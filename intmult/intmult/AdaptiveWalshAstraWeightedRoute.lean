/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedTiles

/-! Both orientations of physical gather/scatter have exactly shift-count
passes and one bank's asymptotic arena, even at arbitrary spectator counts. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Space
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion
open VisitSplice
open private packedBank from AdaptiveWalshMomentSweep
noncomputable section
set_option maxHeartbeats 900000
variable {X : Type} [Codec X]

theorem size_flat (l : List (List X)) : size l.flatten + 2*l.length = size l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have e := size_append_right x xs.flatten
    simp only [List.flatten_cons,List.length_cons,size_cons]; omega

theorem grid_bounds {m n w s V : ℕ} (a : Fin m → Fin n → List X)
    (hm : 0 < m) (hn : 0 < n) (hw : 0 < w) (hs : w ≤ s) (hv : m*n*s+1 = V)
    (ha : ∀ i j, size (a i j) = s+1) :
    size (tally n) ≤ 3*V ∧ size (tally w) ≤ 3*V ∧
    size (tally m,tally n) ≤ 7*V ∧ size (grid a).flatten.flatten = V ∧
    size (grid a).flatten ≤ 3*V ∧ size (grid a) ≤ 5*V ∧ size (grid (flip a)) ≤ 5*V := by
  obtain ⟨hf,hg⟩ := flat_size a ha
  have hb := (flat_size (flip a) (fun i j => ha j i)).2
  have h := size_flat (grid a).flatten
  rw [(flatten_tiles a).1] at h
  rw [Nat.mul_comm n m] at hb
  have h₁ := Nat.le_mul_of_pos_left n hm
  have h₂ := Nat.le_mul_of_pos_right m hn
  have h₃ := Nat.le_mul_of_pos_left s (Nat.mul_pos hm hn)
  have h₄ := Nat.le_mul_of_pos_right (m*n) (hw.trans_le hs)
  simp only [size_prod,size_tally,tally_length]
  simp only [Nat.mul_add,Nat.mul_one] at hf hg hb
  omega

abbrev routeInput (m n w : ℕ) (l : List X) :=
  (tally n, (tally m,tally n), (tally (m*n),tally w), l)

theorem turn_task {I : Type} {m n w s : I → ℕ} (byRows : Bool) (V : I → ℕ)
    (a : (i : I) → Fin (m i) → Fin (n i) → List X)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (hs : ∀ i, w i ≤ s i)
    (hv : ∀ i, m i*n i*s i+1 = V i)
    (ha : ∀ i j k, (a i j k).length = w i) (hb : ∀ i j k, size (a i j k) = s i+1) :
    let passes i := if byRows then m i else n i
    BoundedTask (fun i => (passes i+1)*V i) V
      (fun i => send (routeInput (m i) (n i) (w i) (grid (a i)).flatten.flatten))
      (fun i => send (grid (flip (a i)))) := by
  intro passes
  have run := ((partition_task a hn hw ha).right (fun i => send (tally (n i)))).compose
    (grid_turn byRows a)
  refine run.bound 80 60 ?_ ?_
  all_goals
    intro i
    obtain ⟨ht,hw',hc,hf,hr,hg,_⟩ := grid_bounds (a i) (hm i) (hn i) (hw i) (hs i) (hv i) (hb i)
    have hp : 0 < V i := by rw [← hv]; omega
    have hq : size (tally (n i),grid (a i))+1 ≤ 10*V i := by simp only [size_prod]; omega
  · have he := Nat.mul_le_mul_left (4*(passes i+1)) hq
    rw [show 4*(passes i+1)*(10*V i) = 40*((passes i+1)*V i) by ring] at he
    have hu : V i ≤ (passes i+1)*V i := Nat.le_mul_of_pos_left (V i) (Nat.succ_pos (passes i))
    change size (tally (n i)) + (size (tally (m i),tally (n i)) +
      (size (tally (w i)) + size (grid (a i)).flatten.flatten) +
      (size (tally (n i)) + size (grid (a i)).flatten)) +
      4*(passes i+1)*(size (tally (n i),grid (a i))+1)+1 ≤ _
    omega
  · change max (size (tally (m i),tally (n i)) +
      (size (tally (w i)) + size (grid (a i)).flatten.flatten) +
      (size (tally (n i)) + size (grid (a i)).flatten) + size (tally (n i)))
      (4*(size (tally (n i),grid (a i))+3))+1 ≤ _
    omega

variable {p : Parent}

theorem vol_tiles (p : Parent) :
    slabs p*walshShiftCount p.k*(cells p*(384*p.k+24))+1 = p.volume := by
  rw [← Nat.mul_assoc (slabs p * _),dimensions]; rfl

theorem cells_size (p : Parent) : cells p ≤ cells p*(384*p.k+24) :=
  Nat.le_mul_of_pos_right _ (by omega)

theorem tile_bounds (x : p.Bank) :
    size (grid (tile x)) ≤ 5*p.volume ∧ size (grid (flip (tile x))) ≤ 5*p.volume := by
  obtain ⟨hg,hr,hi⟩ := physical_positive p
  exact (grid_bounds (tile x) hg hr hi (cells_size p) (vol_tiles p) (tile_size x)).2.2.2.2.2

abbrev gatherInput (x : p.Bank) := routeInput (slabs p) (walshShiftCount p.k) (cells p) (p.words x)
abbrev scatterInput (x : p.Bank) :=
  (tally (slabs p),(tally (walshShiftCount p.k),tally (slabs p)),
    (tally (walshShiftCount p.k*slabs p),tally (cells p)),packedBank (gather p x))

variable {I : Type} (P : I → Parent) (x : (i : I) → (P i).Bank)

theorem gather_task :
    BoundedTask (fun i => (walshShiftCount (P i).k+1)*(P i).volume) (fun i => (P i).volume)
      (fun i => send (gatherInput (x i))) (fun i => send (packedBank (gather (P i) (x i)))) := by
  have h := turn_task false (fun i => (P i).volume) (fun i => tile (x i))
    (fun i => (physical_positive (P i)).1) (fun i => (physical_positive (P i)).2.1)
    (fun i => (physical_positive (P i)).2.2) (fun i => cells_size (P i)) (fun i => vol_tiles (P i))
    (fun i => tile_length (x i)) (fun i => tile_size (x i))
  have fin := (BoundedTask.of_time (Easy.flatten (X := Dusk.Pair)).mapping).on
    (fun i => grid (flip (tile (x i))))
  refine ((h.compose fin).conform (fun _ => rfl) (fun _ => rfl)
    (fun i => by rw [tile_words]) (fun i => congrArg send (tile_packed (x i)))).bound 7 10 ?_ ?_
  · intro i
    have h₁ := (tile_bounds (x i)).2
    have h₂ : (P i).volume ≤ (walshShiftCount (P i).k+1)*(P i).volume := Nat.le_mul_of_pos_left (P i).volume (Nat.succ_pos (walshShiftCount (P i).k))
    change (walshShiftCount (P i).k+1)*(P i).volume + size (grid (flip (tile (x i)))) + 1 ≤ _
    omega
  · intro i; have h₁ := (tile_bounds (x i)).2
    change max (P i).volume (size (grid (flip (tile (x i)))) + size (grid (flip (tile (x i))))) + 1 ≤ _
    omega

omit [Codec X] in
theorem map_flat_flat (l : List (List (List X))) :
    (l.map List.flatten).flatten = l.flatten.flatten := by
  induction l with
  | nil => rfl
  | cons r l ih => simp only [List.map_cons,List.flatten_cons,List.flatten_append,ih]

theorem scatter_size (y : p.Bank) : size (scatterInput y) ≤ 24*p.volume := by
  obtain ⟨hg,hr,hi⟩ := physical_positive p
  have hv := vol_tiles p
  have h₁ := Nat.le_mul_of_pos_left (walshShiftCount p.k) hg
  have h₂ := Nat.le_mul_of_pos_right (slabs p) hr
  have h₃ := Nat.le_mul_of_pos_left (cells p*(384*p.k+24)) (Nat.mul_pos hg hr)
  have h₄ := Nat.le_mul_of_pos_right (slabs p * walshShiftCount p.k) (hi.trans_le (cells_size p))
  have h₅ := cells_size p
  have h₆ := (tile_bounds y).2
  have h₇ : size (packedBank (gather p y)) ≤ size (grid (flip (tile y))) := by
    have e := size_flat ((grid (flip (tile y))).map List.flatten)
    rw [List.length_map,map_flat_flat] at e
    have f := size_flat (grid (flip (tile y)))
    have g := size_flat (grid (flip (tile y))).flatten
    rw [← tile_packed]
    omega
  simp only [scatterInput,size_prod,size_tally,tally_length,Nat.mul_comm (walshShiftCount p.k) (slabs p)]
  omega

theorem scatter_task :
    BoundedTask (fun i => (walshShiftCount (P i).k+1)*(P i).volume) (fun i => (P i).volume)
      (fun i => send (scatterInput (x i))) (fun i => send ((P i).words (x i))) := by
  have h := turn_task true (fun i => (P i).volume) (fun i => flip (tile (x i)))
    (fun i => (physical_positive (P i)).2.1) (fun i => (physical_positive (P i)).1)
    (fun i => (physical_positive (P i)).2.2) (fun i => cells_size (P i))
    (fun i => by rw [Nat.mul_comm (walshShiftCount _) (slabs _)]; exact vol_tiles _)
    (fun i j k => tile_length (x i) k j) (fun i j k => tile_size (x i) k j)
  have e : Easy (fun q : Tally × (Tally × Tally) × (Tally × Tally) × List WalshMomentSlice =>
      (q.1,q.2.1,q.2.2.1,q.2.2.2.flatten)) := by fun_prop
  have prep : BoundedTask (fun i => size (scatterInput (x i))) (fun i => size (scatterInput (x i)) + size (scatterInput (x i)))
      (fun i => send (scatterInput (x i)))
      (fun i => send (routeInput (walshShiftCount (P i).k) (slabs (P i)) (cells (P i))
        (grid (flip (tile (x i)))).flatten.flatten)) := by
    refine ((BoundedTask.of_time e).on (fun i => scatterInput (x i))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
    intro i; simp only [scatterInput,← tile_packed,map_flat_flat,routeInput]
  have fin := (BoundedTask.of_time ((Easy.flatten (X := WalshMomentSlice)).compose Easy.flatten)).on
    (fun i => grid (tile (x i)))
  refine (((prep.compose h).compose fin).conform (fun _ => rfl) (fun _ => rfl)
    (fun i => rfl) (fun i => congrArg send (tile_words (x i)))).bound 32 50 ?_ ?_
  · intro i
    have h₁ := (tile_bounds (x i)).1
    have h₂ : (P i).volume ≤ (walshShiftCount (P i).k+1)*(P i).volume :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h₃ := scatter_size (x i)
    change size (scatterInput (x i)) + (walshShiftCount (P i).k+1)*(P i).volume +
      size (grid (tile (x i))) + 1 ≤ _
    omega
  · intro i; have h₁ := (tile_bounds (x i)).1; have h₃ := scatter_size (x i)
    change max (max (size (scatterInput (x i))+size (scatterInput (x i))) (P i).volume)
      (size (grid (tile (x i)))+size (grid (tile (x i)))) + 1 ≤ _
    omega

#print axioms turn_task
#print axioms gather_task
#print axioms scatter_task
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
