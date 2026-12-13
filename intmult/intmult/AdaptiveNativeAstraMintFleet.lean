/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.BoundedProgramForget
import OAI.Computability.IntegerMultiplication.Code.Zip
import AdaptiveNativeAstraMintList

/-! A stream of calls on a ghost-indexed family of buffers. The calls are
on the actual numbered records, not on all possible contents of a record. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Staff
open OAI.Computability.NearSquareRoot Space
set_option maxHeartbeats 700000

variable {I X Y Z : Type} [Codec X] [Codec Y] [Codec Z]

theorem counts {a b : I → Tree} {t s : I → ℕ} (h : BoundedTask t s a b) :
    ∃ C, ∀ i, (a i).count ≤ C*(s i+1) ∧ (b i).count ≤ C*(s i+1) := by
  obtain ⟨cmd,C,run⟩ := h
  refine ⟨C,fun i => ?_⟩
  obtain ⟨_,_,H⟩ := run i [] (fun _ => []) 0 (by simp [letters])
  have st := H.start 0; have en := H.finish 0
  rw [letters_here] at st en
  simpa only [Tree.spell_length,letters,List.flatMap_nil,List.append_nil,Nat.zero_add] using And.intro st en

variable {n t : I → ℕ}

def stream (x : Across n → X) (i : I) := List.ofFn (fun j : Fin (n i) => x ⟨i,j⟩)

private def idx (n : I → ℕ) (i : I) : List (Across n) := List.ofFn (fun j : Fin (n i) => ⟨i,j⟩)

private theorem forest_stream (x : Across n → X) (i : I) :
    Task.forest (fun j => send (x j)) (idx n i) = send (stream x i) := by
  rw [← Task.forest_map,Task.forest_send,idx,List.map_ofFn]; rfl

private theorem zipStreams (x : Across n → X) (y : Across n → Y) :
    Task (fun i => size (stream x i) + size (stream y i))
      (fun i => send (stream x i,stream y i)) (fun i => send (stream (fun j => (x j,y j)) i)) := by
  have h := (Task.zipTrees (fun j => send (x j)) (fun j => send (y j))).on (idx n)
  refine h.conform ?_ ?_ ?_
  · intro i; rw [forest_stream,forest_stream]; rfl
  · intro i; rw [forest_stream,forest_stream]; rfl
  · intro i; exact forest_stream (fun j => (x j,y j)) i

private theorem tabMap {x : Across n → X} {y : Across n → Y}
    (h : Task (fun j => t j.1) (fun j => send (x j)) (fun j => send (y j))) :
    Task (fun i => n i*t i + size (stream x i))
      (fun i => send (stream x i)) (fun i => send (stream y i)) := by
  let u (p : {p : I × Across n // p.1 = p.2.1}) := p.val.2
  have m := Task.mapTask I (fun _ j => send (x j)) (fun _ j => send (y j))
      (a := fun i _ => t i) (B := fun i j => i = j.1)
      ((h.on u).conform (fun p => congrArg t p.property.symm) (fun _ => rfl) (fun _ => rfl))
  refine (m.on (fun i => ⟨(i,idx n i),fun j hj => ?_⟩)).conform ?_ ?_ ?_
  · change j ∈ idx n i at hj; unfold idx at hj; obtain ⟨q,rfl⟩ := List.mem_ofFn.mp hj; rfl
  · intro i
    change costSum (fun _ => t i) (idx n i) + (Task.forest (fun j => send (x j)) (idx n i)).count = _
    rw [forest_stream]
    simp only [costSum,List.map_const',idx,List.length_ofFn,List.sum_replicate,smul_eq_mul]; rfl
  · exact forest_stream x
  · exact forest_stream y

def fleet (n t : I → ℕ) (i : I) := (n i+1)*(t i+1)

/-- Merge the ordinal header stream and the live stream, and run each
command once. Time and peak both pay at most the fleet price. -/
theorem parallel {x : Across n → X} {y : Across n → Y} {z : Across n → Z}
    (h : BoundedTask (fun j => t j.1) (fun j => t j.1)
      (fun j => send (x j,y j)) (fun j => send (z j))) :
    BoundedTask (fleet n t) (fleet n t)
      (fun i => send (stream x i,stream y i)) (fun i => send (stream z i)) := by
  obtain ⟨C,hC⟩ := counts h
  let f := fun j => (x j,y j)
  have sizeAll (i : I) {A : Type} [Codec A] (a : Across n → A)
      (ha : ∀ j, size (a j) ≤ size (f j)) : size (stream a i) ≤ (C+2) * fleet n t i := by
    have H := sizeTab (fun j => a ⟨i,j⟩) (B := C*(t i+1)) (fun j => (ha _).trans (hC ⟨i,j⟩).1)
    apply H.trans
    unfold fleet
    nlinarith [Nat.le_add_right (n i * (t i + 1)) (t i + 1)]
  have start := (zipStreams x y).compose (tabMap (x := f) (y := z) (t := t) h.forget)
  have cost (i : I) : size (stream x i,stream y i) +
      (size (stream x i) + size (stream y i) + (n i*t i + size (stream f i))) + 1 ≤
      (5*(C+2)+3)*(fleet n t i+1) := by
    have := sizeAll i x (fun _ => by simp only [f,size_prod]; omega)
    have := sizeAll i y (fun _ => by simp only [f,size_prod]; omega)
    have := sizeAll i f (fun _ => le_rfl)
    have : n i*t i ≤ fleet n t i := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    simp only [size_prod]; rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_succ (C+2)]; omega
  refine (BoundedTask.of_time start).bound (5*(C+2)+3) (5*(C+2)+3) ?_ cost
  intro i; exact le_trans (Nat.add_le_add (Nat.le_add_left ..) le_rfl) (cost i)

#print axioms parallel
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
