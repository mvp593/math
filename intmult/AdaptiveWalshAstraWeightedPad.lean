/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedColumn

/-! Generate spectator padding from dimensions only. The output is the
entire packed bank which scatter consumes; no initial zeros are assumed. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Space
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion
open VisitSplice
open private packedBank from AdaptiveWalshMomentSweep
open private markSlice marked_size from AdaptiveWalshMomentFold
noncomputable section
set_option maxHeartbeats 1100000
variable {p : Parent}

abbrev padding (p : Parent) := walshShiftCount p.k - walshRepairChecks p.k
abbrev seedInput (p : Parent) := (tally (sites p),tally (componentBits p.k+1))
abbrev zeroRow (p : Parent) := markSlice (fun _ : Fin (sites p) => (0 : Record p.k))
abbrev zeroRows (p : Parent) := List.replicate (padding p) (zeroRow p)

theorem empty_tail (f : Check p.k → Fin (sites p) → Record p.k) (b : Shift p.k)
    (hb : walshRepairChecks p.k ≤ b.val) (j : Fin (sites p)) :
    gather p (store p f) b j = 0 := by
  rw [gather,store_physical,dite_eq_right (not_lt_of_ge hb)]

theorem drop_checks (x : p.Bank) :
    (packedBank (gather p (formed x))).drop (walshRepairChecks p.k) = zeroRows p := by
  apply List.ext_getElem
  · simp [packedBank,zeroRows,padding]
  · intro i h₁ h₂
    simp only [packedBank,zeroRows,List.getElem_drop,List.getElem_ofFn,List.getElem_replicate]
    apply congrArg markSlice
    funext j
    exact empty_tail (formedRow x) _ (Nat.le_add_right _ _) j

theorem pad_checks (x : p.Bank) :
    grid (checkGrid (formed x)) ++ zeroRows p = packedBank (gather p (formed x)) := by
  rw [← take_checks,← drop_checks x,List.take_append_drop]

theorem zero_size (p : Parent) : size (zeroRow p) = sites p * (384*p.k+24)+1 :=
  marked_size ⟨_,rfl⟩

theorem seed_size (p : Parent) :
    12*((sites p+1)*(componentBits p.k+2)) ≤ 24*p.volume ∧
    size (tally (padding p)) ≤ 3*p.volume ∧
    size (zeroRow p) ≤ p.volume ∧
    (padding p+1)*size (zeroRow p) ≤ 3*p.volume ∧
    p.k ≤ p.volume ∧ size (seedInput p) ≤ 8*p.volume := by
  obtain ⟨hm,hv,_,hr,_,hp⟩ := vol_dims p
  have h₁ := Nat.le_mul_of_pos_left (sites p*(384*p.k+24)) (physical_positive p).2.1
  have h₂ := Nat.le_mul_of_pos_left (384*p.k+24) hm
  have h₃ := site_volume p
  have h₄ := Nat.sub_le (walshShiftCount p.k) (walshRepairChecks p.k)
  have h₅ := Nat.mul_le_mul_right (sites p*(384*p.k+24)) h₄
  have h₆ : (sites p+1)*(componentBits p.k+2) ≤ 2*(sites p*(384*p.k+24)) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (by unfold componentBits; omega)
  have h₇ := (vol_dims p).2.2.1
  rw [zero_size,Nat.mul_add (padding p+1),Nat.mul_one,Nat.add_mul (padding p),Nat.one_mul]
  simp only [seedInput,size_prod,size_tally,tally_length,padding,componentBits] at *
  omega

theorem saves_size (x : p.Bank) : size (grid (checkGrid (formed x)),zeroRows p) ≤ 3*p.volume+2 := by
  have hp : size (packedBank (gather p (formed x))) ≤ 3*p.volume := by
    rw [walshMomentPackedBank_size]; exact (vol_dims p).2.2.2.2.2
  have h := size_append_right (grid (checkGrid (formed x))) (zeroRows p)
  rw [pad_checks] at h
  simp only [size_prod]; omega

theorem zero_task {I : Type} (P : I → Parent) :
    BoundedTask (fun i => (P i).volume) (fun i => (P i).volume)
      (fun i => send (tally (padding (P i)),seedInput (P i))) (fun i => send (zeroRows (P i))) := by
  let q i := (tally (padding (P i)),zeroRow (P i))
  have init : BoundedTask (fun i => size (tally (padding (P i))) +
        12*((sites (P i)+1)*(componentBits (P i).k+2)))
      (fun i => 12*((sites (P i)+1)*(componentBits (P i).k+2)) + size (tally (padding (P i))))
      (fun i => send (tally (padding (P i)),seedInput (P i))) (fun i => send (q i)) := by
    refine (((walshZeroSlice_bounded.on fun i => seedInput (P i)).right
      (fun i => send (tally (padding (P i)))))).conform ?_ ?_ (fun _ => rfl) ?_
    · intro i; simp only [tally_length]; rfl
    · intro i; simp only [tally_length]; rfl
    · intro i; simp only [seedInput,walshZeroSlice_eq]; rfl
  have gen := (BoundedTask.of_time generate).on q
  refine ((init.compose gen).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_).bound 32 32 ?_ ?_
  · intro i; simp only [q,tally_length,zeroRows]
  all_goals
    intro i
    obtain ⟨hs,ht,hz,hg,_⟩ := seed_size (P i)
    have hq : (send (q i)).count = size (tally (padding (P i))) + size (zeroRow (P i)) + 1 := size_prod _
    simp only [q,tally_length] at hq ⊢
    omega

abbrev padInput (x : p.Bank) := (grid (checkGrid (formed x)),tally (padding p),seedInput p)

theorem pad_task {I : Type} (P : I → Parent) (x : (i : I) → (P i).Bank) :
    BoundedTask (fun i => (P i).volume) (fun i => (P i).volume)
      (fun i => send (padInput (x i))) (fun i => send (packedBank (gather (P i) (formed (x i))))) := by
  have e : Easy (fun q : List WalshMomentSlice × List WalshMomentSlice => q.1 ++ q.2) := by fun_prop
  let r i := grid (checkGrid (formed (x i)))
  have a := (zero_task P).right (fun i => send (r i))
  have b := (BoundedTask.of_time e).on (fun i => (r i,zeroRows (P i)))
  refine ((a.compose b).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg send (pad_checks (x i)))).bound 10 10 ?_ ?_
  all_goals
    intro i
    have hs := saves_size (x i)
    have hg := check_grid_size (formed (x i))
  · change size (grid (checkGrid (formed (x i)))) + (P i).volume +
      size (grid (checkGrid (formed (x i))),zeroRows (P i)) + 1 ≤ _
    omega
  · change max ((P i).volume + size (grid (checkGrid (formed (x i)))))
      (size (grid (checkGrid (formed (x i))),zeroRows (P i)) +
        size (grid (checkGrid (formed (x i))),zeroRows (P i))) + 1 ≤ _
    omega

#print axioms pad_checks
#print axioms zero_task
#print axioms pad_task
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
