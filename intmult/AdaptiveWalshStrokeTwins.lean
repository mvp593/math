/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeCombine

namespace AdaptiveTape.NativeSite.AstraMint.StrokeCols
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint PhysicalWalshNode
open AdaptiveTape.SharedExecution.AstraWeighted
open AdaptiveTape.SharedExecution.VisitSplice
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {I : Type} {p : Parent}

abbrev Controls := ((Tally × Tally) × Tally × Tally × Tally × Tally) × Tally × Tally
abbrev Data := List Dusk.Pair

def controls (p : Parent) : Controls :=
  (((tally (Lift.bits p.k),tally p.k), tally (walshShiftCount p.k), tally (slabs p),
    tally (slabs p * walshShiftCount p.k), tally (cells p)), tally (sites p), tally (walshRepairChecks p.k))

theorem ctrl_size (p : Parent) (small : walshShiftCount p.k ≤ p.k) :
    size (controls p) ≤ 40*p.volume := by
  obtain ⟨_,hv,hm,hr,hc,_⟩ := vol_dims p
  obtain ⟨hg,_,hi⟩ := physical_positive p
  have ha : slabs p ≤ sites p := Nat.le_mul_of_pos_right _ hi
  have hb : cells p ≤ sites p := Nat.le_mul_of_pos_left _ hg
  have he := dimensions p
  have h₁ := Nat.le_mul_of_pos_right (slabs p * walshShiftCount p.k) hi
  have h₂ := Nat.le_mul_of_pos_right (extent p) (show 0 < 384*p.k+24 by omega)
  have h₃ : extent p*(384*p.k+24)+1 = p.volume := rfl
  have hh : size (tally (Lift.bits p.k),tally p.k) ≤ p.volume :=
    header_le_volume (P := fun _ : Unit => p) () small
  simp only [controls,size_prod,size_tally,tally_length] at hh ⊢
  omega

def attach (z : Data × Controls) :=
  let r := z.2.1.2.1
  let m := z.2.1.2.2.1
  let dims := z.2.1.2.2.2
  (m,(r,m),dims,r,z.2.1.1,z.2.2.1,z.2.2.2,r,(m,r),dims,z.1)

theorem attach_eq (x : p.Bank) : attach (p.words x, controls p) = fields x := by
  unfold fields scatterInput
  rw [Nat.mul_comm (walshShiftCount p.k) (slabs p)]
  rfl

variable (P : I → Parent) (u v : ∀ i, (P i).Bank)
abbrev t (p : Parent) := (walshShiftCount p.k+1)*p.volume

theorem single (small : ∀ i, walshShiftCount (P i).k ≤ (P i).k) :
    BoundedTask (fun i => t (P i)) (fun i => (P i).volume)
      (fun i => send ((P i).words (u i),controls (P i)))
      (fun i => send ((P i).words (shifted (u i)))) := by
  have a := (BoundedTask.of_time (show Easy attach by unfold attach; fun_prop)).on
    (fun i => ((P i).words (u i),controls (P i)))
  have b := (shift P u small).conform (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg send (attach_eq (u i)).symm) (fun _ => rfl)
  refine (a.compose b).bound 44 86 ?_ ?_
  all_goals
    intro i
    have w := (P i).words_le (u i)
    have h := ctrl_size (P i) (small i)
    have e : size ((P i).words (u i),controls (P i)) =
        size ((P i).words (u i)) + size (controls (P i)) + 1 := rfl
    have hv : (P i).volume ≤ t (P i) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · change size ((P i).words (u i),controls (P i)) + t (P i) + 1 ≤ _
    omega
  · change max (size ((P i).words (u i),controls (P i)) + size ((P i).words (u i),controls (P i))) (P i).volume + 1 ≤ _
    omega

def split (z : (Data × Data) × Controls) := ((z.1.1,z.2),(z.1.2,z.2))

theorem pair (small : ∀ i, walshShiftCount (P i).k ≤ (P i).k) :
    BoundedTask (fun i => t (P i)) (fun i => (P i).volume)
      (fun i => send (((P i).words (u i),(P i).words (v i)),controls (P i)))
      (fun i => send ((P i).words (shifted (u i)),(P i).words (shifted (v i)))) := by
  let z := fun i => (((P i).words (u i),(P i).words (v i)),controls (P i))
  have a := (BoundedTask.of_time (show Easy split by unfold split; fun_prop)).on z
  have b := (single P u small).left (fun i => send ((P i).words (v i),controls (P i)))
  have c := (single P v small).right (fun i => send ((P i).words (shifted (u i))))
  refine (a.compose (b.compose c)).bound 50 95 ?_ ?_
  all_goals
    intro i
    have w := (P i).words_le (u i)
    have q := (P i).words_le (v i)
    have h := ctrl_size (P i) (small i)
    have y := (P i).words_le (shifted (u i))
    have hv : (P i).volume ≤ t (P i) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have sz : size (z i) ≤ 42 * (P i).volume + 2 := by
      change size ((P i).words (u i)) + size ((P i).words (v i)) + 1 + size (controls (P i)) + 1 ≤ _
      omega
  · change size (z i) + (t (P i) + (size ((P i).words (shifted (u i))) + t (P i))) + 1 ≤ _
    omega
  · change max (size (z i)+size (z i)) (max ((P i).volume + size ((P i).words (v i),controls (P i)))
      ((P i).volume + size ((P i).words (shifted (u i))))) + 1 ≤ _
    have e : size ((P i).words (v i),controls (P i)) =
        size ((P i).words (v i)) + size (controls (P i)) + 1 := rfl
    omega

#print axioms ctrl_size
#print axioms single
#print axioms pair
end
end AdaptiveTape.NativeSite.AstraMint.StrokeCols
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
