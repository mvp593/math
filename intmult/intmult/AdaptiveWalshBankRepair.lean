/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankMajor
import AdaptiveWalshStrokeRepairCaps

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
open OAI.Computability.NearSquareRoot PhysicalWalshNode WalshGeneratedPhysical
open AstraWeighted Recenter StrokeKernel Lift
noncomputable section
set_option maxHeartbeats 380000
variable {p : Parent} {k l r : ℕ} {R z x : ℝ}

theorem arity_reserve (k : ℕ) : (A k : ℝ) ≤ reserve k := by
  apply cast_reserve (n := 3) _ (by decide)
  apply (A_le_W k).trans
  simpa using factor (k := k) (m := 1) (n := 2) (c := 4) (by decide)

theorem shift_reserve (k : ℕ) : (walshShiftCount k : ℝ) ≤ reserve k :=
  cast_reserve (n := 1) (by simpa using shifts_W k) (by decide)

theorem check_reserve (k : ℕ) : (walshRepairChecks k : ℝ) ≤ reserve k :=
  cast_reserve (n := 1) (by simpa using checks_W k) (by decide)

theorem Major.response (a : Major k R z x r l) : Major k R z (responseGain k * x) r (l+2) := by
  rw [responseGain,mul_assoc]
  exact (a.batch (by positivity) (weight_reserve k)).batch (by positivity) (check_reserve k)

theorem Major.lifted (a : Major k R z x r l) :
    Major k R z (((walshShiftCount k:ℝ)+1)^walshRepairChecks k * x) r (l+1) :=
  a.batch (by positivity) (lift_reserve k)

theorem Major.finer {m n : ℕ} (a : Major k R z (spike m) 0 0) (h : m ≤ n) :
    Major k R z (spike n) 0 0 := a.smaller (by unfold spike; positivity)
  (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h))

abbrev Rel (p : Parent) := Major p.k (widthGain p)

theorem repair_errors (a : Rel p z (spike (60*p.k)) 0 0) :
    Rel p z (solverNoise p (widthGain p * z)) 1 6 ∧
    Rel p z (inverseNoise p (widthGain p * z)) 2 9 ∧
    Rel p z (repairNoise p (widthGain p * z)) 2 12 := by
  have e := a.finer (show 60*p.k ≤ 70*p.k by omega)
  have u := (Major.start p.k a.spatial a.base le_rfl).space.batch (Nat.cast_nonneg _) (arity_reserve p.k)
  have v := (e.batch (Nat.cast_nonneg _) (shift_reserve p.k)).space
  have sample := (u.plus v).batch (by positivity) (scale_reserve p.k)
  have s := (sample.plus sample).response
  have i := u.plus (a.plus s.twice).space
  have b := a.finer (show 60*p.k ≤ 61*p.k by omega)
  exact ⟨s,i,e.plus (i.plus b.twice).lifted⟩

#print axioms repair_errors
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
