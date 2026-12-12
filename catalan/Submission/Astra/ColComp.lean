/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColMom
import Submission.Astra.LiftData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 900000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI AnchorE2 AnchorE2Core AnchorE2Data TerminalC
  CapFields CapSourceData CompletedGas UnsignedInstance RowCertMoved Measure270 T4Instance T4LeafDefs
  CatalanMeasure.Signed.ChebSquare OAI.InternalCatalan
noncomputable section

abbrev deltaA := trialSeqOf rowMove (2^120)
abbrev deltaV := trialSeqOf scaledV (2^120)

theorem scaled (l : List ℤ) : trialSeqOf (smulZ (2^80) l) (2^120) = trialSeqOf l (2^40) := by
  funext k
  simp only [smulZ,trialSeqOf,List.getD_eq_getElem?_getD,List.getElem?_map]
  split_ifs
  · rfl
  cases l[k-1]? <;> simp <;> ring

theorem unscale : deltaV = trialSeqOf colMove (2^40) := by
  unfold deltaV
  rw [show scaledV = smulZ (2^80) colMove by decide +kernel,scaled]

theorem div80 (l : List ℤ) (h : l.length = 80) : ∀ j < l.length, ((j:ℤ)+1) ∣ Lc := by
  intro j hj
  simpa using Lc_div (j+1) (by omega) (by omega)

theorem row_eval : evalZ (zRof Lc rowMove scaledV) = fun _ => (intercept:ℝ) := by
  rw [row_poly]
  funext x
  have zeros (n : ℕ) : evalZ (List.replicate n 0) x = 0 := by
    induction n with
    | zero => simp [evalZ]
    | succ n ih => rw [List.replicate_succ,evalZ,ih]; simp
  rw [evalZ,zeros]; ring

theorem compensation (x : ℝ) : -(2 * barrierTrialT deltaA x) - barrierTrialS deltaV x ≤ 1568/100000000 := by
  have h : (intercept:ℝ) = ((2:ℝ)^120*Lc) * (2 * barrierTrialT deltaA x + barrierTrialS deltaV x) := by
    change (fun _ : ℝ => (intercept:ℝ)) x = _
    rw [← row_eval]
    unfold zRof barrierTrialT barrierTrialS
    rw [evalZ_addL, evalZ_smulL, evalZ_cheb_sum _ _ (div80 _ rowLen), evalZ_pow_sum _ _ (div80 _ scaledLen),
        tsum_eq_sum (s := Finset.range rowMove.length) (by
          intro j hj
          rw [Finset.mem_range, not_lt] at hj
          rw [show deltaA (j+1) = 0 from trialSeqOf_support _ _ (by omega), zero_mul, zero_div]),
        tsum_eq_sum (s := Finset.range scaledV.length) (by
          intro j hj
          rw [Finset.mem_range, not_lt] at hj
          rw [show deltaV (j+1) = 0 from trialSeqOf_support _ _ (by omega), zero_mul, zero_div]),mul_add]
    simp only [Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;>
      simp only [deltaA,deltaV,trialSeqOf,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] <;> push_cast <;> ring
  have h' : (0:ℝ) < Lc := by exact_mod_cast Lc_pos
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^120 * Lc by positivity)
  have cost : -(intercept:ℝ) ≤ 2^120 * Lc * (1568/100000000) := by norm_num [intercept,Lc]
  linarith only [h,cost]

#print axioms compensation
end
end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
