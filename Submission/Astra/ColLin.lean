/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColDefs
import Submission.Astra.ColIntegral

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI TerminalC CapFields CapSourceData CompletedGas UnsignedInstance
  Measure270 T4Instance T4LeafDefs AnchorE2 AnchorE2Core
noncomputable section

private theorem const_phys (L : List YCell) (t : ℝ) :
    physL L (fun _ => t) = massL L * t := by
  induction L with
  | nil => simp [physL, massL]
  | cons c L ih =>
    simp only [physL, massL, List.map_cons, List.sum_cons, add_mul] at ih ⊢
    rw [ih, YCell.phys, YCell.avg, intervalIntegral.integral_const, smul_eq_mul]
    have h := sub_ne_zero.mpr c.lo_lt.ne'
    field_simp

theorem delta_cost : 2 * barrierInner (rowT (refRowF 0)) deltaA +
    barrierInner (anchorV (refRowF 0) (refColF 0)) deltaV ≤ 821/10000000 := by
  unfold deltaA deltaV
  rw [inner_eq (Lc := Lc) refRow_cells (by positivity) Lc_pos
    (by rw [rowLen,scaledLen]) (div80 _ rowLen)]
  have hM : massL (refRowF 0) = 1 := aB_zero
  rw [row_eval, const_phys, hM, one_mul, col_poly]
  have hp : (0:ℝ) < Lc := by exact_mod_cast Lc_pos
  have hc : (colSum colZ Lc (sumP col0) col0 : ℝ) ≤
      ((refColF 0).map fun c => c.avg (evalZ colZ)).sum := by
    simp only [refColF, ite_true]
    exact col_sum_ge Lc_pos (by intro m hm hh; rw [zLen] at hh; exact Lc_div m hm (by omega)) col0_tot col0 col0_ok
  refine le_trans (b := ((intercept:ℝ) - 2*(colSum colZ Lc (sumP col0) col0 : ℝ)) /
      (((2^120:ℕ):ℝ) * Lc)) (div_le_div_of_nonneg_right (by linarith only [hc]) (by positivity)) ?_
  rw [integral]
  have h := (Rat.cast_le (K := ℝ)).mpr cost
  push_cast at h ⊢
  rw [show (2:ℝ)^120 = 1329227995784915872903807060280344576 by norm_num] at h
  exact h

theorem linear : 2 * barrierInner (rowT (refRowF 0)) updatedA +
    barrierInner (anchorV (refRowF 0) (refColF 0)) updatedV ≤ 1/100000 := by
  have hv : ∀ k, 161 ≤ k → dv0S k = 0 := nearData.hv0
  rw [funext a_eq,funext v_eq,barrierInner_add_right _ Lift.support ra_support,
    barrierInner_add_right _ hv rv_support]
  have h : 2 * barrierInner (rowT (refRowF 0)) Lift.amended +
      barrierInner (anchorV (refRowF 0) (refColF 0)) dv0S ≤ ((-721 : ℤ) : ℝ) / 10000000 := Lift.Llift
  push_cast at h
  linarith only [h,delta_cost]

#print axioms linear
end
end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
