/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.LiftSum0
import Submission.Astra.LiftSum1
import Submission.Astra.LiftSum2
set_option maxRecDepth 1000000
set_option maxHeartbeats 2400000
set_option Elab.async false
namespace Astra.Lift
open CatalanMeasure.GenD.Signed.RouteI AnchorE2 AnchorE2Core AnchorE2Data
noncomputable section

theorem shiftedSum : rowSumL zr Lc (br : ℚ) 80 8 (CapSourceData.sumP CapSourceData.row0) Lrow0 =
    (-4096750336483835560626343066575998716734745524532452145436674971941417094290014914964276770010013094095908780395384521651267632399647863 : ℚ) / 1606938044258990275541962092341162602522202993782792835301376 := by
  rw [Lrow0, rowSumL_app, sl0, rowSumL_app, sl1, rowSumL_app, sl2, rowSumL_app, sl3, rowSumL_app, sl4, rowSumL_app, sl5, rowSumL_app, sl6, rowSumL_app, sl7, rowSumL_app, sl8, rowSumL_app, sl9, rowSumL_app, sl10, rowSumL_app, sl11, rowSumL_app, sl12, rowSumL_app, sl13, sl14]
  decide +kernel

theorem final_q : ((-4096750336483835560626343066575998716734745524532452145436674971941417094290014914964276770010013094095908780395384521651267632399647863 : ℚ) / 1606938044258990275541962092341162602522202993782792835301376 - 2 * ((2723861362848541452479412954786615399537947834036496020798695022999232440390886661500547956804732432998800658331391079441314161513274685 : ℚ) / 803469022129495137770981046170581301261101496891396417650688)) / (((2 ^ 40 : ℕ) : ℚ) * (Lc : ℚ)) ≤ -721 / 10000000 := by decide +kernel

theorem Llift :
    2 * CompletedGas.barrierInner (CompletedGas.rowT (CapSourceData.refRowF 0))
        (UnsignedInstance.trialSeqOf movedA (2 ^ 40)) +
      CompletedGas.barrierInner (CompletedGas.anchorV (CapSourceData.refRowF 0) (CapSourceData.refColF 0))
        (UnsignedInstance.trialSeqOf TrialC.dv0 (2 ^ 40)) ≤ ((-721 : ℤ) : ℝ) / 10000000 := by
  have hrow := checkRow
  have hR : rowSum zr Lc (br : ℚ) 80 8 (CapSourceData.sumP CapSourceData.row0) CapSourceData.row0 dat0 =
      (-4096750336483835560626343066575998716734745524532452145436674971941417094290014914964276770010013094095908780395384521651267632399647863 : ℚ) / 1606938044258990275541962092341162602522202993782792835301376 := by
    have := rowSum_flat zr Lc (br : ℚ) 80 8 (CapSourceData.sumP CapSourceData.row0) Lrow0 Lrow0_len
    rw [Lrow0_flat] at this
    rw [show dat0 = (Lrow0.map Prod.snd).flatten from rfl, this]; exact shiftedSum
  have hC : colSum zC0 Lc (CapSourceData.sumP CapSourceData.col0) CapSourceData.col0 = (2723861362848541452479412954786615399537947834036496020798695022999232440390886661500547956804732432998800658331391079441314161513274685 : ℚ) / 803469022129495137770981046170581301261101496891396417650688 := by
    have := colSum_flat zC0 Lc (CapSourceData.sumP CapSourceData.col0) Lcol0
    rw [Lcol0_flat] at this
    rw [this]; exact colsumL0
  have h := E2_bound (la := movedA) (lv := TrialC.dv0) (D := 2 ^ 40)
    (Lc := Lc) (by positivity) Lc_pos
    (by rw [mlen, TrialC.len_dv0]) Lc_div
    (by rw [zr_eq]; decide +kernel) (by rw [zC0_eq]; decide +kernel) (by rw [mlen]; norm_num)
    (k := 80) (N := 8) (dat := dat0) (by rw [zr_eq]; exact hrow)
    (by rw [zr_eq]; decide +kernel) (by rw [zC0_eq]; decide +kernel)
  refine h.trans ?_
  rw [zr_eq, zC0_eq, br_eq, hR, hC]
  have hc := (Rat.cast_le (K := ℝ)).mpr final_q
  push_cast at hc ⊢
  linarith
#print axioms Llift
end
end Astra.Lift
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
