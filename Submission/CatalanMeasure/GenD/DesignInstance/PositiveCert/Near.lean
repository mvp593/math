/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.DesignInstance.PositiveControl.Near
public import Submission.CatalanMeasure.GenD.DesignInstance.PositiveCert.Data

@[expose] public section

/-!
# D58, bank K590: the first coefficient `p_1 ≥ 9/50` of the K590 witness
(the near-field inequality itself is `Cert.near_residual_field_le_d58`, independent of the witness).
-/

namespace CatalanMeasure.GenD.D58.Cert590
open CatalanMeasure.CellCert CatalanMeasure.Cert OAI.InternalCatalan Set
noncomputable section

-- BEGIN GENERATED FIRSTQ (phase2-data/consts/firstq_emit.py)
-- kcost: 0.090 s estimated; first coefficient plus 75 tails, about 12 rational operations/tail.
theorem firstQ_data : (9 / 50 : ℚ) ≤ Cert.firstQ Pc P := by
  unfold Cert.firstQ; decide +kernel

theorem first_lower : (9 / 50 : ℝ) ≤ trialSeqS Pc P 1 := by
  rw [Cert.trialSeqS_one]
  have h : (((9 / 50 : ℚ)) : ℝ) ≤ ((Cert.firstQ Pc P : ℚ) : ℝ) := Rat.cast_le.mpr firstQ_data
  push_cast at h
  exact h
-- END GENERATED FIRSTQ

end
end CatalanMeasure.GenD.D58.Cert590

#print axioms CatalanMeasure.GenD.D58.Cert590.firstQ_data
#print axioms CatalanMeasure.GenD.D58.Cert590.first_lower
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
