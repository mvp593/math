/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.CellCert.NormClosed
public import Submission.CatalanMeasure.GenD.DesignInstance.PositiveCert.NormLogBounds
public import Submission.CatalanMeasure.GenD.DesignInstance.PositiveCert.Data

@[expose] public section

namespace CatalanMeasure.GenD.D58.Cert590
open CatalanMeasure.CellCert CatalanMeasure.Cert OAI.InternalCatalan
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
theorem nlP_0 : logUpperOK (((P.drop (2 * 0)).take 2).flatMap (rowTerms P)) (logBsP.getD 0 0) = true := by decide +kernel
theorem nlP_1 : logUpperOK (((P.drop (2 * 1)).take 2).flatMap (rowTerms P)) (logBsP.getD 1 0) = true := by decide +kernel
theorem nlP_2 : logUpperOK (((P.drop (2 * 2)).take 2).flatMap (rowTerms P)) (logBsP.getD 2 0) = true := by decide +kernel
theorem nlP_3 : logUpperOK (((P.drop (2 * 3)).take 2).flatMap (rowTerms P)) (logBsP.getD 3 0) = true := by decide +kernel
theorem nlP_4 : logUpperOK (((P.drop (2 * 4)).take 2).flatMap (rowTerms P)) (logBsP.getD 4 0) = true := by decide +kernel
theorem nlP_5 : logUpperOK (((P.drop (2 * 5)).take 2).flatMap (rowTerms P)) (logBsP.getD 5 0) = true := by decide +kernel
end CatalanMeasure.GenD.D58.Cert590
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
