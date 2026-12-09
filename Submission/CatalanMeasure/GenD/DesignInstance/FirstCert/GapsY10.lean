/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module
public import Submission.CatalanMeasure.GenD.DesignInstance.FirstCert.Foundations
public meta import Submission.CatalanMeasure.GenD.DesignInstance.FirstCert.FieldsData
public import Submission.CatalanMeasure.Cert.HomWitness
@[expose] public section
namespace CatalanMeasure.GenD.D58.FirstCert
open CatalanMeasure.Cert
set_option maxRecDepth 1000000
set_option maxHeartbeats 6000000
theorem checkY_10 : ipNoRootCheck AZY (30070569:ℤ) (34479177:ℤ) (100000000:ℤ)=true := by
  certify_hom_gap
theorem gapY_10 : PieceNoRoot AY ((30070569 / 100000000 : ℚ),(34479177 / 100000000 : ℚ),false) := by
  intro _
  exact noRoot_of_integer_check hScaleY hIntY
    (a := 30070569) (b := 34479177) (d := 100000000)
    (by norm_num) (by norm_num) checkY_10
end CatalanMeasure.GenD.D58.FirstCert
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
