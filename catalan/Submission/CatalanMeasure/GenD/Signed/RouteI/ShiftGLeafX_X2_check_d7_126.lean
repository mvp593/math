/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.RouteI.ShiftGLeaf

@[expose] public section

namespace CatalanMeasure.GenD.Signed.RouteI.ShiftGLeafX
open CatalanMeasure.GenD.Signed.RouteI.UnsignedInstance CatalanMeasure.GenD.Signed.RouteI.T4Instance
  CatalanMeasure.GenD.Signed.RouteI.ShiftGLeaf OAI.InternalCatalan

/-- Dyadic subtree (17 cell tests). -/
theorem X2_check_d7_126 : checkZ (compLin (-1) 2 (combZ (1484272 * 2 ^ 24 * 5342931457063200) (wts (4 * 10 ^ 8) 5342931457063200 du40)
    (wts (10 ^ 8) 5342931457063200 dv40))) 7 126 7 = true := by
  decide +kernel

end CatalanMeasure.GenD.Signed.RouteI.ShiftGLeafX
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
