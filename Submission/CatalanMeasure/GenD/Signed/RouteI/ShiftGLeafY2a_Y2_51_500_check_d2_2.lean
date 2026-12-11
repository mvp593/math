/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.RouteI.ShiftGLeaf

@[expose] public section

namespace CatalanMeasure.GenD.Signed.RouteI.ShiftGLeafY2a
open CatalanMeasure.GenD.Signed.RouteI.UnsignedInstance CatalanMeasure.GenD.Signed.RouteI.T4Instance
  CatalanMeasure.GenD.Signed.RouteI.ShiftGLeaf OAI.InternalCatalan

/-- Dyadic subtree (23 cell tests). -/
theorem Y2_51_500_check_d2_2 : checkZ (addL (combZ (13909310 * 2 ^ 24 * 5342931457063200 * 4 ^ 65 * L64 * 500)
    (wts (-2 * 4 ^ 65 * L64 * 500 * 10 ^ 8) 5342931457063200 dv40) [])
    (smulL (-(51 * 2 ^ 24 * 5342931457063200 * 10 ^ 8)) (0 :: logW))) 9 2 2 = true := by
  decide +kernel

end CatalanMeasure.GenD.Signed.RouteI.ShiftGLeafY2a
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
