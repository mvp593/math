/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.RouteI.ShiftGLeaf

@[expose] public section

namespace CatalanMeasure.GenD.Signed.RouteI.ShiftGLeafX
open CatalanMeasure.GenD.Signed.RouteI.UnsignedInstance CatalanMeasure.GenD.Signed.RouteI.T4Instance
  CatalanMeasure.GenD.Signed.RouteI.ShiftGLeaf OAI.InternalCatalan

/-- Dyadic subtree (23 cell tests). -/
theorem X1_check_d6_54 : checkZ (compLin (-1) 2 (x1Poly 2748620 5354228880 du24 dv24)) 8 54 6 = true := by
  decide +kernel

end CatalanMeasure.GenD.Signed.RouteI.ShiftGLeafX
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
