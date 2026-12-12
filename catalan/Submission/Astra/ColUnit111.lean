/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U11

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass342 : finMv V342 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass343 : pass V343 20 = true := by decide +kernel

theorem pass344 : finMv V344 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass345 : finMv V345 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass346 : pass V346 16 = true := by decide +kernel

theorem pass347 : finMv V347 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass348 : pass V348 4 = true := by decide +kernel

theorem pass349 : pass V349 28 = true := by decide +kernel

theorem pass350 : pass V350 24 = true := by decide +kernel

theorem pass351 : pass V351 20 = true := by decide +kernel

theorem pass352 : pass V352 20 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
