/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U09

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass282 : pass V282 1 = true := by decide +kernel

theorem pass283 : pass V283 16 = true := by decide +kernel

theorem pass284 : pass V284 12 = true := by decide +kernel

theorem pass285 : pass V285 1 = true := by decide +kernel

theorem pass286 : pass V286 1 = true := by decide +kernel

theorem pass287 : finMv V287 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass288 : finMv V288 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass289 : pass V289 6 = true := by decide +kernel

theorem pass290 : pass V290 12 = true := by decide +kernel

theorem pass291 : pass V291 6 = true := by decide +kernel

theorem pass292 : pass V292 12 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
