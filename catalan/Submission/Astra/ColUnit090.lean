/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U09

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass271 : pass V271 6 = true := by decide +kernel

theorem pass272 : pass V272 1 = true := by decide +kernel

theorem pass273 : pass V273 12 = true := by decide +kernel

theorem pass274 : pass V274 6 = true := by decide +kernel

theorem pass275 : pass V275 1 = true := by decide +kernel

theorem pass276 : pass V276 1 = true := by decide +kernel

theorem pass277 : pass V277 4 = true := by decide +kernel

theorem pass278 : pass V278 2 = true := by decide +kernel

theorem pass279 : finMv V279 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass280 : pass V280 8 = true := by decide +kernel

theorem pass281 : pass V281 12 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
