/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U09

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass293 : pass V293 1 = true := by decide +kernel

theorem pass294 : finMv V294 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass295 : pass V295 2 = true := by decide +kernel

theorem pass296 : pass V296 8 = true := by decide +kernel

theorem pass297 : pass V297 6 = true := by decide +kernel

theorem pass298 : finMv V298 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass299 : pass V299 8 = true := by decide +kernel

theorem pass300 : pass V300 16 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
