/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U04

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass143 : pass V143 12 = true := by decide +kernel

theorem pass144 : pass V144 1 = true := by decide +kernel

theorem pass145 : pass V145 16 = true := by decide +kernel

theorem pass146 : pass V146 8 = true := by decide +kernel

theorem pass147 : pass V147 4 = true := by decide +kernel

theorem pass148 : pass V148 1 = true := by decide +kernel

theorem pass149 : pass V149 1 = true := by decide +kernel

theorem pass150 : pass V150 16 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
