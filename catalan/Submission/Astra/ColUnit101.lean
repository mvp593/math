/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U10

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass312 : pass V312 6 = true := by decide +kernel

theorem pass313 : pass V313 16 = true := by decide +kernel

theorem pass314 : pass V314 48 = true := by decide +kernel

theorem pass315 : pass V315 16 = true := by decide +kernel

theorem pass316 : pass V316 16 = true := by decide +kernel

theorem pass317 : pass V317 16 = true := by decide +kernel

theorem pass318 : pass V318 32 = true := by decide +kernel

theorem pass319 : pass V319 20 = true := by decide +kernel

theorem pass320 : pass V320 32 = true := by decide +kernel

theorem pass321 : pass V321 24 = true := by decide +kernel

theorem pass322 : pass V322 16 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
