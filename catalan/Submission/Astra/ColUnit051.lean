/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U05

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass162 : pass V162 16 = true := by decide +kernel

theorem pass163 : pass V163 32 = true := by decide +kernel

theorem pass164 : pass V164 112 = true := by decide +kernel

theorem pass165 : pass V165 20 = true := by decide +kernel

theorem pass166 : pass V166 16 = true := by decide +kernel

theorem pass167 : pass V167 16 = true := by decide +kernel

theorem pass168 : pass V168 16 = true := by decide +kernel

theorem pass169 : pass V169 32 = true := by decide +kernel

theorem pass170 : pass V170 16 = true := by decide +kernel

theorem pass171 : pass V171 32 = true := by decide +kernel

theorem pass172 : pass V172 32 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
