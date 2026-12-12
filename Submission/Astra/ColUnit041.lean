/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U04

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass132 : pass V132 6 = true := by decide +kernel

theorem pass133 : pass V133 4 = true := by decide +kernel

theorem pass134 : pass V134 1 = true := by decide +kernel

theorem pass135 : pass V135 16 = true := by decide +kernel

theorem pass136 : pass V136 32 = true := by decide +kernel

theorem pass137 : pass V137 64 = true := by decide +kernel

theorem pass138 : pass V138 48 = true := by decide +kernel

theorem pass139 : pass V139 24 = true := by decide +kernel

theorem pass140 : pass V140 12 = true := by decide +kernel

theorem pass141 : pass V141 16 = true := by decide +kernel

theorem pass142 : pass V142 16 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
