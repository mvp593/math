/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U04

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass121 : pass V121 32 = true := by decide +kernel

theorem pass122 : pass V122 64 = true := by decide +kernel

theorem pass123 : pass V123 12 = true := by decide +kernel

theorem pass124 : pass V124 4 = true := by decide +kernel

theorem pass125 : pass V125 12 = true := by decide +kernel

theorem pass126 : pass V126 16 = true := by decide +kernel

theorem pass127 : pass V127 16 = true := by decide +kernel

theorem pass128 : pass V128 32 = true := by decide +kernel

theorem pass129 : pass V129 80 = true := by decide +kernel

theorem pass130 : pass V130 64 = true := by decide +kernel

theorem pass131 : pass V131 24 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
