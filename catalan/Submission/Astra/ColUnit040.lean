/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U04

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass121 : pass V121 16 = true := by decide +kernel

theorem pass122 : pass V122 16 = true := by decide +kernel

theorem pass123 : pass V123 12 = true := by decide +kernel

theorem pass124 : pass V124 4 = true := by decide +kernel

theorem pass125 : pass V125 3 = true := by decide +kernel

theorem pass126 : pass V126 1 = true := by decide +kernel

theorem pass127 : pass V127 6 = true := by decide +kernel

theorem pass128 : pass V128 12 = true := by decide +kernel

theorem pass129 : pass V129 20 = true := by decide +kernel

theorem pass130 : pass V130 16 = true := by decide +kernel

theorem pass131 : pass V131 6 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
