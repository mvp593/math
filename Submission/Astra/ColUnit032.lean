/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U03

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass113 : pass V113 16 = true := by decide +kernel

theorem pass114 : pass V114 12 = true := by decide +kernel

theorem pass115 : pass V115 12 = true := by decide +kernel

theorem pass116 : pass V116 6 = true := by decide +kernel

theorem pass117 : pass V117 4 = true := by decide +kernel

theorem pass118 : pass V118 4 = true := by decide +kernel

theorem pass119 : pass V119 16 = true := by decide +kernel

theorem pass120 : pass V120 32 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
