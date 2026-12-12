/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U00

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass23 : pass V23 16 = true := by decide +kernel

theorem pass24 : pass V24 16 = true := by decide +kernel

theorem pass25 : pass V25 16 = true := by decide +kernel

theorem pass26 : pass V26 1 = true := by decide +kernel

theorem pass27 : pass V27 16 = true := by decide +kernel

theorem pass28 : pass V28 16 = true := by decide +kernel

theorem pass29 : pass V29 16 = true := by decide +kernel

theorem pass30 : pass V30 16 = true := by decide +kernel

theorem pass0 : pass V0 16 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
