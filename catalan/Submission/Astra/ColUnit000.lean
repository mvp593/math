/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U00

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass1 : pass V1 16 = true := by decide +kernel

theorem pass2 : pass V2 2 = true := by decide +kernel

theorem pass3 : pass V3 16 = true := by decide +kernel

theorem pass4 : pass V4 64 = true := by decide +kernel

theorem pass5 : pass V5 128 = true := by decide +kernel

theorem pass6 : pass V6 3 = true := by decide +kernel

theorem pass7 : pass V7 16 = true := by decide +kernel

theorem pass8 : pass V8 16 = true := by decide +kernel

theorem pass9 : pass V9 2 = true := by decide +kernel

theorem pass10 : pass V10 16 = true := by decide +kernel

theorem pass11 : pass V11 2 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
