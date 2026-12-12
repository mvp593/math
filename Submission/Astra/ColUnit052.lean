/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U05

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass173 : pass V173 32 = true := by decide +kernel

theorem pass174 : pass V174 96 = true := by decide +kernel

theorem pass175 : pass V175 24 = true := by decide +kernel

theorem pass176 : pass V176 12 = true := by decide +kernel

theorem pass177 : pass V177 16 = true := by decide +kernel

theorem pass178 : pass V178 32 = true := by decide +kernel

theorem pass179 : pass V179 64 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
