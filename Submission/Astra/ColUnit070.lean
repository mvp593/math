/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U07

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass211 : pass V211 3 = true := by decide +kernel

theorem pass212 : pass V212 1 = true := by decide +kernel

theorem pass213 : pass V213 16 = true := by decide +kernel

theorem pass214 : pass V214 2 = true := by decide +kernel

theorem pass215 : pass V215 16 = true := by decide +kernel

theorem pass216 : pass V216 16 = true := by decide +kernel

theorem pass217 : pass V217 16 = true := by decide +kernel

theorem pass218 : pass V218 16 = true := by decide +kernel

theorem pass219 : pass V219 16 = true := by decide +kernel

theorem pass220 : pass V220 1 = true := by decide +kernel

theorem pass221 : pass V221 1 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
