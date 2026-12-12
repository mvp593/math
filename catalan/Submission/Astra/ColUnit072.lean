/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U07

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass233 : pass V233 32 = true := by decide +kernel

theorem pass234 : pass V234 32 = true := by decide +kernel

theorem pass235 : pass V235 80 = true := by decide +kernel

theorem pass236 : pass V236 48 = true := by decide +kernel

theorem pass237 : pass V237 16 = true := by decide +kernel

theorem pass238 : pass V238 16 = true := by decide +kernel

theorem pass239 : pass V239 6 = true := by decide +kernel

theorem pass240 : pass V240 16 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
