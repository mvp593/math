/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U11

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass353 : pass V353 32 = true := by decide +kernel

theorem pass354 : pass V354 32 = true := by decide +kernel

theorem pass355 : pass V355 80 = true := by decide +kernel

theorem pass356 : pass V356 20 = true := by decide +kernel

theorem pass357 : pass V357 16 = true := by decide +kernel

theorem pass358 : pass V358 12 = true := by decide +kernel

theorem pass359 : pass V359 12 = true := by decide +kernel

theorem pass360 : pass V360 8 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
