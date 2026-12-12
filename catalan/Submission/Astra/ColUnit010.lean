/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U01

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass31 : pass V31 1 = true := by decide +kernel

theorem pass32 : pass V32 1 = true := by decide +kernel

theorem pass33 : pass V33 16 = true := by decide +kernel

theorem pass34 : pass V34 4 = true := by decide +kernel

theorem pass35 : pass V35 16 = true := by decide +kernel

theorem pass36 : pass V36 1 = true := by decide +kernel

theorem pass37 : pass V37 16 = true := by decide +kernel

theorem pass38 : pass V38 16 = true := by decide +kernel

theorem pass39 : pass V39 16 = true := by decide +kernel

theorem pass40 : pass V40 32 = true := by decide +kernel

theorem pass41 : pass V41 64 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
