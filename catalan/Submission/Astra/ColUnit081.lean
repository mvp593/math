/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U08

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass252 : pass V252 1 = true := by decide +kernel

theorem pass253 : pass V253 1 = true := by decide +kernel

theorem pass254 : pass V254 3 = true := by decide +kernel

theorem pass255 : pass V255 2 = true := by decide +kernel

theorem pass256 : pass V256 6 = true := by decide +kernel

theorem pass257 : finMv V257 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass258 : pass V258 16 = true := by decide +kernel

theorem pass259 : pass V259 28 = true := by decide +kernel

theorem pass260 : pass V260 12 = true := by decide +kernel

theorem pass261 : pass V261 8 = true := by decide +kernel

theorem pass262 : pass V262 2 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
