/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U10

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass301 : pass V301 8 = true := by decide +kernel

theorem pass302 : finMv V302 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass303 : pass V303 8 = true := by decide +kernel

theorem pass304 : pass V304 12 = true := by decide +kernel

theorem pass305 : pass V305 8 = true := by decide +kernel

theorem pass306 : finMv V306 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass307 : pass V307 12 = true := by decide +kernel

theorem pass308 : pass V308 16 = true := by decide +kernel

theorem pass309 : pass V309 6 = true := by decide +kernel

theorem pass310 : pass V310 8 = true := by decide +kernel

theorem pass311 : pass V311 12 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
