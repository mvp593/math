/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U12

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass361 : pass V361 6 = true := by decide +kernel

theorem pass362 : pass V362 2 = true := by decide +kernel

theorem pass363 : finMv V363 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass364 : finMv V364 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass365 : finMv V365 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass366 : finMv V366 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass367 : finMv V367 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass368 : finMv V368 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass369 : finMv V369 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass370 : finMv V370 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass371 : pass V371 2 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
