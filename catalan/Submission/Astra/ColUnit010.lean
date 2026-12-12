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

theorem pass33 : pass V33 1 = true := by decide +kernel

theorem pass34 : pass V34 1 = true := by decide +kernel

theorem pass35 : finMv V35 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass36 : pass V36 1 = true := by decide +kernel

theorem pass37 : finMv V37 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass38 : finMv V38 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass39 : finMv V39 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass40 : finMv V40 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass41 : pass V41 16 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
