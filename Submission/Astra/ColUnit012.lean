/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U01

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass53 : pass V53 16 = true := by decide +kernel

theorem pass54 : finMv V54 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass55 : pass V55 1 = true := by decide +kernel

theorem pass56 : finMv V56 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass57 : finMv V57 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass58 : finMv V58 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass59 : finMv V59 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass60 : finMv V60 move0 move1 cut0 cut1 cut2 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
