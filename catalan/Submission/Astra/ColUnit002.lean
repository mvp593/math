/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U00

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass23 : finMv V23 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass24 : finMv V24 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass25 : finMv V25 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass26 : pass V26 1 = true := by decide +kernel

theorem pass27 : finMv V27 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass28 : finMv V28 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass29 : finMv V29 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass30 : finMv V30 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass0 : finMv V0 move0 move1 cut0 cut1 cut2 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
