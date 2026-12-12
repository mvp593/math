/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U00

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass1 : finMv V1 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass2 : pass V2 2 = true := by decide +kernel

theorem pass3 : finMv V3 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass4 : finMv V4 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass5 : pass V5 32 = true := by decide +kernel

theorem pass6 : pass V6 3 = true := by decide +kernel

theorem pass7 : finMv V7 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass8 : finMv V8 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass9 : pass V9 2 = true := by decide +kernel

theorem pass10 : finMv V10 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass11 : pass V11 2 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
