/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U00

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass12 : pass V12 1 = true := by decide +kernel

theorem pass13 : finMv V13 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass14 : finMv V14 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass15 : pass V15 2 = true := by decide +kernel

theorem pass16 : finMv V16 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass17 : finMv V17 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass18 : finMv V18 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass19 : finMv V19 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass20 : finMv V20 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass21 : finMv V21 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass22 : finMv V22 move0 move1 cut0 cut1 cut2 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
