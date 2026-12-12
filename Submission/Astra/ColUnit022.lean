/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U02

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass83 : finMv V83 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass84 : pass V84 16 = true := by decide +kernel

theorem pass85 : pass V85 16 = true := by decide +kernel

theorem pass86 : finMv V86 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass87 : finMv V87 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass88 : finMv V88 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass89 : finMv V89 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass90 : finMv V90 move0 move1 cut0 cut1 cut2 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
