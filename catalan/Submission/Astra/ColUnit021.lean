/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U02

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass72 : pass V72 6 = true := by decide +kernel

theorem pass73 : pass V73 2 = true := by decide +kernel

theorem pass74 : pass V74 1 = true := by decide +kernel

theorem pass75 : finMv V75 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass76 : finMv V76 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass77 : pass V77 1 = true := by decide +kernel

theorem pass78 : finMv V78 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass79 : finMv V79 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass80 : finMv V80 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass81 : finMv V81 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass82 : finMv V82 move0 move1 cut0 cut1 cut2 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
