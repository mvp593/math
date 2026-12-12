/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U02

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass61 : finMv V61 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass62 : finMv V62 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass63 : finMv V63 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass64 : finMv V64 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass65 : pass V65 1 = true := by decide +kernel

theorem pass66 : pass V66 1 = true := by decide +kernel

theorem pass67 : pass V67 3 = true := by decide +kernel

theorem pass68 : pass V68 2 = true := by decide +kernel

theorem pass69 : finMv V69 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass70 : pass V70 6 = true := by decide +kernel

theorem pass71 : pass V71 8 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
