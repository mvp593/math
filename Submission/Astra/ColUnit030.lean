/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U03

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass91 : finMv V91 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass92 : pass V92 1 = true := by decide +kernel

theorem pass93 : pass V93 4 = true := by decide +kernel

theorem pass94 : finMv V94 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass95 : finMv V95 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass96 : pass V96 12 = true := by decide +kernel

theorem pass97 : pass V97 12 = true := by decide +kernel

theorem pass98 : pass V98 12 = true := by decide +kernel

theorem pass99 : pass V99 6 = true := by decide +kernel

theorem pass100 : pass V100 3 = true := by decide +kernel

theorem pass101 : pass V101 16 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
