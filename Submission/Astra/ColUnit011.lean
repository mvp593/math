/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U01

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass42 : finMv V42 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass43 : pass V43 12 = true := by decide +kernel

theorem pass44 : pass V44 12 = true := by decide +kernel

theorem pass45 : pass V45 12 = true := by decide +kernel

theorem pass46 : pass V46 12 = true := by decide +kernel

theorem pass47 : finMv V47 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass48 : finMv V48 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass49 : pass V49 2 = true := by decide +kernel

theorem pass50 : finMv V50 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass51 : pass V51 6 = true := by decide +kernel

theorem pass52 : finMv V52 move0 move1 cut0 cut1 cut2 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
