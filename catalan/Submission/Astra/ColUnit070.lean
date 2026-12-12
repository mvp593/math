/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U07

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass211 : pass V211 3 = true := by decide +kernel

theorem pass212 : pass V212 1 = true := by decide +kernel

theorem pass213 : finMv V213 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass214 : pass V214 2 = true := by decide +kernel

theorem pass215 : finMv V215 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass216 : finMv V216 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass217 : finMv V217 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass218 : finMv V218 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass219 : finMv V219 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass220 : pass V220 1 = true := by decide +kernel

theorem pass221 : pass V221 1 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
