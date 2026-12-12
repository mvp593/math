/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U11

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass331 : finMv V331 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass332 : pass V332 6 = true := by decide +kernel

theorem pass333 : pass V333 3 = true := by decide +kernel

theorem pass334 : pass V334 6 = true := by decide +kernel

theorem pass335 : pass V335 12 = true := by decide +kernel

theorem pass336 : finMv V336 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass337 : finMv V337 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass338 : pass V338 6 = true := by decide +kernel

theorem pass339 : finMv V339 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass340 : pass V340 32 = true := by decide +kernel

theorem pass341 : finMv V341 move0 move1 cut0 cut1 cut2 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
