/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U08

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass263 : finMv V263 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass264 : pass V264 1 = true := by decide +kernel

theorem pass265 : pass V265 2 = true := by decide +kernel

theorem pass266 : pass V266 1 = true := by decide +kernel

theorem pass267 : finMv V267 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass268 : pass V268 1 = true := by decide +kernel

theorem pass269 : pass V269 2 = true := by decide +kernel

theorem pass270 : pass V270 6 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
