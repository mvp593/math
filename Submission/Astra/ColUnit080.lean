/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U08

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass241 : pass V241 2 = true := by decide +kernel

theorem pass242 : pass V242 1 = true := by decide +kernel

theorem pass243 : pass V243 2 = true := by decide +kernel

theorem pass244 : pass V244 1 = true := by decide +kernel

theorem pass245 : finMv V245 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass246 : pass V246 4 = true := by decide +kernel

theorem pass247 : pass V247 16 = true := by decide +kernel

theorem pass248 : pass V248 20 = true := by decide +kernel

theorem pass249 : pass V249 16 = true := by decide +kernel

theorem pass250 : pass V250 8 = true := by decide +kernel

theorem pass251 : finMv V251 move0 move1 cut0 cut1 cut2 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
