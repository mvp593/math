/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U10

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass323 : pass V323 6 = true := by decide +kernel

theorem pass324 : pass V324 6 = true := by decide +kernel

theorem pass325 : pass V325 4 = true := by decide +kernel

theorem pass326 : finMv V326 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass327 : finMv V327 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass328 : pass V328 4 = true := by decide +kernel

theorem pass329 : pass V329 3 = true := by decide +kernel

theorem pass330 : pass V330 8 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
