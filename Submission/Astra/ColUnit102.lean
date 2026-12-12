/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U10

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass323 : pass V323 16 = true := by decide +kernel

theorem pass324 : pass V324 24 = true := by decide +kernel

theorem pass325 : pass V325 4 = true := by decide +kernel

theorem pass326 : pass V326 16 = true := by decide +kernel

theorem pass327 : pass V327 16 = true := by decide +kernel

theorem pass328 : pass V328 4 = true := by decide +kernel

theorem pass329 : pass V329 16 = true := by decide +kernel

theorem pass330 : pass V330 8 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
