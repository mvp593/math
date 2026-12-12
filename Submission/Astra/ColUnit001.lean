/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U00

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass12 : pass V12 1 = true := by decide +kernel

theorem pass13 : pass V13 16 = true := by decide +kernel

theorem pass14 : pass V14 16 = true := by decide +kernel

theorem pass15 : pass V15 2 = true := by decide +kernel

theorem pass16 : pass V16 16 = true := by decide +kernel

theorem pass17 : pass V17 16 = true := by decide +kernel

theorem pass18 : pass V18 16 = true := by decide +kernel

theorem pass19 : pass V19 16 = true := by decide +kernel

theorem pass20 : pass V20 16 = true := by decide +kernel

theorem pass21 : pass V21 16 = true := by decide +kernel

theorem pass22 : pass V22 16 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
