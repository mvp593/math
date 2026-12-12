/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U06

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass203 : pass V203 16 = true := by decide +kernel

theorem pass204 : pass V204 16 = true := by decide +kernel

theorem pass205 : pass V205 6 = true := by decide +kernel

theorem pass206 : pass V206 16 = true := by decide +kernel

theorem pass207 : pass V207 32 = true := by decide +kernel

theorem pass208 : pass V208 64 = true := by decide +kernel

theorem pass209 : pass V209 128 = true := by decide +kernel

theorem pass210 : pass V210 24 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
