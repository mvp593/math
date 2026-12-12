/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U06

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass181 : pass V181 64 = true := by decide +kernel

theorem pass182 : pass V182 16 = true := by decide +kernel

theorem pass183 : pass V183 16 = true := by decide +kernel

theorem pass184 : pass V184 12 = true := by decide +kernel

theorem pass185 : pass V185 16 = true := by decide +kernel

theorem pass186 : pass V186 32 = true := by decide +kernel

theorem pass187 : pass V187 32 = true := by decide +kernel

theorem pass188 : pass V188 28 = true := by decide +kernel

theorem pass189 : pass V189 20 = true := by decide +kernel

theorem pass190 : pass V190 16 = true := by decide +kernel

theorem pass191 : pass V191 16 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
