/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U07

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass222 : finMv V222 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass223 : pass V223 8 = true := by decide +kernel

theorem pass224 : pass V224 16 = true := by decide +kernel

theorem pass225 : pass V225 2 = true := by decide +kernel

theorem pass226 : pass V226 3 = true := by decide +kernel

theorem pass227 : pass V227 3 = true := by decide +kernel

theorem pass228 : pass V228 1 = true := by decide +kernel

theorem pass229 : finMv V229 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass230 : pass V230 1 = true := by decide +kernel

theorem pass231 : pass V231 3 = true := by decide +kernel

theorem pass232 : pass V232 2 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
