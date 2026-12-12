/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U05

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass151 : pass V151 16 = true := by decide +kernel

theorem pass152 : pass V152 16 = true := by decide +kernel

theorem pass153 : pass V153 32 = true := by decide +kernel

theorem pass154 : pass V154 64 = true := by decide +kernel

theorem pass155 : pass V155 48 = true := by decide +kernel

theorem pass156 : pass V156 6 = true := by decide +kernel

theorem pass157 : pass V157 12 = true := by decide +kernel

theorem pass158 : pass V158 16 = true := by decide +kernel

theorem pass159 : pass V159 16 = true := by decide +kernel

theorem pass160 : pass V160 16 = true := by decide +kernel

theorem pass161 : pass V161 12 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
