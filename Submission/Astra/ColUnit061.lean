/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.U06

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

theorem pass192 : pass V192 16 = true := by decide +kernel

theorem pass193 : pass V193 1 = true := by decide +kernel

theorem pass194 : pass V194 1 = true := by decide +kernel

theorem pass195 : pass V195 4 = true := by decide +kernel

theorem pass196 : finMv V196 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass197 : pass V197 1 = true := by decide +kernel

theorem pass198 : pass V198 8 = true := by decide +kernel

theorem pass199 : finMv V199 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass200 : finMv V200 move0 move1 cut0 cut1 cut2 = true := by decide +kernel

theorem pass201 : pass V201 8 = true := by decide +kernel

theorem pass202 : pass V202 6 = true := by decide +kernel


end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
