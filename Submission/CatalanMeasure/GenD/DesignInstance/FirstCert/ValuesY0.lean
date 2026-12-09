/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module
public import Submission.CatalanMeasure.GenD.DesignInstance.FirstCert.Foundations
@[expose] public section
namespace CatalanMeasure.GenD.D58.FirstCert
open CatalanMeasure.Cert OAI.InternalCatalan
set_option maxRecDepth 1000000
set_option maxHeartbeats 6000000
theorem bracketY_1 : shiftedColumnBracketOK C Vc V AY QY MY ((1761943 / 50000000 : ℚ),(3523889 / 100000000 : ℚ),true)=true := by decide +kernel
theorem bracketY_3 : shiftedColumnBracketOK C Vc V AY QY MY ((3630101 / 50000000 : ℚ),(1452041 / 20000000 : ℚ),true)=true := by decide +kernel
theorem bracketY_5 : shiftedColumnBracketOK C Vc V AY QY MY ((16065963 / 100000000 : ℚ),(8032983 / 50000000 : ℚ),true)=true := by decide +kernel
theorem bracketY_7 : shiftedColumnBracketOK C Vc V AY QY MY ((4144523 / 20000000 : ℚ),(10361309 / 50000000 : ℚ),true)=true := by decide +kernel
theorem bracketY_9 : shiftedColumnBracketOK C Vc V AY QY MY ((15035283 / 50000000 : ℚ),(30070569 / 100000000 : ℚ),true)=true := by decide +kernel
end CatalanMeasure.GenD.D58.FirstCert
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
