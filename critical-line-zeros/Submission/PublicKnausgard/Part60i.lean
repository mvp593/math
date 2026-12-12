/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part60h
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomASChk4
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MA
theorem ajChk4 : ∀ i, i < 214 → ∀ j, j < 259 → i + 45 ≤ j → pairChk (i + 45) j = true := by decide +kernel
end Distinct67.WPF.MA
end Src_Distinct67_WPF_MomASChk4
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
