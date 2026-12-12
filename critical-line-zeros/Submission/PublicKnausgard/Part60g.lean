/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part60f
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomASChk2
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MA
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
theorem ajChk2_0 : ∀ i, i < 3 → ∀ j, j < 259 → i + 15 ≤ j → pairChk (i + 15) j = true := by decide +kernel
theorem ajChk2_1 : ∀ i, i < 3 → ∀ j, j < 259 → i + 18 ≤ j → pairChk (i + 18) j = true := by decide +kernel
theorem ajChk2_2 : ∀ i, i < 3 → ∀ j, j < 259 → i + 21 ≤ j → pairChk (i + 21) j = true := by decide +kernel
theorem ajChk2_3 : ∀ i, i < 3 → ∀ j, j < 259 → i + 24 ≤ j → pairChk (i + 24) j = true := by decide +kernel
theorem ajChk2_4 : ∀ i, i < 3 → ∀ j, j < 259 → i + 27 ≤ j → pairChk (i + 27) j = true := by decide +kernel
theorem ajChk2 : ∀ i, i < 15 → ∀ j, j < 259 → i + 15 ≤ j → pairChk (i + 15) j = true := by
  intro i hi j hj hij
  by_cases h0 : i < 3
  · exact ajChk2_0 i h0 j hj hij
  by_cases h1 : i < 6
  · have h := ajChk2_1 (i - 3) (by omega) j hj (by omega); rwa [show i - 3 + 18 = i + 15 by omega] at h
  by_cases h2 : i < 9
  · have h := ajChk2_2 (i - 6) (by omega) j hj (by omega); rwa [show i - 6 + 21 = i + 15 by omega] at h
  by_cases h3 : i < 12
  · have h := ajChk2_3 (i - 9) (by omega) j hj (by omega); rwa [show i - 9 + 24 = i + 15 by omega] at h
  · have h := ajChk2_4 (i - 12) (by omega) j hj (by omega); rwa [show i - 12 + 27 = i + 15 by omega] at h
end Distinct67.WPF.MA
end Src_Distinct67_WPF_MomASChk2
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
