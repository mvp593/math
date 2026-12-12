/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part60e
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomASChk1
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MA
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
theorem ajChk1_0 : ∀ i, i < 3 → ∀ j, j < 259 → i ≤ j → pairChk i j = true := by decide +kernel
theorem ajChk1_1 : ∀ i, i < 3 → ∀ j, j < 259 → i + 3 ≤ j → pairChk (i + 3) j = true := by decide +kernel
theorem ajChk1_2 : ∀ i, i < 3 → ∀ j, j < 259 → i + 6 ≤ j → pairChk (i + 6) j = true := by decide +kernel
theorem ajChk1_3 : ∀ i, i < 3 → ∀ j, j < 259 → i + 9 ≤ j → pairChk (i + 9) j = true := by decide +kernel
theorem ajChk1_4 : ∀ i, i < 3 → ∀ j, j < 259 → i + 12 ≤ j → pairChk (i + 12) j = true := by decide +kernel
theorem ajChk1 : ∀ i, i < 15 → ∀ j, j < 259 → i ≤ j → pairChk i j = true := by
  intro i hi j hj hij
  by_cases h0 : i < 3
  · exact ajChk1_0 i h0 j hj hij
  by_cases h1 : i < 6
  · have h := ajChk1_1 (i - 3) (by omega) j hj (by omega); rwa [show i - 3 + 3 = i by omega] at h
  by_cases h2 : i < 9
  · have h := ajChk1_2 (i - 6) (by omega) j hj (by omega); rwa [show i - 6 + 6 = i by omega] at h
  by_cases h3 : i < 12
  · have h := ajChk1_3 (i - 9) (by omega) j hj (by omega); rwa [show i - 9 + 9 = i by omega] at h
  · have h := ajChk1_4 (i - 12) (by omega) j hj (by omega); rwa [show i - 12 + 12 = i by omega] at h
end Distinct67.WPF.MA
end Src_Distinct67_WPF_MomASChk1
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
