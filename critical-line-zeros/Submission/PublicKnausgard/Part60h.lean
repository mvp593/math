/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part60g
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomASChk3
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MA
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
theorem ajChk3_0 : ∀ i, i < 3 → ∀ j, j < 259 → i + 30 ≤ j → pairChk (i + 30) j = true := by decide +kernel
theorem ajChk3_1 : ∀ i, i < 3 → ∀ j, j < 259 → i + 33 ≤ j → pairChk (i + 33) j = true := by decide +kernel
theorem ajChk3_2 : ∀ i, i < 3 → ∀ j, j < 259 → i + 36 ≤ j → pairChk (i + 36) j = true := by decide +kernel
theorem ajChk3_3 : ∀ i, i < 3 → ∀ j, j < 259 → i + 39 ≤ j → pairChk (i + 39) j = true := by decide +kernel
theorem ajChk3_4 : ∀ i, i < 3 → ∀ j, j < 259 → i + 42 ≤ j → pairChk (i + 42) j = true := by decide +kernel
theorem ajChk3 : ∀ i, i < 15 → ∀ j, j < 259 → i + 30 ≤ j → pairChk (i + 30) j = true := by
  intro i hi j hj hij
  by_cases h0 : i < 3
  · exact ajChk3_0 i h0 j hj hij
  by_cases h1 : i < 6
  · have h := ajChk3_1 (i - 3) (by omega) j hj (by omega); rwa [show i - 3 + 33 = i + 30 by omega] at h
  by_cases h2 : i < 9
  · have h := ajChk3_2 (i - 6) (by omega) j hj (by omega); rwa [show i - 6 + 36 = i + 30 by omega] at h
  by_cases h3 : i < 12
  · have h := ajChk3_3 (i - 9) (by omega) j hj (by omega); rwa [show i - 9 + 39 = i + 30 by omega] at h
  · have h := ajChk3_4 (i - 12) (by omega) j hj (by omega); rwa [show i - 12 + 42 = i + 30 by omega] at h
end Distinct67.WPF.MA
end Src_Distinct67_WPF_MomASChk3
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
