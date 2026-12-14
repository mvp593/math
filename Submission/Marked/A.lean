/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.ACore
attribute [-instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 4000000
section Src_Distinct67_MarkedPF_MomASChk1
namespace Distinct67.MarkedPF.MA
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
private theorem ajChk1_0 : ∀ i, i < 3 → ∀ j, j < 191 → i ≤ j → pairChk i j = true := by decide +kernel
private theorem ajChk1_1 : ∀ i, i < 3 → ∀ j, j < 191 → i + 3 ≤ j → pairChk (i + 3) j = true := by decide +kernel
private theorem ajChk1_2 : ∀ i, i < 3 → ∀ j, j < 191 → i + 6 ≤ j → pairChk (i + 6) j = true := by decide +kernel
private theorem ajChk1_3 : ∀ i, i < 3 → ∀ j, j < 191 → i + 9 ≤ j → pairChk (i + 9) j = true := by decide +kernel
private theorem ajChk1_4 : ∀ i, i < 3 → ∀ j, j < 191 → i + 12 ≤ j → pairChk (i + 12) j = true := by decide +kernel
theorem ajChk1 : ∀ i, i < 15 → ∀ j, j < 191 → i ≤ j → pairChk i j = true := by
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
end Distinct67.MarkedPF.MA
end Src_Distinct67_MarkedPF_MomASChk1
section Src_Distinct67_MarkedPF_MomASChk2
namespace Distinct67.MarkedPF.MA
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
private theorem ajChk2_0 : ∀ i, i < 3 → ∀ j, j < 191 → i + 15 ≤ j → pairChk (i + 15) j = true := by decide +kernel
private theorem ajChk2_1 : ∀ i, i < 3 → ∀ j, j < 191 → i + 18 ≤ j → pairChk (i + 18) j = true := by decide +kernel
private theorem ajChk2_2 : ∀ i, i < 3 → ∀ j, j < 191 → i + 21 ≤ j → pairChk (i + 21) j = true := by decide +kernel
private theorem ajChk2_3 : ∀ i, i < 3 → ∀ j, j < 191 → i + 24 ≤ j → pairChk (i + 24) j = true := by decide +kernel
private theorem ajChk2_4 : ∀ i, i < 3 → ∀ j, j < 191 → i + 27 ≤ j → pairChk (i + 27) j = true := by decide +kernel
theorem ajChk2 : ∀ i, i < 15 → ∀ j, j < 191 → i + 15 ≤ j → pairChk (i + 15) j = true := by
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
end Distinct67.MarkedPF.MA
end Src_Distinct67_MarkedPF_MomASChk2
section Src_Distinct67_MarkedPF_MomASChk3
namespace Distinct67.MarkedPF.MA
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
private theorem ajChk3_0 : ∀ i, i < 3 → ∀ j, j < 191 → i + 30 ≤ j → pairChk (i + 30) j = true := by decide +kernel
private theorem ajChk3_1 : ∀ i, i < 3 → ∀ j, j < 191 → i + 33 ≤ j → pairChk (i + 33) j = true := by decide +kernel
private theorem ajChk3_2 : ∀ i, i < 3 → ∀ j, j < 191 → i + 36 ≤ j → pairChk (i + 36) j = true := by decide +kernel
private theorem ajChk3_3 : ∀ i, i < 3 → ∀ j, j < 191 → i + 39 ≤ j → pairChk (i + 39) j = true := by decide +kernel
private theorem ajChk3_4 : ∀ i, i < 3 → ∀ j, j < 191 → i + 42 ≤ j → pairChk (i + 42) j = true := by decide +kernel
theorem ajChk3 : ∀ i, i < 15 → ∀ j, j < 191 → i + 30 ≤ j → pairChk (i + 30) j = true := by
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
end Distinct67.MarkedPF.MA
end Src_Distinct67_MarkedPF_MomASChk3
section Src_Distinct67_MarkedPF_MomASChk4
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.MarkedPF.MA
theorem ajChk4 : ∀ i, i < 146 → ∀ j, j < 191 → i + 45 ≤ j → pairChk (i + 45) j = true := by decide +kernel
end Distinct67.MarkedPF.MA
end Src_Distinct67_MarkedPF_MomASChk4
section Src_Distinct67_MarkedPF_MomASChk
namespace Distinct67.MarkedPF.MA
theorem ajChk : ∀ i, i < 191 → ∀ j, j < 191 → i ≤ j → pairChk i j = true := by
  intro i hi j hj hij
  by_cases h1 : i < 15
  · exact ajChk1 i h1 j hj (by omega)
  by_cases h2 : i < 30
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 15 := ⟨i - 15, by omega⟩
    exact ajChk2 k (by omega) j hj hij
  by_cases h3 : i < 45
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 30 := ⟨i - 30, by omega⟩
    exact ajChk3 k (by omega) j hj hij
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 45 := ⟨i - 45, by omega⟩
    exact ajChk4 k (by omega) j hj hij
end Distinct67.MarkedPF.MA
end Src_Distinct67_MarkedPF_MomASChk
section Src_Distinct67_MarkedPF_MomASound
namespace Distinct67.MarkedPF.Raw
theorem aj_slice : PairSlice fun a b => isJ a ≠ isJ b := by
  intro i j hij hj hP
  exact MA.pairChk_sound i j (MA.ajChk i (by omega) j hj hij) hP
end Distinct67.MarkedPF.Raw
end Src_Distinct67_MarkedPF_MomASound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
