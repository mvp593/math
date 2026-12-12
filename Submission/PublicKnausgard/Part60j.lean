/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part60i
section Src_Distinct67_WPF_MomASChk
namespace Distinct67.WPF.MA
theorem ajChk : ∀ i, i < 259 → ∀ j, j < 259 → i ≤ j → pairChk i j = true := by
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
end Distinct67.WPF.MA
end Src_Distinct67_WPF_MomASChk
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
