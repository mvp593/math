/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part60j
section Src_Distinct67_WPF_MomASound
namespace Distinct67.WPF.Raw
theorem aj_slice : PairSlice fun a b => isJ a ≠ isJ b := by
  intro i j hij hj hP
  exact MA.pairChk_sound i j (MA.ajChk i (by omega) j hj hij) hP
end Distinct67.WPF.Raw
end Src_Distinct67_WPF_MomASound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
