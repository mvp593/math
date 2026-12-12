/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part62g
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomDetACheck
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MD
open Raw
noncomputable def lQ (t i : ℕ) : ℚ :=
  ((lTab.getD t []).getD i (0, 0)).1 * 2 ^ ((lTab.getD t []).getD i (0, 0)).2 / (lDen : ℚ)
theorem check0 : ∀ i < 45, detW kq (rawW.getD i []) 1 = lQ 0 i := by decide +kernel
end Distinct67.WPF.MD
end Src_Distinct67_WPF_MomDetACheck
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
