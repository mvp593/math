/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part63c3c1
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomDSCheckJ
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MD
open Raw
namespace FastJ
theorem chkJ2 : ∀ i < 259, 45 ≤ i → detWFast kq (rawW.getD i []) 3 = lQ 2 i := by decide +kernel
theorem chkJ3 : ∀ i < 259, 45 ≤ i → detWFast kq (rawW.getD i []) 4 = lQ 3 i := by decide +kernel
end FastJ
end Distinct67.WPF.MD
end Src_Distinct67_WPF_MomDSCheckJ
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
