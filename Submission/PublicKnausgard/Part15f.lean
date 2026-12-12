/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15e
section Src_Distinct67_WPF_RunX5
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
theorem cert_static_ok : checkStatic D.cert bpLit eiLit = true := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunX5
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
