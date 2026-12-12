/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15g2a
section Src_Distinct67_WPF_RunX6cs2
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem bp_struct2 : (alignOK bpU (bpX 0 false) && alignOK bpU (bpX 1 false) && alignOK bpU (bpX 2 false) &&
    alignOK bpU (bpX 0 true) && alignOK bpU (bpX 1 true) && alignOK bpU (bpX 2 true)) = true := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunX6cs2
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
