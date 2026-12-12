/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15g2s2
section Src_Distinct67_WPF_RunX6cs3
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem bp_struct3 : (sortedStrict (bpU.map fun e => (e.code, 0)) &&
    sortedStrict (bpX 0 false) && sortedStrict (bpX 1 false) && sortedStrict (bpX 2 false) &&
    sortedStrict (bpX 0 true) && sortedStrict (bpX 1 true) && sortedStrict (bpX 2 true)) = true := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunX6cs3
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
