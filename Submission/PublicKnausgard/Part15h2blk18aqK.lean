/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk18aqP
section Src_Distinct67_WPF_RunYPart15h2blk18aqK
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blk18a_K : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 36000).take 500)) = 0 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYPart15h2blk18aqK
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
