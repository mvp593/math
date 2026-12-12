/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk15cqK
section Src_Distinct67_WPF_RunYPart15h2blk15cqL
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blk15c_L : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 31000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 0 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYPart15h2blk15cqL
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
