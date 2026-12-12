/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk3
section Src_Distinct67_WPF_RunYPart15h2blk11a
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blk11a_P : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 22000).take 1000)) = 12421983388483555118044322925097365478877856 := by decide +kernel
theorem ei_blk11a_K : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 22000).take 1000)) = 0 := by decide +kernel
theorem ei_blk11a_L : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 22000).take 1000)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 78185185970393585958129553847563823820346520421489211295001796733627877144645309397012723827473059264896095439217598495373366433334812589514436317750889474906570805083746267523735156126590386520634256309584820724595493816844515476703752372863001866710645595228880036100470955887820800 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYPart15h2blk11a
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
