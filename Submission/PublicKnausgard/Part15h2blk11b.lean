/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk11a
section Src_Distinct67_WPF_RunYPart15h2blk11b
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blk11b_P : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 23000).take 1000)) = 18655820925355015518368882927215746164091616 := by decide +kernel
theorem ei_blk11b_K : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 23000).take 1000)) = 0 := by decide +kernel
theorem ei_blk11b_L : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 23000).take 1000)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 343065145449469054744564116300204287760192419753136358473765321061304365552194278156485762159570500027206924051171040191934900509923315363507716489726276974054075930050028811361824081190132385887525923054528085667239577607086127289455375152438007673666070922956939046962899679115126592 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYPart15h2blk11b
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
