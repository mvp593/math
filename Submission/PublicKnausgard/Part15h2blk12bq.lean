/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk12aq
section Src_Distinct67_WPF_RunYPart15h2blk12bq
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blk12b_P : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 24500).take 500)) = 11301982477222165667194116272601181528604888 := by decide +kernel
theorem ei_blk12b_K : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 24500).take 500)) = 0 := by decide +kernel
theorem ei_blk12b_L : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 24500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 80157444435271874451208687050319041045187485803891669007195695940069096490152834298341887461251102818522586296178188762462917874897235298694054960621124228031604811297488189637429290357037129399045087393587519517245470121238144587309000156282712825903991578804205051963306657817034752 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYPart15h2blk12bq
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
