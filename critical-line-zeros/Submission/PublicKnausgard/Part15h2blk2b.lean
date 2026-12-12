/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk2
section Src_Distinct67_WPF_RunYblk2b
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blkP_9 : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 18000).take 2000)) = 43126118977034485476663621909178172207667888 := by decide +kernel
theorem ei_blkK_9 : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 18000).take 2000)) = 0 := by decide +kernel
theorem ei_blkL_9 : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 18000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 1255741406435369459299623815187864931395464299105134811801857806307778651665531326724936876055328196489072963772048961075794667142653094427290443146743713798512985385383050396934438114445926195054601414149507636591899939860641007581088825923619393775701269043841999680590542521906495488 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYblk2b
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
