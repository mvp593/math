/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk1c
section Src_Distinct67_WPF_RunYblk2
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blkP_8 : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 16000).take 2000)) = 29800588069934530608974292963461899406418944 := by decide +kernel
theorem ei_blkK_8 : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 16000).take 2000)) = 0 := by decide +kernel
theorem ei_blkL_8 : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 16000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 1293898345203761021735550077803191667253253345322592756173547116090976127025719737764275495971840015839543068105127402140806703477313288436534965553630486463436010201448776571330970631259358225309622841990576497022140670888928182811626157620027470704159653198126871605942871254347284480 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYblk2
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
