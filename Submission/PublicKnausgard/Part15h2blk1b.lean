/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk1
section Src_Distinct67_WPF_RunYblk1b
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blkP_6 : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 12000).take 2000)) = 22025973394731709511053249670600584848519680 := by decide +kernel
theorem ei_blkK_6 : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 12000).take 2000)) = 0 := by decide +kernel
theorem ei_blkL_6 : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 12000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 714676121862218973830852133627331789909017497818693404986762291228850223205449749045372474407189545558667122174847001243968602676724232056551448449860780564551620374646595613360080939616951440193868605490821227941715010075094273630915777561573540251013318410742777969494251416584494344 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYblk1b
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
