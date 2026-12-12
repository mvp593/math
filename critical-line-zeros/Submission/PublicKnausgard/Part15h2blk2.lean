/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk1c
section Src_Distinct67_WPF_RunYblk2
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blkP_8 : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 16000).take 2000)) = 16144459827307831256095980246245274458465552 := by decide +kernel
theorem ei_blkK_8 : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 16000).take 2000)) = 0 := by decide +kernel
theorem ei_blkL_8 : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 16000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 441724600299875899844040218582931585259808329866927712828565517431986044018422670922595175340264840760374724156011529932714377448047968149590728100714205413993939457349445858070606666083995363592112101086861588781119890563471561337487166329143838281919205740440727729272823978485874688 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYblk2
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
