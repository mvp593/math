/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk2b
section Src_Distinct67_WPF_RunYblk3
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blkP_10 : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 20000).take 2000)) = 20735448983929224332882013193645752578053792 := by decide +kernel
theorem ei_blkK_10 : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 20000).take 2000)) = 0 := by decide +kernel
theorem ei_blkL_10 : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 20000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 344144554651338821108895928454783961249220880377919091516186393715001043674556316269712950707373900090817710256931146912695482930373010421421506742881529931016568296557137224847502430182899796505903552559875691793173869839168980213598190459343579013473651304494158757813876406970482688 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYblk3
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
