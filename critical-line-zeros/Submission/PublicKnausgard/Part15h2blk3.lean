/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk2b
section Src_Distinct67_WPF_RunYblk3
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blkP_10 : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 20000).take 2000)) = 44734450784514004552189420396113409797805400 := by decide +kernel
theorem ei_blkK_10 : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 20000).take 2000)) = 0 := by decide +kernel
theorem ei_blkL_10 : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 20000).take 2000)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 1216967949892543447947961606328413275690030602797827616355926409991790645078034802836837657765145054076024082413019973762576302093803784360679826013107513156823951029216074124841857717457200765801350606134697743542606125364919305353213761751250652855419121887968199255882335151886172160 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYblk3
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
