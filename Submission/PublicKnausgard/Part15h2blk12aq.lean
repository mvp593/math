/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk11b
section Src_Distinct67_WPF_RunYPart15h2blk12aq
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blk12a_P : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 24000).take 500)) = 9857573541768300758169414195673960020402992 := by decide +kernel
theorem ei_blk12a_K : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 24000).take 500)) = 0 := by decide +kernel
theorem ei_blk12a_L : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 24000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 624368191231646224178924416926243971693888195864022765497352919096053050341918959066551677804208367184842501889676675895123521718763415506566223898345791400804951031215403859669685605042483975181523891142472555147623532442904883795375995634270673267204260694364496030932405387582211312 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYPart15h2blk12aq
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
