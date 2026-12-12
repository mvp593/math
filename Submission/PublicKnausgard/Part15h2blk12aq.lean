/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk11b
section Src_Distinct67_WPF_RunYPart15h2blk12aq
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blk12a_P : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 24000).take 500)) = 4022850927947304365302014363599465974684832 := by decide +kernel
theorem ei_blk12a_K : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 24000).take 500)) = 0 := by decide +kernel
theorem ei_blk12a_L : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 24000).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 196979495792425737760864310170679142290562786666382181978293200852884012303452569095772265525423648717823191675110443205055269132271302820781916238454231027071201144630088942052752026290187364167878093744416654698513386483193474546477878172769424562774214730755033205864557895211079552 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYPart15h2blk12aq
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
