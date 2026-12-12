/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2blk12aq
section Src_Distinct67_WPF_RunYPart15h2blk12bq
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem ei_blk12b_P : bsum 0 Nat.add (eiPureFast ((bpEvs.drop 24500).take 500)) = 4183013893510219461707930380481696651984896 := by decide +kernel
theorem ei_blk12b_K : bsum 0 Nat.add (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop 24500).take 500)) = 0 := by decide +kernel
theorem ei_blk12b_L : ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop 24500).take 500)).map (fun x => Nat.shiftLeft x.2 x.1)).sum = 34667197929382352049809939924868058387513009036069183764160589460556762927311726801684564934594114046964802411436460984366520785751865314366980326082892543181064182962201648908563940828876719459569893660860783247722697395295098187833119664592664419552410016557716138969205192536358912 := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunYPart15h2blk12bq
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
