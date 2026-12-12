/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part12a
section Src_Distinct67_WPF_Run_2c
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
theorem out_loc3_diff : eqL (dropZero (merge D.loc2Lit (locOutDiff D.cert.DL D.cert.wid (D.blocks.getD 5 default)))) D.loc3Lit = true := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_Run_2c
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
