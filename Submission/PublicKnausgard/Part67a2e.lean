/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part67a2d
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomTCheck
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MT
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
open Raw
theorem chk_O1 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 13).take 14) (rD.drop 13) (cvD.drop 13) = true := by
  decide +kernel
end Distinct67.WPF.MT
end Src_Distinct67_WPF_MomTCheck
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
