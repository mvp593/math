/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part67a2e
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomTCheck
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MT
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
open Raw
theorem chk_O2 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 27).take 15) (rD.drop 27) (cvD.drop 27) = true := by
  decide +kernel
end Distinct67.WPF.MT
end Src_Distinct67_WPF_MomTCheck
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
