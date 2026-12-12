/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part67a2
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomTCheck
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MT
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
open Raw
theorem chk_O3 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 42).take 16) (rD.drop 42) (cvD.drop 42) = true := by
  decide +kernel
theorem chk_O4 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 58).take 17) (rD.drop 58) (cvD.drop 58) = true := by
  decide +kernel
theorem chk_O5 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 75).take 19) (rD.drop 75) (cvD.drop 75) = true := by
  decide +kernel
theorem chk_O6 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 94).take 21) (rD.drop 94) (cvD.drop 94) = true := by
  decide +kernel
end Distinct67.WPF.MT
end Src_Distinct67_WPF_MomTCheck
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
