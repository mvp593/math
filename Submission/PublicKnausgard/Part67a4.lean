/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part67a3
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomTCheck
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MT
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
open Raw
theorem chk_O7 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 115).take 25) (rD.drop 115) (cvD.drop 115) = true := by
  decide +kernel
theorem chk_O8 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 140).take 31) (rD.drop 140) (cvD.drop 140) = true := by
  decide +kernel
theorem chk_O9 : allOFast D.QO oDen (((D.coords.map (·.orow)).drop 171).take 78) (rD.drop 171) (cvD.drop 171) = true := by
  decide +kernel
theorem chk_L : allL D.QL lDen cvD D.LN lTab = true := by decide +kernel
theorem chk_N : chkN nTab nTab.length nDen D.norms nHint = true :=
  chkNFast_sound nTab nTab.length le_rfl nDen D.norms nHint (by decide +kernel)
end Distinct67.WPF.MT
end Src_Distinct67_WPF_MomTCheck
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
