/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15j
section Src_Distinct67_WPF_RunX10
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
theorem cert_finalOK' : finalOKWith' D.cert (D.cert.blocks.map (blockOut D.cert)) = true := by
  unfold finalOKWith'
  exact final_ok_with

end Distinct67.WPF
end Src_Distinct67_WPF_RunX10
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
