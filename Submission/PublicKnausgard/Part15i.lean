/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h
section Src_Distinct67_WPF_RunX8
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
theorem final_with : checkWith D.cert [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit] = true := checkWith_of_parts D.cert [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit] bpLit eiLit cert_static_ok cert_bp_ok cert_ei_ok

noncomputable def finalOKWith' (ce : Cert) (_outs : List (List Item)) : Bool :=
  Nat.ble ce.splits.length (Nat.shiftLeft 1 21)

end Distinct67.WPF
end Src_Distinct67_WPF_RunX8
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
