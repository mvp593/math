/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15g
import Submission.PublicKnausgard.Part15h2fin6
section Src_Distinct67_WPF_RunX7
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
theorem cert_ei_ok : checkEI D.cert [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit] eiLit = true := by
  have hU : bpU = mergeEv (List.map evCP (cpList D.cert.coords (corrRow (Nat.shiftLeft D.cert.S KB) D.cert.lam D.cert.bq D.cert.sig D.cert.cq))) (List.map (evSplit (mkBT 10 ⟨0, 1, 0, []⟩ D.cert.coords) (mkBT 10 ⟨0, 0, 1, 0, 0, 1, 0, 0⟩ D.cert.norms)) D.cert.splits) := rfl
  have hOuts : bpOuts = [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit] := rfl
  have hEvs : bpEvs = fill bpU (alignV bpU (classList 0 false D.cert.blocks [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit])) (alignV bpU (classList 1 false D.cert.blocks [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit])) (alignV bpU (classList 2 false D.cert.blocks [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit])) (alignV bpU (classList 0 true D.cert.blocks [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit])) (alignV bpU (classList 1 true D.cert.blocks [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit])) (alignV bpU (classList 2 true D.cert.blocks [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit])) := rfl
  have hS1 : bpScalars.1 = Nat.div (Nat.shiftLeft D.cert.S KB) D.cert.Sloc := rfl
  have hS21 : bpScalars.2.1 = Nat.div D.cert.Sloc D.cert.Smom := rfl
  have hS22221 : bpScalars.2.2.2.2.1 = Nat.shiftRight bpScalars.2.1 (v2n bpScalars.2.1) := rfl
  have hS222221 : bpScalars.2.2.2.2.2.1 = v2n bpScalars.2.1 := rfl
  rw [checkEI_eq]
  dsimp only
  rw [← hU, ← hEvs, ← hS1, ← hS21, ← hS22221, ← hS222221]
  rw [ei_EI_eq]
  exact Nat.beq_refl _

end Distinct67.WPF
end Src_Distinct67_WPF_RunX7
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
