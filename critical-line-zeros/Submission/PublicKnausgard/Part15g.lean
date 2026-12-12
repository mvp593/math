/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15g2fin
section Src_Distinct67_WPF_RunX6
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
theorem cert_bp_ok : checkBP D.cert [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit] bpLit = true := by
  have hU : bpU = mergeEv (List.map evCP (cpList D.cert.coords (corrRow (Nat.shiftLeft D.cert.S KB) D.cert.lam D.cert.bq D.cert.sig D.cert.cq))) (List.map (evSplit (mkBT 10 ⟨0, 1, 0, []⟩ D.cert.coords) (mkBT 10 ⟨0, 0, 1, 0, 0, 1, 0, 0⟩ D.cert.norms)) D.cert.splits) := rfl
  have hX0f : bpX 0 false = classList 0 false D.cert.blocks bpOuts := rfl
  have hX1f : bpX 1 false = classList 1 false D.cert.blocks bpOuts := rfl
  have hX2f : bpX 2 false = classList 2 false D.cert.blocks bpOuts := rfl
  have hX0t : bpX 0 true = classList 0 true D.cert.blocks bpOuts := rfl
  have hX1t : bpX 1 true = classList 1 true D.cert.blocks bpOuts := rfl
  have hX2t : bpX 2 true = classList 2 true D.cert.blocks bpOuts := rfl
  have hOuts : bpOuts = [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit] := rfl
  have hEvs : bpEvs = fill bpU (alignV bpU (classList 0 false D.cert.blocks [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit])) (alignV bpU (classList 1 false D.cert.blocks [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit])) (alignV bpU (classList 2 false D.cert.blocks [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit])) (alignV bpU (classList 0 true D.cert.blocks [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit])) (alignV bpU (classList 1 true D.cert.blocks [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit])) (alignV bpU (classList 2 true D.cert.blocks [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit])) := rfl
  have hS1 : bpScalars.1 = Nat.div (Nat.shiftLeft D.cert.S KB) D.cert.Sloc := rfl
  have hS21 : bpScalars.2.1 = Nat.div D.cert.Sloc D.cert.Smom := rfl
  have hS221 : bpScalars.2.2.1 = Nat.shiftRight (Nat.div (Nat.shiftLeft D.cert.S KB) D.cert.Sloc) (v2n (Nat.div (Nat.shiftLeft D.cert.S KB) D.cert.Sloc)) := rfl
  have hS2221 : bpScalars.2.2.2.1 = v2n (Nat.div (Nat.shiftLeft D.cert.S KB) D.cert.Sloc) := rfl
  have hS22221 : bpScalars.2.2.2.2.1 = Nat.shiftRight (Nat.div D.cert.Sloc D.cert.Smom) (v2n (Nat.div D.cert.Sloc D.cert.Smom)) := rfl
  have hS222221 : bpScalars.2.2.2.2.2.1 = v2n (Nat.div D.cert.Sloc D.cert.Smom) := rfl
  have hS2222221 : bpScalars.2.2.2.2.2.2.1 = Nat.shiftRight (Nat.mul (Nat.div (Nat.shiftLeft D.cert.S KB) D.cert.Sloc) (Nat.div D.cert.Sloc D.cert.Smom)) (v2n (Nat.mul (Nat.div (Nat.shiftLeft D.cert.S KB) D.cert.Sloc) (Nat.div D.cert.Sloc D.cert.Smom))) := rfl
  have hS2222222 : bpScalars.2.2.2.2.2.2.2 = v2n (Nat.mul (Nat.div (Nat.shiftLeft D.cert.S KB) D.cert.Sloc) (Nat.div D.cert.Sloc D.cert.Smom)) := rfl
  have hList : bpList = bpItemsFast (Nat.div (Nat.shiftLeft D.cert.S KB) D.cert.Sloc) (Nat.div D.cert.Sloc D.cert.Smom)
      (Nat.shiftRight (Nat.div (Nat.shiftLeft D.cert.S KB) D.cert.Sloc) (v2n (Nat.div (Nat.shiftLeft D.cert.S KB) D.cert.Sloc)))
      (v2n (Nat.div (Nat.shiftLeft D.cert.S KB) D.cert.Sloc))
      (Nat.shiftRight (Nat.div D.cert.Sloc D.cert.Smom) (v2n (Nat.div D.cert.Sloc D.cert.Smom)))
      (v2n (Nat.div D.cert.Sloc D.cert.Smom))
      (Nat.shiftRight (Nat.mul (Nat.div (Nat.shiftLeft D.cert.S KB) D.cert.Sloc) (Nat.div D.cert.Sloc D.cert.Smom)) (v2n (Nat.mul (Nat.div (Nat.shiftLeft D.cert.S KB) D.cert.Sloc) (Nat.div D.cert.Sloc D.cert.Smom))))
      (v2n (Nat.mul (Nat.div (Nat.shiftLeft D.cert.S KB) D.cert.Sloc) (Nat.div D.cert.Sloc D.cert.Smom)))
      bpEvs := rfl
  have h1 : bpU.all evOK = true := bp_struct1
  have h2 : (alignOK bpU (bpX 0 false) && alignOK bpU (bpX 1 false) && alignOK bpU (bpX 2 false) &&
      alignOK bpU (bpX 0 true) && alignOK bpU (bpX 1 true) && alignOK bpU (bpX 2 true)) = true := bp_struct2
  have h3 : (sortedStrict (bpU.map fun e => (e.code, 0)) &&
      sortedStrict (bpX 0 false) && sortedStrict (bpX 1 false) && sortedStrict (bpX 2 false) &&
      sortedStrict (bpX 0 true) && sortedStrict (bpX 1 true) && sortedStrict (bpX 2 true)) = true := bp_struct3
  have h4 : Nat.beq D.cert.blocks.length bpOuts.length = true := bp_struct4
  have h5 : (Nat.beq (Nat.shiftLeft bpScalars.2.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.2) (Nat.mul bpScalars.1 bpScalars.2.1) &&
      Nat.beq (Nat.shiftLeft bpScalars.2.2.1 bpScalars.2.2.2.1) bpScalars.1 &&
      Nat.beq (Nat.shiftLeft bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1) bpScalars.2.1) = true := bp_struct5
  have h6 : bpList.all (fun it => Nat.ble (Int.natAbs (Int.subNatNat it.2 OVB)) (Nat.shiftLeft 1 2376)) = true := bp_bound
  have h7 : ieqI (bsum 0 Int.add ((msortO OVB bpList).map (fun x => Int.mul (Int.subNatNat x.2 OVB) (Int.ofNat (Nat.shiftLeft 1 x.1))))) bpLit = true := bp_ieq
  rw [hU] at h1 h2 h3
  rw [hX0f, hX1f, hX2f, hX0t, hX1t, hX2t] at h2 h3
  rw [hOuts] at h2 h3 h4
  rw [hS1, hS21, hS221, hS2221, hS22221, hS222221, hS2222221, hS2222222] at h5
  rw [hList, hEvs] at h6 h7
  rw [hU] at h6 h7
  unfold checkBP
  dsimp only
  simp only [Bool.and_eq_true] at h2 h3 h5
  rw [h1, h2.1.1.1.1.1, h2.1.1.1.1.2, h2.1.1.1.2, h2.1.1.2, h2.1.2, h2.2,
    h3.1.1.1.1.1.1, h3.1.1.1.1.1.2, h3.1.1.1.1.2, h3.1.1.1.2, h3.1.1.2, h3.1.2, h3.2, h4,
    h5.1.1, h5.1.2, h5.2, h6, h7]
  rfl

end Distinct67.WPF
end Src_Distinct67_WPF_RunX6
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
