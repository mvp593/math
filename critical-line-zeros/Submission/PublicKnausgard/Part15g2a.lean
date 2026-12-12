/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15g2
section Src_Distinct67_WPF_RunX6c
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

noncomputable def bpOuts : List (List Item) := [D.Y1MLit, D.m2Lit, D.m2Lit, D.GReY1Lit, D.GImY1Lit, D.loc2Lit, D.loc3Lit, D.W3Lit, D.Ue1Lit, D.Ue2Lit, D.Ue2Lit, D.Uo1Lit, D.Uo2Lit, D.Uo2Lit, D.Z2Lit, D.Z3Lit]

noncomputable def bpU : List Ev :=
  let ce := D.cert
  let T := Nat.shiftLeft ce.S KB
  let ct := mkBT 10 ⟨0, 1, 0, []⟩ ce.coords
  let nt := mkBT 10 ⟨0, 0, 1, 0, 0, 1, 0, 0⟩ ce.norms
  let cps := cpList ce.coords (corrRow T ce.lam ce.bq ce.sig ce.cq)
  mergeEv (cps.map evCP) (ce.splits.map (evSplit ct nt))

noncomputable def bpX (c : Nat) (l : Bool) : List Item := classList c l D.cert.blocks bpOuts

noncomputable def bpEvs : List Ev :=
  let U := bpU
  fill U (alignV U (bpX 0 false)) (alignV U (bpX 1 false)) (alignV U (bpX 2 false))
    (alignV U (bpX 0 true)) (alignV U (bpX 1 true)) (alignV U (bpX 2 true))

noncomputable def bpScalars : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let ce := D.cert
  let T := Nat.shiftLeft ce.S KB
  let cl := Nat.div T ce.Sloc
  let cle := v2n cl
  let clo := Nat.shiftRight cl cle
  let q := Nat.div ce.Sloc ce.Smom
  let qe := v2n q
  let qo := Nat.shiftRight q qe
  let cm := Nat.mul cl q
  let cme := v2n cm
  let cmo := Nat.shiftRight cm cme
  (cl, q, clo, cle, qo, qe, cmo, cme)

noncomputable def bpTerms (evs : List Ev) : List Int :=
  bpItemsFast bpScalars.1 bpScalars.2.1 bpScalars.2.2.1 bpScalars.2.2.2.1 bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.2 evs |>.map fun x =>
    Int.mul (Int.subNatNat x.2 OVB) (Int.ofNat (Nat.shiftLeft 1 x.1))

noncomputable def bpList : List Item :=
  bpItemsFast bpScalars.1 bpScalars.2.1 bpScalars.2.2.1 bpScalars.2.2.2.1 bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.2 bpEvs

theorem bp_struct1 : bpU.all evOK = true := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_RunX6c
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
