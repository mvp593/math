/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15h2fin5
section Src_Distinct67_WPF_RunYfin6
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem checkEI_eq : ∀ (ce : Cert) (outs : List (List Item)) (l : Nat),
    checkEI ce outs l =
    (let T := Nat.shiftLeft ce.S KB
     let cl := Nat.div T ce.Sloc
     let q := Nat.div ce.Sloc ce.Smom
     let qe := v2n q
     let qo := Nat.shiftRight q qe
     let cm := Nat.mul cl q
     let ct := mkBT 10 ⟨0, 1, 0, []⟩ ce.coords
     let nt := mkBT 10 ⟨0, 0, 1, 0, 0, 1, 0, 0⟩ ce.norms
     let cps := cpList ce.coords (corrRow T ce.lam ce.bq ce.sig ce.cq)
     let U := mergeEv (cps.map evCP) (ce.splits.map (evSplit ct nt))
     let x0 := classList 0 false ce.blocks outs
     let x1 := classList 1 false ce.blocks outs
     let x2 := classList 2 false ce.blocks outs
     let y0 := classList 0 true ce.blocks outs
     let y1 := classList 1 true ce.blocks outs
     let y2 := classList 2 true ce.blocks outs
     let evs := fill U (alignV U x0) (alignV U x1) (alignV U x2) (alignV U y0) (alignV U y1) (alignV U y2)
     let eiP := bsum 0 Nat.add (eiPureFast evs)
     let eiK := bsum 0 Nat.add (eiKFast cl q evs)
     let eiL := bsum 0 Nat.add ((msortAdd (eiLocFast qo qe evs)).map fun x => Nat.shiftLeft x.2 x.1)
     let EI := Nat.add eiK (Nat.add (Nat.mul eiL cl) (Nat.mul eiP cm))
     Nat.beq EI l) := by
  intro ce outs l
  rfl

end Distinct67.WPF
end Src_Distinct67_WPF_RunYfin6
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
