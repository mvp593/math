/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part1
import Lean
section Src_Distinct67_WPF_Data_Cert

namespace Distinct67.WPF.D

noncomputable def cert : Cert := ⟨blocks, DL, wid, Lint, Gs, Smom, Sloc, S, QO, coords, QL, LN, QDD, DDN, QD, DN,
  lamD, sigD, bq, cqD, norms, splits, [Y1M_r0, Y1M_r1, Y1M_r2, Y1M_r3, Y1M_r4, Y1M_r5, Y1M_r6, Y1M_r7, Y1M_r8, Y1M_r9, Y1M_r10, Y1M_r11, Y1M_r12, Y1M_r13, Y1M_r14, Y1M_r15, Y1M_r16, Y1M_r17, Y1M_r18, Y1M_r19, Y1M_r20, Y1M_r21, Y1M_r22, Y1M_r23, Y1M_r24, Y1M_r25, Y1M_r26, Y1M_r27, Y1M_r28, Y1M_r29, Y1M_r30, Y1M_r31, Y1M_r32, Y1M_r33, Y1M_r34, Y1M_r35]⟩

end Distinct67.WPF.D
end Src_Distinct67_WPF_Data_Cert

section Src_Distinct67_WPF_Run

namespace Distinct67.WPF

theorem cert_check : check D.cert = true := by decide +kernel

def bpW' (cl q cmo : Nat) (e : Ev) : Int :=
  cond e.pure (cond e.cp (Int.mul (Int.mul (Int.subNatNat OV e.x2) (Int.ofNat cmo)) e.on) (0 : Int))
    (cond e.cp (Int.mul (vval cl q e.k2 e.x2 e.y2) e.on) (0 : Int))

noncomputable def finalOKWith' (ce : Cert) (outs : List (List Item)) : Bool :=
  let T := Nat.shiftLeft ce.S KB
  let cl := Nat.div T ce.Sloc
  let q := Nat.div ce.Sloc ce.Smom
  let cm := Nat.mul cl q
  let cmo := Nat.shiftRight cm (v2n cm)
  let ct := mkBT 8 ⟨0, 1, 0, []⟩ ce.coords
  let nt := mkBT 8 ⟨0, 0, 1, 0, 0, 1, 0, 0⟩ ce.norms
  let cps := cpList ce.coords (corrRow T ce.lam ce.bq ce.sig ce.cq)
  let U := mergeEv (cps.map evCP) (ce.splits.map (evSplit ct nt))
  let evs := fill U (alignV U (classList 0 false ce.blocks outs)) (alignV U (classList 1 false ce.blocks outs))
    (alignV U (classList 2 false ce.blocks outs)) (alignV U (classList 0 true ce.blocks outs))
    (alignV U (classList 1 true ce.blocks outs)) (alignV U (classList 2 true ce.blocks outs))
  Nat.ble ce.splits.length (Nat.shiftLeft 1 23) &&
    evs.all fun e => Nat.ble (Int.natAbs (bpW' cl q cmo e)) (Nat.shiftLeft 1 2376)

theorem cert_finalOK' : finalOKWith' D.cert (D.cert.blocks.map (blockOut D.cert)) = true := by decide +kernel

end Distinct67.WPF
end Src_Distinct67_WPF_Run
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
