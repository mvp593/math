/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.AdaptiveNative.GradeBoundaryLinkRAM
import Submission.AdaptiveNative.MiddleBankPackingRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Traverse one full or partial middle bank on a flat input tape

The bank's geometry plan is reusable across physical batches. Packing
supplies the padded top grade, the linked traversal runs the prepared
boundary, and extraction returns only the occupied writes for the
parent's scatter.
-/

namespace AdaptiveDFT.PreparedFlatMiddleBatchRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveAxisPassRAM (ChildPort Signal)
open MiddleGradeInjectionRAM (Bank Data)
open MiddleBankPackingRAM (Params Write params)
noncomputable section

abbrev Program := Code false ChildPort
abbrev Traversal := p (GradeBoundaryLinkRAM.Plans GradeBoundaryLinkRAM.ConcretePlan)
  MiddleGaugeReadoutRAM.Params
abbrev Layout := p Params Traversal
abbrev WithBank := p Layout (Bank .left)
abbrev Input := p Layout Signal

private def fst {s u v : Ty} (x : Program s (p u v)) := Code.comp x (.atom .fst)
private def snd {s u v : Ty} (x : Program s (p u v)) := Code.comp x (.atom .snd)
private def packArgs : Program Input MiddleBankPackingRAM.In :=
  .fork (fst (.atom .fst)) (.atom .snd)
private def extractArgs : Program WithBank MiddleBankPackingRAM.Out :=
  .fork (fst (.atom .fst)) (.atom .snd)
private def traverseArgs : Program WithBank
    (p (GradeBoundaryLinkRAM.Plans GradeBoundaryLinkRAM.ConcretePlan) (MiddleGaugeReadoutRAM.Prepared .left)) :=
  let settings := snd (.atom .fst)
  .fork (fst settings) (.fork (snd settings) (.atom .snd))
private def pack : Program Input WithBank :=
  .fork (.atom .fst) (.comp packArgs (.importClosed MiddleBankPackingRAM.pack))
private def traverse : Program WithBank WithBank :=
  .fork (.atom .fst) (.comp traverseArgs GradeBoundaryLinkRAM.concrete)
private def extract : Program WithBank (a Write) :=
  .comp extractArgs (.importClosed MiddleBankPackingRAM.extract)

def execute : Program Input (a Write) := .comp pack (.comp traverse extract)

private theorem seq {s t u : Ty} {h : Handler ChildPort} {f : Program s t} {g : Program t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h y).OK z l cap) : ((f.comp g).run h x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
private theorem pair {s t u : Ty} {h : Handler ChildPort}
    {f : Program s t} {g : Program s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h x).OK z l cap) : ((f.fork g).run h x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ cap))

set_option maxHeartbeats 900000 in
/-- Compose the packing bill with the actual linked traversal bill
and the occupied-write extraction bill. The traversal premise is
provided by the prepared-plan theorem on the freshly packed bank. -/
theorem execute_ok (h : Handler ChildPort) (W B V slots start pos N cap work : ℕ)
    (Q : Traversal.T) (X : Tape ℂ) (Y : Data)
    (hblock : start+W*slots*V ≤ N) (hV : 0<V)
    (hcap : MiddleBankPackingRAM.cap W B V slots N ≤ cap)
    (ht : (GradeBoundaryLinkRAM.concrete.run h (Q.1,Q.2,
      MiddleBankPackingRAM.packed W B V slots start pos X)).OK Y work cap) :
    (execute.run h ((params W B V slots start pos,Q),X)).OK
      (MiddleBankPackingRAM.entries W B V slots start pos Y)
      (work + 300*(W+1)*(B+1)*(V+1) + 300*(W*MiddleBankPackingRAM.count B slots pos*V+1) + 100) cap := by
  let R := params W B V slots start pos
  let L : Layout.T := (R,Q)
  let U := MiddleBankPackingRAM.packed W B V slots start pos X
  have hpa : (packArgs.run h (L,X)).OK (R,X) 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [packArgs, fst, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have hpb := ((MiddleBankPackingRAM.pack_ok W B V slots start pos N X hblock).mono le_rfl hcap).pay
    (t := 1) (Nat.zero_le cap)
  have hp := seq hpa (g := .importClosed MiddleBankPackingRAM.pack) hpb
  have hp' := pair (h := h) (x := (L,X)) (f := (.atom .fst : Program Input Layout))
    (Bill.one_ok L cap) hp
  have hta : (traverseArgs.run h (L,U)).OK (Q.1,Q.2,U) 30 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [traverseArgs, fst, snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have htravel := seq hta ht
  have htravel' := pair (h := h) (x := (L,U)) (f := (.atom .fst : Program WithBank Layout))
    (Bill.one_ok L cap) htravel
  have hea : (extractArgs.run h (L,Y)).OK (R,Y) 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [extractArgs, fst, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have heb := ((MiddleBankPackingRAM.extract_ok W B V slots start pos N Y hblock hV).mono le_rfl hcap).pay
    (t := 1) (Nat.zero_le cap)
  have hextract := seq hea (g := .importClosed MiddleBankPackingRAM.extract) heb
  exact (seq hp' (seq htravel' hextract)).mono (by omega) le_rfl

end
end AdaptiveDFT.PreparedFlatMiddleBatchRAM

#print axioms AdaptiveDFT.PreparedFlatMiddleBatchRAM.execute_ok
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
