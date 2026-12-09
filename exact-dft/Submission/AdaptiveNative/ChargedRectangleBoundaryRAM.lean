/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.AdaptiveNative.ChargedRectangleQueriesRAM
import Submission.AdaptiveNative.ChargedRectangleReadoutRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Execute one charged rectangle and read its local destination bank -/

namespace AdaptiveDFT.ChargedRectangleBoundaryRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveAxisPassRAM (ChildPort)
open MiddleGradeInjectionRAM (Bank Data Rectangular)
open ChargedRectangleQueriesRAM (Query atQuery)
noncomputable section

abbrev OutputPlan := p (p w (p w w)) (p sc ChargedRectangleReadoutRAM.Maps)
abbrev Plan := p OutputPlan (a Query)
abbrev Input := p Plan (Bank .left)
abbrev Staged := p OutputPlan ChargedRectangleQueriesRAM.QueryImages

def plan (W B V : ℕ) (scale : ℂ) (M : ChargedRectangleReadoutRAM.MapBank) (Q : Tape Query.T) : Plan.T :=
  (((W,B,V),scale,M), Q)

private def fst {s u v : Ty} (x : Code false ChildPort s (p u v)) := Code.comp x (.atom .fst)
private def snd {s u v : Ty} (x : Code false ChildPort s (p u v)) := Code.comp x (.atom .snd)
private def outPlan : Code false ChildPort Input OutputPlan := fst (.atom .fst)
private def queryArgs : Code false ChildPort Input ChargedRectangleQueriesRAM.Input :=
  .fork (.fork (snd (snd (fst outPlan))) (.atom .snd)) (snd (.atom .fst))
private def readArgs : Code false ChildPort Staged (ChargedRectangleReadoutRAM.Input .left) :=
  .fork (fst (.atom .fst)) (.fork (fst (snd (.atom .fst))) (.fork (snd (snd (.atom .fst))) (.atom .snd)))

/-- Common images are evaluated once and retained while reading all endpoints. -/
def execute : Code false ChildPort Input (Bank .left) :=
  .comp (.fork outPlan (.comp queryArgs ChargedRectangleQueriesRAM.execute))
    (.comp readArgs (.importClosed (ChargedRectangleReadoutRAM.readout .left)))

def images (h : Handler ChildPort) (f V : ℕ) (Q : Tape Query.T) (U : Data) : Data :=
  Tape.tab Q.len fun j => ChargedRectangleQueriesRAM.queryImage h f V U (atQuery Q j)

def image (h : Handler ChildPort) (f W B V : ℕ) (scale : ℂ)
    (M : ChargedRectangleReadoutRAM.MapBank) (Q : Tape Query.T) (U : Data) : Data :=
  ChargedRectangleReadoutRAM.output W B V scale M (images h f V Q U)

def localWork (W B V : ℕ) (Q : Tape Query.T) :=
  30*(Q.len+1)+600*(W+1)*(B+1)*(V+1)*(Q.len+1)+120 +
    ∑ j ∈ range Q.len, ChargedRectangleQueriesRAM.localWork V (atQuery Q j)

def childWork (h : Handler ChildPort) (f V : ℕ) (Q : Tape Query.T) (U : Data) :=
  ∑ j ∈ range Q.len, ChargedRectangleQueriesRAM.childWork h f V U (atQuery Q j)

private theorem seq {s t u : Ty} {h : Handler ChildPort}
    {f : Code false ChildPort s t} {g : Code false ChildPort t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h y).OK z l cap) : ((f.comp g).run h x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
private theorem pair {s t u : Ty} {h : Handler ChildPort}
    {f : Code false ChildPort s t} {g : Code false ChildPort s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h x).OK z l cap) : ((f.fork g).run h x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ cap))

theorem execute_ok (h : Handler ChildPort) (f W B V n cap : ℕ) (scale : ℂ)
    (M : ChargedRectangleReadoutRAM.MapBank) (Q : Tape Query.T) (U : Data)
    (hCap : W+B+V+Q.len+4 ≤ cap)
    (hFit : ∀ j < Q.len, ChargedRectangleQueriesRAM.Fits h f V n cap U (atQuery Q j)) :
    (execute.run h (plan W B V scale M Q,U)).OK (image h f W B V scale M Q U)
      (localWork W B V Q + childWork h f V Q U) cap := by
  let p : OutputPlan.T := ((W,B,V),scale,M)
  let u : Input.T := ((p,Q),U)
  let X := images h f V Q U
  let v : Staged.T := (p,X)
  have hp : (outPlan.run h u).OK p 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [outPlan, fst, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have ha : (queryArgs.run h u).OK ((V,U),Q) 22 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [queryArgs, outPlan, fst, snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have hq := ChargedRectangleQueriesRAM.execute_ok h f V n cap U Q (by omega) hFit
  have hb : (readArgs.run h v).OK ((W,B,V),scale,M,X) 28 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [readArgs, fst, snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have hr := (ChargedRectangleReadoutRAM.readout_ok .left W B V scale M X).mono le_rfl hCap
  have done := seq (pair hp (seq ha hq)) (seq hb (g := .importClosed (ChargedRectangleReadoutRAM.readout .left))
    (hr.pay (t := 1) (Nat.zero_le cap)))
  exact done.mono (by simp [localWork, childWork, X, images, sum_add_distrib]; omega) le_rfl

end
end AdaptiveDFT.ChargedRectangleBoundaryRAM

#print axioms AdaptiveDFT.ChargedRectangleBoundaryRAM.execute_ok
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
