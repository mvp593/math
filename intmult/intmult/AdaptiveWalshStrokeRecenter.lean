/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeRecenterEnd
import AdaptiveWalshStrokeMiddle

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open VisitSplice WalshGeneratedPhysical Filter AstraPredict Route
noncomputable section
set_option maxHeartbeats 55000

variable {I : Type} (P : I → Parent) (W : (i : I) → Wiring (P i)) (X : (i : I) → (P i).Bank)

theorem front (h : Wiring.PointWork P W X) :
    StrokePipe P (fun i => ((W i).circuit (X i)).ask (X i))
      (fun i => prepareInverse ((W i).left (X i)) ((W i).right (X i)))
      (fun i => (W i).firstPair (X i)) := by
  have f := dual_pipe P .checkPX .checkX (fun i => (W i).d.px) (fun i => (W i).d.x)
    (fun i => formed ((W i).forecast (X i))) (fun i => formed (X i))
  have first := (StrokePipe.localRun (Wiring.strokeRows P W X)).join f.stroke
  simpa only [List.nil_append,Wiring.firstPair,pairJobs,serialJobs] using
    first.after (StrokePipe.localRun h)

theorem rear : StrokePipe P (fun i => prepareInverse ((W i).left (X i)) ((W i).right (X i)))
      (fun i => lifted (left (W i) (X i)) (right (W i) (X i)))
      (fun i => back (W i) (X i)) := by
  have g := cross P (fun i => (W i).solve (X i) false) (fun i => (W i).solve (X i) true)
    (fun i => (W i).d.z) (fun i => (W i).d.fz)
  have run : Pipe P (fun i => packTwo ((W i).solve (X i) false) ((W i).solve (X i) true))
      (fun i => post (left (W i) (X i)) (right (W i) (X i))) (fun i => back (W i) (X i)) := by
    simpa only [left,right,back] using g
  simpa only [Wiring.solve,prepareInverse] using ((finish P W X).after run).stroke

theorem ask_eq {p : Parent} (w : Wiring p) (x : p.Bank) :
    (circuit w x).ask x = (w.circuit x).ask x := by
  have h : (circuit w x).first = (w.circuit x).first := rfl
  exact congrArg (fun d => (Mint.wire p,p.words x,p.words (Lookup.evaluate p d .input x))) h

theorem got_eq {p : Parent} (w : Wiring p) (x : p.Bank) :
    (circuit w x).got = lifted (left w x) (right w x) := rfl

theorem jobs_eq {p : Parent} (w : Wiring p) (x : p.Bank) :
    (circuit w x).middle = w.firstPair x ++ back w x := rfl

theorem middle (h : Wiring.PointWork P W X) :
    StrokePipe P (fun i => (circuit (W i) (X i)).ask (X i))
      (fun i => (circuit (W i) (X i)).got) (fun i => (circuit (W i) (X i)).middle) := by
  simp only [ask_eq,got_eq,jobs_eq]
  exact (front P W X h).join (rear P W X)

#print axioms middle
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
