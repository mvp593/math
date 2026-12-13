/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictContacts
import AdaptiveWalshAstraWeightedMiddle

namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open VisitSplice WalshGeneratedPhysical Filter AstraPredict
open AstraPredict.Tape AstraPredict.Lookup AstraPredict.Route
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

/-- No intermediate banks or check-job lists are fields. -/
structure Wiring (p : Parent) where
  first : Driver p
  second : Driver p
  third : Driver p
  fourth : Driver p
  d : Programs p

namespace Wiring
variable {p : Parent} (w : Wiring p) (x : p.Bank)
def forecast := evaluate p w.first .input x
def left := checked w.d.px .checkPX (w.forecast x)
def right := checked w.d.x .checkX x
def solve (b : Bool) := inverseInput p (results (w.left x) (w.right x)) b
def z := converted w.d.z .inverseZ (w.solve x false)
def fz := converted w.d.fz .inverseFZ (w.solve x true)
def firstPair := pairJobs w.d.px w.d.x (w.forecast x) x
def lastPair := serialJobs .inverseZ .inverseFZ w.d.z w.d.fz (w.solve x false) (w.solve x true)

def circuit : Circuit p where
  first := w.first
  second := w.second
  third := w.third
  fourth := w.fourth
  z := leg (w.z x)
  fz := leg (w.fz x)
  middle := w.firstPair x ++ w.lastPair x
  order := by simp only [firstPair,pairJobs,lastPair,serialJobs,Route.checks,List.map_append,
    Parent.jobs_visits,List.append_assoc]

variable {I : Type} (P : I → Parent) (W : (i : I) → Wiring (P i)) (X : (i : I) → (P i).Bank)

structure Commands : Prop where
  rows : Local P (fun i => ((W i).circuit (X i)).ask (X i))
    (fun i => packTwo (formed ((W i).forecast (X i))) (formed (X i))) (fun i => (W i).firstPair (X i))
  point : Local P (fun i => post ((W i).left (X i)) ((W i).right (X i)))
    (fun i => prepareInverse ((W i).left (X i)) ((W i).right (X i))) (fun i => (W i).firstPair (X i))
  shifts : Local P (fun i => post ((W i).z (X i)) ((W i).fz (X i)))
    (fun i => lifted ((W i).z (X i)) ((W i).fz (X i))) (fun i => (W i).lastPair (X i))

theorem pipe (h : Commands P W X) : Pipe P (fun i => ((W i).circuit (X i)).ask (X i))
    (fun i => ((W i).circuit (X i)).got) (fun i => ((W i).circuit (X i)).middle) := by
  have f := dual_pipe P .checkPX .checkX (fun i => (W i).d.px) (fun i => (W i).d.x)
    (fun i => formed ((W i).forecast (X i))) (fun i => formed (X i))
  have g := dual_pipe P .inverseZ .inverseFZ (fun i => (W i).d.z) (fun i => (W i).d.fz)
    (fun i => (W i).solve (X i) false) (fun i => (W i).solve (X i) true)
  exact (h.point.after (h.rows.before f)).join (h.shifts.after g)

#print axioms pipe
end Wiring
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
