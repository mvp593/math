/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeCorrectTail
import AdaptiveWalshStrokePath

namespace AdaptiveTape.SharedExecution.AstraPredict.Route
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice Filter Tape
open private regroup from AdaptiveWalshAstraPredictFinish
noncomputable section
set_option maxHeartbeats 400000
variable {I : Type} (P : I → Parent) (a : (i : I) → Path (P i))

def Path.corrected {p : Parent} (q : Path p) := correctedTail q.tail

theorem corrected_end : Pipe P (fun i => (a i).fourOut)
    (fun i => request (P i) (a i).corrected) (fun _ => []) := by
  have h := (row_light P (fun i => (a i).pz)).pair ((row_light P (fun i => (a i).pppx)).pair
    ((row_light P (fun i => (a i).px)).pair ((row_light P (fun i => (a i).fz)).pair (wire_light P))))
  have r : Pipe P (fun i => (a i).fourOut) (fun i => (a i).tailIn) (fun _ => []) :=
    Pipe.easy h (show Easy regroup by unfold regroup; fun_prop)
  have t : Pipe P (fun i => (((P i).words (a i).pppx,(P i).words (a i).px),
      ((P i).words (a i).fz,(P i).words (a i).pz)))
      (fun i => (P i).words (a i).corrected) (fun _ => []) :=
    Pipe.task (corrected_bounded.on (fun i => (a i).tail))
  have z := (row_light P (fun i => (a i).corrected)).pair (wire_light P)
  exact ((t.keep (wire_light P)).before r).after (Pipe.easy z Easy.exchange)

theorem Scalar.correctedFinish (op : Cmd) (L : ℕ) (ok : ∀ i, Scalar.Arithmetic (a i) op L)
    (mid : StrokeMiddle P a) :
    StrokePipe P (fun i => request (P i) (a i).x) (fun i => request (P i) (a i).corrected)
      (fun i => (a i).ordered) := by
  have check := StrokePipe.keepRight mid (request_light P (fun i => (a i).px))
  exact (((((Scalar.one ok).stroke.join check).join (Scalar.two ok).stroke).join
    (Scalar.three ok).stroke).join (Scalar.four ok).stroke).after (corrected_end P a).stroke

theorem Full.correctedFinish (op : Cmd) (L : ℕ) (ok : ∀ i, Full.Arithmetic (a i) op L)
    (mid : StrokeMiddle P a) :
    StrokePipe P (fun i => request (P i) (a i).x) (fun i => request (P i) (a i).corrected)
      (fun i => (a i).ordered) := by
  obtain ⟨u,B,r⟩ := Phase.install op L
  obtain ⟨n,installed⟩ := eventually_atTop.1 r
  let J := {i : I // n ≤ (P i).k ∧ Good (P i) (P i).k}
  let j : J → I := Subtype.val
  have w (i : J) : Scalar.Arithmetic (a (j i)) u B := by
    have go := installed (P (j i)).k i.property.1 (P (j i)) i.property.2
    exact ⟨go _ _ _ (ok _).one,go _ _ _ (ok _).two,go _ _ _ (ok _).three,go _ _ _ (ok _).four⟩
  have m : StrokeMiddle (P ∘ j) (fun i => a (j i)) := StrokePipe.map mid j
  obtain ⟨cmd,K,g⟩ := Scalar.correctedFinish _ _ _ _ w m
  refine ⟨cmd,K,?_⟩
  filter_upwards [g,eventually_ge_atTop n] with k run hn i hi
  have sub : n ≤ (P i).k ∧ Good (P i) (P i).k := by rw [hi.eq]; exact ⟨hn,hi⟩
  exact run ⟨i,sub⟩ hi

#print axioms Full.correctedFinish
end
end AdaptiveTape.SharedExecution.AstraPredict.Route
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
