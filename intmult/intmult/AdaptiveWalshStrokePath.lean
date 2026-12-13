/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokePipe

namespace AdaptiveTape.SharedExecution.AstraPredict.Route
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice Filter
open private endgame from AdaptiveWalshAstraPredictFinish
noncomputable section
set_option maxHeartbeats 810000
variable {I : Type} (P : I → Parent) (a : (i : I) → Path (P i))

def StrokeMiddle := StrokePipe P (fun i => (a i).ask) (fun i => (a i).got) (fun i => (a i).middle)

theorem Scalar.strokeFinish (op : Cmd) (L : ℕ) (ok : ∀ i, Scalar.Arithmetic (a i) op L)
    (mid : StrokeMiddle P a) :
    StrokePipe P (fun i => request (P i) (a i).x) (fun i => request (P i) (a i).answer)
      (fun i => (a i).ordered) := by
  have check := StrokePipe.keepRight mid (request_light P (fun i => (a i).px))
  exact (((((Scalar.one ok).stroke.join check).join (Scalar.two ok).stroke).join
    (Scalar.three ok).stroke).join (Scalar.four ok).stroke).after (endgame P a).stroke

theorem Full.strokeFinish (op : Cmd) (L : ℕ) (ok : ∀ i, Full.Arithmetic (a i) op L)
    (mid : StrokeMiddle P a) :
    StrokePipe P (fun i => request (P i) (a i).x) (fun i => request (P i) (a i).answer)
      (fun i => (a i).ordered) := by
  obtain ⟨u,B,r⟩ := Phase.install op L
  obtain ⟨n,installed⟩ := eventually_atTop.1 r
  let J := {i : I // n ≤ (P i).k ∧ Good (P i) (P i).k}
  let j : J → I := Subtype.val
  have w (i : J) : Scalar.Arithmetic (a (j i)) u B := by
    have go := installed (P (j i)).k i.property.1 (P (j i)) i.property.2
    exact ⟨go _ _ _ (ok _).one,go _ _ _ (ok _).two,go _ _ _ (ok _).three,go _ _ _ (ok _).four⟩
  have m : StrokeMiddle (P ∘ j) (fun i => a (j i)) := StrokePipe.map mid j
  obtain ⟨cmd,K,g⟩ := Scalar.strokeFinish _ _ _ _ w m
  refine ⟨cmd,K,?_⟩
  filter_upwards [g,eventually_ge_atTop n] with k run hn i hi
  have sub : n ≤ (P i).k ∧ Good (P i) (P i).k := by rw [hi.eq]; exact ⟨hn,hi⟩
  exact run ⟨i,sub⟩ hi

#print axioms Full.strokeFinish
end
end AdaptiveTape.SharedExecution.AstraPredict.Route
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
