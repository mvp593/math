/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeDeliver
import AdaptiveWalshStrokeReturn

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Station.Batch
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint PhysicalWalshNode
open VisitSplice WalshGeneratedPhysical Filter
noncomputable section
set_option maxHeartbeats 660000

def reply (r : Bool) (b : Batch) := inverseInput b.p (results b.u b.v) r
abbrev fromWire (b : Batch) := (wire b.p,wire b.p,b.source)

theorem direction (r : Bool) : ∃ N, ∀ {I : Type} {cut : ℕ} (m : Minted cut) (b : I → Batch),
    (∀ i, WireReady cut (b i).p) → (∀ i, N ≤ (b i).p.k) →
    BoundedTask (fun i => allowance (b i).p) (fun i => (b i).p.volume)
      (fun i => send (b i).fromWire) (fun i => send (single (reply r (b i)))) := by
  obtain ⟨n,gen⟩ := load_task
  obtain ⟨l,scan⟩ := across r
  refine ⟨max n l,?_⟩
  intro I cut m b ok large
  let P i := (b i).p
  have a := signed m b ok
  have c := gen b (fun i => (max_le_iff.mp (large i)).1) (fun i => (ok i).lo)
  have d := scan b (fun i => (max_le_iff.mp (large i)).2)
  have e := ((a.compose c).compose d).right (fun i => send (wire (P i)))
  have f := return_words P (fun i => reply r (b i)) (fun i => inverse_padded _ _) m ok
  refine ((e.compose f).right (fun i => send (wire (P i)))).bound 10 10 ?_ ?_
  all_goals
    intro i
    have hw := (m.sizes _ (ok i)).1
    have ht := allowance_le (P i)
    have hr := route_le (P i)
  · change size (wire (P i))+(size (wire (P i))+((P i).volume+allowance (P i)+allowance (P i))+routePrice (P i))+1 ≤ 10*(allowance (P i)+1)
    change size (wire (P i)) ≤ (P i).volume at hw
    omega
  · change max (max (max (P i).volume (P i).volume) (P i).volume+size (wire (P i))) (P i).volume+size (wire (P i))+1 ≤ 10*((P i).volume+1)
    change size (wire (P i)) ≤ (P i).volume at hw
    omega

#print axioms direction
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Station.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
