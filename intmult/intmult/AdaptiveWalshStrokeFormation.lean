/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeFormPair
import AdaptiveWalshStrokeAsk

namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open VisitSplice WalshGeneratedPhysical Filter AstraPredict
open NativeSite.AstraMint.StrokeAsk NativeSite.AstraMint.WalshStrokeThinBits
noncomputable section
set_option maxHeartbeats 750000

/-- Both formed banks starting with the exact ask. The local polynomial
in the batch width is charged to time alone. -/
theorem strokeAsk : ∃ K : ℕ, ∀ {I : Type} {cut : ℕ} (m : Minted cut) (P : I → Parent),
    (∀ i, WireReady cut (P i)) → (∀ i, K ≤ (P i).k) →
    ∀ (w : (i : I) → Wiring (P i)) (x : (i : I) → (P i).Bank),
    BoundedTask (fun i => forwardTime (P i)) (fun i => (P i).volume)
      (fun i => send (circuitAsk P w x i))
      (fun i => send (pairInput ((w i).forecast (x i)) (x i),wire (P i))) := by
  obtain ⟨K,hK⟩ := forward_sweep
  refine ⟨K,?_⟩
  intro I cut m P hP h₀ w x
  have two := strokePair (k₀ := K) hK m P hP h₀ (fun i => (w i).forecast (x i)) x
  refine ((ask_to_pair P w x m hP).compose two).bound 2 1 ?_ ?_
  · intro i
    have hr := (seed_controls (P i)).2.2.2.trans (routePrice_le_forward (P i))
    change (P i).volume + forwardTime (P i) + 1 ≤ _
    omega
  · intro i; simp

#print axioms strokeAsk
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
