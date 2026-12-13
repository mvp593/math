/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictEndpoint
import AdaptiveWalshAstraPredictBound

/-! Top-level reached-step reduction with explicit deterministic predictor
rows. The remaining ordinary command sees enriched, generated descriptors;
no Horner coefficients, phase words or signs are required as advice. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Routes
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Route Lookup
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024

theorem step (ok : Node → Prop) (op : Cmd) (L : ℕ) (c : (i : Active ok) → Circuit (parent i))
    (good : ∀ i : Active ok, Good (parent i) i.val.k)
    (valid : ∀ i, Valid (c i) i.val.x op L)
    (terminal : ∀ i, (c i).answer i.val.x = i.val.y)
    (children : ∀ i, ∀ j ∈ (c i).ordered i.val.x, ok j.node)
    (mid : Pipe parent (fun i => (c i).ask i.val.x) (fun i => (c i).got) (fun i => (c i).middle)) :
    ∃ N K : ℕ, ∃ cmd : Cmd, Node.FundedStep (fun n => ok n ∧ N ≤ n.k) K cmd := by
  obtain ⟨cmd,K,z⟩ := Routes.interpreter op L
  let a (i : Active ok) : Forecast.Certificate (parent i) cmd K := {
    good := good i
    x := i.val.x
    px := (c i).px i.val.x
    ppx := (c i).ppx i.val.x
    pppx := (c i).pppx i.val.x
    z := (c i).z
    fz := (c i).fz
    pz := (c i).pz
    d₁ := (c i).first
    d₂ := (c i).second
    d₃ := (c i).third
    d₄ := (c i).fourth
    one := z _ (good i) _ _ _ (valid i).one
    two := z _ (good i) _ _ _ (valid i).two
    three := z _ (good i) _ _ _ (valid i).three
    four := z _ (good i) _ _ _ (valid i).four
    middle := (c i).middle
    sites := (c i).order }
  exact Forecast.step ok cmd K a (fun _ => rfl) terminal children mid

#print axioms step
end
end AdaptiveTape.SharedExecution.AstraPredict.Routes
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
