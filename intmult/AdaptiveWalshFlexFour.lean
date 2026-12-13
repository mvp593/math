/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPredict
import AdaptiveWalshFlexLegs
import AdaptiveWalshFlexPath

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical Filter AstraPredict Tape Route Pencil AstraWeighted Recenter
noncomputable section
set_option maxHeartbeats 380000

def Installed (d : Budget) := ∃ (op : Cmd) (L : ℕ), ∀ᶠ k : ℕ in atTop,
  ∀ p : Parent, Good p k → ∀ (c : Calls p) (src : CoreSource) (x : p.Bank),
    d.Markers op L p (Film.script c x) src (empty p x)

variable {d : Budget} {I : Type} (P : I → Parent)

theorem Installed.pass (h : d.Installed) (c : (i : I) → Calls (P i)) (src : CoreSource)
    (x : (i : I) → (P i).Bank) :
    d.Pass P (fun i => Film.script (c i) (x i)) src x
      (fun i => Lookup.evaluate (P i) (driver (Film.ops (P i)) (c i)) src (x i)) := by
  obtain ⟨op,L,run⟩ := h
  refine d.predict P op L (fun i => Film.script (c i) (x i)) src x _ ?_
    (fun i => reached_image (c i) src (x i))
  filter_upwards [run] with k r i g
  exact r _ g _ _ _

theorem Installed.four (h : d.Installed) (a : (i : I) → Casts (P i)) (x : (i : I) → (P i).Bank) :
    d.Four P (fun i => Recenter.path (a i) (x i)) := by
  let b i := Recenter.path (a i) (x i)
  exact ⟨h.pass P (fun i => (a i).input) .input x,
    h.pass P (fun i => (a i).px) .px (fun i => (b i).px),
    h.pass P (fun i => (a i).ppx) .ppx (fun i => (b i).ppx),
    h.pass P (fun i => (a i).z) .z (fun i => (b i).z)⟩

#print axioms Installed.four
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
