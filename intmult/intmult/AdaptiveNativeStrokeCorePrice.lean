/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeHeaderPrice
import AdaptiveNativeStrokeGeometry
import AdaptiveNativeAstraMintSpeed

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange OAI.Computability.NearSquareRoot.AdaptiveTape
open NativeSite.AstraMint StrokeRank HeaderPrice31 AstraPivot
noncomputable section
set_option maxHeartbeats 550000

private theorem core_bound (p k : ℕ) : size (core p k) ≤
    2 * (size (geometry p k) + size (geometry p k) * size (geometry p k)) := by
  have hk : k ≤ 2^k := (Nat.lt_two_pow_self).le
  have prod : (2*p-1) * Fintype.card (Word p (2^k)) ≤ size (geometry p k) * size (geometry p k) := by
    apply Nat.mul_le_mul <;> unfold geometry <;> rw [header_size_eq] <;> omega
  unfold geometry at *
  rw [header_size_eq] at prod ⊢
  simp only [core,size_prod,size_tally,tally_length]
  omega

abbrev chosen (j : PlanJob) := adaptivePrimeForArity j.m
abbrev exponent (j : PlanJob) := adaptiveLabelRadixExponent (chosen j) j.m
abbrev smallPart (j : PlanJob) := core (chosen j) (exponent j)

theorem core_price : Dom (fun j : PlanJob => R j.m) (fun j => size (smallPart j)) := by
  have h : Dom (fun j : PlanJob => R j.m) (fun j => size (geometry (chosen j) (exponent j))) :=
    header_price_dom
  exact ((Dom.const _ 2).mul (h.add (h.mul h))).mono fun j => core_bound _ _

/-- Compile one minor from the five projections of the original stage
header, uniformly in the packet and without reading any bank cells. -/
def generate (x : Core) := compact (dimensions x)

theorem generate_poly : Poly generate := dimensions_poly.compose compact_poly

theorem generate_fast : Fast (fun j : PlanJob => R j.m) (fun _ => 0) smallPart
    (fun j => compact (geometry (chosen j) (exponent j))) := by
  obtain ⟨t,ht,h⟩ := generate_poly.on (q := smallPart) core_price
  have run : Fast (fun j : PlanJob => R j.m) (fun _ => 0) smallPart (fun j => generate (smallPart j)) :=
    Fast.task (Cost.small _ core_price) (Cost.small _ ht) h
  exact run.eq fun j => congrArg compact (dimensions_eq (adaptivePrimeForArity_spec j.m).2.2.pos _)

#print axioms core_price
#print axioms generate_fast
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
