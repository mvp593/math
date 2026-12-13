/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMicro
import AdaptiveNativeStrokePrefixDom
import AdaptiveNativeStrokeRank

/-! # Uniform `Dom R` bound for micro-scan lengths over arbitrary gates

For every varying `StrokeRank.PlanJob` (its own arity `m ≥ 2`, selected
prime `p = adaptivePrimeForArity m`, radix exponent `k`, slot width `f`,
bias and moves all varying; nothing is hardcoded) and for *every*
`AstraPivot.Gate p k (2^f) m`, the micro-scan list produced by
`StrokeMicro.scans` has length at most the preferred bound
`2 * StrokeScript.width p k + 1` itself (`StrokeMicro.length`).
Since `StrokeScript.width p k = card (Axis p k)` is `Dom` in
`R = rows m` over `PlanJob`s (`StrokePrefixDom.planJob_card_dom`),
the scan length is `Dom` in `R` uniformly over the bundled
`GateJob`s below (a `PlanJob` together with an arbitrary gate at its
own selected parameters).  This follows chapters 03–04 trait by
construction: the trace/list is defined from the actual gate, and the
bound is the actual `2 * width + 1`, with no tariff or listing hypothesis.

No downstream imports are used. -/

namespace AdaptiveTape.NativeSite.AstraMint.StrokeShort
open NativeSite.AstraMint
open OAI.Computability.NearSquareRoot Interchange
  OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.IntegerMultiplication.Code
open AstraPivot
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

/-- A physical plan job together with an arbitrary gate at that job's
own selected prime, radix exponent, slot width and arity.  All of
`m, f` (hence `p, k`) and the gate itself vary. -/
structure GateJob where
  job : StrokeRank.PlanJob
  gate : Gate (adaptivePrimeForArity job.m)
    (adaptiveLabelRadixExponent (adaptivePrimeForArity job.m) job.m)
    (2 ^ job.f) job.m

/-- The preferred bound itself, for an arbitrary gate at arbitrary
parameters: `(StrokeMicro.scans g).length ≤ 2 * width p k + 1`. -/
theorem scans_length_le_two_width_add_one {p k f m : ℕ}
    (g : Gate p k (2 ^ f) m) :
    (StrokeMicro.scans g).length ≤ 2 * StrokeScript.width p k + 1 :=
  StrokeMicro.length g

/-- Pointwise form over a bundled `GateJob`: the scan length is at most
`2 * StrokeScript.width p k + 1` at the job's own `p, k`. -/
theorem gateJob_scans_length_le (g : GateJob) :
    (StrokeMicro.scans g.gate).length ≤
      2 * StrokeScript.width (adaptivePrimeForArity g.job.m)
        (adaptiveLabelRadixExponent (adaptivePrimeForArity g.job.m) g.job.m) + 1 :=
  StrokeMicro.length g.gate

/-- `StrokeScript.width` at the selected parameters is `Dom` in
`R = rows m` over varying `PlanJob`s, from
`StrokePrefixDom.planJob_card_dom` (width is definitionally the axis
cardinality). -/
theorem planJob_width_dom :
    Dom (fun j : StrokeRank.PlanJob => StrokeRank.R j.m)
      (fun j : StrokeRank.PlanJob =>
        StrokeScript.width (adaptivePrimeForArity j.m)
          (adaptiveLabelRadixExponent (adaptivePrimeForArity j.m) j.m)) :=
  StrokePrefixDom.planJob_card_dom.mono (fun j => le_rfl)

/-- **Uniform `Dom R` bound for scan lengths of arbitrary gates over
each `PlanJob`.**  The scan-length function on `GateJob`s (a `PlanJob`
plus an arbitrary gate at its selected parameters) is `Dom` in
`R = rows m`: it is bounded pointwise by `2 * width + 1`, itself a
`Dom` function, via `StrokeMicro.length`. -/
theorem gateJob_scans_length_dom :
    Dom (fun g : GateJob => StrokeRank.R g.job.m)
      (fun g : GateJob => (StrokeMicro.scans g.gate).length) := by
  obtain ⟨k, C, hC⟩ := planJob_width_dom.map (fun g : GateJob => g.job)
  refine ⟨k, 2 * C + 1, fun g => ?_⟩
  have hle := gateJob_scans_length_le g
  have hwidth : StrokeScript.width (adaptivePrimeForArity g.job.m)
        (adaptiveLabelRadixExponent (adaptivePrimeForArity g.job.m) g.job.m)
      ≤ C * (StrokeRank.R g.job.m + 1) ^ k := hC g
  have hpos : (1 : ℕ) ≤ (StrokeRank.R g.job.m + 1) ^ k :=
    Nat.one_le_pow k _ (Nat.succ_pos _)
  calc (StrokeMicro.scans g.gate).length
      ≤ 2 * StrokeScript.width (adaptivePrimeForArity g.job.m)
          (adaptiveLabelRadixExponent (adaptivePrimeForArity g.job.m) g.job.m) + 1 := hle
    _ ≤ 2 * (C * (StrokeRank.R g.job.m + 1) ^ k) + 1 := by omega
    _ ≤ (2 * C + 1) * (StrokeRank.R g.job.m + 1) ^ k := by
        have : (2 * C + 1) * (StrokeRank.R g.job.m + 1) ^ k
            = 2 * (C * (StrokeRank.R g.job.m + 1) ^ k)
              + (StrokeRank.R g.job.m + 1) ^ k := by ring
        omega

#print axioms scans_length_le_two_width_add_one
#print axioms gateJob_scans_length_le
#print axioms planJob_width_dom
#print axioms gateJob_scans_length_dom

end
end AdaptiveTape.NativeSite.AstraMint.StrokeShort
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
