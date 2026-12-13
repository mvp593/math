/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeListing
import AdaptiveNativeStrokeKeyCount
import AdaptiveNativeStrokeKeyPower
import AdaptiveNativeStrokeCosts
import AdaptiveNativeStrokeEK
import AdaptiveNativeStrokeLabels
import AdaptiveNativeStrokeLogDom
import AdaptiveNativeStrokeOpFlatten

namespace AdaptiveTape.NativeSite.AstraMint.StrokeOpCount
open OAI.Computability.NearSquareRoot Interchange
open OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open StrokeRank StrokeOpFlatten
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 512

local instance planPrime (m : ℕ) : Fact (adaptivePrimeForArity m).Prime :=
  ⟨(adaptivePrimeForArity_spec m).2.2⟩

abbrev program (j : PlanJob) := AstraPivot.plan (adaptivePrimeForArity j.m)
  (adaptiveLabelRadixExponent (adaptivePrimeForArity j.m) j.m) j.bias j.moves

theorem planJob_listing_dom : Dom (fun j : PlanJob => R j.m)
    (fun j => (listing (program j)).length) := by
  refine StrokeLogDom.planJob_two_pow_log_dom.mono ?_
  intro j
  let m := j.m
  let p := adaptivePrimeForArity m
  let k := adaptiveLabelRadixExponent p m
  let t := Nat.log 2 (2+m)
  have hp := (adaptivePrimeForArity_spec m).2.2
  obtain ⟨hpt,hL,hinc⟩ := StrokeLabels.selected_labels_bounds j.hm
  have hex := (StrokeLabels.selected_exponents j.hm).2.2
  have hkey := (card_key_le (k := k) hp.pos).trans
    (StrokeKeyPower.card_key_rhs_le_two_pow_keyExponentEK p k)
  have hB := hkey.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (NativeStrokeEK.ek_le_of_t hp.two_le hex hpt))
  have hm : m ≤ 2 ^ (t+1) := (Nat.le_add_left m 2).trans
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2+m)).le
  refine (plan_listing_length_le_template (p := p) (k := k) j.bias j.moves).trans ?_
  exact StrokeCosts.template_rhs_le_pow_two t _ _ m _ _ hm hL
    (adaptive_radix_rank_mass (p := p) j.hm) hB hinc

theorem plan_gt (j : PlanJob) : 2 < adaptivePrimeForArity j.m := by
  have := (adaptivePrimeForArity_spec j.m).1
  omega

/-- The schedule bound alone omits the local instructions. This clock counts
all of them, for the actual compiler, including the zero-call transitions. -/
theorem planJob_compiled_dom : Dom (fun j : PlanJob => R j.m)
    (fun j => (flattenBy (actualCode (plan_gt j) j.f) (program j)).length) := by
  exact (StrokePrefixDom.planJob_stroke_limit_dom.mul planJob_listing_dom).mono
    (fun j => actual_flatten_length_le (plan_gt j) j.f (program j))

#print axioms planJob_listing_dom
#print axioms planJob_compiled_dom
end
end AdaptiveTape.NativeSite.AstraMint.StrokeOpCount
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
