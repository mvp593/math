/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitCheckRun
import AdaptiveWalshBatchTally

/-! Polynomial producer for `VisitSplice.roleInput` from the canonical width
header `send (tally k)` alone.

No derived factors are supplied: the input tree is exactly `tally k`, and the
output tree is exactly `send (roleInput k) =
send (tally (labelWidth k), tally (walshShiftCount k),
tally (walshRepairChecks k))`.

The proof uses the width-free regime `scale = id`, `header k = send (tally k)`
of `AdaptiveWalshBatchTally` (re-declared here, since that regime is private
to its file), the explicit domination `walshBatchWidth_dom_id`, and the
geometry producers (`clog2_realizes`, `sqrt_realizes`, `max_realizes` from
`AdaptiveWalshEmittedSweep`, plus the `Realizes` arithmetic API).  The only
component beyond those needed for `walshBatchWidth` is
`walshRepairChecks k = walshShiftCount k / walshQueryCount k ^ 3`, obtained
by `Realizes.dividing`. -/

namespace AdaptiveTape.SharedExecution.VisitSplice

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space

open private clog2_realizes sqrt_realizes max_realizes from AdaptiveWalshEmittedSweep

/-- The width-free regime on the canonical width header: scale is the
identity on the address width `k`, header is `send (tally k)`.
(Identical to the private regime of `AdaptiveWalshBatchTally`.) -/
private def roleInputRegime : Regime ℕ where
  scale := id
  header k := send (tally k)
  gauge := by
    refine ⟨1, 4, fun k => ?_⟩
    show size (tally k) ≤ 4 * (k + 1) ^ 1
    simp only [size_tally, tally_length, pow_one]
    omega

/-- Compute `roleInput k = (tally (labelWidth k), tally (walshShiftCount k),
tally (walshRepairChecks k))` from the canonical width header bytes
`send (tally k)` alone, in time and space `C * (k + 1) ^ d` for fixed
`d, C`.  No derived factor (batch width, shift count, query count, label
width, ...) is supplied as input; everything is produced inside the
width-free regime from `tally k`. -/
theorem roleInput_tally_bounded :
    ∃ d C : ℕ,
      BoundedTask (fun k => C * (k + 1) ^ d) (fun k => C * (k + 1) ^ d)
        (fun k => send (tally k)) (fun k => send (roleInput k)) := by
  let r := roleInputRegime
  have hk : Realizes r id := Regime.self
  have hqDom : Dom r.scale walshQueryCount := by
    refine walshBatchWidth_dom_id.mono (fun k => ?_)
    have h1 : walshQueryCount k ≤ walshShiftCount k := by
      have hq : walshQueryCount k ≤ 2 ^ walshShiftDegree k :=
        Nat.le_pow_clog (by decide) _
      have hmom : 1 ≤ walshShiftMoment k := by
        have := walshShiftMoment_pos k
        omega
      calc walshQueryCount k ≤ (2 ^ walshShiftDegree k) ^ 1 := by
            simpa using hq
        _ ≤ (2 ^ walshShiftDegree k) ^ walshShiftMoment k :=
            Nat.pow_le_pow_right (Nat.two_pow_pos _) hmom
    unfold walshBatchWidth
    exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have he : Realizes r walshQueryExponent := by
    have c1 := clog2_realizes ((Realizes.fix 2).plus hk)
    have c2 := clog2_realizes c1
    have exp := ((Realizes.fix 2).times c2).dividing (Realizes.fix 5)
    have fig := (Figure.natural 2).repeated exp
    exact fig.pay (hqDom.mono (fun k => by
      change walshQueryExponent k ≤ walshQueryCount k
      unfold walshQueryCount
      exact (Nat.lt_two_pow_self (n := walshQueryExponent k)).le.trans
        (Nat.le_add_left ..)))
  have hq : Realizes r walshQueryCount := by
    have p2 := ((Figure.natural 2).repeated he).pay (hqDom.mono (fun k => by
      unfold walshQueryCount
      omega))
    exact (Realizes.fix 1).plus p2
  have hm : Realizes r walshHalfLabels := by
    have denom := clog2_realizes ((Realizes.fix 2).plus he)
    exact max_realizes (Realizes.fix 1) (sqrt_realizes (he.dividing denom))
  have hb : Realizes r walshAlphabetExponent := by
    have num := (clog2_realizes hq).plus (hm.minused (Realizes.fix 1))
    exact (Realizes.fix 2).plus (num.dividing hm)
  have hsd : Realizes r walshShiftDegree := clog2_realizes hq
  have hsm : Realizes r walshShiftMoment := (Realizes.fix 6).times hsd
  have hsc : Realizes r walshShiftCount := by
    have base := ((Figure.natural 2).repeated hsd).pay
      (walshBatchWidth_dom_id.mono (fun k => by
        have hmom : 1 ≤ walshShiftMoment k := by
          have := walshShiftMoment_pos k
          omega
        have h1 : 2 ^ walshShiftDegree k ≤ walshShiftCount k := by
          unfold walshShiftCount
          calc 2 ^ walshShiftDegree k = (2 ^ walshShiftDegree k) ^ 1 :=
                (pow_one _).symm
            _ ≤ (2 ^ walshShiftDegree k) ^ walshShiftMoment k :=
                Nat.pow_le_pow_right (Nat.two_pow_pos _) hmom
        unfold walshBatchWidth
        exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))))
    exact ((Figure.of_spoken base).repeated hsm).pay
      (walshBatchWidth_dom_id.mono (fun k => by
        unfold walshBatchWidth
        exact Nat.le_mul_of_pos_right _ (by positivity)))
  have h2b : Realizes r (fun k => 2 ^ walshAlphabetExponent k) := by
    refine ((Figure.natural 2).repeated hb).pay
      (walshBatchWidth_dom_id.mono (fun k => ?_))
    have hm1 : 1 ≤ walshHalfLabels k := le_max_left ..
    have hpow : 2 ^ walshAlphabetExponent k ≤
        (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) := by
      calc 2 ^ walshAlphabetExponent k = (2 ^ walshAlphabetExponent k) ^ 1 :=
            (pow_one _).symm
        _ ≤ (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) :=
            Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)
    unfold walshBatchWidth
    have hpos : 0 < walshShiftCount k := by
      unfold walshShiftCount
      positivity
    exact hpow.trans (Nat.le_mul_of_pos_left _ hpos)
  have hlabelPow : Realizes r
      (fun k => (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k)) := by
    refine ((Figure.of_spoken h2b).repeated ((Realizes.fix 2).times hm)).pay
      (walshBatchWidth_dom_id.mono (fun k => by
        unfold walshBatchWidth
        have hpos : 0 < walshShiftCount k := by
          unfold walshShiftCount
          positivity
        exact Nat.le_mul_of_pos_left _ hpos))
  -- `walshRepairChecks k = walshShiftCount k / walshQueryCount k ^ 3`,
  -- by unary division inside the same regime (no supplied factor).
  have hrep : Realizes r walshRepairChecks := by
    change Realizes r (fun k => walshShiftCount k / walshQueryCount k ^ 3)
    simp only [pow_succ, pow_zero, one_mul]
    exact hsc.dividing ((hq.times hq).times hq)
  have out : r.Has (fun k => (tally (labelWidth k),
        tally (walshShiftCount k), tally (walshRepairChecks k))) :=
    hlabelPow.pair (hsc.pair hrep)
  have out' : r.Has roleInput := out
  obtain ⟨b', hb', task⟩ := out'
  obtain ⟨d, C, bound⟩ := r.gauge.add hb'
  refine ⟨d, C, (BoundedTask.of_time task).mono (fun k => ?_) (fun k => bound k)⟩
  exact (Nat.le_add_left (b' k) (r.header k).count).trans (bound k)

end AdaptiveTape.SharedExecution.VisitSplice

#print axioms AdaptiveTape.SharedExecution.VisitSplice.roleInput_tally_bounded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
