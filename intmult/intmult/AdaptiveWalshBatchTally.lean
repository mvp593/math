/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshEmittedSweep

/-! # Width-free tally producer for the Walsh batch width

The checked geometry producer `walshGeometrySetup_bounded`
(`AdaptiveWalshEmittedSweep.lean`) computes `tally (walshBatchWidth k)` in a
regime whose scale already contains `walshBatchWidth k` itself
(`scale p := p.1 + p.2 + walshBatchWidth p.1`), i.e. it assumes the width in
its own allowance. This file removes that free width:

* `walshBatchWidth_dom_id`: an explicit all-`k` polynomial domination
  `walshBatchWidth k ≤ 4^112 * (k + 1)^112` (`Dom id walshBatchWidth`),
  derived from `walshBatchWidth_dyadic` and `walshQueryExponent_fifthPower`.
  No eventual/asymptotic hypothesis is used (the `∀ᶠ` facts
  `walshBatchWidth_pow_fits`/`_pow_subpower` are false at small `k` and are
  not usable here).

* `walshBatchWidth_tally_bounded`: the canonical width header bytes
  `send (tally k)` are mapped to `send (tally (walshBatchWidth k))` — equality
  at the actual wire, no free width parameter — in time and space
  `C * (k + 1)^d` for fixed `d, C`.

* `walshBatchGeometry_tally_bounded`: the pair-wire analogue of
  `walshGeometrySetup_bounded` with width-free budget
  `C * (p.1 + p.2 + 1)^d`: from `send (tally p.1, tally p.2)` to
  `send ((tally (walshArity p.1), tally (walshBatchWidth p.1)),
  (tally p.1, tally p.2))`.

The construction inside both producers is the `hW` construction of
`walshGeometrySetup_bounded` transplanted from the `k + s + W` regime to
width-free regimes (`scale := id`, resp. `scale p := p.1 + p.2`), legitimized
by `walshBatchWidth_dom_id`. `clog2_realizes`, `sqrt_realizes`, `max_realizes`
are the private theorems of `AdaptiveWalshEmittedSweep`, opened here exactly
as in `AdaptiveWalshWireProducersCoeffs`.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space

open private clog2_realizes sqrt_realizes max_realizes from AdaptiveWalshEmittedSweep

/-- Copy of the (private) dyadic bound of `AdaptiveWalshParameters`:
`2 ^ Nat.clog 2 x ≤ 2 * x` for `0 < x`. -/
private theorem walshPowClog_two_le {x : ℕ} (hx : 0 < x) :
    2 ^ Nat.clog 2 x ≤ 2 * x := by
  by_cases one : x = 1
  · subst x
    decide
  · have more : 1 < x := by omega
    have pos := Nat.clog_pos (by decide : 1 < 2) more
    have lower := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) more
    calc
      2 ^ Nat.clog 2 x = 2 ^ (Nat.clog 2 x - 1 + 1) := by congr 1; omega
      _ ≤ 2 * x := by
        rw [pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left _ lower.le

/-- Explicit all-`k` polynomial domination of the batch width by the address
width: `walshBatchWidth k ≤ 4^112 * (k + 1)^112`.

From `walshBatchWidth_dyadic` (`W = 2^b`, `b ≤ 14 * walshShiftDegree k ^ 2`)
and `e^2 ≤ 2 * clog 2 (2 + k)` for `e = walshQueryExponent k` (from
`e^5 ≤ 4x^2` in `walshQueryExponent_fifthPower`, since otherwise
`(2x + 1)^2 ≤ e^4 ≤ e^5 ≤ 4x^2 < (2x + 1)^2`), with
`2^(clog 2 (2+k)) ≤ 2 * (2 + k) ≤ 4 * (k + 1)`. Hence `b ≤ 112 * x` and
`W ≤ (2^x)^112 ≤ 4^112 * (k + 1)^112`. -/
theorem walshBatchWidth_le (k : ℕ) :
    walshBatchWidth k ≤ 4 ^ 112 * (k + 1) ^ 112 := by
  obtain ⟨b, hbW, hb⟩ := walshBatchWidth_dyadic k
  have he1 : 1 ≤ walshQueryExponent k := Nat.two_pow_pos _
  have hf5 : walshQueryExponent k ^ 5 ≤ 4 * (Nat.clog 2 (2 + k)) ^ 2 :=
    (walshQueryExponent_fifthPower k).2
  have ht : walshShiftDegree k = walshQueryExponent k + 1 :=
    walshQueryCount_clog k
  have h45 : walshQueryExponent k ^ 4 ≤ walshQueryExponent k ^ 5 :=
    Nat.pow_le_pow_right he1 (by decide)
  have he2 : walshQueryExponent k ^ 2 ≤ 2 * Nat.clog 2 (2 + k) := by
    by_contra hlt
    push Not at hlt
    have h1 : (2 * Nat.clog 2 (2 + k) + 1) * (2 * Nat.clog 2 (2 + k) + 1)
        ≤ (walshQueryExponent k ^ 2) * (walshQueryExponent k ^ 2) :=
      Nat.mul_le_mul hlt hlt
    nlinarith [h1, h45, hf5]
  have hsq : (walshQueryExponent k + 1) ^ 2 ≤ 4 * walshQueryExponent k ^ 2 := by
    calc (walshQueryExponent k + 1) ^ 2 ≤ (2 * walshQueryExponent k) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
      _ = 4 * walshQueryExponent k ^ 2 := by ring
  have hb112 : b ≤ 112 * Nat.clog 2 (2 + k) := by
    rw [ht] at hb
    nlinarith [hb, hsq, he2]
  have hpow : 2 ^ Nat.clog 2 (2 + k) ≤ 4 * (k + 1) := by
    have h := walshPowClog_two_le (show 0 < 2 + k by omega)
    omega
  calc walshBatchWidth k = 2 ^ b := hbW
    _ ≤ 2 ^ (112 * Nat.clog 2 (2 + k)) :=
        Nat.pow_le_pow_right (by decide) hb112
    _ = (2 ^ Nat.clog 2 (2 + k)) ^ 112 := by rw [Nat.mul_comm 112 _, pow_mul]
    _ ≤ (4 * (k + 1)) ^ 112 := Nat.pow_le_pow_left hpow 112
    _ = 4 ^ 112 * (k + 1) ^ 112 := by rw [mul_pow]

/-- `Dom id walshBatchWidth` with the explicit witnesses of
`walshBatchWidth_le`: `⟨112, 4^112, _⟩`. -/
theorem walshBatchWidth_dom_id : Dom id walshBatchWidth :=
  ⟨112, 4 ^ 112, fun k => walshBatchWidth_le k⟩

/-- The width-free regime on the canonical width header: scale is the
identity on the address width `k`, header is `send (tally k)`. -/
private def walshBatchWidthRegime : Regime ℕ where
  scale := id
  header k := send (tally k)
  gauge := by
    refine ⟨1, 4, fun k => ?_⟩
    show size (tally k) ≤ 4 * (k + 1) ^ 1
    simp only [size_tally, tally_length, pow_one]
    omega

/-- Compute `tally (walshBatchWidth k)` from the canonical width header bytes
`send (tally k)` alone, in time and space `C * (k + 1)^d` for fixed `d, C`
(width-free polynomial clock). The output at the wire is exactly
`send (tally (walshBatchWidth k))`; there is no free width parameter. -/
theorem walshBatchWidth_tally_bounded :
    ∃ d C : ℕ,
      BoundedTask (fun k => C * (k + 1) ^ d) (fun k => C * (k + 1) ^ d)
        (fun k => send (tally k)) (fun k => send (tally (walshBatchWidth k))) := by
  let r := walshBatchWidthRegime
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
  have hW : Realizes r walshBatchWidth := hsc.times hlabelPow
  obtain ⟨b', hb', task⟩ := hW
  obtain ⟨d, C, bound⟩ := r.gauge.add hb'
  refine ⟨d, C, (BoundedTask.of_time task).mono (fun k => ?_) (fun k => bound k)⟩
  exact (Nat.le_add_left (b' k) (r.header k).count).trans (bound k)

/-- The width-free pair regime: scale is `p.1 + p.2` (no `walshBatchWidth`
term), header is `send (tally p.1, tally p.2)`. -/
private def walshBatchPairRegime : Regime (ℕ × ℕ) where
  scale p := p.1 + p.2
  header p := send (tally p.1, tally p.2)
  gauge := by
    refine ⟨1, 4, fun p => ?_⟩
    show size (tally p.1, tally p.2) ≤ 4 * (p.1 + p.2 + 1) ^ 1
    simp only [size_prod, size_tally, tally_length, pow_one]
    omega

/-- Width-free pair-wire analogue of `walshGeometrySetup_bounded`: compute
the geometry `(walshArity k, walshBatchWidth k)` from
`send (tally k, tally s)` in time and space `C * (k + s + 1)^d` for fixed
`d, C`. Unlike `walshGeometrySetup_bounded`, the budget contains no
`walshBatchWidth k` term; the output at the wire is exactly
`send ((tally (walshArity p.1), tally (walshBatchWidth p.1)),
(tally p.1, tally p.2))`. -/
theorem walshBatchGeometry_tally_bounded :
    ∃ d C : ℕ,
      BoundedTask (fun p : ℕ × ℕ => C * (p.1 + p.2 + 1) ^ d)
        (fun p : ℕ × ℕ => C * (p.1 + p.2 + 1) ^ d)
        (fun p : ℕ × ℕ => send (tally p.1, tally p.2))
        (fun p => send ((tally (walshArity p.1), tally (walshBatchWidth p.1)),
          (tally p.1, tally p.2))) := by
  let r := walshBatchPairRegime
  have given : r.Has (fun p : ℕ × ℕ => (tally p.1, tally p.2)) := Regime.self
  have hk : Realizes r (fun p => p.1) := given.ez Easy.fst
  have hs : Realizes r (fun p => p.2) := given.ez Easy.snd
  have hbatchDom : Dom r.scale (fun p => walshBatchWidth p.1) := by
    obtain ⟨d0, C0, h0⟩ := walshBatchWidth_dom_id
    refine ⟨d0, C0, fun p => (h0 p.1).trans ?_⟩
    dsimp [r, walshBatchPairRegime]
    exact Nat.mul_le_mul_left C0 (Nat.pow_le_pow_left (by omega) d0)
  have hqDom : Dom r.scale (fun p => walshQueryCount p.1) := by
    refine hbatchDom.mono (fun p => ?_)
    have h1 : walshQueryCount p.1 ≤ walshShiftCount p.1 := by
      have hq : walshQueryCount p.1 ≤ 2 ^ walshShiftDegree p.1 :=
        Nat.le_pow_clog (by decide) _
      have hmom : 1 ≤ walshShiftMoment p.1 := by
        have := walshShiftMoment_pos p.1
        omega
      calc walshQueryCount p.1 ≤ (2 ^ walshShiftDegree p.1) ^ 1 := by
            simpa using hq
        _ ≤ (2 ^ walshShiftDegree p.1) ^ walshShiftMoment p.1 :=
            Nat.pow_le_pow_right (Nat.two_pow_pos _) hmom
    unfold walshBatchWidth
    exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have he : Realizes r (fun p => walshQueryExponent p.1) := by
    have c1 := clog2_realizes ((Realizes.fix 2).plus hk)
    have c2 := clog2_realizes c1
    have exp := ((Realizes.fix 2).times c2).dividing (Realizes.fix 5)
    have fig := (Figure.natural 2).repeated exp
    exact fig.pay (hqDom.mono (fun p => by
      change walshQueryExponent p.1 ≤ walshQueryCount p.1
      unfold walshQueryCount
      exact (Nat.lt_two_pow_self (n := walshQueryExponent p.1)).le.trans
        (Nat.le_add_left ..)))
  have hq : Realizes r (fun p => walshQueryCount p.1) := by
    have p2 := ((Figure.natural 2).repeated he).pay (hqDom.mono (fun p => by
      unfold walshQueryCount
      omega))
    exact (Realizes.fix 1).plus p2
  have hm : Realizes r (fun p => walshHalfLabels p.1) := by
    have denom := clog2_realizes ((Realizes.fix 2).plus he)
    exact max_realizes (Realizes.fix 1) (sqrt_realizes (he.dividing denom))
  have hb : Realizes r (fun p => walshAlphabetExponent p.1) := by
    have num := (clog2_realizes hq).plus (hm.minused (Realizes.fix 1))
    exact (Realizes.fix 2).plus (num.dividing hm)
  have hsd : Realizes r (fun p => walshShiftDegree p.1) := clog2_realizes hq
  have hsm : Realizes r (fun p => walshShiftMoment p.1) :=
    (Realizes.fix 6).times hsd
  have hsc : Realizes r (fun p => walshShiftCount p.1) := by
    have base := ((Figure.natural 2).repeated hsd).pay (hbatchDom.mono (fun p => by
      have hmom : 1 ≤ walshShiftMoment p.1 := by
        have := walshShiftMoment_pos p.1
        omega
      have h1 : 2 ^ walshShiftDegree p.1 ≤ walshShiftCount p.1 := by
        unfold walshShiftCount
        calc 2 ^ walshShiftDegree p.1 = (2 ^ walshShiftDegree p.1) ^ 1 :=
              (pow_one _).symm
          _ ≤ (2 ^ walshShiftDegree p.1) ^ walshShiftMoment p.1 :=
              Nat.pow_le_pow_right (Nat.two_pow_pos _) hmom
      unfold walshBatchWidth
      exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))))
    exact ((Figure.of_spoken base).repeated hsm).pay (hbatchDom.mono (fun p => by
      unfold walshBatchWidth
      exact Nat.le_mul_of_pos_right _ (by positivity)))
  have h2b : Realizes r (fun p => 2 ^ walshAlphabetExponent p.1) := by
    refine ((Figure.natural 2).repeated hb).pay (hbatchDom.mono (fun p => ?_))
    have hm1 : 1 ≤ walshHalfLabels p.1 := le_max_left ..
    have hpow : 2 ^ walshAlphabetExponent p.1 ≤
        (2 ^ walshAlphabetExponent p.1) ^ (2 * walshHalfLabels p.1) := by
      calc 2 ^ walshAlphabetExponent p.1 =
            (2 ^ walshAlphabetExponent p.1) ^ 1 := (pow_one _).symm
        _ ≤ (2 ^ walshAlphabetExponent p.1) ^ (2 * walshHalfLabels p.1) :=
            Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)
    unfold walshBatchWidth
    have hpos : 0 < walshShiftCount p.1 := by
      unfold walshShiftCount
      positivity
    exact hpow.trans (Nat.le_mul_of_pos_left _ hpos)
  have hlabelPow : Realizes r
      (fun p => (2 ^ walshAlphabetExponent p.1) ^ (2 * walshHalfLabels p.1)) := by
    refine ((Figure.of_spoken h2b).repeated ((Realizes.fix 2).times hm)).pay
      (hbatchDom.mono (fun p => ?_))
    unfold walshBatchWidth
    have hpos : 0 < walshShiftCount p.1 := by
      unfold walshShiftCount
      positivity
    exact Nat.le_mul_of_pos_left _ hpos
  have hW : Realizes r (fun p => walshBatchWidth p.1) := hsc.times hlabelPow
  have hA : Realizes r (fun p => walshArity p.1) :=
    (Realizes.fix 2).times (hq.plus (((Realizes.fix 2).times hm).times h2b))
  have out : r.Has (fun p => ((tally (walshArity p.1),
        tally (walshBatchWidth p.1)), (tally p.1, tally p.2))) :=
    (hA.pair hW).pair given
  obtain ⟨b', hb', task⟩ := out
  obtain ⟨d, C, bound⟩ := r.gauge.add hb'
  refine ⟨d, C, (BoundedTask.of_time task).mono (fun p => ?_) (fun p => bound p)⟩
  exact (Nat.le_add_left (b' p) (r.header p).count).trans (bound p)


end AdaptiveTape

#print axioms AdaptiveTape.walshBatchWidth_dom_id
#print axioms AdaptiveTape.walshBatchWidth_tally_bounded
#print axioms AdaptiveTape.walshBatchGeometry_tally_bounded
#print axioms AdaptiveTape.walshBatchWidth_le
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
