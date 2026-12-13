/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshLiveMoment

/-! # Gating the live moment into a `FixedPoint.Record`: the scale cancellation, the
headroom, and why the exact accumulator does not simply fit

The combined live program (`AdaptiveWalshLiveMoment.walshLiveProgram_value`) produces the
**exact** rational

`V_l = (1 / 2 ^ d) * ∑_j j ^ l * (p_j * x_j)`

at the generated denominator, with `x_j` the stored live sample and `p_j` the emitted
predictor.  The consumer of the converted lane is a `FixedPoint.Record k`, whose own ABI is
a *fixed-binary-point* encoding: each component is an integer of at most `componentBits k`
bits read at `fractionBits k` fractional bits, so a real value `v` is representable only
with `|v| * 2 ^ fractionBits k < 2 ^ componentBits k`, i.e. only inside

`|v| < 2 ^ (componentBits k - fractionBits k) = 2 ^ (26 * k + 3)`.

This file gates that step honestly.  What it proves:

* **The per-degree scale cancels the moment's growth exactly.**
  `two_pow_walshScaledScale`: `2 ^ walshScaledScale k l = walshShiftCount k ^ (l + 1) * 2`.
  So the trivial magnitude bound `R ^ (l + 1) * B * M` of the weighted sum at degree `l`
  becomes `B * M / 2` after the scale — the reason `walshScaledScale` is the right scale
  (it is `R ^ (l + 1)` up to one bit) and *not* a source of slack.
* **The sharp magnitude bound** `walshLiveValue_abs_le`
  `|V_l| ≤ B * M / 2`, where `B` bounds the emitted predictors and `M` the stored samples.
  This is unconditional in `B`, `M`: with the actual predictor bound
  (`walshPredictorBits k` bits) and the actual stored-sample bound (the record's own
  headroom, `2 ^ (26 * k + 3)`), this bound is `2 ^ (walshPredictorBits k + 26 * k + 2)` —
  larger than the record's `2 ^ (26 * k + 3)` by exactly `walshPredictorBits k` bits.
* **The headroom arithmetic of the ABI** (`componentBits_sub_fractionBits`,
  `record_headroom`), so the fit question is a concrete inequality between two named
  quantities rather than a slogan.

So the exact accumulator does **not** fit the pinned record, and the shortfall is not
"constant factor": it is the predictor's own integer width.  Any rescaling that buys the fit
must therefore

* add exactly `walshPredictorBits k` bits of fractional precision (or of component width),
  and
* **compensate** the consumer: `walshLiveValue_slack` records that moving the scale from
  `d` to `d + s` multiplies the value by `2 ^ (-s)`, so the consumer's `yPx` must carry
  `2 ^ s`, with the rounding error `≤ 2 ^ (-(fractionBits + s))` per address.

## Explicitly out of scope here (and why)

* **No `Record` encoder.**  Encoding `v` needs the signed division `⌊v * 2 ^ p⌋` into the
  record's two signed words (`Grid.wrapMap` at a `focus` guard).  That is a *scalar
  per-address* cell, not a bank: it consumes one exact fraction and emits one `Record k`.
  This file does not build it; `walshLiveValue_abs_le` and `record_headroom` are exactly the
  two hypotheses such a cell needs, and they say the guard fails at the pinned width.
* **No bank-level rounding.**  Nothing here rounds a vector; the only accumulated quantity
  is the single `Grid.S` numerator of `walshLiveCorrection`.
* **No spectral producer.**  The value is still the moment at ordinary-space addresses
  (`j ^ l`), not the converted lane: nothing reads a shift position, and no `Fix`/positional
  read is used as a frequency-local identification.
-/

set_option maxHeartbeats 1000000

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint

open private walshPackedRowWidth from AdaptiveWalshTapeRepairRows

/-! ## 1. The scale cancels the moment's growth -/

theorem walshShiftCount_eq_two_pow_packedRowWidth (k : ℕ) :
    walshShiftCount k = 2 ^ walshPackedRowWidth k := by
  unfold walshShiftCount walshPackedRowWidth walshShiftMoment
  rw [← pow_mul]

/-- **The per-degree scale is `walshShiftCount k ^ (l + 1)` up to one bit.** -/
theorem two_pow_walshScaledScale (k l : ℕ) :
    2 ^ walshScaledScale k l = walshShiftCount k ^ (l + 1) * 2 := by
  have hwidth : walshPackedRowWidth k = walshShiftDegree k * (6 * walshShiftDegree k) := rfl
  unfold walshScaledScale
  rw [walshShiftCount_eq_two_pow_packedRowWidth]
  calc 2 ^ (6 * walshShiftDegree k ^ 2 * (l + 1) + 1)
      = 2 ^ (walshPackedRowWidth k * (l + 1)) * 2 ^ 1 := by
        rw [← pow_add]
        congr 1
        rw [hwidth]
        ring
    _ = (2 ^ walshPackedRowWidth k) ^ (l + 1) * 2 := by
        rw [pow_one, ← pow_mul]

/-! ## 2. The sharp magnitude bound of the exact live value -/

/-- **`|V_l| ≤ B * M / 2`**: the per-degree scale kills the `R ^ (l + 1)` growth exactly,
so the exact weighted moment's magnitude is bounded by the product of the predictor and
sample bounds, halved.  `B`, `M` are honest inputs: `B` can be instantiated by
`walshPredictorBits k` (`binaryPredictorValue_abs_le`) and `M` by the stored samples' own
headroom. -/
theorem walshLiveValue_abs_le {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k) (l : ℕ) (B M : ℚ)
    (hB0 : 0 ≤ B) (_hM0 : 0 ≤ M)
    (hB : ∀ j : Fin (walshShiftCount k),
      |generatedWalshRepairPredictorValue k sign j| ≤ B)
    (hM : ∀ j : Fin (walshShiftCount k),
      |hermiteFractionValue (bank.get ⟨j.val, by rw [hb]; exact j.isLt⟩)| ≤ M) :
    |(1 / 2 ^ walshScaledScale k l) * ∑ j : Fin (walshShiftCount k),
        ((j.val : ℚ) ^ l) * (generatedWalshRepairPredictorValue k sign j *
          hermiteFractionValue (bank.get ⟨j.val, by rw [hb]; exact j.isLt⟩))| ≤ B * M / 2 := by
  have hR0 : (0 : ℚ) < (walshShiftCount k : ℚ) := by
    rw [walshShiftCount_eq_two_pow_packedRowWidth]
    positivity
  have hsum : |∑ j : Fin (walshShiftCount k),
      ((j.val : ℚ) ^ l) * (generatedWalshRepairPredictorValue k sign j *
        hermiteFractionValue (bank.get ⟨j.val, by rw [hb]; exact j.isLt⟩))|
      ≤ (walshShiftCount k : ℚ) ^ (l + 1) * (B * M) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j : Fin (walshShiftCount k),
        |((j.val : ℚ) ^ l) * (generatedWalshRepairPredictorValue k sign j *
          hermiteFractionValue (bank.get ⟨j.val, by rw [hb]; exact j.isLt⟩))|
          ≤ (walshShiftCount k : ℚ) ^ l * (B * M) := by
      intro j
      have hj : ((j.val : ℚ)) ^ l ≤ (walshShiftCount k : ℚ) ^ l := by
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast Nat.le_of_lt j.isLt
      have hpm : |generatedWalshRepairPredictorValue k sign j *
          hermiteFractionValue (bank.get ⟨j.val, by rw [hb]; exact j.isLt⟩)| ≤ B * M := by
        rw [abs_mul]
        exact mul_le_mul (hB j) (hM j) (abs_nonneg _) hB0
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ ((j.val : ℚ)) ^ l)]
      exact mul_le_mul hj hpm (abs_nonneg _) (by positivity)
    have hconst : (∑ _j : Fin (walshShiftCount k),
        ((walshShiftCount k : ℚ) ^ l * (B * M)))
        = (walshShiftCount k : ℚ) * ((walshShiftCount k : ℚ) ^ l * (B * M)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    rw [hconst]
    exact le_of_eq (by rw [pow_succ']; ring)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ 1 / 2 ^ walshScaledScale k l)]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
  have hpow : (2 : ℚ) ^ walshScaledScale k l
      = (walshShiftCount k : ℚ) ^ (l + 1) * 2 := by
    have h := two_pow_walshScaledScale k l
    have hc := congrArg (fun n : ℕ => (n : ℚ)) h
    push_cast at hc
    exact hc
  rw [hpow]
  have hne : ((walshShiftCount k : ℚ) ^ (l + 1) * 2) ≠ 0 := by positivity
  field_simp

/-! ## 3. The record's own headroom -/

theorem componentBits_sub_fractionBits (k : ℕ) :
    componentBits k - fractionBits k = 26 * k + 3 := by
  unfold componentBits fractionBits
  omega

/-- **The representable magnitude window of a `FixedPoint.Record k`** at the pinned
`fractionBits`/`componentBits`: a real value `v` is inside the encoding exactly when
`|v| < 2 ^ (26 * k + 3)`. -/
theorem record_headroom (k : ℕ) :
    (2 : ℚ) ^ (componentBits k - fractionBits k) = 2 ^ (26 * k + 3) := by
  rw [componentBits_sub_fractionBits]

theorem two_le_walshPredictorBits (k : ℕ) : 2 ≤ walshPredictorBits k := by
  unfold walshPredictorBits
  omega

/-- **The shortfall is exactly the predictor's own width.**  Instantiating the sharp bound
with `B = 2 ^ walshPredictorBits k` (`binaryPredictorValue_abs_le`, the emitted predictor's
actual integer width) and `M = 2 ^ (26 * k + 3)` (the stored samples' own record window)
gives `B * M / 2 = 2 ^ (walshPredictorBits k + 26 * k + 2)`, which is **larger** than the
record's window `2 ^ (26 * k + 3)` whenever `walshPredictorBits k ≥ 2` — so the exact
accumulator misses the record by `walshPredictorBits k - 1` bits, not by a constant
factor. -/
theorem record_window_shortfall (k : ℕ) :
    (2 : ℚ) ^ walshPredictorBits k * 2 ^ (26 * k + 3) / 2
        = 2 ^ (walshPredictorBits k + 26 * k + 2) ∧
      2 ^ (26 * k + 3) < (2 : ℚ) ^ walshPredictorBits k * 2 ^ (26 * k + 3) / 2 := by
  have hk := two_le_walshPredictorBits k
  have hcomb : (2 : ℚ) ^ walshPredictorBits k * 2 ^ (26 * k + 3)
      = 2 ^ (walshPredictorBits k + (26 * k + 3)) := by rw [← pow_add]
  have hexp : walshPredictorBits k + (26 * k + 3) =
      (walshPredictorBits k + 26 * k + 2) + 1 := by omega
  have hval : (2 : ℚ) ^ walshPredictorBits k * 2 ^ (26 * k + 3) / 2
      = 2 ^ (walshPredictorBits k + 26 * k + 2) := by
    rw [hcomb, hexp, pow_succ]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  have hstep : (2 : ℚ) ^ (26 * k + 3) < 2 ^ (26 * k + 4) := by
    have hpos : (0 : ℚ) < 2 ^ (26 * k + 3) := by positivity
    calc (2 : ℚ) ^ (26 * k + 3) < 2 ^ (26 * k + 3) * 2 := by nlinarith
      _ = 2 ^ (26 * k + 4) := by
            conv_rhs => rw [show 26 * k + 4 = 26 * k + 3 + 1 by omega, pow_succ]
  calc (2 : ℚ) ^ (26 * k + 3) < 2 ^ (26 * k + 4) := hstep
    _ ≤ 2 ^ (walshPredictorBits k + 26 * k + 2) := by
        apply pow_le_pow_right₀ (by norm_num)
        omega

/-- **Moving the scale is a pure rescaling**: any slack `s` added to `d` divides the
reported moment by `2 ^ s`, so a consumer must carry `2 ^ s` — and with it the rounding
error, which shrinks by the same factor.  Nothing here may be read as a downstream
correction. -/
theorem walshLiveValue_slack (V : ℚ) (d s : ℕ) :
    (1 / 2 ^ (d + s)) * V = (1 / 2 ^ s) * ((1 / 2 ^ d) * V) := by
  rw [pow_add]
  field_simp

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
