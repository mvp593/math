/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import InterpolationSamples
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Integer parameters for the linear-space interpolation wrapper. Using a
power of two for the chunk count makes rounding and padding computable by
bit lengths and shifts while retaining the intended fifth-root arity. -/

namespace AdaptiveTape

/-- Bit length scale, with an offset to cover small inputs uniformly. -/
def sampleLogWidth (n : ℕ) : ℕ := Nat.log 2 (2 + n)

/-- Power-of-two approximation to the fifth root of the bit length scale. -/
def sampleSplitCount (n : ℕ) : ℕ := 2 ^ (Nat.log 2 (sampleLogWidth n) / 5)

/-- Bits per digit, rounding up so all input bits are retained. -/
def sampleLimbWidth (n : ℕ) : ℕ :=
  (n + sampleSplitCount n - 1) / sampleSplitCount n

theorem sampleSplitCount_pos (n : ℕ) : 0 < sampleSplitCount n := by
  unfold sampleSplitCount
  positivity

theorem sampleSplitCount_fifthRoot (n : ℕ) :
    (sampleSplitCount n) ^ 5 ≤ sampleLogWidth n ∧
      sampleLogWidth n < 32 * (sampleSplitCount n) ^ 5 := by
  let k := sampleLogWidth n
  let l := Nat.log 2 k
  have hk : 0 < k :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (by simp [pow_one])
  have hlow : 2 ^ ((l / 5) * 5) ≤ k :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.div_mul_le_self l 5)).trans
      (Nat.pow_log_le_self 2 hk.ne')
  have hhigh : k < 2 ^ ((l / 5) * 5 + 5) :=
    Nat.lt_pow_of_log_lt (by decide : 1 < 2) (by change l < _; omega)
  constructor
  · simpa [sampleSplitCount, k, l, pow_mul] using hlow
  · change k < 32 * (2 ^ (l / 5)) ^ 5
    calc
      k < 2 ^ ((l / 5) * 5 + 5) := hhigh
      _ = 32 * (2 ^ (l / 5)) ^ 5 := by rw [pow_add, pow_mul, Nat.mul_comm]; norm_num

theorem sampleLimbWidth_padding (n : ℕ) :
    n ≤ sampleSplitCount n * sampleLimbWidth n ∧
      sampleSplitCount n * sampleLimbWidth n < n + sampleSplitCount n := by
  let r := sampleSplitCount n
  let u := sampleLimbWidth n
  have hr : 0 < r := sampleSplitCount_pos n
  have hus : u = (n + r - 1) / r := rfl
  have lo : n + r - 1 < (u + 1) * r :=
    (Nat.div_lt_iff_lt_mul hr).mp (by rw [← hus]; exact Nat.lt_succ_self _)
  have hi : u * r ≤ n + r - 1 := by
    rw [hus]
    exact Nat.div_mul_le_self _ _
  rw [Nat.add_mul, Nat.one_mul] at lo
  change n ≤ r * u ∧ r * u < n + r
  rw [Nat.mul_comm r u]
  omega

private theorem exponent_succ_le_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [pow_succ]
      have : 1 ≤ (2 : ℕ) ^ e := Nat.two_pow_pos e
      omega

/-- The total extra padding for a bank of raw sample operands is linear.
This includes every zero evaluation at the common padded width. -/
theorem sampleSplitCount_padding_le (n : ℕ) :
    (sampleSplitCount n) ^ 2 * Nat.clog 2 (2 * sampleSplitCount n) ≤ 2 + n := by
  let k := sampleLogWidth n
  let e := Nat.log 2 k / 5
  let r := sampleSplitCount n
  have hr : r = 2 ^ e := rfl
  have hce : Nat.clog 2 (2 * r) ≤ e + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [hr, pow_succ]
    exact Nat.mul_comm _ _ ▸ le_rfl
  have hthree : e * 3 ≤ k := by
    have h := Nat.log_le_self 2 k
    change Nat.log 2 k / 5 * 3 ≤ k
    omega
  change r ^ 2 * Nat.clog 2 (2 * r) ≤ 2 + n
  calc
    _ ≤ r ^ 2 * r := Nat.mul_le_mul_left _
      (hce.trans (hr ▸ exponent_succ_le_pow e))
    _ = 2 ^ (e * 3) := by rw [hr, pow_mul, show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hthree
    _ ≤ 2 + n := Nat.pow_log_le_self 2 (by omega)

/-- One common operand width, amortized over the split count. -/
theorem sampleOperandWidth_mul_split_le (n : ℕ) :
    sampleSplitCount n * interpolationOperandWidth (sampleLimbWidth n) (sampleSplitCount n) ≤
      3 * n + 4 := by
  let r := sampleSplitCount n
  let u := sampleLimbWidth n
  let W := interpolationOperandWidth u r
  have hr : r ≤ n + 2 := by
    have hle : r ≤ r ^ 5 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (sampleSplitCount_pos n)
        (show (1 : ℕ) ≤ 5 by decide)
    exact hle.trans ((sampleSplitCount_fifthRoot n).1.trans
      (by simpa [sampleLogWidth, Nat.add_comm] using Nat.log_le_self 2 (2 + n)))
  have hlimbs : r * u < n + r := (sampleLimbWidth_padding n).2
  have hpadding : r ^ 2 * Nat.clog 2 (2 * r) ≤ 2 + n := sampleSplitCount_padding_le n
  change r * (u + r * Nat.clog 2 (2 * r)) ≤ _
  rw [Nat.mul_add, ← Nat.mul_assoc, ← pow_two]
  omega

/-- Across all interpolation nodes, the sum of the padded widths passed to
one operand of the raw multiplier is linear in the original input length. -/
theorem sampleOperandWidths_total_le (n : ℕ) :
    (2 * sampleSplitCount n - 1) *
        interpolationOperandWidth (sampleLimbWidth n) (sampleSplitCount n) ≤ 6 * n + 8 := by
  let r := sampleSplitCount n
  let W := interpolationOperandWidth (sampleLimbWidth n) r
  change (2 * r - 1) * W ≤ _
  have hwidth := sampleOperandWidth_mul_split_le n
  change r * W ≤ _ at hwidth
  calc
    _ ≤ (2 * r) * W := Nat.mul_le_mul_right W (Nat.sub_le _ _)
    _ = 2 * (r * W) := Nat.mul_assoc _ _ _
    _ ≤ 6 * n + 8 := by omega

private theorem square_succ_le_four_pow (e : ℕ) : (e + 1) ^ 2 ≤ 4 * 2 ^ e := by
  induction e with
  | zero => decide
  | succ e ih =>
      by_cases h : e < 2
      · have he : e = 0 ∨ e = 1 := by omega
        rcases he with rfl | rfl <;> decide
      have hs : (e + 1 + 1) ^ 2 ≤ 2 * (e + 1) ^ 2 := by
        nlinarith [Nat.mul_self_le_mul_self (show 2 ≤ e by omega)]
      calc
        _ ≤ 2 * (e + 1) ^ 2 := hs
        _ ≤ 2 * (4 * 2 ^ e) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (e + 1) := by rw [pow_succ]; ring

/-- The interpolation wrapper's per-bit work factor is at most twice the
square root of the original width's logarithmic scale. -/
theorem sampleLinearScanFactor_squared_le (n : ℕ) :
    ((sampleSplitCount n) ^ 2 * Nat.clog 2 (2 * sampleSplitCount n)) ^ 2 ≤
      4 * sampleLogWidth n := by
  let e := Nat.log 2 (sampleLogWidth n) / 5
  let r := sampleSplitCount n
  have hr : r = 2 ^ e := rfl
  have hce : Nat.clog 2 (2 * r) ≤ e + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [hr, pow_succ, Nat.mul_comm]
  change (r ^ 2 * Nat.clog 2 (2 * r)) ^ 2 ≤ _
  have hlog : (Nat.clog 2 (2 * r)) ^ 2 ≤ 4 * r := by
    rw [hr]
    exact (Nat.pow_le_pow_left hce 2).trans (square_succ_le_four_pow e)
  calc
    _ = r ^ 4 * (Nat.clog 2 (2 * r)) ^ 2 := by rw [mul_pow, ← pow_mul]
    _ ≤ r ^ 4 * (4 * r) := Nat.mul_le_mul_left _ hlog
    _ = 4 * r ^ 5 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (sampleSplitCount_fifthRoot n).1

/-- If the raw multiplier needs space proportional to its operand width
times the logarithmic width to the power one sixth, one padded sample
fits in the wrapper's reusable linear-space allowance. The bound retains
the saving of one thirtieth in the logarithmic factor. -/
theorem sampleOperandWorkspace_le (n : ℕ) :
    (interpolationOperandWidth (sampleLimbWidth n) (sampleSplitCount n) : ℝ) *
        (sampleLogWidth n : ℝ) ^ (1 / 6 : ℝ) ≤
      (6 * (n : ℝ) + 8) * (sampleLogWidth n : ℝ) ^ (-1 / 30 : ℝ) := by
  let k := sampleLogWidth n
  let r := sampleSplitCount n
  let w := interpolationOperandWidth (sampleLimbWidth n) r
  have hk' : 0 < k :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (by simp [pow_one])
  have hk : (0 : ℝ) < k := by exact_mod_cast hk'
  have hrw : (r : ℝ) * w ≤ 3 * (n : ℝ) + 4 := by
    exact_mod_cast sampleOperandWidth_mul_split_le n
  have hkbound : (k : ℝ) ≤ (2 * (r : ℝ)) ^ (5 : ℕ) := by
    have hh : k ≤ 32 * r ^ 5 := (sampleSplitCount_fifthRoot n).2.le
    have hh' : k ≤ (2 * r) ^ 5 := by
      rw [mul_pow]
      exact hh
    exact_mod_cast hh'
  have hroot : (k : ℝ) ^ (1 / 5 : ℝ) ≤ 2 * r := by
    have hh := Real.rpow_le_rpow hk.le hkbound (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast_mul (by positivity) 5, show
      ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at hh
    exact hh
  have hwork : (w : ℝ) * (k : ℝ) ^ (1 / 5 : ℝ) ≤ 6 * (n : ℝ) + 8 := by
    calc
      _ ≤ (w : ℝ) * (2 * r) := mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = 2 * ((r : ℝ) * w) := by ring
      _ ≤ _ := by linarith
  change (w : ℝ) * (k : ℝ) ^ (1 / 6 : ℝ) ≤ _
  calc
    _ = ((w : ℝ) * (k : ℝ) ^ (1 / 5 : ℝ)) *
        (k : ℝ) ^ (-1 / 30 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hk, show (1 / 5 : ℝ) + (-1 / 30) = 1 / 6 by norm_num]
    _ ≤ _ := mul_le_mul_of_nonneg_right hwork (Real.rpow_nonneg hk.le _)

/-- Above a fixed cutoff, each padded sample fits within the original
operand's length. No monotonicity of the raw machine's actual runtime
is needed to use its monotone per-bit comparison function. -/
theorem sampleOperandWidth_le_of_large_input {n : ℕ} (hn : 1024 ≤ sampleLogWidth n) :
    interpolationOperandWidth (sampleLimbWidth n) (sampleSplitCount n) ≤ n := by
  let r := sampleSplitCount n
  let w := interpolationOperandWidth (sampleLimbWidth n) r
  have hloglog : 10 ≤ Nat.log 2 (sampleLogWidth n) := by
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have h4 : 4 ≤ r := by
    change 2 ^ 2 ≤ 2 ^ (Nat.log 2 (sampleLogWidth n) / 5)
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  have hn4 : 4 ≤ n := by
    have h := Nat.log_le_self 2 (2 + n)
    unfold sampleLogWidth at hn
    omega
  have hwidth : 4 * w ≤ 3 * n + 4 :=
    (Nat.mul_le_mul_right w h4).trans (sampleOperandWidth_mul_split_le n)
  change w ≤ n
  omega

/-- Sum the raw multiplication calls using their per-bit time envelope.
Each call has the padded sample width, including zero evaluations. -/
theorem sampleOperandTimes_total_le {n : ℕ} (hn : 1024 ≤ sampleLogWidth n)
    (time : ℕ → ℕ) (perBit : ℕ → ℝ)
    (mono : Monotone perBit) (nonneg : 0 ≤ perBit n)
    (bound : ∀ v, (time v : ℝ) ≤ (v : ℝ) * perBit v) :
    ((2 * sampleSplitCount n - 1 : ℕ) : ℝ) *
        (time (interpolationOperandWidth (sampleLimbWidth n) (sampleSplitCount n)) : ℝ) ≤
      (6 * (n : ℝ) + 8) * perBit n := by
  let v := interpolationOperandWidth (sampleLimbWidth n) (sampleSplitCount n)
  let count := 2 * sampleSplitCount n - 1
  change (count : ℝ) * (time v : ℝ) ≤ _
  have hw : (count : ℝ) * (v : ℝ) ≤ 6 * (n : ℝ) + 8 := by
    exact_mod_cast sampleOperandWidths_total_le n
  calc
    _ ≤ (count : ℝ) * ((v : ℝ) * perBit v) :=
      mul_le_mul_of_nonneg_left (bound v) (Nat.cast_nonneg _)
    _ = ((count : ℝ) * v) * perBit v := by ring
    _ ≤ ((count : ℝ) * v) * perBit n :=
      mul_le_mul_of_nonneg_left (mono (sampleOperandWidth_le_of_large_input hn)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hw nonneg

end AdaptiveTape

#print axioms AdaptiveTape.sampleSplitCount_fifthRoot
#print axioms AdaptiveTape.sampleLimbWidth_padding
#print axioms AdaptiveTape.sampleSplitCount_padding_le

#print axioms AdaptiveTape.sampleOperandWidths_total_le
#print axioms AdaptiveTape.sampleLinearScanFactor_squared_le
#print axioms AdaptiveTape.sampleOperandWorkspace_le
#print axioms AdaptiveTape.sampleOperandTimes_total_le
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
