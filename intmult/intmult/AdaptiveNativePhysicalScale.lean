/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeShift

/-! Physical scale bounds for the native predictor window (`03-native-predictor-repair.md` §1).

Uniform in the input: for every `m ≥ 2`, with `d = Nat.clog 2 m`, `v = 6 * d` and
`R = 2 ^ (d * v)`, both `binarySearchScale d + 1` and `binarySearchScale (d * v) + 1`
are at most `(R + 1) ^ 3`, and moreover `m ≤ R` and `d * v ≤ R`. -/

namespace AdaptiveTape.NativeGood

/-- `k + 1 ≤ 2 ^ k` for every `k`. -/
private theorem succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ] at *
      omega

/-- If `a ≤ R` and `b ≤ R` then `a * b + 1 ≤ (R + 1) ^ 3`. -/
private theorem mul_add_one_le_cube {R a b : ℕ} (ha : a ≤ R) (hb : b ≤ R) :
    a * b + 1 ≤ (R + 1) ^ 3 := by
  have h1 : a * b + 1 ≤ R * R + 1 := Nat.add_le_add_right (Nat.mul_le_mul ha hb) 1
  have h2 : R * R + 1 ≤ (R + 1) * (R + 1) := by
    have hexp : (R + 1) * (R + 1) = R * R + (2 * R + 1) := by ring
    omega
  have h3 : (R + 1) * (R + 1) = (R + 1) ^ 2 := by ring
  have h4 : (R + 1) ^ 2 ≤ (R + 1) ^ 3 :=
    Nat.pow_le_pow_right (Nat.succ_pos R) (by norm_num)
  exact h1.trans (h2.trans (h3 ▸ h4))

/-- Uniform physical scale bounds: for all `m ≥ 2`, writing `d = Nat.clog 2 m`,
`v = 6 * d` and `R = 2 ^ (d * v)`, one has `m ≤ R`, `d * v ≤ R`,
`binarySearchScale d + 1 ≤ (R + 1) ^ 3` and
`binarySearchScale (d * v) + 1 ≤ (R + 1) ^ 3`. -/
theorem physicalScale_bounds {m : ℕ} (hm : 2 ≤ m) :
    let d := Nat.clog 2 m
    let v := 6 * d
    let R := 2 ^ (d * v)
    m ≤ R ∧ d * v ≤ R ∧ binarySearchScale d + 1 ≤ (R + 1) ^ 3 ∧
      binarySearchScale (d * v) + 1 ≤ (R + 1) ^ 3 := by
  show m ≤ 2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m)) ∧
      Nat.clog 2 m * (6 * Nat.clog 2 m) ≤ 2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m)) ∧
      binarySearchScale (Nat.clog 2 m) + 1 ≤
        (2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m)) + 1) ^ 3 ∧
      binarySearchScale (Nat.clog 2 m * (6 * Nat.clog 2 m)) + 1 ≤
        (2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m)) + 1) ^ 3
  set d := Nat.clog 2 m with hd
  set v := 6 * d with hv
  set R := 2 ^ (d * v) with hR
  have hm_le : m ≤ 2 ^ d := Nat.le_pow_clog (by norm_num) m
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h] at hm_le
      simp at hm_le
      omega
    · exact h
  have hv_pos : 0 < v := by omega
  have hd_le_dv : d ≤ d * v := by
    calc d = d * 1 := (Nat.mul_one d).symm
      _ ≤ d * v := Nat.mul_le_mul_left d hv_pos
  have hpow_d_le_R : 2 ^ d ≤ R :=
    Nat.pow_le_pow_right (by norm_num) hd_le_dv
  have hm_le_R : m ≤ R := hm_le.trans hpow_d_le_R
  have hdv_le_R : d * v ≤ R := by
    have h := succ_le_two_pow (d * v)
    omega
  have hscale_d : binarySearchScale d + 1 ≤ (R + 1) ^ 3 := by
    have ha : d + 1 ≤ R := (succ_le_two_pow d).trans hpow_d_le_R
    have hb : 2 ^ d ≤ R := hpow_d_le_R
    have h := mul_add_one_le_cube ha hb
    simpa [binarySearchScale] using h
  have hscale_dv : binarySearchScale (d * v) + 1 ≤ (R + 1) ^ 3 := by
    have ha : d * v + 1 ≤ R := succ_le_two_pow (d * v)
    have hb : R ≤ R := le_rfl
    have h := mul_add_one_le_cube ha hb
    simpa [binarySearchScale, hR] using h
  exact ⟨hm_le_R, hdv_le_R, hscale_d, hscale_dv⟩

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.physicalScale_bounds
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
