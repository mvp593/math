/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilReal

/-!
# Adaptive native price clog (completion-proof chapters 03 and 04)

For a native slice `a` (chapter 03 §2: the slice carries the large
predictor of grade `largeG a.m`, and chapter 04 §3: its price is charged
through `limits.b + limits.k + limits.w + 2`), with `a.p ≤ 2 + a.m` and
`a.k ≤ (largeR a.m)^2`, the price numerator is at most `(largeR a.m)^24`.

Here `a.limits.b = largeG a.m * largeG a.m`, `a.limits.k = a.k`, and
`a.limits.w = Nat.clog 2 a.p + 1` by definition of `Slice.limits` in
`AdaptiveNativePencilReal`.  The bound uses `largeG_le_pow_ten`
(`largeG m ≤ m^10`) and `m ≤ largeR m`.  No downstream or Walsh-visit
imports are used.
-/

namespace AdaptiveTape.NativePrice

open AdaptiveTape.NativeLarge

/-- **Native price clog bound.** For `a : NativeSite.Slice` with
`a.p ≤ 2 + a.m` and `a.k ≤ (largeR a.m)^2`,
`a.limits.b + a.limits.k + a.limits.w + 2 ≤ (largeR a.m)^24`. -/
theorem limits_bkw_add_two_le_pow24 (a : AdaptiveTape.NativeSite.Slice)
    (hp : a.p ≤ 2 + a.m) (hk : a.k ≤ (largeR a.m) ^ 2) :
    a.limits.b + a.limits.k + a.limits.w + 2 ≤ (largeR a.m) ^ 24 := by
  have hm : 2 ≤ a.m := a.arity
  have hd1 : 1 ≤ largeD a.m := Nat.clog_pos (by decide) (by omega)
  -- `a.m ≤ largeR a.m`: `m ≤ 2^d ≤ 2^(d*(6*d)) = largeR m`.
  have hmR : a.m ≤ largeR a.m := by
    have hexp : largeD a.m ≤ largeD a.m * (6 * largeD a.m) := by
      calc largeD a.m = largeD a.m * 1 := (mul_one _).symm
      _ ≤ largeD a.m * (6 * largeD a.m) :=
          Nat.mul_le_mul_left _ (by omega)
    calc a.m ≤ 2 ^ largeD a.m := Nat.le_pow_clog (by decide : 1 < 2) a.m
    _ ≤ 2 ^ (largeD a.m * (6 * largeD a.m)) :=
        Nat.pow_le_pow_right (by decide) hexp
    _ = largeR a.m := rfl
  have hR2 : 2 ≤ largeR a.m := le_trans hm hmR
  have hR1 : 1 ≤ largeR a.m := by omega
  -- `limits.b = largeG m * largeG m ≤ (m^10)^2 = m^20 ≤ R^20`.
  have hg : largeG a.m ≤ a.m ^ 10 := largeG_le_pow_ten hm
  have hb : largeG a.m * largeG a.m ≤ (largeR a.m) ^ 20 := by
    calc largeG a.m * largeG a.m ≤ a.m ^ 10 * a.m ^ 10 :=
          Nat.mul_le_mul hg hg
    _ = a.m ^ 20 := by rw [← pow_add]
    _ ≤ (largeR a.m) ^ 20 := Nat.pow_le_pow_left hmR 20
  -- `limits.k = a.k ≤ R^2 ≤ R^20`.
  have hk20 : a.k ≤ (largeR a.m) ^ 20 :=
    le_trans hk (Nat.pow_le_pow_right hR1 (by norm_num))
  -- `limits.w = clog 2 p + 1 ≤ p + 1 ≤ m + 3 ≤ R^20`.
  have hw20 : Nat.clog 2 a.p + 1 ≤ (largeR a.m) ^ 20 := by
    have hclog : Nat.clog 2 a.p ≤ a.p := largeD_le_self a.p
    have h3 : (3 : ℕ) ≤ (largeR a.m) ^ 2 := by
      calc (3 : ℕ) ≤ 2 ^ 2 := by norm_num
      _ ≤ (largeR a.m) ^ 2 := Nat.pow_le_pow_left hR2 2
    have hRle : largeR a.m ≤ (largeR a.m) ^ 2 := by
      calc largeR a.m = largeR a.m * 1 := (mul_one _).symm
      _ ≤ largeR a.m * largeR a.m := Nat.mul_le_mul_left _ hR1
      _ = (largeR a.m) ^ 2 := by ring
    have h2le : (2 : ℕ) ≤ (largeR a.m) ^ 2 := by omega
    calc Nat.clog 2 a.p + 1 ≤ a.m + 3 := by omega
    _ ≤ largeR a.m + 3 := by omega
    _ ≤ 2 * (largeR a.m) ^ 2 := by omega
    _ ≤ (largeR a.m) ^ 2 * (largeR a.m) ^ 2 :=
        Nat.mul_le_mul_right _ h2le
    _ = (largeR a.m) ^ 4 := by rw [← pow_add]
    _ ≤ (largeR a.m) ^ 20 := Nat.pow_le_pow_right hR1 (by norm_num)
  -- The constant `2` is also at most `R^20`.
  have hconst : (2 : ℕ) ≤ (largeR a.m) ^ 20 := by
    calc (2 : ℕ) ≤ 2 ^ 2 := by norm_num
    _ ≤ (largeR a.m) ^ 2 := Nat.pow_le_pow_left hR2 2
    _ ≤ (largeR a.m) ^ 20 := Nat.pow_le_pow_right hR1 (by norm_num)
  -- Sum the four terms, then absorb the factor `4 ≤ R^4`.
  have h4le : (4 : ℕ) ≤ (largeR a.m) ^ 4 := by
    calc (4 : ℕ) ≤ 2 ^ 4 := by norm_num
    _ ≤ (largeR a.m) ^ 4 := Nat.pow_le_pow_left hR2 4
  show largeG a.m * largeG a.m + a.k + (Nat.clog 2 a.p + 1) + 2
      ≤ (largeR a.m) ^ 24
  calc largeG a.m * largeG a.m + a.k + (Nat.clog 2 a.p + 1) + 2
      ≤ 4 * (largeR a.m) ^ 20 := by omega
  _ ≤ (largeR a.m) ^ 4 * (largeR a.m) ^ 20 :=
      Nat.mul_le_mul_right _ h4le
  _ = (largeR a.m) ^ 24 := by rw [← pow_add]

#print axioms limits_bkw_add_two_le_pow24

end AdaptiveTape.NativePrice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
