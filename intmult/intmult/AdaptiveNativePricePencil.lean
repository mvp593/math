/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilReal

namespace AdaptiveTape.NativePrice

open AdaptiveTape.NativeSite AdaptiveTape.NativeLarge
open AdaptiveTape.NativePairLoop.Path

/-- **Native pencil price (Slice form).** For a slice `a`, under the
assumption `b + k + w + 2 ≤ (largeR m)^24`, the uniform pencil clock
at price parameter `d` (chapter 03's affine-pencil formula realised
by chapter 04's native schedule) is at most
`(n + 1) * (largeR m)^(200 + 24 * d)`.

Proof: the predictor tree has `treeSize ≤ (largeR m)^12`
(`large_predictor_bounds`), the limits satisfy `steps = b^2`, and
the hypothesis bounds `b, k, w` by `(largeR m)^24`.  The three
squared factors contribute exponents `26 + 26 + 98 = 150`, and the
price factor `(b + k + w + 2)^d` contributes `24 * d`. -/
theorem family_clock_le_largeR (a : Slice) (s q : ℕ) (x : Buffer)
    (hx : Full a.limits x) (d : ℕ)
    (hB : a.limits.b + a.limits.k + a.limits.w + 2 ≤ (largeR a.m) ^ 24) :
    (a.family s q x hx).clock d
      ≤ (a.limits.n + 1) * (largeR a.m) ^ (200 + 24 * d) := by
  have hm : 2 ≤ a.m := a.arity
  set R := largeR a.m with hRdef
  -- `R ≥ 64`: `largeD a.m ≥ 1`, so the exponent in `largeR` is `≥ 6`.
  have hd1 : 1 ≤ largeD a.m := by
    unfold largeD
    exact Nat.clog_pos (by decide) (by omega)
  have hexp : 6 ≤ largeD a.m * (6 * largeD a.m) := by nlinarith
  have hR64 : 64 ≤ R := by
    calc (64 : ℕ) = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (largeD a.m * (6 * largeD a.m)) :=
          Nat.pow_le_pow_right (by decide) hexp
      _ = R := rfl
  have hR1 : 1 ≤ R := by omega
  have hR2 : 2 ≤ R := by omega
  have hR3 : 3 ≤ R := by omega
  have hR4 : 4 ≤ R := by omega
  have hR12 : 1 ≤ R ^ 12 := Nat.one_le_pow 12 R (by omega)
  have hR48 : 1 ≤ R ^ 48 := Nat.one_le_pow 48 R (by omega)
  -- Tree size: `a.tree` is the large predictor at `largeG a.m`.
  have hT : a.tree.treeSize ≤ R ^ 12 :=
    (large_predictor_bounds a.arity a.β a.start).2.2
  -- The two tree factors in the clock.
  have hbase1 : 2 * a.tree.treeSize + 1 ≤ R ^ 13 := by
    calc 2 * a.tree.treeSize + 1 ≤ 2 * R ^ 12 + 1 := by omega
      _ ≤ 3 * R ^ 12 := by omega
      _ ≤ R * R ^ 12 := Nat.mul_le_mul_right _ hR3
      _ = R ^ 13 := by
          rw [show (13 : ℕ) = 12 + 1 by norm_num, pow_succ]; ring
  have hbase2 : 3 * a.tree.treeSize * 1 + 1 ≤ R ^ 13 := by
    calc 3 * a.tree.treeSize * 1 + 1 ≤ 3 * R ^ 12 + 1 := by omega
      _ ≤ 4 * R ^ 12 := by omega
      _ ≤ R * R ^ 12 := Nat.mul_le_mul_right _ hR4
      _ = R ^ 13 := by
          rw [show (13 : ℕ) = 12 + 1 by norm_num, pow_succ]; ring
  have hA : (2 * a.tree.treeSize + 1) ^ 2 ≤ R ^ 26 := by
    calc (2 * a.tree.treeSize + 1) ^ 2 ≤ (R ^ 13) ^ 2 :=
          Nat.pow_le_pow_left hbase1 2
      _ = R ^ 26 := by rw [← pow_mul]
  have hC : (3 * a.tree.treeSize * 1 + 1) ^ 2 ≤ R ^ 26 := by
    calc (3 * a.tree.treeSize * 1 + 1) ^ 2 ≤ (R ^ 13) ^ 2 :=
          Nat.pow_le_pow_left hbase2 2
      _ = R ^ 26 := by rw [← pow_mul]
  -- Steps: `a.limits.steps = a.limits.b ^ 2` and `b ≤ R ^ 24`.
  have hB' : a.limits.b + a.limits.k + a.limits.w + 2 ≤ R ^ 24 := by
    rw [hRdef]; exact hB
  have hb24 : a.limits.b ≤ R ^ 24 := by omega
  have hsteps_eq : a.limits.steps = a.limits.b ^ 2 := rfl
  have hsteps : a.limits.steps ≤ R ^ 48 := by
    rw [hsteps_eq]
    calc a.limits.b ^ 2 ≤ (R ^ 24) ^ 2 := Nat.pow_le_pow_left hb24 2
      _ = R ^ 48 := by rw [← pow_mul]
  have hsbase : a.limits.steps + 1 ≤ R ^ 49 := by
    calc a.limits.steps + 1 ≤ R ^ 48 + R ^ 48 := by omega
      _ = 2 * R ^ 48 := by ring
      _ ≤ R * R ^ 48 := Nat.mul_le_mul_right _ hR2
      _ = R ^ 49 := by
          rw [show (49 : ℕ) = 48 + 1 by norm_num, pow_succ]; ring
  have hS : (a.limits.steps + 1) ^ 2 ≤ R ^ 98 := by
    calc (a.limits.steps + 1) ^ 2 ≤ (R ^ 49) ^ 2 :=
          Nat.pow_le_pow_left hsbase 2
      _ = R ^ 98 := by rw [← pow_mul]
  -- The price factor `(b + k + w + 2)^d ≤ R^(24 * d)`.
  have hBd : (a.limits.b + a.limits.k + a.limits.w + 2) ^ d ≤ R ^ (24 * d) := by
    calc (a.limits.b + a.limits.k + a.limits.w + 2) ^ d ≤ (R ^ 24) ^ d :=
          Nat.pow_le_pow_left hB' d
      _ = R ^ (24 * d) := by rw [← pow_mul]
  -- Assemble: the clock unfolds definitionally to the product bounded above.
  calc (a.family s q x hx).clock d
        = (2 * a.tree.treeSize + 1) ^ 2 * (3 * a.tree.treeSize * 1 + 1) ^ 2 *
            ((a.limits.steps + 1) ^ 2 *
              ((a.limits.n + 1) *
                (a.limits.b + a.limits.k + a.limits.w + 2) ^ d)) := rfl
    _ ≤ R ^ 26 * R ^ 26 * (R ^ 98 * ((a.limits.n + 1) * R ^ (24 * d))) :=
        Nat.mul_le_mul (Nat.mul_le_mul hA hC)
          (Nat.mul_le_mul hS (Nat.mul_le_mul le_rfl hBd))
    _ = (a.limits.n + 1) * R ^ (150 + 24 * d) := by
        rw [pow_add]; ring
    _ ≤ (a.limits.n + 1) * R ^ (200 + 24 * d) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR1 (by omega))

#print axioms family_clock_le_largeR

end AdaptiveTape.NativePrice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
