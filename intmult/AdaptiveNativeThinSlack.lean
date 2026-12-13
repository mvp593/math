/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI
import AdaptiveNativeAstraChartSlab
import AdaptiveNativeAstraFourierPhysical

/-! # Thin slack for the physical batch (chapters 03–04)

For `B = Wire.batch j hm` the physical batch has, definitionally,
`B.m = m j`, `B.P = cols j * pre j`, `B.R = rows (m j)`,
`B.C = capacity (m j)`, `B.S = tail j * (src j).w` and
`B.span = cols j * pre j * capacity (m j)`, while
`B.thin = B.R / B.m ^ 3` (chapter 03 §1: the bad set has size
`≤ floor(R / m^3)`).

With the physical stride hypothesis
`hJ : J j = rows (m j) * capacity (m j)` and `Layout.fill_bounds`
(`cols j * J j ≤ 2 * 2 ^ frag j`), the thin bound gives, with the
multiplier `L = B.m ^ 3 / 2`,
`cols j * (B.thin * B.C) * L ≤ 2 ^ frag j`, and the volume identity
`pre j * (cols j * (B.thin * B.C) * tail j) * (src j).w
  = B.span * B.thin * B.S`. -/

namespace AdaptiveTape.NativeFourier.Batch

open NativeGood NativeLiveFrame.Radices AstraSolve OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication Code Bits
open AdaptiveTape.NativeLarge

noncomputable section

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m) (hp : 2 < p)

/-- For `m ≥ 2`, `m ^ 3 ≤ rows m`: with `d = clog₂ m ≥ 1`,
`m ≤ 2 ^ d` and `3 * d ≤ 6 * d * d = d * (6 * d)`. -/
theorem cube_le_rows {m : ℕ} (hm : 2 ≤ m) : m ^ 3 ≤ rows m := by
  have hd : 0 < Nat.clog 2 m :=
    Nat.clog_pos (by decide) (by omega)
  have hmle : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide) m
  have hle : Nat.clog 2 m ≤ Nat.clog 2 m * Nat.clog 2 m :=
    Nat.le_mul_of_pos_right _ hd
  calc m ^ 3 ≤ (2 ^ Nat.clog 2 m) ^ 3 := Nat.pow_le_pow_left hmle 3
    _ = 2 ^ (3 * Nat.clog 2 m) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m)) := by
        apply Nat.pow_le_pow_right (by decide)
        calc 3 * Nat.clog 2 m ≤ 6 * Nat.clog 2 m := by omega
          _ ≤ 6 * (Nat.clog 2 m * Nat.clog 2 m) :=
              Nat.mul_le_mul_left 6 hle
          _ = Nat.clog 2 m * (6 * Nat.clog 2 m) := by ring
    _ = rows m := rfl

/-- The thin check count `B.thin = B.R / B.m ^ 3` is positive. -/
theorem thin_pos : 0 < B.thin := by
  have hm0 : 0 < B.m := by
    have h := B.arity; omega
  exact Nat.div_pos (cube_le_rows B.arity) (pow_pos hm0 3)

/-- Division bound: `B.thin * B.m ^ 3 ≤ B.R`. -/
theorem thin_mul_cube_le : B.thin * B.m ^ 3 ≤ B.R :=
  Nat.div_mul_le_self _ _

variable {cutoff parameter : ℕ}
  (j : AdaptiveTape.NativeStrideGather.StrideStage cutoff parameter)
  (hm : 2 ≤ AdaptiveTape.NativeAstraChart.Layout.m j)

/-- Positivity of the thin count of the physical batch `Wire.batch j hm`. -/
theorem physical_thin_pos : 0 < (Wire.batch j hm).thin :=
  thin_pos (Wire.batch j hm)

/-- Un-halved thin bound for the physical batch: multiplying
`thin * m ^ 3 ≤ rows (m j)` by `cols j * capacity (m j)` gives
`cols j * J j` (via `hJ`), hence at most `2 * 2 ^ frag j`
by `Layout.fill_bounds`. -/
theorem physical_thin_cols_le
    (hJ : AdaptiveTape.NativeAstraChart.Layout.J j =
      rows (AdaptiveTape.NativeAstraChart.Layout.m j) *
        AdaptiveTape.NativeLarge.capacity (AdaptiveTape.NativeAstraChart.Layout.m j)) :
    AdaptiveTape.NativeAstraChart.Layout.cols j *
        ((Wire.batch j hm).thin * (Wire.batch j hm).C) * (Wire.batch j hm).m ^ 3 ≤
      2 * 2 ^ AdaptiveTape.NativeAstraChart.Layout.frag j := by
  have h1 : (Wire.batch j hm).thin * (Wire.batch j hm).m ^ 3 ≤
      rows (AdaptiveTape.NativeAstraChart.Layout.m j) :=
    thin_mul_cube_le (Wire.batch j hm)
  have h2 : AdaptiveTape.NativeAstraChart.Layout.cols j *
        ((Wire.batch j hm).thin * (Wire.batch j hm).C) * (Wire.batch j hm).m ^ 3 ≤
      AdaptiveTape.NativeAstraChart.Layout.cols j *
        AdaptiveTape.NativeAstraChart.Layout.J j := by
    rw [hJ]
    show AdaptiveTape.NativeAstraChart.Layout.cols j *
          ((Wire.batch j hm).thin *
            AdaptiveTape.NativeLarge.capacity (AdaptiveTape.NativeAstraChart.Layout.m j)) *
          (AdaptiveTape.NativeAstraChart.Layout.m j) ^ 3 ≤
        AdaptiveTape.NativeAstraChart.Layout.cols j *
          (rows (AdaptiveTape.NativeAstraChart.Layout.m j) *
            AdaptiveTape.NativeLarge.capacity (AdaptiveTape.NativeAstraChart.Layout.m j))
    calc AdaptiveTape.NativeAstraChart.Layout.cols j *
            ((Wire.batch j hm).thin *
              AdaptiveTape.NativeLarge.capacity (AdaptiveTape.NativeAstraChart.Layout.m j)) *
            (AdaptiveTape.NativeAstraChart.Layout.m j) ^ 3
        = (AdaptiveTape.NativeAstraChart.Layout.cols j *
            AdaptiveTape.NativeLarge.capacity (AdaptiveTape.NativeAstraChart.Layout.m j)) *
            ((Wire.batch j hm).thin *
              (AdaptiveTape.NativeAstraChart.Layout.m j) ^ 3) := by ring
      _ ≤ (AdaptiveTape.NativeAstraChart.Layout.cols j *
            AdaptiveTape.NativeLarge.capacity (AdaptiveTape.NativeAstraChart.Layout.m j)) *
            rows (AdaptiveTape.NativeAstraChart.Layout.m j) :=
          Nat.mul_le_mul_left _ h1
      _ = AdaptiveTape.NativeAstraChart.Layout.cols j *
            (rows (AdaptiveTape.NativeAstraChart.Layout.m j) *
              AdaptiveTape.NativeLarge.capacity (AdaptiveTape.NativeAstraChart.Layout.m j)) := by ring
  exact h2.trans (AdaptiveTape.NativeAstraChart.Layout.fill_bounds j).2

/-- Thin slack with the halved multiplier `L = B.m ^ 3 / 2`:
`cols j * (B.thin * B.C) * L ≤ 2 ^ frag j`.  Indeed
`2 * (thin * (m ^ 3 / 2)) ≤ thin * m ^ 3 ≤ rows (m j)`, so twice the
left side is at most `cols j * J j ≤ 2 * 2 ^ frag j` by `hJ` and
`Layout.fill_bounds`. -/
theorem physical_thin_slack
    (hJ : AdaptiveTape.NativeAstraChart.Layout.J j =
      rows (AdaptiveTape.NativeAstraChart.Layout.m j) *
        AdaptiveTape.NativeLarge.capacity (AdaptiveTape.NativeAstraChart.Layout.m j)) :
    AdaptiveTape.NativeAstraChart.Layout.cols j *
        ((Wire.batch j hm).thin * (Wire.batch j hm).C) *
        ((Wire.batch j hm).m ^ 3 / 2) ≤
      2 ^ AdaptiveTape.NativeAstraChart.Layout.frag j := by
  have h1 : (Wire.batch j hm).thin * ((Wire.batch j hm).m ^ 3 / 2) * 2 ≤
      rows (AdaptiveTape.NativeAstraChart.Layout.m j) := by
    calc (Wire.batch j hm).thin * ((Wire.batch j hm).m ^ 3 / 2) * 2
        = (Wire.batch j hm).thin * (2 * ((Wire.batch j hm).m ^ 3 / 2)) := by ring
      _ ≤ (Wire.batch j hm).thin * (Wire.batch j hm).m ^ 3 := by
          apply Nat.mul_le_mul_left
          calc 2 * ((Wire.batch j hm).m ^ 3 / 2)
              = (Wire.batch j hm).m ^ 3 / 2 * 2 := by ring
            _ ≤ (Wire.batch j hm).m ^ 3 := Nat.div_mul_le_self _ _
      _ ≤ rows (AdaptiveTape.NativeAstraChart.Layout.m j) :=
          thin_mul_cube_le (Wire.batch j hm)
  have h2 : 2 * (AdaptiveTape.NativeAstraChart.Layout.cols j *
        ((Wire.batch j hm).thin * (Wire.batch j hm).C) *
        ((Wire.batch j hm).m ^ 3 / 2)) ≤
      2 * 2 ^ AdaptiveTape.NativeAstraChart.Layout.frag j := by
    calc 2 * (AdaptiveTape.NativeAstraChart.Layout.cols j *
            ((Wire.batch j hm).thin * (Wire.batch j hm).C) *
            ((Wire.batch j hm).m ^ 3 / 2))
        = (AdaptiveTape.NativeAstraChart.Layout.cols j *
            AdaptiveTape.NativeLarge.capacity (AdaptiveTape.NativeAstraChart.Layout.m j)) *
            ((Wire.batch j hm).thin * ((Wire.batch j hm).m ^ 3 / 2) * 2) := by
          show 2 * (AdaptiveTape.NativeAstraChart.Layout.cols j *
              ((Wire.batch j hm).thin *
                AdaptiveTape.NativeLarge.capacity (AdaptiveTape.NativeAstraChart.Layout.m j)) *
              ((AdaptiveTape.NativeAstraChart.Layout.m j) ^ 3 / 2)) =
            (AdaptiveTape.NativeAstraChart.Layout.cols j *
              AdaptiveTape.NativeLarge.capacity (AdaptiveTape.NativeAstraChart.Layout.m j)) *
              ((Wire.batch j hm).thin *
                ((AdaptiveTape.NativeAstraChart.Layout.m j) ^ 3 / 2) * 2)
          ring
      _ ≤ (AdaptiveTape.NativeAstraChart.Layout.cols j *
            AdaptiveTape.NativeLarge.capacity (AdaptiveTape.NativeAstraChart.Layout.m j)) *
            rows (AdaptiveTape.NativeAstraChart.Layout.m j) :=
          Nat.mul_le_mul_left _ h1
      _ = AdaptiveTape.NativeAstraChart.Layout.cols j *
            AdaptiveTape.NativeAstraChart.Layout.J j := by rw [hJ]; ring
      _ ≤ 2 * 2 ^ AdaptiveTape.NativeAstraChart.Layout.frag j :=
          (AdaptiveTape.NativeAstraChart.Layout.fill_bounds j).2
  exact Nat.le_of_mul_le_mul_left h2 (by decide)

/-- Volume identity for the physical batch, with the word factor on
the left: `pre j * (cols j * (thin * C) * tail j) * (src j).w
  = span * thin * S`, by the definitional values of `span` and `S`
and commutativity of multiplication. -/
theorem physical_volume_eq :
    AdaptiveTape.NativeAstraChart.Layout.pre j *
        (AdaptiveTape.NativeAstraChart.Layout.cols j *
          ((Wire.batch j hm).thin * (Wire.batch j hm).C) *
          AdaptiveTape.NativeAstraChart.Layout.tail j) *
        (AdaptiveTape.NativeAstraChart.Layout.src j).w =
      (Wire.batch j hm).span * (Wire.batch j hm).thin * (Wire.batch j hm).S := by
  show AdaptiveTape.NativeAstraChart.Layout.pre j *
        (AdaptiveTape.NativeAstraChart.Layout.cols j *
          ((Wire.batch j hm).thin *
            AdaptiveTape.NativeLarge.capacity (AdaptiveTape.NativeAstraChart.Layout.m j)) *
          AdaptiveTape.NativeAstraChart.Layout.tail j) *
        (AdaptiveTape.NativeAstraChart.Layout.src j).w =
      ((AdaptiveTape.NativeAstraChart.Layout.cols j *
          AdaptiveTape.NativeAstraChart.Layout.pre j) *
        AdaptiveTape.NativeLarge.capacity (AdaptiveTape.NativeAstraChart.Layout.m j)) *
        (Wire.batch j hm).thin *
        (AdaptiveTape.NativeAstraChart.Layout.tail j *
          (AdaptiveTape.NativeAstraChart.Layout.src j).w)
  ring

#print axioms thin_pos
#print axioms physical_thin_pos
#print axioms physical_thin_cols_le
#print axioms physical_thin_slack
#print axioms physical_volume_eq

end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
