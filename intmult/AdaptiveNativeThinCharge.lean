/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI
import AdaptiveNativeThinSlack
import AdaptiveNativeThinSlab

/-! # Thin charge for the physical batch (chapters 03–04)

For the physical batch `B = Wire.batch j hm` (chapter 03 §1: the bad
set has size `≤ floor(R / m^3) = B.thin`), put

* `D = cols j * (B.thin * B.C)` (depth),
* `L = B.m ^ 3 / 2` (label count),
* `total = (ThinSlabGen.thin j D).rows.count * ((src j).w + 1)`.

By `physical_thin_slack` (chapter 04 §2: `s / R ≤ m⁻³`, charged here
with the factor `m^3 / 2`) we have `L * D ≤ 2 ^ frag j`, i.e.
`ThinSlabGen.slack j D L`.  Hence `ThinSlabGen.pay` gives
`L * (thin j D).rows.count ≤ (src j).rows.count`, and multiplying by
`(src j).w + 1` bounds `L * total`.

The remaining factor `B.m * (clog 2 B.m + 2)^3` is at most `96 * L`:
with `d = clog 2 m`, `2^(d-1) < m` and `(d+2)^3 ≤ 8 * (2^d)^2 ≤ 32 m^2`
(uniform in `m`), while `m^3 ≤ 3 * (m^3 / 2)`.  Altogether

`B.m * (clog 2 B.m + 2)^3 * total ≤ 96 * (src j).rows.count * ((src j).w + 1)`

with the uniform numeric constant `96`. -/

namespace AdaptiveTape.NativeFourier.Batch

open NativeGood NativeLiveFrame.Radices AstraSolve OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication Code Bits
open AdaptiveTape.NativeLarge

noncomputable section

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m) (hp : 2 < p)

/-- Uniform cubic-versus-square bound: `(d + 2)^3 ≤ 8 * (2^d)^2` for
all `d`, by induction (the step uses `(d+3)^3 ≤ 4 * (d+2)^3`). -/
theorem clog_cube_le_sq (d : ℕ) : (d + 2) ^ 3 ≤ 8 * (2 ^ d) ^ 2 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hstep : (d + 3) ^ 3 ≤ 4 * (d + 2) ^ 3 := by
      have e1 : (d + 3) ^ 3 = d ^ 3 + 9 * d ^ 2 + 27 * d + 27 := by ring
      have e2 : 4 * (d + 2) ^ 3 = 4 * d ^ 3 + 24 * d ^ 2 + 48 * d + 32 := by ring
      omega
    have h2 : d + 1 + 2 = d + 3 := by omega
    rw [h2]
    calc (d + 3) ^ 3 ≤ 4 * (d + 2) ^ 3 := hstep
      _ ≤ 4 * (8 * (2 ^ d) ^ 2) := Nat.mul_le_mul_left 4 ih
      _ = 8 * (2 ^ (d + 1)) ^ 2 := by rw [pow_succ]; ring

/-- `m * (clog 2 m + 2)^3 ≤ 96 * (m^3 / 2)` for `m ≥ 2`: since
`2^(clog 2 m - 1) < m`, `(clog 2 m + 2)^3 ≤ 32 * m^2`, so the left
side is at most `32 * m^3 ≤ 96 * (m^3 / 2)`. -/
theorem cube_clog_mul_le {m : ℕ} (hm : 2 ≤ m) :
    m * (Nat.clog 2 m + 2) ^ 3 ≤ 96 * (m ^ 3 / 2) := by
  set d := Nat.clog 2 m with hd_def
  have hd : 0 < d := Nat.clog_pos (by decide) (by omega)
  have hlt : 2 ^ (d - 1) < m :=
    (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
  have h2d : (2 : ℕ) ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 from by omega]
    rw [pow_succ]; ring
  have hcube : (d + 2) ^ 3 ≤ 32 * m ^ 2 := by
    calc (d + 2) ^ 3 ≤ 8 * (2 ^ d) ^ 2 := clog_cube_le_sq d
      _ = 32 * (2 ^ (d - 1)) ^ 2 := by rw [h2d]; ring
      _ ≤ 32 * m ^ 2 :=
          Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hlt.le 2)
  have hcube3 : m ^ 3 ≤ 3 * (m ^ 3 / 2) := by
    have hdiv : m ^ 3 ≤ 2 * (m ^ 3 / 2) + 1 := by
      have h1 := Nat.div_add_mod (m ^ 3) 2
      have h2 := Nat.mod_lt (m ^ 3) (show 0 < 2 by decide)
      omega
    have hL1 : 1 ≤ m ^ 3 / 2 := by
      apply Nat.div_pos _ (by decide)
      calc 2 * 1 ≤ 2 ^ 3 := by norm_num
        _ ≤ m ^ 3 := Nat.pow_le_pow_left hm 3
    omega
  calc m * (d + 2) ^ 3 ≤ 32 * m ^ 3 := by
        have h := Nat.mul_le_mul_left m hcube
        calc m * (d + 2) ^ 3 ≤ m * (32 * m ^ 2) := h
          _ = 32 * m ^ 3 := by ring
    _ ≤ 32 * (3 * (m ^ 3 / 2)) := Nat.mul_le_mul_left 32 hcube3
    _ = 96 * (m ^ 3 / 2) := by ring

namespace ThinSlabGen

variable {cutoff parameter : ℕ} (j : AdaptiveTape.NativeStrideGather.StrideStage cutoff parameter) (D : ℕ)

/-- Total charge of the thinned packet: rows times one-plus word width. -/
abbrev total := (thin j D).rows.count * ((src j).w + 1)

end ThinSlabGen

variable {cutoff parameter : ℕ}
  (j : AdaptiveTape.NativeStrideGather.StrideStage cutoff parameter)
  (hm : 2 ≤ AdaptiveTape.NativeAstraChart.Layout.m j)

/-- Thin charge for the physical batch `Wire.batch j hm`, with the
uniform numeric constant `96`: writing `D = cols j * (thin * C)` and
`L = B.m^3 / 2`, `ThinSlabGen.pay` (fed by `physical_thin_slack`)
bounds `L * total` by `(src j).rows.count * ((src j).w + 1)`, and
`cube_clog_mul_le` bounds `B.m * (clog 2 B.m + 2)^3 ≤ 96 * L`. -/
theorem physical_thin_charge
    (hJ : AdaptiveTape.NativeAstraChart.Layout.J j =
      AdaptiveTape.NativeGood.rows (AdaptiveTape.NativeAstraChart.Layout.m j) *
        AdaptiveTape.NativeLarge.capacity (AdaptiveTape.NativeAstraChart.Layout.m j)) :
    (Wire.batch j hm).m * (Nat.clog 2 (Wire.batch j hm).m + 2) ^ 3 *
        ThinSlabGen.total j
          (AdaptiveTape.NativeAstraChart.Layout.cols j *
            ((Wire.batch j hm).thin * (Wire.batch j hm).C)) ≤
      96 * (ThinSlabGen.src j).rows.count * ((ThinSlabGen.src j).w + 1) := by
  set B' := Wire.batch j hm with hB'
  set D := AdaptiveTape.NativeAstraChart.Layout.cols j * (B'.thin * B'.C) with hDdef
  set L := B'.m ^ 3 / 2 with hLdef
  have hm' : 2 ≤ B'.m := hm
  have hcols : 0 < AdaptiveTape.NativeAstraChart.Layout.cols j :=
    Nat.pos_of_mul_pos_right
      ((Nat.two_pow_pos _).trans_le
        (AdaptiveTape.NativeAstraChart.Layout.fill_bounds j).1)
  have hthin : 0 < B'.thin := physical_thin_pos j hm
  have hC : 0 < B'.C := AdaptiveTape.NativeLarge.capacity_pos _
  have hD : 0 < D := Nat.mul_pos hcols (Nat.mul_pos hthin hC)
  have hL : 0 < L := by
    apply Nat.div_pos _ (by decide)
    calc 2 * 1 ≤ 2 ^ 3 := by norm_num
      _ ≤ B'.m ^ 3 := Nat.pow_le_pow_left hm' 3
  have hslack : ThinSlabGen.slack j D L := by
    show L * D ≤ 2 ^ ThinSlabGen.frag j
    rw [Nat.mul_comm]
    exact physical_thin_slack j hm hJ
  have hpay := ThinSlabGen.pay j D L hD hL hslack
  have hpay2 : L * ThinSlabGen.total j D ≤
      (ThinSlabGen.src j).rows.count * ((ThinSlabGen.src j).w + 1) := by
    show L * ((ThinSlabGen.thin j D).rows.count * ((ThinSlabGen.src j).w + 1)) ≤ _
    calc L * ((ThinSlabGen.thin j D).rows.count * ((ThinSlabGen.src j).w + 1))
        = (L * (ThinSlabGen.thin j D).rows.count) * ((ThinSlabGen.src j).w + 1) := by ring
      _ ≤ (ThinSlabGen.src j).rows.count * ((ThinSlabGen.src j).w + 1) :=
          Nat.mul_le_mul_right _ hpay
  calc B'.m * (Nat.clog 2 B'.m + 2) ^ 3 * ThinSlabGen.total j D
      = (B'.m * (Nat.clog 2 B'.m + 2) ^ 3) * ThinSlabGen.total j D := rfl
    _ ≤ (96 * L) * ThinSlabGen.total j D :=
        Nat.mul_le_mul_right _ (cube_clog_mul_le hm')
    _ = 96 * (L * ThinSlabGen.total j D) := by ring
    _ ≤ 96 * ((ThinSlabGen.src j).rows.count * ((ThinSlabGen.src j).w + 1)) :=
        Nat.mul_le_mul_left 96 hpay2
    _ = 96 * (ThinSlabGen.src j).rows.count * ((ThinSlabGen.src j).w + 1) := by ring

#print axioms clog_cube_le_sq
#print axioms cube_clog_mul_le
#print axioms physical_thin_charge

end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
