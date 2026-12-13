/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! Padded batch and label-bundle volumes for the native construction.

This module is deliberately purely arithmetic.  It certifies the dyadic
padding step in which a batch width `W = N * R * C` is rounded up to a
dyadic length `L = 2 ^ Nat.clog 2 W`, the padded length is split into
`B = (L + W - 1) / W` batches, and the resulting label-bundle element
invoice is bounded.  No statement here assumes that a total packet
volume is divisible by the label count `N`: the per-bundle bound is
stated with an explicit natural division `(2 * V) / N`, and description /
record-width factors are carried as separate explicit multipliers and an
additive term.

The key dyadic estimate `2 ^ Nat.clog 2 W ≤ 2 * W` is the same estimate as
the (private) `pow_clog_two_le` in `AdaptiveWalshParameters` (lines
41--50 there); it is reproved here because that lemma is private.
-/

namespace AdaptiveTape.NativeBatchVolume

/-- The direct fragment exchanges depend on the bit lengths of the dimensions,
not on the number of clock coordinates or the padded batch length. -/
theorem fragmentWidth_le (N R C : ℕ) :
    Nat.clog 2 (N*R*C) ≤ Nat.clog 2 N + Nat.clog 2 R + Nat.clog 2 C := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.le_pow_clog (by decide : 1 < 2) N) (Nat.le_pow_clog (by decide : 1 < 2) R))
    (Nat.le_pow_clog (by decide : 1 < 2) C)

/-- The least dyadic length at least `W`, obtained by rounding `W` up to a
power of two via `Nat.clog 2 W`. -/
def dyadicLength (W : ℕ) : ℕ := 2 ^ Nat.clog 2 W

/-- The number of batches of width `W` needed to cover a padded length
`L` (ceiling division, written with natural subtraction). -/
def batchCount (L W : ℕ) : ℕ := (L + W - 1) / W

/-- The dyadic rounding of `1` is `1` itself. -/
theorem dyadicLength_one : dyadicLength 1 = 1 := by
  have hle : Nat.clog 2 1 ≤ 0 := Nat.clog_le_of_le_pow (by simp)
  have h0 : Nat.clog 2 1 = 0 := by omega
  simp [dyadicLength, h0]

/-- The dyadic rounding of a positive `W` is at least `W`. -/
theorem dyadicLength_ge {W : ℕ} (_hW : 0 < W) : W ≤ dyadicLength W :=
  Nat.le_pow_clog (by decide) W

/-- The dyadic rounding of a positive `W` is at most `2 * W`.  This is the
uniform form of the bound; for `W = 1` it specialises via
`dyadicLength_one` to `L = W`. -/
theorem dyadicLength_le_two_mul {W : ℕ} (hW : 0 < W) : dyadicLength W ≤ 2 * W := by
  by_cases one : W = 1
  · subst W
    rw [dyadicLength_one]
    decide
  · have more : 1 < W := by omega
    have pos := Nat.clog_pos (by decide : 1 < 2) more
    have lower := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) more
    show 2 ^ Nat.clog 2 W ≤ 2 * W
    calc
      2 ^ Nat.clog 2 W = 2 ^ (Nat.clog 2 W - 1 + 1) := by congr 1; omega
      _ ≤ 2 * W := by
        rw [pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left _ lower.le

/-- For `W > 1` the dyadic rounding is strictly below `2 * W`, i.e.
`W ≤ L < 2 * W`. -/
theorem dyadicLength_lt_two_mul {W : ℕ} (hW : 1 < W) : dyadicLength W < 2 * W := by
  have pos := Nat.clog_pos (by decide : 1 < 2) hW
  have lower := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hW
  have heq : 2 ^ Nat.clog 2 W = 2 * 2 ^ (Nat.clog 2 W - 1) := by
    calc
      2 ^ Nat.clog 2 W = 2 ^ (Nat.clog 2 W - 1 + 1) := by congr 1; omega
      _ = 2 * 2 ^ (Nat.clog 2 W - 1) := by rw [pow_succ, Nat.mul_comm]
  change (2 : ℕ) ^ (Nat.clog 2 W - 1) < W at lower
  show 2 ^ Nat.clog 2 W < 2 * W
  rw [heq]
  exact Nat.mul_lt_mul_of_pos_left lower (by decide)

/-- Combined dyadic bounds: `W ≤ L ≤ 2 * W` for the clog-rounded length. -/
theorem dyadicLength_bounds {W : ℕ} (hW : 0 < W) :
    W ≤ dyadicLength W ∧ dyadicLength W ≤ 2 * W :=
  ⟨dyadicLength_ge hW, dyadicLength_le_two_mul hW⟩

/-- Exact ceiling-division estimate: the padded batch total `B * W` never
exceeds `L + W - 1`. -/
theorem batchCount_mul_le_add_pred {L W : ℕ} :
    batchCount L W * W ≤ L + W - 1 :=
  Nat.div_mul_le_self _ _

/-- If `W ≤ L` then the padded batch total `B * W` is at most `2 * L`. -/
theorem batchCount_mul_le_two_mul {L W : ℕ} (_hW : 0 < W) (hLW : W ≤ L) :
    batchCount L W * W ≤ 2 * L := by
  have h := batchCount_mul_le_add_pred (L := L) (W := W)
  omega

/-- If `L ≤ 2 * W` (in particular for the dyadic rounding) then at most two
batches are needed: `B ≤ 2`. -/
theorem batchCount_le_two {L W : ℕ} (_hW : 0 < W) (hL2 : L ≤ 2 * W) :
    batchCount L W ≤ 2 := by
  by_contra h
  have h3 : 3 ≤ batchCount L W := by omega
  have hmul : 3 * W ≤ batchCount L W * W := Nat.mul_le_mul_right W h3
  have hle := batchCount_mul_le_add_pred (L := L) (W := W)
  omega

/-- Combined batch bounds for a padded length satisfying `W ≤ L ≤ 2 * W`:
at most two batches, and the padded total `B * W` is at most `2 * L`. -/
theorem batchCount_bounds {L W : ℕ} (hW : 0 < W) (hLW : W ≤ L) (hL2 : L ≤ 2 * W) :
    batchCount L W ≤ 2 ∧ batchCount L W * W ≤ 2 * L :=
  ⟨batchCount_le_two hW hL2, batchCount_mul_le_two_mul hW hLW⟩

/-- The clog-rounded batch count for width `W = N * R * C` is at most two,
and its padded total is at most twice the dyadic length. -/
theorem batchCount_dyadic_bounds {N R C : ℕ} (hN : 0 < N) (hR : 0 < R) (hC : 0 < C) :
    batchCount (dyadicLength (N * R * C)) (N * R * C) ≤ 2 ∧
      batchCount (dyadicLength (N * R * C)) (N * R * C) * (N * R * C) ≤
        2 * dyadicLength (N * R * C) := by
  have hW : 0 < N * R * C := Nat.mul_pos (Nat.mul_pos hN hR) hC
  exact batchCount_bounds hW (dyadicLength_ge hW) (dyadicLength_le_two_mul hW)

/-- Exact total label-bundle element invoice, bounded by twice the padded
volume: with `W = N * R * C` and `L` its dyadic rounding,
`B * N * (R * C * S) ≤ 2 * (L * S)`. -/
theorem totalInvoice_le {N R C S : ℕ} (hN : 0 < N) (hR : 0 < R) (hC : 0 < C) :
    batchCount (dyadicLength (N * R * C)) (N * R * C) * N * (R * C * S) ≤
      2 * (dyadicLength (N * R * C) * S) := by
  have hW : 0 < N * R * C := Nat.mul_pos (Nat.mul_pos hN hR) hC
  have hBW := batchCount_mul_le_two_mul hW (dyadicLength_ge hW)
  calc
    batchCount (dyadicLength (N * R * C)) (N * R * C) * N * (R * C * S)
        = (batchCount (dyadicLength (N * R * C)) (N * R * C) * (N * R * C)) * S := by
          ring
    _ ≤ (2 * dyadicLength (N * R * C)) * S := Nat.mul_le_mul_right S hBW
    _ = 2 * (dyadicLength (N * R * C) * S) := by ring

/-- The total invoice multiplied by a full spectator product `P` and an
arbitrary positive record width `d`, with a separate additive description
cost `desc`.  No divisibility of the total packet volume by `N` is
assumed: the description cost stays outside the multiplied bound. -/
theorem totalInvoice_packet_le {N R C S P d desc : ℕ}
    (hN : 0 < N) (hR : 0 < R) (hC : 0 < C) (_hd : 0 < d) :
    (batchCount (dyadicLength (N * R * C)) (N * R * C) * N * (R * C * S)) * P * d + desc ≤
      (2 * (dyadicLength (N * R * C) * S)) * P * d + desc :=
  Nat.add_le_add_right
    (Nat.mul_le_mul_right d (Nat.mul_le_mul_right P (totalInvoice_le hN hR hC))) desc

/-- Individual label bundle: one bundle of `R * C * S` elements is at most
`(2 * V) / N` (natural division), where `V = L * S` is the padded volume.
This is proved by the product inequality `N * (R * C * S) = W * S ≤ L * S`,
not by assuming any packet volume is divisible by `N`. -/
theorem bundle_le_div {N R C S : ℕ} (hN : 0 < N) (hR : 0 < R) (hC : 0 < C) :
    R * C * S ≤ (2 * (dyadicLength (N * R * C) * S)) / N := by
  have hW : 0 < N * R * C := Nat.mul_pos (Nat.mul_pos hN hR) hC
  rw [Nat.le_div_iff_mul_le hN]
  calc
    (R * C * S) * N = (N * R * C) * S := by ring
    _ ≤ dyadicLength (N * R * C) * S :=
        Nat.mul_le_mul_right S (dyadicLength_ge hW)
    _ ≤ 2 * (dyadicLength (N * R * C) * S) := by omega

/-- Individual bundle volume with the full spectator product `P`, an
arbitrary positive record width `d`, and a separate additive description
cost `desc`: `(R * C * S) * P * d + desc ≤ ((2 * V) / N) * P * d + desc`. -/
theorem bundle_packet_le {N R C S P d desc : ℕ}
    (hN : 0 < N) (hR : 0 < R) (hC : 0 < C) (_hd : 0 < d) :
    (R * C * S) * P * d + desc ≤
      ((2 * (dyadicLength (N * R * C) * S)) / N) * P * d + desc :=
  Nat.add_le_add_right
    (Nat.mul_le_mul_right d (Nat.mul_le_mul_right P (bundle_le_div hN hR hC))) desc

end AdaptiveTape.NativeBatchVolume

#print axioms AdaptiveTape.NativeBatchVolume.fragmentWidth_le
#print axioms AdaptiveTape.NativeBatchVolume.dyadicLength_one
#print axioms AdaptiveTape.NativeBatchVolume.dyadicLength_bounds
#print axioms AdaptiveTape.NativeBatchVolume.dyadicLength_lt_two_mul
#print axioms AdaptiveTape.NativeBatchVolume.batchCount_bounds
#print axioms AdaptiveTape.NativeBatchVolume.batchCount_dyadic_bounds
#print axioms AdaptiveTape.NativeBatchVolume.totalInvoice_le
#print axioms AdaptiveTape.NativeBatchVolume.totalInvoice_packet_le
#print axioms AdaptiveTape.NativeBatchVolume.bundle_le_div
#print axioms AdaptiveTape.NativeBatchVolume.bundle_packet_le
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
