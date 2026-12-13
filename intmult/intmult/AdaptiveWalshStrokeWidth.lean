/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScaledEmitted

/-! # Actual emitted per-degree cell width, linear in the scaled scale

Sharpening of `walshEmittedScaledCoeff_cellWidth_perDegree`
(`AdaptiveWalshPerDegreeGenerated`, an opaque `C * (walshWireScale k + 1)^e`
budget).  Here the width is computed from the actual emitted encoding:
`walshEmittedScaledCoeff d l j = walshDyadicMomentWeight (tally d)
(tally l, tag j)`, whose numerator word is `momentPowerWord` applied
`l` times to the packed shift tag (each `Carry.times0` is a resize to the
sum of operand lengths, `Carry.tm_length`), and whose denominator is
`fill false (tally d) ++ [true]`, of length `d + 1`.  Hence the actual
cell width is *exactly* `d + 6 * walshShiftDegree k ^ 2 * l + 3`, and at
the per-degree scale `walshScaledScale k l = 6 deg ^ 2 (l + 1) + 1` it is
at most `2 * walshScaledScale k l + 2`: linear in the scaled scale with
overhead `2`, no wire-scale polynomial.  Under the usual headroom
criterion it is at most `2 * k + 2`, matching the compact encoding of
slim22/price (`compactRowCoeff_width_le_k`). -/
namespace AdaptiveTape.NativeSite.AstraMint.WalshStrokeWidth
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits (Word phrase)
open OAI.Computability.NearSquareRoot.Space
open private momentPowerWord from AdaptiveWalshMomentWeights

variable {k : ℕ}

/-- The actual cell width of an emitted scaled coefficient: numerator
length plus denominator length plus one (the `short` width of
`AdaptiveWalshMomentFold`, spelled out). -/
def emittedCellWidth {k : ℕ} (d : ℕ) (l : Fin (walshRepairChecks k))
    (j : Fin (walshShiftCount k)) : ℕ :=
  (walshEmittedScaledCoeff d l j).1.2.length +
    (walshEmittedScaledCoeff d l j).2.length + 1

theorem momentPowerWord_length_sum (xs : List Word) (a : Word) :
    (momentPowerWord (xs, a)).length = a.length + (xs.map List.length).sum := by
  induction xs generalizing a with
  | nil => simp [momentPowerWord]
  | cons x xs ih =>
      change (momentPowerWord (xs, Carry.times0 (a, x))).length = _
      rw [ih, Carry.tm_length, List.map_cons, List.sum_cons]
      omega

theorem momentPowerWord_length_replicate (n : ℕ) (x a : Word) :
    (momentPowerWord (List.replicate n x, a)).length = a.length + n * x.length := by
  rw [momentPowerWord_length_sum, List.map_replicate, List.sum_replicate, smul_eq_mul]

/-- The packed shift tag has length `6 * deg ^ 2`. -/
theorem packedRowTag_length (j : Fin (walshShiftCount k)) :
    (walshPackedRowTag k j).length = 6 * walshShiftDegree k ^ 2 := by
  unfold walshPackedRowTag walshShiftMoment
  rw [Bits.phrase_length]
  ring

/-- **Exact width of the actual emitted scaled coefficient.**  Numerator:
`1 + l * (6 deg ^ 2)` (the initial `[true]` times the tag `l` times, each
multiplication resizing to the sum of lengths); denominator: `d + 1`;
plus the width tag `1`. -/
theorem emittedCellWidth_eq (d : ℕ) (l : Fin (walshRepairChecks k))
    (j : Fin (walshShiftCount k)) :
    emittedCellWidth d l j = d + 6 * walshShiftDegree k ^ 2 * l.val + 3 := by
  have hnum : (walshEmittedScaledCoeff d l j).1.2.length =
      1 + l.val * (6 * walshShiftDegree k ^ 2) := by
    have h : (walshEmittedScaledCoeff d l j).1.2 =
        momentPowerWord (List.replicate l.val (walshPackedRowTag k j), [true]) := by
      rw [walshEmittedScaledCoeff, walshDyadicMomentWeight, walshMomentWeight, fill_eq,
        tally_length]
    rw [h, momentPowerWord_length_replicate, packedRowTag_length]
    simp
  have hden : (walshEmittedScaledCoeff d l j).2.length = d + 1 := by
    rw [walshEmittedScaledCoeff, walshDyadicMomentWeight, walshMomentWeight]
    simp [fill_eq, tally_length]
  unfold emittedCellWidth
  rw [hnum, hden]
  ring

/-- **The per-degree cell width is linear in the per-degree scale.**
At `d = walshScaledScale k l = 6 deg ^ 2 (l + 1) + 1`, the exact width
`d + 6 deg ^ 2 * l + 3` is at most `2 * walshScaledScale k l + 2`, since
`6 deg ^ 2 * l ≤ walshScaledScale k l - 1`.  No wire-scale polynomial,
no headroom criterion needed. -/
theorem emittedCellWidth_perDegree_le (l : Fin (walshRepairChecks k))
    (j : Fin (walshShiftCount k)) :
    emittedCellWidth (walshScaledScale k l.val) l j ≤
      2 * walshScaledScale k l.val + 2 := by
  rw [emittedCellWidth_eq]
  have hsplit : walshScaledScale k l.val =
      6 * walshShiftDegree k ^ 2 * l.val + (6 * walshShiftDegree k ^ 2 + 1) := by
    unfold walshScaledScale; ring
  rw [hsplit]
  omega

/-- Under the headroom criterion the actual per-degree emitted width is
at most `2 * k + 2` (the scaled scale itself is at most `k - 1`). -/
theorem emittedCellWidth_perDegree_le_k
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (l : Fin (walshRepairChecks k)) (j : Fin (walshShiftCount k)) :
    emittedCellWidth (walshScaledScale k l.val) l j ≤ 2 * k + 2 := by
  have hsmall : walshScaledScale k l.val + 1 ≤ k := by
    have hmul : 6 * walshShiftDegree k ^ 2 * (l.val + 1) ≤
        6 * walshShiftDegree k ^ 2 * walshRepairChecks k :=
      Nat.mul_le_mul_left _ l.isLt
    have h : walshScaledScale k l.val + 1 ≤
        6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
          6 * walshShiftDegree k ^ 2 := by
      unfold walshScaledScale
      have h2 : 1 ≤ 6 * walshShiftDegree k ^ 2 := by
        have h := two_le_shiftDegree k; nlinarith
      omega
    exact h.trans hcrit
  exact (emittedCellWidth_perDegree_le l j).trans (by omega)

#print axioms emittedCellWidth_eq
#print axioms emittedCellWidth_perDegree_le
#print axioms emittedCellWidth_perDegree_le_k

end AdaptiveTape.NativeSite.AstraMint.WalshStrokeWidth
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
