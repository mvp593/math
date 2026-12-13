/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRectangleWeights
import AdaptiveHermiteTapeArithmetic

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Bits (Word)

private theorem walshNumeratorBound (m s : ℕ) (hs : s ≤ m) (j : ℕ) :
    ((walshRectangleNumerators (2 * m) s).getD j 0).natAbs ≤ (4 * m + 1) ^ s := by
  induction s generalizing j with
  | zero =>
    cases j <;> simp [walshRectangleNumerators]
  | succ s ih =>
    by_cases hj : j < s + 2
    · rw [walshRectangleNumerators, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, dite_eq_left hj, Option.getD_some]
      let a : ℤ := 2 * (s + 1 : ℤ) - ((2 * m : ℕ) : ℤ) + j
      let row := walshRectangleNumerators (2 * m) s
      change (a * row.getD j 0 + (j : ℤ) * row.getD (j - 1) 0).natAbs ≤ _
      have ha : a.natAbs ≤ 2 * m := by
        dsimp only [a]
        omega
      have hprev (i : ℕ) : (row.getD i 0).natAbs ≤ (4 * m + 1) ^ s :=
        ih (Nat.le_of_succ_le hs) i
      calc
        _ ≤ (a * row.getD j 0).natAbs + ((j : ℤ) * row.getD (j - 1) 0).natAbs :=
          Int.natAbs_add_le ..
        _ ≤ (2 * m + j) * (4 * m + 1) ^ s := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.add_mul]
          exact Nat.add_le_add (Nat.mul_le_mul ha (hprev j))
            (Nat.mul_le_mul_left j (hprev (j - 1)))
        _ ≤ (4 * m + 1) ^ s.succ := by
          rw [pow_succ, Nat.mul_comm ((4 * m + 1) ^ s)]
          exact Nat.mul_le_mul_right _ (by omega)
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp only [walshRectangleNumerators_length]; omega)]
      exact Nat.zero_le _

private theorem walshDistanceNumeratorBound (m s d : ℕ) (hs : s ≤ m) (hd : d ≤ 2 * m) :
    (walshDistanceNumerator d s).natAbs ≤ (4 * m + 1) ^ s := by
  induction s with
  | zero => simp [walshDistanceNumerator]
  | succ s ih =>
    rw [walshDistanceNumerator, Int.natAbs_mul, pow_succ]
    have hstep : (2 * (s + 1 : ℤ) - d).natAbs ≤ 4 * m + 1 := by omega
    exact Nat.mul_le_mul (ih (Nat.le_of_succ_le hs)) hstep

private theorem walshDenominatorBound (m s : ℕ) (hs : s ≤ m) :
    walshRectangleDenominator s ≤ (4 * m + 1) ^ s := by
  induction s with
  | zero => simp [walshRectangleDenominator]
  | succ s ih =>
    rw [walshRectangleDenominator, pow_succ]
    exact Nat.mul_le_mul (ih (Nat.le_of_succ_le hs)) (by omega)

/-- Both parts of each coefficient use this many magnitude bits. -/
def walshRectangleWordWidth (m : ℕ) : ℕ :=
  Nat.clog 2 (4 * m + 1) * m + 1

private theorem walshRectangleBound_lt (m : ℕ) :
    (4 * m + 1) ^ m < 2 ^ walshRectangleWordWidth m := by
  have h := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (4 * m + 1)) m
  rw [← pow_mul] at h
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))

private def walshPackFraction (width : ℕ) (a : ℤ) (d : ℕ) : HermiteFraction :=
  ((decide (a < 0), Bits.phrase width a.natAbs), Bits.phrase width d)

private theorem walshPackFraction_spec {width : ℕ} {a : ℤ} {d : ℕ}
    (ha : a.natAbs < 2 ^ width) (hd : d < 2 ^ width) (hp : 0 < d) :
    hermiteFractionValue (walshPackFraction width a d) = (a : ℚ) / (d : ℚ) ∧
      hermiteFractionValid (walshPackFraction width a d) := by
  have hwhole : Grid.whole (walshPackFraction width a d).1 = a := by
    change Grid.tag (decide (a < 0)) * (Bits.value (Bits.phrase width a.natAbs) : ℤ) = a
    rw [Bits.value_phrase ha, Int.natCast_natAbs]
    by_cases h : a < 0
    · simp [Grid.tag, h, abs_of_neg h]
    · simp [Grid.tag, h, abs_of_nonneg (le_of_not_gt h)]
  unfold hermiteFractionValue hermiteFractionValid
  rw [hwhole]
  change (a : ℚ) / (Bits.value (Bits.phrase width d) : ℚ) = (a : ℚ) / (d : ℚ) ∧
    0 < Bits.value (Bits.phrase width d)
  rw [Bits.value_phrase hd]
  exact ⟨rfl, hp⟩

def walshChargedCoefficientWord (m : ℕ) (j : Fin (m + 1)) : HermiteFraction :=
  walshPackFraction (walshRectangleWordWidth m) ((walshRectangleNumerators (2 * m) m).getD j.val 0)
    (walshRectangleDenominator m)

def walshFreeCoefficientWord (m d : ℕ) : HermiteFraction :=
  walshPackFraction (walshRectangleWordWidth m) (-walshDistanceNumerator d m)
    (walshRectangleDenominator m)

theorem walshChargedCoefficientWord_spec (m : ℕ) (j : Fin (m + 1)) :
    hermiteFractionValue (walshChargedCoefficientWord m j) = walshRectangleWeight m j ∧
      hermiteFractionValid (walshChargedCoefficientWord m j) := by
  have h := walshRectangleBound_lt m
  exact walshPackFraction_spec ((walshNumeratorBound m m le_rfl j).trans_lt h)
    ((walshDenominatorBound m m le_rfl).trans_lt h) (walshRectangleDenominator_pos m)

theorem walshFreeCoefficientWord_spec (m d : ℕ) (hd : d ≤ 2 * m) :
    hermiteFractionValue (walshFreeCoefficientWord m d) = walshFreeRectangleWeight m d ∧
      hermiteFractionValid (walshFreeCoefficientWord m d) := by
  have h := walshRectangleBound_lt m
  have hn := (walshDistanceNumeratorBound m m d le_rfl hd).trans_lt h
  simpa only [walshFreeCoefficientWord, walshFreeRectangleWeight, Int.cast_neg, neg_div] using
    (walshPackFraction_spec (a := -walshDistanceNumerator d m)
      (by simpa only [Int.natAbs_neg] using hn)
      ((walshDenominatorBound m m le_rfl).trans_lt h) (walshRectangleDenominator_pos m))

theorem walshChargedCoefficientWord_width (m : ℕ) (j : Fin (m + 1)) :
    (walshChargedCoefficientWord m j).1.2.length + (walshChargedCoefficientWord m j).2.length + 1 =
      2 * walshRectangleWordWidth m + 1 := by
  simp only [walshChargedCoefficientWord, walshPackFraction, Bits.phrase_length]
  omega

theorem walshFreeCoefficientWord_width (m d : ℕ) :
    (walshFreeCoefficientWord m d).1.2.length + (walshFreeCoefficientWord m d).2.length + 1 =
      2 * walshRectangleWordWidth m + 1 := by
  simp only [walshFreeCoefficientWord, walshPackFraction, Bits.phrase_length]
  omega

#print axioms walshChargedCoefficientWord_spec
#print axioms walshFreeCoefficientWord_spec

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
