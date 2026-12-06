/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorFactors
import Quartic.SourceComparisonAlgebra
import Quartic.SourceCurveTransport
import Quartic.SourceDetectorPowerData

namespace Quartic.Detector
noncomputable section
open RawRows

/-- The plain parameter difference with the conjugation in the second ratio. -/
def comparisonDifference (x : Fin 258 → ℚ) (k : Fin 4) : SourceField :=
  SourceComparison.L x k - sourcePair (x (SourceComparison.ratios k 2))
    (-x (SourceComparison.ratios k 3))

/-- The input comparison uses the stored square of the input. -/
def inputDifference (x : Fin 258 → ℚ) : SourceField :=
  sourcePair (x 94 - (51 * x 110 + 2504)) (x 95)

/-- Center the shared Lucas value after undoing its detector weight. -/
def centeredLucas (x : Fin 258 → ℚ) : SourceField :=
  ratMap (x 155) * sourcePair (x 115) (2 * x 116) - 1

private theorem scale_pair (s a b : ℚ) :
    ratMap s * sourcePair a b = sourcePair (s * a) (s * b) := by
  simp only [sourcePair, map_mul]
  ring

private theorem sq_eq_scaled (a b r u s : ℚ)
    (hr : a ^ 2 + 2 * b ^ 2 = s * r) (hu : 2 * (a * b) = s * u) :
    sourcePair a b ^ 2 = ratMap s * sourcePair r u := by
  rw [sourcePair_sq, scale_pair, hr, hu]

private theorem fourth_eq_sq_sq (a : SourceField) : a ^ 4 = (a ^ 2) ^ 2 := by ring

private theorem fourth_eq_scaled {a r u : SourceField} {s t : ℚ}
    (ha : a ^ 2 = ratMap s * r) (hr : r ^ 2 = ratMap t * u) :
    a ^ 4 = ratMap (t * s ^ 2) * u := by
  rw [fourth_eq_sq_sq, ha, mul_pow, hr, map_mul, map_pow]
  ring

private theorem comparisonDifference_pair (x : Fin 258 → ℚ) (k : Fin 4) :
    comparisonDifference x k = sourcePair
      (x (SourceComparison.ratios k 0) - x (SourceComparison.ratios k 2))
      (x (SourceComparison.ratios k 1) + x (SourceComparison.ratios k 3)) := by
  rw [comparisonDifference, SourceComparison.L, SourcePair.sub, sub_neg_eq_add]

/-- The first plain difference is handled by the intermediate square with no scale. -/
theorem firstDifference_fourth_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    comparisonDifference x 0 ^ 4 = sourcePair (x 186) (x 187) := by
  rw [fourth_eq_sq_sq, comparisonDifference_pair]
  change (sourcePair (x 94 - x 96) (x 95 + x 97) ^ 2) ^ 2 = _
  have he : sourcePair (x 94 - x 96) (x 95 + x 97) ^ 2 = sourcePair (x 125) (2 * x 126) := by
    rw [sourcePair_sq]
    congr 1
    · linear_combination row62 h
    · linear_combination 2 * row63 h
  rw [he, sourcePair_sq]
  congr 1
  · linear_combination row157 h
  · linear_combination row158 h

/-- The amplified input rows encode the shift from `2501` to `2504`. -/
theorem inputDifference_fourth_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    inputDifference x ^ 4 = sourcePair (x 188) (x 189) := by
  let a := x 94 - (51 * x 110 + 2501)
  let b := x 95
  have he : sourcePair a b ^ 2 = sourcePair (x 127) (2 * x 128) := by
    rw [sourcePair_sq]
    congr 1 <;> dsimp only [a, b]
    · linear_combination row64 h
    · linear_combination 2 * row65 h
  have hs : inputDifference x ^ 2 =
      sourcePair (x 127 - 6 * a + 9) (2 * x 128 - 6 * b) := by
    have ho : (3 : SourceField) = sourcePair 3 0 := by norm_num [sourcePair]
    have hh : inputDifference x = sourcePair a b - 3 := by
      rw [ho, SourcePair.sub]
      unfold inputDifference a b
      congr 1 <;> ring
    rw [hh]
    calc
      _ = sourcePair a b ^ 2 - 6 * sourcePair a b + 3 ^ 2 := by ring
      _ = _ := by
        rw [he]
        have hn : (6 : SourceField) = ratMap 6 := by norm_num
        have h9 : (3 : SourceField) ^ 2 = sourcePair 9 0 := by norm_num [sourcePair]
        rw [hn, h9, scale_pair, SourcePair.sub, SourcePair.add]
        congr 1; ring
  rw [fourth_eq_sq_sq, hs, sourcePair_sq]
  congr 1 <;> dsimp only [a, b]
  · linear_combination row159 h
  · linear_combination row160 h

/-- Squaring the three weighted difference squares gives the exact deep
comparison data, retaining the common denominator. -/
theorem deeperDifferences_fourth_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    (comparisonDifference x 1 ^ 4 = ratMap (sharedDeepScale x) * sourcePair (x 247) (x 248)) ∧
    (comparisonDifference x 2 ^ 4 = ratMap (sharedDeepScale x) * sourcePair (x 251) (x 252)) ∧
    (comparisonDifference x 3 ^ 4 = ratMap (sharedDeepScale x) * sourcePair (x 253) (x 254)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply fourth_eq_scaled (r := sourcePair (x 131) (2 * x 132)) (s := x 155) (t := x 142)
    · rw [comparisonDifference_pair]
      change sourcePair (x 98 - x 100) (x 99 + x 101) ^ 2 = _
      exact sq_eq_scaled _ _ _ _ _ (by linear_combination row68 h)
        (by linear_combination 2 * row69 h)
    · exact sq_eq_scaled _ _ _ _ _ (by linear_combination row220 h) (by linear_combination row221 h)
  · apply fourth_eq_scaled (r := sourcePair (x 133) (2 * x 134)) (s := x 155) (t := x 142)
    · rw [comparisonDifference_pair]
      change sourcePair (x 102 - x 104) (x 103 + x 105) ^ 2 = _
      exact sq_eq_scaled _ _ _ _ _ (by linear_combination row70 h)
        (by linear_combination 2 * row71 h)
    · exact sq_eq_scaled _ _ _ _ _ (by linear_combination row224 h) (by linear_combination row225 h)
  · apply fourth_eq_scaled (r := sourcePair (x 135) (2 * x 136)) (s := x 155) (t := x 142)
    · rw [comparisonDifference_pair]
      change sourcePair (x 106 - x 108) (x 107 + x 109) ^ 2 = _
      exact sq_eq_scaled _ _ _ _ _ (by linear_combination row72 h)
        (by linear_combination 2 * row73 h)
    · exact sq_eq_scaled _ _ _ _ _ (by linear_combination row226 h) (by linear_combination row227 h)

/-- The two eliminated Lucas squares preserve the center and give its fourth power. -/
theorem centeredLucas_fourth_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    centeredLucas x ^ 4 = ratMap (sharedDeepScale x) * sourcePair (x 249) (x 250) := by
  let T := sourcePair (x 115) (2 * x 116)
  let U := sourcePair (x 137) (4 * x 138)
  let J := sourcePair (2 * x 115 - x 137 - x 154) (4 * x 116 - 4 * x 138)
  have ht : T ^ 2 = ratMap (x 154) * U :=
    sq_eq_scaled _ _ _ _ _ (by linear_combination row74 h) (by linear_combination 4 * row75 h)
  have hj : J ^ 2 = ratMap (x 142) * sourcePair (x 249) (x 250) :=
    sq_eq_scaled _ _ _ _ _ (by linear_combination row222 h) (by linear_combination row223 h)
  have hJ : J = 2 * T - U - ratMap (x 154) := by
    have h2 : (2 : SourceField) = ratMap 2 := by norm_num
    have hx : ratMap (x 154) = sourcePair (x 154) 0 := by simp [sourcePair]
    rw [h2, hx]
    dsimp only [T, U, J]
    rw [scale_pair, SourcePair.sub, SourcePair.sub]
    congr 1; ring
  have h1 : ratMap (x 155) * ratMap (x 154) = 1 := by
    rw [mul_comm, ← map_mul]
    exact ((congrArg ratMap (show x 154 * x 155 = 1 from
      (inverseWeights_of_oldRows h 1).1)).trans (map_one _))
  have he : centeredLucas x ^ 2 = ratMap (x 155) * (-J) := by
    change (ratMap (x 155) * T - 1) ^ 2 = _
    rw [hJ]
    calc
      _ = ratMap (x 155) ^ 2 * T ^ 2 - 2 * (ratMap (x 155) * T) + 1 := by ring
      _ = _ := by
        rw [ht, show ratMap (x 155) ^ 2 * (ratMap (x 154) * U) = ratMap (x 155) * U by
          calc
            _ = ratMap (x 155) * ((ratMap (x 155) * ratMap (x 154)) * U) := by ring
            _ = _ := by rw [h1, one_mul]]
        rw [mul_neg, mul_sub, mul_sub, h1]
        ring
  exact fourth_eq_scaled he (by simpa only [neg_sq] using hj)

/-- The simple shifted expression is exactly the input test, with no
inference about integrality of the input. -/
theorem inputDifference_eq_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    inputDifference x = SourceComparison.L x 0 - ratMap (51 * x 0 ^ 2 + 2504) := by
  have he : x 110 = x 0 ^ 2 := by linear_combination -row47 h
  have hq (a : ℚ) : ratMap a = sourcePair a 0 := by simp [sourcePair]
  rw [inputDifference, hq, SourceComparison.L, SourcePair.sub, he, sub_zero]
  rfl

/-- The weighted Lucas rows represent the unweighted quadratic gap test. -/
theorem centeredLucas_eq_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    let L := SourceComparison.L x
    centeredLucas x = L 2 ^ 2 - L 1 * (L 1 - 2) * L 2 * L 3 + (L 1 - 2) ^ 2 * L 3 ^ 2 - 1 := by
  let T := sourcePair (x 98) (x 99)
  let V := sourcePair (x 102) (x 103)
  let W := sourcePair (x 106) (x 107)
  let C := sourcePair (x 111) (x 112)
  let A := sourcePair (x 113) (x 114)
  have hC : T * W = C := by
    dsimp only [T, W, C]
    rw [SourcePair.mul]
    congr 1
    · linear_combination row48 h
    · linear_combination row49 h
  have hA : T * V = A := by
    dsimp only [T, V, A]
    rw [SourcePair.mul]
    congr 1
    · linear_combination row50 h
    · linear_combination row51 h
  have h2 : (2 : SourceField) = ratMap 2 := by norm_num
  have hF : V ^ 2 + (2 * W - C) ^ 2 + (2 * W - C) * A =
      ratMap (x 155) * sourcePair (x 115) (2 * x 116) := by
    rw [h2]
    dsimp only [V, W, C, A]
    rw [scale_pair, SourcePair.sub, sourcePair_sq, sourcePair_sq, SourcePair.mul,
      SourcePair.add, SourcePair.add, scale_pair]
    congr 1
    · linear_combination row52 h
    · linear_combination row53 h
  change _ = V ^ 2 - T * (T - 2) * V * W + (T - 2) ^ 2 * W ^ 2 - 1
  rw [centeredLucas, ← hF, ← hA, ← hC]
  ring

/-- The Galois involution on the source presentation. -/
def sourceConjugate : SourceField →+* SourceField :=
  sourceFieldEquiv.toRingHom.comp ((starRingEnd ZInQ.K0).comp sourceFieldEquiv.symm.toRingHom)

@[simp] theorem sourceConjugate_pair (a b : ℚ) :
    sourceConjugate (sourcePair a b) = sourcePair a (-b) := by
  have hm (a b : ℚ) : sourceFieldEquiv (⟨a, b⟩ : ZInQ.K0) = sourcePair a b := by
    change a • (1 : SourceField) + b • sourceRho = _
    simp [sourcePair, Algebra.smul_def]
  rw [← hm, ← hm]
  change sourceFieldEquiv (star (sourceFieldEquiv.symm (sourceFieldEquiv ⟨a, b⟩))) = _
  rw [sourceFieldEquiv.symm_apply_apply, ZInQ.K0.star_eq']

/-- Primary and alternate reciprocal abscissas. Both include infinity,
where the scalar `r` (respectively `g`) is zero. -/
def primaryReciprocal (x : Fin 258 → ℚ) (k : Fin 4) : SourceField :=
  (SourceComparison.V x k / (sourceBasicChart x k).H) ^ 2

def alternateReciprocal (x : Fin 258 → ℚ) (k : Fin 4) : SourceField :=
  (SourceComparison.Q x k / (sourceBasicChart x k).H) ^ 2

def primarySq (x : Fin 258 → ℚ) (k : Fin 4) : SourceField :=
  sourcePair (x ⟨117 + 2 * k.val, by omega⟩) (2 * x ⟨118 + 2 * k.val, by omega⟩)

private theorem primarySq_raw {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (k : Fin 4) :
    SourceComparison.I x k ^ 2 = (sourceBasicChart x k).X * (1 - sourceD * primarySq x k) := by
  have hd : sourceD = sourcePair 11 (-6) := by
    unfold sourceD sourcePair
    push_cast
    norm_num
    ring
  have ho : (1 : SourceField) = sourcePair 1 0 := by simp [sourcePair]
  fin_cases k
  · change sourcePair (x 19) (x 20) ^ 2 = sourcePair (((1 : ℤ) : ℚ) * x 46) (2 * x 47) * (1 - sourceD * sourcePair (x 117) (2 * x 118))
    rw [Int.cast_one, one_mul, hd, ho, sourcePair_sq, SourcePair.mul, SourcePair.sub, SourcePair.mul]
    congr 1
    · linear_combination row54 h
    · linear_combination 2 * row55 h
  · change sourcePair (x 23) (x 24) ^ 2 = sourcePair (((1 : ℤ) : ℚ) * x 48) (2 * x 49) * (1 - sourceD * sourcePair (x 119) (2 * x 120))
    rw [Int.cast_one, one_mul, hd, ho, sourcePair_sq, SourcePair.mul, SourcePair.sub, SourcePair.mul]
    congr 1
    · linear_combination row56 h
    · linear_combination 2 * row57 h
  · change sourcePair (x 27) (x 28) ^ 2 = sourcePair (((2 : ℤ) : ℚ) * x 50) (2 * x 51) * (1 - sourceD * sourcePair (x 121) (2 * x 122))
    rw [Int.cast_ofNat, hd, ho, sourcePair_sq, SourcePair.mul, SourcePair.sub, SourcePair.mul]
    congr 1
    · linear_combination row58 h
    · linear_combination 2 * row59 h
  · change sourcePair (x 31) (x 32) ^ 2 = sourcePair (((1 : ℤ) : ℚ) * x 52) (2 * x 53) * (1 - sourceD * sourcePair (x 123) (2 * x 124))
    rw [Int.cast_one, one_mul, hd, ho, sourcePair_sq, SourcePair.mul, SourcePair.sub, SourcePair.mul]
    congr 1
    · linear_combination row60 h
    · linear_combination 2 * row61 h

theorem primarySq_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (k : Fin 4) :
    primarySq x k = primaryReciprocal x k ^ 2 := by
  let p := sourceBasicChart x k
  have hp := sourceBasicChart_valid c x h k
  have he := (SourceComparison.reciprocal_of_oldRows c x h k).1.first
  change (SourceComparison.I x k / p.H) ^ 2 + sourceD * (SourceComparison.V x k / p.H) ^ 4 = 1 at he
  have hr := primarySq_raw h k
  change _ = p.X * _ at hr
  have hj : (SourceComparison.I x k / p.H) ^ 2 = 1 - sourceD * primarySq x k := by
    have hX : p.X ≠ 0 := hp.h_sq ▸ pow_ne_zero 2 hp.h_ne_zero
    rw [div_pow, hp.h_sq, hr, mul_comm p.X, mul_div_cancel_right₀ _ hX]
  rw [hj] at he
  have hd : sourceD ≠ 0 := sourceD_ne_zero
  rw [primaryReciprocal, ← fourth_eq_sq_sq]
  apply mul_left_cancel₀ hd
  linear_combination -he

/-- Pure row algebra for every shared power in the local detector. The two
reference reciprocals are supplied by the already checked reference chart. -/
theorem testPowers_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} {g : SourceField} (h : OldRows c x)
    (hg : sourceRefW x = g ^ 2) :
    TestPowers x (sourceRefF x) (inputDifference x) (centeredLucas x) (comparisonDifference x)
      (primaryReciprocal x)
      (Fin.cases (sourceConjugate g) (fun k => sourceConjugate (alternateReciprocal x k))) := by
  have hr := (oldRows_iff_indexed c x).mp h
  have hF := ((sourceReferenceRows_iff c x).mp ⟨⟨hr 16, hr 17⟩, ⟨hr 18, hr 19⟩,
    ⟨hr 20, hr 21⟩, ⟨hr 65, hr 66⟩⟩).2.2.2
  have hA := primarySq_of_oldRows h
  have hB (k : Fin 4) : sourcePair (altPair x k).1 (altPair x k).2 =
      sourceConjugate (alternateReciprocal x k) ^ 2 := by
    rw [← map_pow, alternateReciprocal, ← fourth_eq_sq_sq,
      ← (SourceComparison.reciprocal_of_oldRows c x h k).2.2.2.1, SourceComparison.fSquare,
      sourceConjugate_pair]
    fin_cases k <;> rfl
  obtain ⟨h1, h2, h3⟩ := deeperDifferences_fourth_of_oldRows h
  constructor
  · intro k
    fin_cases k
    · exact h1.symm
    · exact (centeredLucas_fourth_of_oldRows h).symm
    · exact h2.symm
    · exact h3.symm
  · intro k
    fin_cases k
    · exact (firstDifference_fourth_of_oldRows h).symm
    · exact hA 2
    · exact hA 1
    · exact hA 0
  · intro k
    fin_cases k
    · exact hF.symm
    · change sourcePair (x 84) (-(2 * x 85)) = sourceConjugate g ^ 2
      rw [← map_pow, ← hg, sourceRefW, sourceConjugate_pair]
    · exact (inputDifference_fourth_of_oldRows h).symm
    · exact hA 3
  · intro k
    fin_cases k
    · exact hB 0
    · exact hB 1
    · exact hB 2
    · exact hB 3

end
end Quartic.Detector
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
