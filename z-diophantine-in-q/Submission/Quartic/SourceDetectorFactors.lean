/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorProduct
import Quartic.SourceLocalFactor

/-! Literal cleared factor equations for all three detectors. The four
vectors describe shared comparison data; they do not depend on the detector. -/
namespace Quartic.Detector
noncomputable section
open RawRows

abbrev ratMap := algebraMap ℚ SourceField

def deepPair (x : Fin 258 → ℚ) (k : Fin 4) : ℚ × ℚ :=
  ![(x 247, x 248), (x 249, x 250), (x 251, x 252), (x 253, x 254)] k

def middlePair (x : Fin 258 → ℚ) (k : Fin 4) : ℚ × ℚ :=
  ![(x 186, x 187), (x 121, 2 * x 122), (x 119, 2 * x 120), (x 117, 2 * x 118)] k

def lowPair (x : Fin 258 → ℚ) (k : Fin 4) : ℚ × ℚ :=
  ![(x 129, 2 * x 130), (x 84, -(2 * x 85)), (x 188, x 189), (x 123, 2 * x 124)] k

def altPair (x : Fin 258 → ℚ) (k : Fin 4) : ℚ × ℚ :=
  ![(x 86, -(2 * x 87)), (x 88, -(2 * x 89)), (x 90, -(2 * x 91)), (x 92, -(2 * x 93))] k

private def pair (a : ℚ × ℚ) : SourceField := sourcePair a.1 a.2

def clearingFourth (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := ![x 143 ^ 2, x 156 ^ 2, x 226] i

def storedFifth (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := ![x 255, x 256, x 257] i

def clearingCoeff (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := ![x 143, x 156, x 226] i

private theorem pair_factor (s e f a b t : ℚ) (D M L R : ℚ × ℚ)
    (he : s * e = t + a * D.1 + b * M.1 + f * L.1 + (R.1 ^ 2 + 2 * R.2 ^ 2))
    (g : ℚ) (hg : s * g = a * D.2 + b * M.2 + f * L.2 + 2 * (R.1 * R.2)) :
    ratMap s * sourcePair e g =
      ratMap t + ratMap a * pair D + ratMap b * pair M + ratMap f * pair L + pair R ^ 2 := by
  simp only [pair]
  rw [sourcePair_sq]
  simp only [sourcePair, map_add, map_mul, map_pow, map_ofNat]
  have he' := congrArg ratMap he
  have hg' := congrArg ratMap hg
  simp only [map_add, map_mul, map_pow, map_ofNat] at he' hg'
  linear_combination he' + sourceRho * hg'

local macro "read_factor" : tactic => `(tactic|
  simp [deepPair, middlePair, lowPair, altPair, clearingFourth, storedFifth,
    inverseWeight, inverseWeightSq, clearingCoeff])

/-- Each of the 24 factor component rows, without dropping a scale or sign. -/
theorem clearedFactor_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3) (k : Fin 4) :
    ratMap (clearingCoeff x i) * storedFactor x i k = ratMap (clearingFourth x i) +
      ratMap (storedFifth x i) * pair (deepPair x k) +
      ratMap (inverseWeight x i) * pair (middlePair x k) +
      ratMap (inverseWeightSq x i) * pair (lowPair x k) + pair (altPair x k) ^ 2 := by
  fin_cases i <;> fin_cases k
  · exact pair_factor _ _ _ _ _ _ _ _ _ _ (by read_factor; linear_combination -row161 h) _
      (by read_factor; linear_combination row162 h)
  · exact pair_factor _ _ _ _ _ _ _ _ _ _ (by read_factor; linear_combination -row163 h) _
      (by read_factor; linear_combination row164 h)
  · exact pair_factor _ _ _ _ _ _ _ _ _ _ (by read_factor; linear_combination -row165 h) _
      (by read_factor; linear_combination row166 h)
  · exact pair_factor _ _ _ _ _ _ _ _ _ _ (by read_factor; linear_combination -row167 h) _
      (by read_factor; linear_combination row168 h)
  · exact pair_factor _ _ _ _ _ _ _ _ _ _ (by read_factor; linear_combination -row175 h) _
      (by read_factor; linear_combination row176 h)
  · exact pair_factor _ _ _ _ _ _ _ _ _ _ (by read_factor; linear_combination -row177 h) _
      (by read_factor; linear_combination row178 h)
  · exact pair_factor _ _ _ _ _ _ _ _ _ _ (by read_factor; linear_combination -row179 h) _
      (by read_factor; linear_combination row180 h)
  · exact pair_factor _ _ _ _ _ _ _ _ _ _ (by read_factor; linear_combination -row181 h) _
      (by read_factor; linear_combination row182 h)
  · exact pair_factor _ _ _ _ _ _ _ _ _ _ (by read_factor; linear_combination -row206 h) _
      (by read_factor; linear_combination row207 h)
  · exact pair_factor _ _ _ _ _ _ _ _ _ _ (by read_factor; linear_combination -row208 h) _
      (by read_factor; linear_combination row209 h)
  · exact pair_factor _ _ _ _ _ _ _ _ _ _ (by read_factor; linear_combination -row210 h) _
      (by read_factor; linear_combination row211 h)
  · exact pair_factor _ _ _ _ _ _ _ _ _ _ (by read_factor; linear_combination -row212 h) _
      (by read_factor; linear_combination row213 h)

def sharedDeepScale (x : Fin 258 → ℚ) : ℚ := x 142 * x 155 ^ 2

private theorem clearingFourth_eq {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3) :
    clearingFourth x i = inverseWeight x i ^ 4 := by
  have hs := (inverseWeights_of_oldRows h i).2
  have hh : clearingFourth x i = inverseWeightSq x i ^ 2 := by
    fin_cases i
    · rfl
    · rfl
    · change x 226 = x 225 ^ 2
      linear_combination -row204 h
  rw [hh, ← hs]
  ring

private theorem clearingCoeff_mul_factorScale (x : Fin 258 → ℚ) (i : Fin 3) :
    clearingCoeff x i * factorScale x i = clearingFourth x i := by
  fin_cases i <;> simp [clearingCoeff, factorScale, clearingFourth, pow_two]

private theorem storedFifth_eq {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3) :
    storedFifth x i = q x i ^ 5 * sharedDeepScale x := by
  have hq := (inverseWeights_of_oldRows h i).1
  have hsq := (inverseWeights_of_oldRows h i).2
  have hf := clearingFourth_eq h i
  have h₁ : x 154 * x 155 = 1 := (inverseWeights_of_oldRows h 1).1
  have h₁sq : x 155 ^ 2 = x 156 := (inverseWeights_of_oldRows h 1).2
  have hu : x 155 ≠ 0 := by intro he; rw [he, mul_zero] at h₁; norm_num at h₁
  fin_cases i
  · let Q := q x 0
    have hi : Q * x 142 = 1 := hq
    have hsi : x 142 ^ 2 = x 143 := hsq
    have hf₀ : x 142 ≠ 0 := by intro he; rw [he, mul_zero] at hi; norm_num at hi
    have hr : Q * x 155 = x 141 := div_mul_cancel₀ _ hu
    change x 255 = Q ^ 5 * (x 142 * x 155 ^ 2)
    apply mul_left_cancel₀ (show x 143 ≠ 0 from hsi ▸ pow_ne_zero _ hf₀)
    calc
      x 143 * x 255 = x 141 ^ 2 := by linear_combination -row228 h
      _ = Q ^ 2 * x 155 ^ 2 := by rw [← hr, mul_pow]
      _ = (Q * x 142) ^ 3 * (Q ^ 2 * x 155 ^ 2) := by rw [hi, one_pow, one_mul]
      _ = _ := by rw [← hsi]; ring
  · change x 256 = x 154 ^ 5 * (x 142 * x 155 ^ 2)
    apply mul_left_cancel₀ (show x 156 ≠ 0 from h₁sq ▸ pow_ne_zero _ hu)
    calc
      x 156 * x 256 = x 142 * x 154 := by linear_combination -row229 h
      _ = (x 154 * x 155) ^ 4 * (x 142 * x 154) := by rw [h₁, one_pow, one_mul]
      _ = _ := by rw [← h₁sq]; ring
  · let Q := q x 2
    have hi : Q * x 224 = 1 := hq
    have hfi : x 226 = x 224 ^ 4 := hf
    have hi₀ : x 224 ≠ 0 := by intro he; rw [he, mul_zero] at hi; norm_num at hi
    have hv : x 156 ≠ 0 := h₁sq ▸ pow_ne_zero _ hu
    have hr : Q * x 156 = x 223 := div_mul_cancel₀ _ hv
    change x 257 = Q ^ 5 * (x 142 * x 155 ^ 2)
    apply mul_left_cancel₀ (show x 226 ≠ 0 from hfi.symm ▸ pow_ne_zero _ hi₀)
    calc
      x 226 * x 257 = x 142 * x 223 := by linear_combination -row230 h
      _ = (Q * x 224) ^ 4 * (x 142 * (Q * x 156)) := by rw [hi, one_pow, one_mul, hr]
      _ = _ := by rw [hfi, ← h₁sq]; ring

/-- Exact shared power identities needed to interpret the cleared rows.
The paired entries are deliberately distinguished from the elliptic values. -/
structure TestPowers (x : Fin 258 → ℚ) (DH I G : SourceField)
    (C A : Fin 4 → SourceField) (B : Fin 5 → SourceField) : Prop where
  deep : ∀ k : Fin 4, ratMap (sharedDeepScale x) * pair (deepPair x k) =
    ![C 1 ^ 4, G ^ 4, C 2 ^ 4, C 3 ^ 4] k
  middle : ∀ k : Fin 4, pair (middlePair x k) = ![C 0 ^ 4, A 2 ^ 2, A 1 ^ 2, A 0 ^ 2] k
  low : ∀ k : Fin 4, pair (lowPair x k) = ![DH ^ 2, B 0 ^ 2, I ^ 4, A 3 ^ 2] k
  alt : ∀ k : Fin 4, pair (altPair x k) = ![B 1 ^ 2, B 2 ^ 2, B 3 ^ 2, B 4 ^ 2] k

private theorem factor_algebra {s q f a T X Y Z V : SourceField}
    (hq : q * s = 1) (ha : a ≠ 0) (hf : a * f = s ^ 4)
    (h : a * T = s ^ 4 + q ^ 5 * X + s * Y + s ^ 2 * Z + V ^ 2) :
    T = f * (1 + q ^ 9 * X + q ^ 3 * Y + q ^ 2 * Z + q ^ 4 * V ^ 2) := by
  apply mul_left_cancel₀ ha
  rw [h, ← mul_assoc, hf]
  calc
    _ = s ^ 4 + (q * s) ^ 4 * (q ^ 5 * X) + (q * s) ^ 3 * (s * Y) +
      (q * s) ^ 2 * (s ^ 2 * Z) + (q * s) ^ 4 * V ^ 2 := by rw [hq]; ring
    _ = _ := by ring

/-- Match the four scaled factors to the v21 local test, assuming only the
shared identities on comparison powers. All inverse and fifth powers are
read from the exact balanced rows, not assumed. -/
theorem storedFactor_eq_testTerms {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    {DH I G : SourceField} {C A : Fin 4 → SourceField} {B : Fin 5 → SourceField}
    (hP : TestPowers x DH I G C A B) (k : Fin 4) :
    storedFactor x i k = ratMap (factorScale x i) *
      (∑ j, sourceTestTerms (ratMap (q x i)) DH I G C A B k j) := by
  obtain ⟨hq, hsq⟩ := inverseWeights_of_oldRows h i
  have hq' : ratMap (q x i) * ratMap (inverseWeight x i) = 1 := by
    rw [← map_mul, hq, map_one]
  have hp : ratMap (clearingCoeff x i) * ratMap (factorScale x i) = ratMap (inverseWeight x i) ^ 4 := by
    rw [← map_mul, clearingCoeff_mul_factorScale, clearingFourth_eq h i, map_pow]
  have ha : ratMap (clearingCoeff x i) ≠ 0 := by
    intro he
    rw [he, zero_mul] at hp
    have hs : ratMap (inverseWeight x i) ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hq'
      exact zero_ne_one hq'
    exact (pow_ne_zero 4 hs) hp.symm
  have ht := clearedFactor_of_oldRows h i k
  rw [clearingFourth_eq h i, storedFifth_eq h i, ← hsq, map_mul, map_pow, map_pow,
    map_pow, mul_assoc (ratMap (q x i) ^ 5), hP.deep, hP.middle, hP.low, hP.alt] at ht
  have he := factor_algebra hq' ha hp ht
  fin_cases k <;>
    simpa [sourceTestTerms, sourceFactorTerms, Fin.sum_univ_succ, add_assoc,
      show ∀ b : SourceField, (b ^ 2) ^ 2 = b ^ 4 from fun b => by rw [← pow_mul]] using he

end
end Quartic.Detector
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
