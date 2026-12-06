/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceBasicCharts
import Quartic.SourceDetectorTraceRows
import Quartic.SourceDetectorFactorData
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp

/-! The stored detector coordinates use two distinct scales. This module
checks the scale on the product and cancels it from the two trace equations. -/
namespace Quartic.Detector
noncomputable section

open RawRows
open scoped BigOperators

private theorem pair_scale (s a b : ℚ) :
    algebraMap ℚ SourceField s * sourcePair a b = sourcePair (s * a) (s * b) := by
  simp only [sourcePair, map_mul]
  ring

private theorem pair_mul (a b c d : ℚ) :
    sourcePair a b * sourcePair c d = sourcePair (a * c + 2 * b * d) (a * d + b * c) := by
  simp only [sourcePair, map_add, map_mul, map_ofNat]
  linear_combination (algebraMap ℚ SourceField b * algebraMap ℚ SourceField d) * sourceRho_sq

private theorem pair_product {s a b c d e f : ℚ}
    (h₁ : s * e = a * c + 2 * b * d) (h₂ : s * f = a * d + b * c) :
    algebraMap ℚ SourceField s * sourcePair e f = sourcePair a b * sourcePair c d := by
  rw [pair_scale, pair_mul, h₁, h₂]

/-- Scale on the stored factors and on both intermediate products. -/
def factorScale (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := ![x 143, x 156, 1] i

/-- Scale on `W` and its norm-over-trace coordinate. -/
def traceScale (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := ![x 143, x 156, x 155] i

def physicalW₀ (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := w₀ x i / traceScale x i

def physicalW₁ (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := w₁ x i / traceScale x i

def physicalTau (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := τ x i / traceScale x i

def physicalPole (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := b x i / traceScale x i ^ 2

def storedFactor (x : Fin 258 → ℚ) (i : Fin 3) (k : Fin 4) : SourceField :=
  (![![sourcePair (x 190) (x 191), sourcePair (x 192) (x 193),
        sourcePair (x 194) (x 195), sourcePair (x 196) (x 197)],
      ![sourcePair (x 202) (x 203), sourcePair (x 204) (x 205),
        sourcePair (x 206) (x 207), sourcePair (x 208) (x 209)],
      ![sourcePair (x 235) (x 236), sourcePair (x 237) (x 238),
        sourcePair (x 239) (x 240), sourcePair (x 241) (x 242)]] i) k

private def midProduct₁ (x : Fin 258 → ℚ) (i : Fin 3) : SourceField :=
  ![sourcePair (x 198) (x 199), sourcePair (x 210) (x 211), sourcePair (x 243) (x 244)] i

private def midProduct₂ (x : Fin 258 → ℚ) (i : Fin 3) : SourceField :=
  ![sourcePair (x 200) (x 201), sourcePair (x 212) (x 213), sourcePair (x 245) (x 246)] i

private def lastScale (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := ![x 143, x 156, x 154] i

local macro "reduce_product" : tactic => `(tactic| simp [factorScale, lastScale, w₀, w₁])

private theorem productRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3) :
    algebraMap ℚ SourceField (factorScale x i) * midProduct₁ x i =
      storedFactor x i 0 * storedFactor x i 1 ∧
    algebraMap ℚ SourceField (factorScale x i) * midProduct₂ x i =
      storedFactor x i 2 * midProduct₁ x i ∧
    algebraMap ℚ SourceField (lastScale x i) * sourcePair (w₀ x i) (w₁ x i) =
      storedFactor x i 3 * midProduct₂ x i := by
  fin_cases i
  · exact ⟨pair_product (by reduce_product; linear_combination row169 h)
        (by reduce_product; linear_combination row170 h),
      pair_product (by reduce_product; linear_combination row171 h)
        (by reduce_product; linear_combination row172 h),
      pair_product (by reduce_product; linear_combination row173 h)
        (by reduce_product; linear_combination row174 h)⟩
  · exact ⟨pair_product (by reduce_product; linear_combination row183 h)
        (by reduce_product; linear_combination row184 h),
      pair_product (by reduce_product; linear_combination row185 h)
        (by reduce_product; linear_combination row186 h),
      pair_product (by reduce_product; linear_combination row187 h)
        (by reduce_product; linear_combination row188 h)⟩
  · exact ⟨pair_product (by reduce_product; linear_combination -row214 h)
        (by reduce_product; linear_combination -row215 h),
      pair_product (by reduce_product; linear_combination -row216 h)
        (by reduce_product; linear_combination -row217 h),
      pair_product (by reduce_product; linear_combination row218 h)
        (by reduce_product; linear_combination row219 h)⟩

private theorem inverseWeightSq_ne_zero {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3) :
    inverseWeightSq x i ≠ 0 := by
  obtain ⟨hi, hs⟩ := inverseWeights_of_oldRows h i
  rw [← hs]
  apply pow_ne_zero
  intro he
  rw [he, mul_zero] at hi
  norm_num at hi

theorem traceScale_ne_zero {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3) :
    traceScale x i ≠ 0 := by
  fin_cases i
  · exact inverseWeightSq_ne_zero h 0
  · exact inverseWeightSq_ne_zero h 1
  · have hi := (inverseWeights_of_oldRows h 1).1
    change x 154 * x 155 = 1 at hi
    change x 155 ≠ 0
    intro he
    rw [he, mul_zero] at hi
    norm_num at hi

private theorem factorScale_ne_zero {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3) :
    factorScale x i ≠ 0 := by
  fin_cases i
  · exact inverseWeightSq_ne_zero h 0
  · exact inverseWeightSq_ne_zero h 1
  · exact one_ne_zero

private theorem scale_relation {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3) :
    lastScale x i * traceScale x i = factorScale x i ^ 2 := by
  fin_cases i
  · exact (pow_two _).symm
  · exact (pow_two _).symm
  · change x 154 * x 155 = (1 : ℚ) ^ 2
    have hi : x 154 * x 155 = 1 := (inverseWeights_of_oldRows h 1).1
    simpa only [one_pow] using hi

/-- Any four unscaled factors satisfying the stated individual scale equations
have product exactly the physical trace value, including the third detector. -/
theorem physicalProduct_of_scaledFactors {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    (i : Fin 3) (T : Fin 4 → SourceField)
    (hT : ∀ k, storedFactor x i k = algebraMap ℚ SourceField (factorScale x i) * T k) :
    (∏ k, T k) = sourcePair (physicalW₀ x i) (physicalW₁ x i) := by
  let m := algebraMap ℚ SourceField
  let s := m (factorScale x i)
  let t := m (traceScale x i)
  let r := m (lastScale x i)
  let W := sourcePair (w₀ x i) (w₁ x i)
  obtain ⟨h₁, h₂, h₃⟩ := productRows h i
  change s * midProduct₁ x i = _ at h₁
  change s * midProduct₂ x i = _ at h₂
  change r * W = _ at h₃
  simp only [hT] at h₁ h₂ h₃
  change _ = (s * T 0) * (s * T 1) at h₁
  change _ = (s * T 2) * midProduct₁ x i at h₂
  change _ = (s * T 3) * midProduct₂ x i at h₃
  have hrt : r * t = s ^ 2 := by
    dsimp [r, t, s]
    rw [← map_mul, ← map_pow, scale_relation h i]
  have hs : s ≠ 0 := by
    change m (factorScale x i) ≠ 0
    rw [← map_zero m, m.injective.ne_iff]
    exact factorScale_ne_zero h i
  have ht : t ≠ 0 := by
    change m (traceScale x i) ≠ 0
    rw [← map_zero m, m.injective.ne_iff]
    exact traceScale_ne_zero h i
  have hmid₁ : midProduct₁ x i = s * (T 0 * T 1) := by
    apply mul_left_cancel₀ hs
    linear_combination h₁
  have hmid₂ : midProduct₂ x i = s * (T 2 * (T 0 * T 1)) := by
    rw [hmid₁] at h₂
    apply mul_left_cancel₀ hs
    linear_combination h₂
  have hW : W = t * (T 3 * (T 2 * (T 0 * T 1))) := by
    rw [hmid₂] at h₃
    have hr : r ≠ 0 := by intro he; rw [he, zero_mul] at hrt; exact (pow_ne_zero 2 hs) hrt.symm
    apply mul_left_cancel₀ hr
    linear_combination h₃ - (T 3 * (T 2 * (T 0 * T 1))) * hrt
  apply mul_left_cancel₀ ht
  change t * (∏ k, T k) = m (traceScale x i) * _
  rw [pair_scale, Fin.prod_univ_four]
  have hu := traceScale_ne_zero h i
  simp only [physicalW₀, physicalW₁, mul_comm (traceScale x i), div_mul_cancel₀ _ hu]
  change _ = W
  rw [hW]
  ring

/-- Cancellation of the trace scale in both normalized equations. -/
theorem physicalTrace_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3) :
    DetectorTraceRows (q x i) (physicalPole x i) (physicalW₀ x i) (physicalW₁ x i) (physicalTau x i) := by
  obtain ⟨hq, ht, hb⟩ := trace_of_oldRows h i
  have hs := traceScale_ne_zero h i
  refine ⟨hq, ?_, ?_⟩
  · unfold physicalW₀ physicalW₁ physicalTau
    field_simp
    linear_combination ht
  · unfold physicalPole physicalTau
    calc
      _ = ((1 + q x i) * b x i) / traceScale x i ^ 2 := by ring
      _ = _ := by rw [hb, div_pow]; ring

end
end Quartic.Detector
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
