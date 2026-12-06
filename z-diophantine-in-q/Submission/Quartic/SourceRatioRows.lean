/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceReferenceRows

/-! The eight direct ratios of the four translated numerator charts. -/
namespace Quartic
noncomputable section

namespace SourcePair

theorem add (a b c d : ℚ) :
    sourcePair a b + sourcePair c d = sourcePair (a+c) (b+d) := by
  unfold sourcePair
  push_cast
  ring

theorem sub (a b c d : ℚ) :
    sourcePair a b - sourcePair c d = sourcePair (a-c) (b-d) := by
  unfold sourcePair
  push_cast
  ring

theorem mul (a b c d : ℚ) :
    sourcePair a b * sourcePair c d = sourcePair (a*c + 2*b*d) (a*d+b*c) := by
  unfold sourcePair
  calc
    _ = (algebraMap ℚ SourceField a) * (algebraMap ℚ SourceField c) +
        ((algebraMap ℚ SourceField a) * (algebraMap ℚ SourceField d) +
          (algebraMap ℚ SourceField b) * (algebraMap ℚ SourceField c)) * sourceRho +
        (algebraMap ℚ SourceField b) * (algebraMap ℚ SourceField d) * sourceRho ^ 2 := by ring
    _ = _ := by rw [sourceRho_sq]; push_cast; norm_num; ring

theorem eq_zero (a b : ℚ) : sourcePair a b = 0 ↔ a = 0 ∧ b = 0 := by
  have h : sourcePair a b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
    unfold sourcePair
    rw [← Algebra.smul_def]
    exact sourceField_chart_ne_zero_iff a b
  simpa only [not_or, not_ne_iff] using not_congr h

end SourcePair

namespace SourceComparison

def vi (k : Fin 4) (j : Fin 4) : Fin 258 := ⟨17 + 4 * k.val + j.val, by omega⟩
def qwk (k : Fin 4) (j : Fin 6) : Fin 258 := ⟨56 + 6 * k.val + j.val, by omega⟩
def ratios (k : Fin 4) (j : Fin 4) : Fin 258 := ⟨94 + 4 * k.val + j.val, by omega⟩

def V (x : Fin 258 → ℚ) (k : Fin 4) := sourcePair (x (vi k 0)) (x (vi k 1))
def I (x : Fin 258 → ℚ) (k : Fin 4) := sourcePair (x (vi k 2)) (x (vi k 3))
def Q (x : Fin 258 → ℚ) (k : Fin 4) := sourcePair (x (qwk k 0)) (x (qwk k 1))
def W (x : Fin 258 → ℚ) (k : Fin 4) := sourcePair (x (qwk k 2)) (x (qwk k 3))
def K (x : Fin 258 → ℚ) (k : Fin 4) := sourcePair (x (qwk k 4)) (x (qwk k 5))
def L (x : Fin 258 → ℚ) (k : Fin 4) := sourcePair (x (ratios k 0)) (x (ratios k 1))
/-- The direct alternate ratio, before any conjugation in the tests. -/
def LP (x : Fin 258 → ℚ) (k : Fin 4) := sourcePair (x (ratios k 2)) (x (ratios k 3))

def primaryRow (k : Fin 4) (j : Fin 2) : Fin 230 := ⟨38 + 2 * k.val + j.val, by omega⟩
def alternateRow (k : Fin 4) (j : Fin 2) : Fin 230 := ⟨24 + 4 * k.val + j.val, by omega⟩

private def primary₀ (k : Fin 4) : Raw 258 :=
  [(([vi k 0, 82], 0), 1), (([vi k 1, 83], 0), 2),
   (([vi k 2, ratios k 0], 0), -1), (([vi k 3, ratios k 1], 0), -2)]
private def primary₁ (k : Fin 4) : Raw 258 :=
  [(([vi k 0, 83], 0), 1), (([vi k 1, 82], 0), 1),
   (([vi k 2, ratios k 1], 0), -1), (([vi k 3, ratios k 0], 0), -1)]
private def alternate₀ (k : Fin 4) : Raw 258 :=
  [(([54, qwk k 0], 0), 1), (([55, qwk k 1], 0), 2),
   (([qwk k 4, ratios k 2], 0), -1), (([qwk k 5, ratios k 3], 0), -2)]
private def alternate₁ (k : Fin 4) : Raw 258 :=
  [(([54, qwk k 1], 0), 1), (([55, qwk k 0], 0), 1),
   (([qwk k 4, ratios k 3], 0), -1), (([qwk k 5, ratios k 2], 0), -1)]

private theorem primary_at₀ (k : Fin 4) : sourceRowAt (primaryRow k 0) = primary₀ k := by
  fin_cases k <;> rfl
private theorem primary_at₁ (k : Fin 4) : sourceRowAt (primaryRow k 1) = primary₁ k := by
  fin_cases k <;> rfl
private theorem alternate_at₀ (k : Fin 4) : sourceRowAt (alternateRow k 0) = alternate₀ k := by
  fin_cases k <;> rfl
private theorem alternate_at₁ (k : Fin 4) : sourceRowAt (alternateRow k 1) = alternate₁ k := by
  fin_cases k <;> rfl

theorem primary_rows_iff (c : ℚ) (x : Fin 258 → ℚ) (k : Fin 4) :
    (∀ j : Fin 2, tableEval c x (sourceRowAt (primaryRow k j)) = 0) ↔
      V x k * sourceRefS x = I x k * L x k := by
  have he : V x k * sourceRefS x - I x k * L x k =
      sourcePair (tableEval c x (sourceRowAt (primaryRow k 0)))
        (tableEval c x (sourceRowAt (primaryRow k 1))) := by
    rw [primary_at₀, primary_at₁]
    simp only [V, sourceRefS, I, L, SourcePair.mul, SourcePair.sub]
    congr 1 <;> simp [primary₀, primary₁, tableEval, keyEval] <;> ring
  rw [← sub_eq_zero, he, SourcePair.eq_zero]
  exact ⟨fun h => ⟨h 0, h 1⟩, fun h j => by fin_cases j; exact h.1; exact h.2⟩

theorem alternate_rows_iff (c : ℚ) (x : Fin 258 → ℚ) (k : Fin 4) :
    (∀ j : Fin 2, tableEval c x (sourceRowAt (alternateRow k j)) = 0) ↔
      Q x k * sourceRefT x = K x k * LP x k := by
  have he : sourceRefT x * Q x k - K x k * LP x k =
      sourcePair (tableEval c x (sourceRowAt (alternateRow k 0)))
        (tableEval c x (sourceRowAt (alternateRow k 1))) := by
    rw [alternate_at₀, alternate_at₁]
    simp only [sourceRefT, Q, K, LP, SourcePair.mul, SourcePair.sub]
    congr 1 <;> simp [alternate₀, alternate₁, tableEval, keyEval] <;> ring
  rw [mul_comm (Q x k), ← sub_eq_zero, he, SourcePair.eq_zero]
  exact ⟨fun h => ⟨h 0, h 1⟩, fun h j => by fin_cases j; exact h.1; exact h.2⟩

/-- The two ratios require only the certified denominators, not nonzero
numerators. This leaves both identity-point branches available. -/
theorem ratio_rows_iff (c : ℚ) (x : Fin 258 → ℚ) (k : Fin 4)
    (hi : I x k ≠ 0) (hk : K x k ≠ 0) :
    ((∀ j : Fin 2, tableEval c x (sourceRowAt (primaryRow k j)) = 0) ∧
     (∀ j : Fin 2, tableEval c x (sourceRowAt (alternateRow k j)) = 0)) ↔
    (L x k = V x k / I x k * sourceRefS x ∧ LP x k = Q x k / K x k * sourceRefT x) := by
  rw [primary_rows_iff, alternate_rows_iff]
  simp only [div_mul_eq_mul_div, eq_div_iff hi, eq_div_iff hk]
  rw [mul_comm (L x k), mul_comm (LP x k)]
  exact and_congr eq_comm eq_comm

end SourceComparison
end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
