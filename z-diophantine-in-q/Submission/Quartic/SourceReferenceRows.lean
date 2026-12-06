/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceReferenceData

/-! Exact binding of the corrected compressed reference chart to the source rows. -/
namespace Quartic
noncomputable section

private theorem pair_add (a b c d : ℚ) :
    sourcePair a b + sourcePair c d = sourcePair (a+c) (b+d) := by
  unfold sourcePair
  push_cast
  ring

private theorem pair_mul (a b c d : ℚ) :
    sourcePair a b * sourcePair c d = sourcePair (a*c + 2*b*d) (a*d+b*c) := by
  unfold sourcePair
  calc
    _ = (algebraMap ℚ SourceField a) * (algebraMap ℚ SourceField c) +
        ((algebraMap ℚ SourceField a) * (algebraMap ℚ SourceField d) +
          (algebraMap ℚ SourceField b) * (algebraMap ℚ SourceField c)) * sourceRho +
        (algebraMap ℚ SourceField b) * (algebraMap ℚ SourceField d) * sourceRho ^ 2 := by ring
    _ = _ := by rw [sourceRho_sq]; push_cast; norm_num; ring

private theorem pair_zero (a b : ℚ) : sourcePair a b = 0 ↔ a = 0 ∧ b = 0 := by
  have h : sourcePair a b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
    unfold sourcePair
    rw [← Algebra.smul_def]
    exact sourceField_chart_ne_zero_iff a b
  constructor
  · intro hz
    exact ⟨Classical.byContradiction fun ha => (h.mpr (Or.inl ha)) hz,
      Classical.byContradiction fun hb => (h.mpr (Or.inr hb)) hz⟩
  · rintro ⟨rfl, rfl⟩
    simp [sourcePair]

def sourceRefF (x : Fin 258 → ℚ) : SourceField := sourcePair (x 80) (x 81)
def sourceRefS (x : Fin 258 → ℚ) : SourceField := sourcePair (x 82) (x 83)
def sourceRefB (x : Fin 258 → ℚ) : SourceField := sourcePair (x 129) (2 * x 130)
def sourceRefW (x : Fin 258 → ℚ) : SourceField := sourcePair (x 84) (2 * x 85)
def sourceRefT (x : Fin 258 → ℚ) : SourceField := sourcePair (x 54) (x 55)

theorem sourceRefWL_eq (f S B w T : SourceField) :
    sourceRefWL f S B w T = sourceRefM f S B w T * w + sourceRefL f S B w T := by
  unfold sourceRefWL sourceRefM sourceRefL
  ring

set_option maxHeartbeats 800000 in
private theorem refQ1_pair (c : ℚ) (x : Fin 258 → ℚ) :
    sourceRefQ1 (sourceRefF x) (sourceRefS x) (sourceRefB x) (sourceRefW x) (sourceRefT x) =
      sourcePair (tableEval c x (sourceRowAt 16) / 402282898)
        (tableEval c x (sourceRowAt 17) / (-804565796)) := by
  rw [show sourceRowAt 16 = sourceRefRaw17 from rfl,
    show sourceRowAt 17 = sourceRefRaw18 from rfl]
  simp only [sourceRefQ1, sourceRefF, sourceRefS, sourceRefT, pair_add, pair_mul]
  congr 1 <;> simp [sourceRefRaw17, sourceRefRaw18, tableEval, keyEval] <;> ring

set_option maxHeartbeats 800000 in
private theorem refWL_pair (c : ℚ) (x : Fin 258 → ℚ) :
    sourceRefWL (sourceRefF x) (sourceRefS x) (sourceRefB x) (sourceRefW x) (sourceRefT x) =
      sourcePair (tableEval c x (sourceRowAt 18) / (-1723051656304506319706496064))
        (tableEval c x (sourceRowAt 19) / (-1723051656304506319706496064)) := by
  rw [show sourceRowAt 18 = sourceRefRaw19 from rfl,
    show sourceRowAt 19 = sourceRefRaw20 from rfl]
  simp only [sourceRefWL, sourceRefF, sourceRefS, sourceRefB, sourceRefW, sourceRefT,
    pair_add, pair_mul]
  congr 1 <;> simp [sourceRefRaw19, sourceRefRaw20, tableEval, keyEval] <;> ring

set_option maxHeartbeats 800000 in
private theorem refQ3_pair (c : ℚ) (x : Fin 258 → ℚ) :
    sourceRefQ3 (sourceRefF x) (sourceRefS x) (sourceRefB x) (sourceRefW x) (sourceRefT x) =
      sourcePair (tableEval c x (sourceRowAt 20) / 658952)
        (tableEval c x (sourceRowAt 21) / 658952) := by
  rw [show sourceRowAt 20 = sourceRefRaw21 from rfl,
    show sourceRowAt 21 = sourceRefRaw22 from rfl]
  simp only [sourceRefQ3, sourceRefF, sourceRefS, sourceRefB, sourceRefT, pair_add, pair_mul]
  congr 1 <;> simp [sourceRefRaw21, sourceRefRaw22, tableEval, keyEval] <;> ring

private theorem refB_pair (c : ℚ) (x : Fin 258 → ℚ) :
    sourceRefF x ^ 2 - sourceRefB x =
      sourcePair (tableEval c x (sourceRowAt 65)) (2 * tableEval c x (sourceRowAt 66)) := by
  rw [show sourceRowAt 65 = sourceRefRaw66 from rfl,
    show sourceRowAt 66 = sourceRefRaw67 from rfl]
  have hn (a b : ℚ) : -sourcePair a b = sourcePair (-a) (-b) := by
    unfold sourcePair
    push_cast
    ring
  rw [sourceRefF, sourceRefB, sourcePair_sq, sub_eq_add_neg, hn, pair_add]
  congr 1 <;> simp [sourceRefRaw66, sourceRefRaw67, tableEval, keyEval] <;> ring

/-- Each source pair vanishes iff its corrected field equation holds. In
particular this is independent of the remaining source rows. -/
theorem sourceReferenceRows_iff (c : ℚ) (x : Fin 258 → ℚ) :
    ((tableEval c x (sourceRowAt 16) = 0 ∧ tableEval c x (sourceRowAt 17) = 0) ∧
     (tableEval c x (sourceRowAt 18) = 0 ∧ tableEval c x (sourceRowAt 19) = 0) ∧
     (tableEval c x (sourceRowAt 20) = 0 ∧ tableEval c x (sourceRowAt 21) = 0) ∧
     (tableEval c x (sourceRowAt 65) = 0 ∧ tableEval c x (sourceRowAt 66) = 0)) ↔
    (sourceRefQ1 (sourceRefF x) (sourceRefS x) (sourceRefB x) (sourceRefW x) (sourceRefT x) = 0 ∧
     sourceRefWL (sourceRefF x) (sourceRefS x) (sourceRefB x) (sourceRefW x) (sourceRefT x) = 0 ∧
     sourceRefQ3 (sourceRefF x) (sourceRefS x) (sourceRefB x) (sourceRefW x) (sourceRefT x) = 0 ∧
     sourceRefF x ^ 2 = sourceRefB x) := by
  have hB : sourceRefF x ^ 2 = sourceRefB x ↔ sourceRefF x ^ 2 - sourceRefB x = 0 :=
    sub_eq_zero.symm
  rw [hB, refQ1_pair c x, refWL_pair c x, refQ3_pair c x, refB_pair c x]
  norm_num [pair_zero]

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
