/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMinor

namespace AdaptiveTape.StrokeMinor
open Matrix OAI.Computability.NearSquareRoot.Interchange
noncomputable section
variable {L K : Type} [Field K] {n : ℕ} (A : Matrix L L K) (c : MinorROM.Code L K n)

/-- The two `submatrix` projections of the reconstruction error `T`
agree with those of `A` precisely because of the two-sided inverse
identities for the selected minor.  First the row projection, which
uses only `Sound`, i.e. `M * middle = 1` for `M = A.submatrix c.row c.col`. -/
theorem Sound.rows (h : Sound A c) (i : Fin n) (y : L) :
    residual A c (c.row i) y = 0 := by
  have hm : A.submatrix c.row c.col * c.middle = 1 := h
  have hT : (A.submatrix id c.col * c.middle * A.submatrix c.row id).submatrix
        c.row id = A.submatrix c.row id := by
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    simp only [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp,
      Matrix.submatrix_id_id]
    rw [hm, Matrix.one_mul]
  have hentry := congrFun (congrFun hT i) y
  simp only [Matrix.submatrix_apply, id_eq] at hentry
  unfold residual
  simp only [Matrix.sub_apply]
  rw [hentry, sub_self]

/-- The column projection, using the commuted inverse identity
`middle * M = 1` (square matrices over a field are Dedekind-finite). -/
theorem Sound.cols (h : Sound A c) (x : L) (j : Fin n) :
    residual A c x (c.col j) = 0 := by
  have hm : A.submatrix c.row c.col * c.middle = 1 := h
  have hm2 : c.middle * A.submatrix c.row c.col = 1 :=
    mul_eq_one_comm.mp hm
  have hT : (A.submatrix id c.col * c.middle * A.submatrix c.row id).submatrix
        id c.col = A.submatrix id c.col := by
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    simp only [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp,
      Matrix.submatrix_id_id]
    rw [Matrix.mul_assoc, hm2, Matrix.mul_one]
  have hentry := congrFun (congrFun hT x) j
  simp only [Matrix.submatrix_apply, id_eq] at hentry
  unfold residual
  simp only [Matrix.sub_apply]
  rw [hentry, sub_self]

/-- From `Sound`, the selected minor `M` and `c.middle` are two-sided
inverses of each other.  Hence the rows of `M` are pairwise distinct
(otherwise two rows of `1 = M * middle` would coincide) and the
columns of `M` are pairwise distinct (otherwise two columns of
`1 = middle * M` would coincide); consequently `c.row` and `c.col`
are injective. -/
theorem Sound.injective (h : Sound A c) :
    Function.Injective c.row ∧ Function.Injective c.col := by
  have hm : A.submatrix c.row c.col * c.middle = 1 := h
  have hm2 : c.middle * A.submatrix c.row c.col = 1 :=
    mul_eq_one_comm.mp hm
  constructor
  · intro i j hij
    by_contra hne
    have hrow : ∀ k, (A.submatrix c.row c.col) i k = (A.submatrix c.row c.col) j k := by
      intro k
      simp only [Matrix.submatrix_apply, hij]
    have h1 : (1 : Matrix (Fin n) (Fin n) K) i i = (1 : Matrix (Fin n) (Fin n) K) j i := by
      rw [← hm]
      simp only [Matrix.mul_apply, hrow]
    rw [Matrix.one_apply_eq, Matrix.one_apply_ne] at h1
    · exact one_ne_zero h1
    · exact fun hji => hne hji.symm
  · intro i j hij
    by_contra hne
    have hcol : ∀ k, (A.submatrix c.row c.col) k i = (A.submatrix c.row c.col) k j := by
      intro k
      simp only [Matrix.submatrix_apply, hij]
    have h1 : (1 : Matrix (Fin n) (Fin n) K) i i = (1 : Matrix (Fin n) (Fin n) K) i j := by
      rw [← hm2]
      simp only [Matrix.mul_apply, hcol]
    rw [Matrix.one_apply_eq, Matrix.one_apply_ne hne] at h1
    exact one_ne_zero h1

#print axioms Sound.rows
#print axioms Sound.cols
#print axioms Sound.injective
end
end AdaptiveTape.StrokeMinor
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
