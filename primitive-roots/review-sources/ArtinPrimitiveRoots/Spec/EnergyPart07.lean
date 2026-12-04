import ArtinPrimitiveRoots.Spec.EnergyPart06

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
theorem energyAux_t2_h3_herm_action (F : Type) [Field F] [NumberField F]
    [IsTotallyComplex F] (g : SL(2,ℂ)) (z : H3) :
    herm (g • z) = (g : Matrix (Fin 2) (Fin 2) ℂ) * herm z * star (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  rcases G1_h3_basics (F := F) with ⟨_, _, _, hherm, _, _, _, _, _, _, _, _⟩
  exact hherm g z

theorem energyAux_t2_herm_pt_entries (x : ℂ) (y : ℝ) (hy : 0 < y) :
    herm (pt x y) 0 0 = ((Complex.normSq x / y + y : ℝ) : ℂ) ∧
    herm (pt x y) 0 1 = x / y ∧
    herm (pt x y) 1 0 = star x / y ∧
    herm (pt x y) 1 1 = ((1 / y : ℝ) : ℂ) := by
  have hsqrt : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  have hsqrt4 : Real.sqrt y ^ 4 = y ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsqrt]
  have hsqrtC : (Real.sqrt y : ℂ) ^ 2 = (y : ℂ) := by exact_mod_cast hsqrt
  have hsqrt4C : (Real.sqrt y : ℂ) ^ 4 = (y : ℂ) ^ 2 := by exact_mod_cast hsqrt4
  have hsqrt_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  constructor
  · simp only [pt, dif_pos hy]
    change (((ptMat x y hy : SL(2,ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
      star ((ptMat x y hy : SL(2,ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 = _
    simp [ptMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      Complex.normSq_eq_conj_mul_self]
    push_cast
    by_cases hx : x = 0
    · subst x
      exact (by simpa [pow_two] using hsqrtC)
    · have hstar : star x ≠ 0 := by simpa using hx
      field_simp [hsqrt_ne, hy.ne', hx, hstar]
      rw [hsqrt4C, hsqrtC]
      ring_nf
  constructor
  · simp only [pt, dif_pos hy]
    change (((ptMat x y hy : SL(2,ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
      star ((ptMat x y hy : SL(2,ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = _
    simp [ptMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    push_cast
    by_cases hx : x = 0
    · subst x
      simp
    · field_simp [hsqrt_ne, hy.ne', hx]
      exact hsqrtC.symm
  constructor
  · simp only [pt, dif_pos hy]
    change (((ptMat x y hy : SL(2,ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
      star ((ptMat x y hy : SL(2,ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 = _
    simp [ptMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    push_cast
    by_cases hx : x = 0
    · subst x
      simp
    · have hstar : star x ≠ 0 := by simpa using hx
      field_simp [hsqrt_ne, hy.ne', hstar]
      rw [hsqrtC]
      ring_nf
  · simp only [pt, dif_pos hy]
    change (((ptMat x y hy : SL(2,ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
      star ((ptMat x y hy : SL(2,ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 = _
    simp [ptMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    push_cast
    field_simp [hsqrt_ne, hy.ne']
    exact hsqrtC.symm

theorem energyAux_t2_horiz_action_pt (F : Type) [Field F] [NumberField F]
    [IsTotallyComplex F] (g : SL(2,ℂ)) (x : ℂ) (y : ℝ) (hy : 0 < y) :
    horiz (g • pt x y) =
      (((g 0 0 * x + g 0 1) * star (g 1 0 * x + g 1 1) +
        g 0 0 * star (g 1 0) * (y : ℂ) ^ 2) /
        (Complex.normSq (g 1 0 * x + g 1 1) + Complex.normSq (g 1 0) * y ^ 2 : ℝ) : ℂ) := by
  let den : ℝ := Complex.normSq (g 1 0 * x + g 1 1) + Complex.normSq (g 1 0) * y ^ 2
  have hden : den ≠ 0 := by
    intro hzero
    have hheight := (G1_h3_basics (F := F)).2.2.1 g x y hy
    have hpositive : 0 < height (g • pt x y) := by
      rw [height_eq_hyperbolicHeight]
      exact OAI.CubicEisenstein.hyperbolicHeight_pos _
    rw [hheight] at hpositive
    change 0 < y / den at hpositive
    rw [hzero] at hpositive
    simp at hpositive
  have hherm := energyAux_t2_h3_herm_action F g (pt x y)
  rcases energyAux_t2_herm_pt_entries x y hy with ⟨h00, h01, h10, h11⟩
  have hnormx : (Complex.normSq x : ℂ) = star x * x := by
    simpa [Complex.star_def] using (Complex.normSq_eq_conj_mul_self (z := x))
  have h01value :
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * herm (pt x y) *
          star (g : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 =
        ((g 0 0 * x + g 0 1) * star (g 1 0 * x + g 1 1) +
          g 0 0 * star (g 1 0) * (y : ℂ) ^ 2) / (y : ℂ) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h00, h01, h10, h11]
    push_cast
    simp only [Complex.star_def, map_add, map_mul]
    rw [hnormx]
    field_simp [hy.ne']
    simp only [starRingEnd_apply]
    ring
  have h11value :
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * herm (pt x y) *
          star (g : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 =
        ((Complex.normSq (g 1 0 * x + g 1 1) +
          Complex.normSq (g 1 0) * y ^ 2 : ℝ) : ℂ) / (y : ℂ) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h00, h01, h10, h11]
    push_cast
    simp only [Complex.star_def, map_add, map_mul, Complex.normSq_eq_conj_mul_self]
    field_simp [hy.ne']
    ring_nf
  rw [horiz, hherm, h01value, h11value]
  field_simp [den, hden, hy.ne']
  <;> ring_nf

theorem energyAux_t2_action_den_pos (F : Type) [Field F] [NumberField F]
    [IsTotallyComplex F] (g : SL(2,ℂ)) (x : ℂ) (y : ℝ) (hy : 0 < y) :
    0 < Complex.normSq (g 1 0 * x + g 1 1) + Complex.normSq (g 1 0) * y ^ 2 := by
  let d := Complex.normSq (g 1 0 * x + g 1 1) + Complex.normSq (g 1 0) * y ^ 2
  have hheight := (G1_h3_basics (F := F)).2.2.1 g x y hy
  have hpos : 0 < height (g • pt x y) := by
    rw [height_eq_hyperbolicHeight]
    exact OAI.CubicEisenstein.hyperbolicHeight_pos _
  rw [hheight] at hpos
  have hdne : d ≠ 0 := by
    intro hd
    change 0 < y / d at hpos
    rw [hd] at hpos
    simp at hpos
  have hdn : 0 ≤ d := by
    dsimp [d]
    exact add_nonneg (Complex.normSq_nonneg _)
      (mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))
  exact lt_of_le_of_ne hdn (Ne.symm hdne)


end ArtinPrimitiveRoots.A1.Spec
