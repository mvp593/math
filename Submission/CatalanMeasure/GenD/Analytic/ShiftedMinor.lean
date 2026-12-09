/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Analytic.ShiftedAtoms
public import Submission.CatalanMeasure.GenD.Analytic.MarkedMixedMajorant

@[expose] public section

namespace CatalanMeasure.GenD.Analytic

open CatalanMeasure.Parametric OAI.InternalCatalan Polynomial Finset Set Matrix

noncomputable section

def shiftedColFun (P : Parameters) (N : ℕ) {p : ℕ} (E : Fin p → ℕ) (i : Fin p) (s : ℝ) :=
  (shiftedFilter P N (E i) (1/4)).eval s

theorem shifted_mixed_le {P : Parameters} (hP : Admissible P) {N p m : ℕ}
    (hN : 0 < N) (hpm : p+m=P.n N)
    (E : Fin p → ℕ) (hE : Function.Injective E) (hEn : ∀ i, E i < P.n N)
    (x : Fin p → ℝ) (y : Fin m → ℝ) (s : Fin p → ℝ)
    (hx : ∀ i, x i ∈ Ioo (-1 : ℝ) 1) (hx0 : ∀ i, x i ≠ 0)
    (hy : ∀ j, y j ∈ Ioo (-1 : ℝ) 1) (hy0 : ∀ j, y j ≠ 0)
    (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) :
    |mixedDoubleWithAtoms (paramPinRowFun P N) (originalPolyAtoms P N y)
      (shiftedColFun P N E) paramPinKernel (realCoordinateInv ∘ x) s| ≤
      (∏ l, (1 + 3/4 * s l)) ^ m *
        (|(markedLaurentMatrix (P.g N)
          (fun i => Fin.append x y (Fin.cast hpm.symm i))
          (fun i => Fin.addCases (fun _ => false) (fun _ => true) (Fin.cast hpm.symm i))).det| *
          (∏ j, paramRowNodeWeight P N (y j)) * paramPinPrincipal P N x s) := by
  let B (l : Fin p) := s l^(P.b N) * (1-s l)^(P.q N)
  let Z := (∏ l, (1 + 3/4*s l))^m
  have hZ : 0 ≤ Z := pow_nonneg (prod_nonneg (fun i _ => by have := (hs i).1; positivity)) _
  have hb : 0 ≤ ∏ l, B l := prod_nonneg fun l _ => mul_nonneg (pow_nonneg (hs l).1.le _)
    (pow_nonneg (sub_nonneg.mpr (hs l).2.le) _)
  have h0 := original_poly_atoms_mixedDouble_le_of_vand hP hN hpm (fun j : Fin p => (j : ℕ))
    x y s hx hx0 hy hy0 hs (F := 1) (by change |(vandermonde s).det| ≤ _; rw [det_vandermonde, one_mul])
  rw [one_mul] at h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 hZ)
  have hV := shifted_minor_le s (1/4) (fun l => (hs l).1.le)
    (fun l => by linarith [(hs l).2]) E hE hEn
  rw [show P.n N - p = m by omega] at hV
  norm_num only [show (1-(1/4):ℝ) = 3/4 by norm_num] at hV
  have hA : Matrix.of (fun l i : Fin p => shiftedColFun P N E i (s l)) =
      Matrix.of (fun l i : Fin p => B l * (s l ^ E i * (1-1/4*s l)^(P.n N-1-E i))) := by
    ext l i
    simp only [B, shiftedColFun, shiftedFilter, Parametric.filteredColumn, of_apply, eval_mul,
      eval_pow, eval_X, eval_one, eval_C, eval_sub, pow_add]
    ring
  have hB : Matrix.of (fun l i : Fin p => paramPinColFun P N (fun j : Fin p => (j:ℕ)) i (s l)) =
      Matrix.of (fun l i : Fin p => B l * vandermonde s l i) := by
    ext l i
    simp only [paramPinColFun, B, Parametric.filteredColumn, of_apply, vandermonde_apply, eval_mul, eval_pow,
      eval_X, eval_sub, eval_one, pow_add]
    ring
  unfold mixedDoubleWithAtoms
  rw [hA, hB]
  have sc (M : Matrix (Fin p) (Fin p) ℝ) :
      |(Matrix.of fun l i => B l * M l i).det| = (∏ l, B l) * |M.det| := by
    rw [Matrix.det_mul_column, abs_mul, abs_of_nonneg hb]
  simp only [abs_mul]
  have hsc := sc (Matrix.of fun l i : Fin p => s l ^ E i * (1-1/4*s l)^(P.n N-1-E i))
  simp only [Matrix.of_apply] at hsc
  rw [hsc, sc (vandermonde s)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV hb)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by ring

/-- Shifted minors retain the full joint sheet-branch Vandermonde in the mixed-integrand
bound. This is the branch-preserving counterpart to `shifted_mixed_le`. -/
theorem shifted_mixed_le_sum_full_vandermonde {P : Parameters} (hP : Admissible P)
    {N p m : ℕ} (hN : 0 < N) (hpm : p + m = P.n N)
    (E : Fin p → ℕ) (hE : Function.Injective E) (hEn : ∀ i, E i < P.n N)
    (x : Fin p → ℝ) (y : Fin m → ℝ) (s : Fin p → ℝ)
    (hx : ∀ i, x i ∈ Ioo (-1 : ℝ) 1) (hx0 : ∀ i, x i ≠ 0)
    (hy : ∀ j, y j ∈ Ioo (-1 : ℝ) 1) (hy0 : ∀ j, y j ≠ 0)
    (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) :
    let z : Fin (P.n N) → ℝ := fun i => Fin.append x y (Fin.cast hpm.symm i)
    let marked : Fin (P.n N) → Bool := fun i =>
      Fin.addCases (fun _ => false) (fun _ => true) (Fin.cast hpm.symm i)
    |mixedDoubleWithAtoms (paramPinRowFun P N) (originalPolyAtoms P N y)
      (shiftedColFun P N E) paramPinKernel (realCoordinateInv ∘ x) s| ≤
      (∏ l, (1 + 3/4 * s l)) ^ m *
        ((∑ t : Fin (P.n N) → Bool,
          |∏ i, (if marked i then (1 / 2 : ℝ) else realSheetCoefficient (z i) (t i))| *
            (∏ i, |realSheetNode (z i) (t i) ^ (-(P.g N : ℤ))|) *
            |(Matrix.det (Matrix.vandermonde fun i => realSheetNode (z i) (t i)))|) *
          (∏ j, paramRowNodeWeight P N (y j)) * paramPinPrincipal P N x s) := by
  dsimp only
  let B (l : Fin p) := s l^(P.b N) * (1-s l)^(P.q N)
  let Z := (∏ l, (1 + 3/4*s l))^m
  have hZ : 0 ≤ Z := pow_nonneg (prod_nonneg (fun i _ => by have := (hs i).1; positivity)) _
  have hb : 0 ≤ ∏ l, B l := prod_nonneg fun l _ => mul_nonneg (pow_nonneg (hs l).1.le _)
    (pow_nonneg (sub_nonneg.mpr (hs l).2.le) _)
  have h0 := original_poly_atoms_mixedDouble_le_sum_full_vandermonde hP hN hpm
    (fun j : Fin p => (j : ℕ)) x y s hx hx0 hy hy0 hs (F := 1) (by norm_num)
    (by change |(vandermonde s).det| ≤ _; rw [det_vandermonde, one_mul])
  simp only [one_mul] at h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 hZ)
  have hV := shifted_minor_le s (1/4) (fun l => (hs l).1.le)
    (fun l => by linarith [(hs l).2]) E hE hEn
  rw [show P.n N - p = m by omega] at hV
  norm_num only [show (1-(1/4):ℝ) = 3/4 by norm_num] at hV
  have hA : Matrix.of (fun l i : Fin p => shiftedColFun P N E i (s l)) =
      Matrix.of (fun l i : Fin p => B l * (s l ^ E i * (1-1/4*s l)^(P.n N-1-E i))) := by
    ext l i
    simp only [B, shiftedColFun, shiftedFilter, Parametric.filteredColumn, of_apply, eval_mul,
      eval_pow, eval_X, eval_one, eval_C, eval_sub, pow_add]
    ring
  have hB : Matrix.of (fun l i : Fin p => paramPinColFun P N (fun j : Fin p => (j:ℕ)) i (s l)) =
      Matrix.of (fun l i => B l * vandermonde s l i) := by
    ext l i
    simp only [paramPinColFun, B, Parametric.filteredColumn, of_apply, vandermonde_apply, eval_mul, eval_pow,
      eval_X, eval_sub, eval_one, pow_add]
    ring
  unfold mixedDoubleWithAtoms
  rw [hA, hB]
  have sc (M : Matrix (Fin p) (Fin p) ℝ) :
      |(Matrix.of fun l i => B l * M l i).det| = (∏ l, B l) * |M.det| := by
    rw [Matrix.det_mul_column, abs_mul, abs_of_nonneg hb]
  simp only [abs_mul]
  have hsc := sc (Matrix.of fun l i : Fin p => s l ^ E i * (1-1/4*s l)^(P.n N-1-E i))
  simp only [Matrix.of_apply] at hsc
  rw [hsc, sc (vandermonde s)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV hb)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by ring

 theorem shifted_mixed_weight_le {P : Parameters} (hP : Admissible P)
    {N p m : ℕ} (hN : 0 < N) (hpm : p + m = P.n N)
    (E : Fin p → ℕ) (hE : Function.Injective E) (hEn : ∀ i, E i < P.n N)
    (x : Fin p → ℝ) (y : Fin m → ℝ) (s : Fin p → ℝ) (β : Fin m → ℝ)
    (hx : ∀ i, x i ∈ Ioo (-1 : ℝ) 1) (hx0 : ∀ i, x i ≠ 0)
    (hy : ∀ j, y j ∈ Ioo (-1 : ℝ) 1) (hy0 : ∀ j, y j ≠ 0)
    (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) {Q : Fin m → ℝ}
    (hweight : ∀ j, |(rowCommonFactor P N).eval (realCoordinateInv (y j))| * |β j| ≤ Q j) :
    |CatalanMeasure.mixedDoubleWithAtoms (paramPinRowFun P N) (originalPolyAtoms P N y)
      (shiftedColFun P N E) paramPinKernel (realCoordinateInv ∘ x) s| * (∏ j, |β j|) ≤
      (∏ l, (1 + 3/4 * s l)) ^ m * (markedSheetFree P N hpm x y s * ∏ j, Q j) := by
  let C := ∏ j, |(rowCommonFactor P N).eval (realCoordinateInv (y j))|
  have hc (j : Fin m) : 0 < |(rowCommonFactor P N).eval (realCoordinateInv (y j))| := by
    apply abs_pos.mpr
    apply rowCommonFactor_eval_ne_zero_of P N
    · unfold realCoordinateInv
      exact div_ne_zero (mul_ne_zero (by norm_num) (hy0 j)) (by positivity)
    · exact (sub_pos.mp (one_sub_realCoordinateInv_pos (hy j))).ne
  have hC : 0 < C := prod_pos fun j _ => hc j
  have hp : 0 ≤ markedSheetFree P N hpm x y s := by
    unfold markedSheetFree
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (abs_nonneg _)
        (prod_nonneg fun j _ => paramRowNodeWeight_nonneg P N (hy j)))
        (paramPinPrincipal_nonneg P N x s hx hs)
    · exact hC.le
  have hZ : 0 ≤ (∏ l, (1 + 3/4 * s l)) ^ m :=
    pow_nonneg (prod_nonneg fun l _ => by have := (hs l).1; positivity) _
  have hbase := shifted_mixed_le hP hN hpm E hE hEn x y s hx hx0 hy hy0 hs
  have hprod := prod_le_prod₀ (s := univ) (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (fun j _ => hweight j)
  rw [prod_mul_distrib] at hprod
  have heq : (markedSheetFree P N hpm x y s) * C =
      |(markedLaurentMatrix (P.g N)
        (fun i => Fin.append x y (Fin.cast hpm.symm i))
        (fun i => Fin.addCases (fun _ => false) (fun _ => true) (Fin.cast hpm.symm i))).det| *
        (∏ j, paramRowNodeWeight P N (y j)) * paramPinPrincipal P N x s := by
    exact div_mul_cancel₀ _ hC.ne'
  rw [← heq] at hbase
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hbase (prod_nonneg fun j _ => abs_nonneg _)
    _ = _ := by exact mul_assoc _ _ _ |>.trans (congrArg _ (mul_assoc _ _ _))
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hp) hZ

end
end CatalanMeasure.GenD.Analytic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
