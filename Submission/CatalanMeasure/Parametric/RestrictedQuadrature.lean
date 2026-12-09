/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module
public import Submission.CatalanMeasure.Parametric.CommonFactor
public import Submission.CatalanMeasure.Quadrature
@[expose] public section
namespace CatalanMeasure.Parametric
open Polynomial Finset
noncomputable section

def rowCommonFactor (P : Parameters) (N : ℕ) : ℝ[X] :=
  X^(P.A N) * (1-X)^(P.h N)

theorem rowResidual_interpolate {P : Parameters} (hP : Admissible P) {N : ℕ}
    (hN : 0<N) {J : ℕ} (hJ : P.n N-P.g N ≤ J) {τ : Fin J → ℝ}
    (hτ : Function.Injective τ) (r : ℕ) :
    OAI.InternalCatalan.realPoly (rowResidualP P N r) =
      ∑ a, C ((OAI.InternalCatalan.realPoly (rowResidualP P N r)).eval (τ a)) *
        OAI.InternalCatalan.quadBasis τ a := by
  have hd := rowResidualP_natDegree_le P N r
  have hg := two_g_lt_n hP hN
  have hdeg : (OAI.InternalCatalan.realPoly (rowResidualP P N r)).degree <
      (#(univ : Finset (Fin J)) : WithBot ℕ) := by
    rw [card_univ,Fintype.card_fin]
    have hn : (OAI.InternalCatalan.realPoly (rowResidualP P N r)).natDegree ≤
        P.n N-P.g N-1 := Polynomial.natDegree_map_le.trans hd
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show
      (OAI.InternalCatalan.realPoly (rowResidualP P N r)).natDegree < J by omega))
  have h := Lagrange.eq_interpolate (s := (univ : Finset (Fin J))) (v := τ)
    (fun x _ y _ hxy => hτ hxy) hdeg
  simpa only [Lagrange.interpolate_apply,OAI.InternalCatalan.quadBasis] using h

/-- Interpolation needs only n-g nodes after removing the shared row factor. -/
theorem rowP_restricted_interpolate {P : Parameters} (hP : Admissible P) {N r : ℕ}
    (hN : 0<N) (hr : r<P.n N) {J : ℕ} (hJ : P.n N-P.g N ≤ J)
    {τ : Fin J → ℝ} (hτ : Function.Injective τ) :
    OAI.InternalCatalan.realPoly (rowP P N r) =
      ∑ a, C ((OAI.InternalCatalan.realPoly (rowResidualP P N r)).eval (τ a)) *
        (rowCommonFactor P N * OAI.InternalCatalan.quadBasis τ a) := by
  rw [rowP_common_factor hP hN hr]
  unfold OAI.InternalCatalan.realPoly
  rw [Polynomial.map_mul]
  have hf : (X^(P.A N)*(1-X)^(P.h N) : ℤ[X]).map (Int.castRingHom ℝ) =
      rowCommonFactor P N := by simp [rowCommonFactor]
  rw [hf]
  change rowCommonFactor P N * OAI.InternalCatalan.realPoly (rowResidualP P N r) = _
  conv_lhs => rw [rowResidual_interpolate hP hN hJ hτ]
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [OAI.InternalCatalan.realPoly]
  ring

/-- Coefficientwise form of restricted interpolation. This is the row identity needed to turn
atom evaluations into coefficient rows before applying the mixed-Andréief determinant bridge. -/
theorem rowP_restricted_coeff_interpolate {P : Parameters} (hP : Admissible P)
    {N r : ℕ} (hN : 0 < N) (hr : r < P.n N) {J : ℕ}
    (hJ : P.n N - P.g N ≤ J) {τ : Fin J → ℝ}
    (hτ : Function.Injective τ) (k : ℕ) :
    (OAI.InternalCatalan.realPoly (rowP P N r)).coeff k =
      ∑ a, (OAI.InternalCatalan.realPoly (rowResidualP P N r)).eval (τ a) *
        (rowCommonFactor P N * OAI.InternalCatalan.quadBasis τ a).coeff k := by
  rw [rowP_restricted_interpolate hP hN hr hJ hτ]
  simp [coeff_C_mul]

/-- The coefficient vector of each selected `rowP` atom column is a mixture of the common
quadrature-basis coefficient vectors. This supplies the fixed-atom-column equation (`hV`) in the
mixed coefficient-determinant adapter. -/
theorem rowP_coeff_atom_column_decomp {P : Parameters} (hP : Admissible P)
    {N p m J : ℕ} (hN : 0 < N) (hpm : p + m = P.n N)
    (hJ : P.n N - P.g N ≤ J) (τ : Fin J → ℝ) (hτ : Function.Injective τ) :
    let U : Fin (p + m) → Fin J → ℝ := fun i a =>
      (OAI.InternalCatalan.realPoly
        (rowResidualP P N (Fin.cast hpm i).val)).eval (τ a)
    let W : Fin J → ℝ[X] := fun a => rowCommonFactor P N * OAI.InternalCatalan.quadBasis τ a
    let V : Fin (p + m) → Fin m → ℝ := fun r j =>
      (OAI.InternalCatalan.realPoly
        (rowP P N (Fin.cast hpm (Fin.natAdd p j)).val)).coeff r.val
    ∀ r j, V r j = ∑ a, U (Fin.natAdd p j) a * (W a).coeff r.val := by
  intro U W V r j
  dsimp [U, W, V]
  exact rowP_restricted_coeff_interpolate hP hN
    (Fin.cast hpm (Fin.natAdd p j)).isLt hJ hτ r.val

end
end CatalanMeasure.Parametric
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
