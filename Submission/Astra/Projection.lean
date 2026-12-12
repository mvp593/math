/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Border
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace Astra
open Matrix Finset Module
noncomputable section
variable {n m p : ℕ}

abbrev order (h : p+m=n) : Fin p ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr h)

def rows (h : p+m=n) (G : Mat p n) (W : Mat m n) :=
  (fromRows G W).submatrix (order h).symm id

def cols (h : p+m=n) (G : Mat n p) (U : Mat n m) :=
  (fromCols G U).submatrix id (order h).symm

theorem absRe {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
    (M : Matrix I I ℝ) (g e : J ≃ I) : |(M.submatrix g e).det| = |M.det| := by
  have h : M.submatrix g e = (M.submatrix id (g.symm.trans e)).submatrix g g := by
    ext r c; simp
  rw [h, det_submatrix_equiv_self, det_permute', abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (g.symm.trans e)) with hs | hs <;> simp [hs]

theorem li_of_border (A : Mat n n) (U : Mat n m) (W : Mat m n)
    (hb : border A U W ≠ 0) : LinearIndependent ℝ W.row := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin m → ℝ) := {
    toFun := fun v => Sum.elim v (fun _ => 0)
    map_add' := by intro x y; ext (i|i) <;> simp
    map_smul' := by intro x y; ext (i|i) <;> simp }
  have hi : LinearIndependent ℝ (fromBlocks A U W 0).row :=
    linearIndependent_rows_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hb))
  apply LinearIndependent.of_comp L
  have hh : L ∘ W.row = (fromBlocks A U W 0).row ∘ Sum.inr := by
    ext i (j|j) <;> rfl
  rw [hh]; exact hi.comp _ Sum.inr_injective

/-- Extend the atom weight rows to a basis; the first p inverse columns annihilate W. -/
theorem completion (h : p+m=n) (W : Mat m n) (hi : LinearIndependent ℝ W.row) :
    ∃ Q : Mat n n, 0 < |Q.det| ∧ ∀ i j, (W * Q) i j = (1 : Mat n n) (order h (.inr i)) j := by
  classical
  let b := Basis.sumExtend hi
  let I := ↥(Basis.sumExtendIndex hi)
  haveI : Finite (Fin m ⊕ I) := Module.Finite.finite_basis b
  haveI : Finite I := Finite.of_injective (Sum.inr : I → Fin m ⊕ I) Sum.inr_injective
  letI : Fintype I := Fintype.ofFinite _
  have hc : Fintype.card I = p := by
    have he := Module.finrank_eq_card_basis b
    change finrank ℝ (Fin n → ℝ) = Fintype.card (Fin m ⊕ I) at he
    rw [finrank_pi, Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at he
    omega
  let e := (Equiv.sumCongr (Equiv.refl (Fin m)) (Fintype.equivFinOfCardEq hc)).trans
    ((Equiv.sumComm _ _).trans (order h))
  let T : Mat n n := of fun i j => b (e.symm i) j
  have hT : IsUnit T.det := (isUnit_iff_isUnit_det _).mp
    ((linearIndependent_rows_iff_isUnit (A := T)).mp (b.linearIndependent.comp _ e.symm.injective))
  have hrow (i : Fin m) (j : Fin n) : T (order h (.inr i)) j = W i j := by
    change b (e.symm (e (.inl i))) j = _
    rw [Equiv.symm_apply_apply]
    dsimp only [b, Basis.sumExtend]
    rw [Basis.reindex_apply, Basis.extend_apply_self]
    rfl
  refine ⟨T⁻¹, abs_pos.mpr ?_, fun i j => ?_⟩
  · have hh : T.det * T⁻¹.det = 1 := by rw [← det_mul, mul_nonsing_inv _ hT, det_one]
    exact right_ne_zero_of_mul (by rw [hh]; norm_num)
  · conv_rhs => rw [← mul_nonsing_inv T hT]
    simp only [mul_apply,hrow]

/-- Recover the physical-plus-atom determinant without bounding individual minors. -/
theorem project (h : p+m=n) (A : Mat n n) (U : Mat n m) (W : Mat m n)
    (hb : border A U W ≠ 0) :
    ∃ (L : Mat n p) (D : ℝ), 0 < D ∧
      |border A U W| * D = |(cols h (A*L) U).det| ∧
      ∀ G : Mat p n, |(rows h G W).det| * D = |(G*L).det| := by
  obtain ⟨Q,hQ,hw⟩ := completion h W (li_of_border A U W hb)
  let e := order h
  let L := Q.submatrix id (fun i => e (.inl i))
  let R := Q.submatrix id (fun i => e (.inr i))
  have wl (i : Fin m) (j : Fin p) : (W*Q) i (e (.inl j)) = 0 := by
    rw [hw, one_apply, if_neg]; exact fun hh => Sum.inr_ne_inl (e.injective hh)
  have wr (i j : Fin m) : (W*Q) i (e (.inr j)) = (1 : Mat m m) i j := by
    rw [hw, one_apply, one_apply]; simp only [e, Equiv.apply_eq_iff_eq, Sum.inr.injEq]
  refine ⟨L, |Q.det|, hQ, ?_, fun G => ?_⟩
  · let B := fromBlocks A U W 0
    let T := fromBlocks Q (0 : Mat n m) (0 : Mat m n) (1 : Mat m m)
    let f : Equiv.Perm (Fin n ⊕ Fin m) :=
      (Equiv.sumCongr e.symm (Equiv.refl _)).trans ((Equiv.sumAssoc _ _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
      ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr e (Equiv.refl _)))))
    have hf1 (i : Fin p) : f (.inl (e (.inl i))) = .inl (e (.inl i)) := by simp [f]
    have hf2 (i : Fin m) : f (.inl (e (.inr i))) = .inr i := by simp [f]
    have hf3 (i : Fin m) : f (.inr i) = .inl (e (.inr i)) := by simp [f]
    have heq : (B*T).submatrix id f = fromBlocks (cols h (A*L) U) (A*R) 0 1 := by
      have hprod : B*T = fromBlocks (A*Q) U (W*Q) 0 := by
        simp [B,T,fromBlocks_multiply]
      rw [hprod]
      ext (i|i) (j|j)
      · obtain ⟨j,rfl⟩ := e.surjective j
        cases j <;> simp only [submatrix_apply,hf1,hf2,id,fromBlocks_apply₁₁,fromBlocks_apply₁₂,cols,
          show (order h).symm = e.symm from rfl,Equiv.symm_apply_apply] <;> rfl
      · rw [submatrix_apply,hf3]; rfl
      · obtain ⟨j,rfl⟩ := e.surjective j
        cases j <;> simp only [submatrix_apply,hf1,hf2,id,fromBlocks_apply₂₁,fromBlocks_apply₂₂,wl,Matrix.zero_apply]
      · rw [submatrix_apply,hf3]; exact wr _ _
    have hdet := absRe (B*T) (Equiv.refl _) f
    change |((B*T).submatrix id f).det| = _ at hdet
    rw [heq,det_fromBlocks_zero₂₁,det_one,mul_one,det_mul,abs_mul,
      show T.det = Q.det by simp [T,det_fromBlocks_zero₂₁]] at hdet
    exact hdet.symm
  · have heq : ((rows h G W)*Q).submatrix e e = fromBlocks (G*L) (G*R) 0 1 := by
      have hr : rows h G W * Q = (fromRows (G*Q) (W*Q)).submatrix e.symm id := by
        rw [← fromRows_mul]; rfl
      rw [hr]
      ext (i|i) (j|j) <;> simp only [submatrix_apply, Equiv.symm_apply_apply, id,
        fromRows_apply_inl,fromRows_apply_inr,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
        fromBlocks_apply₂₁,fromBlocks_apply₂₂,wl,wr,Matrix.zero_apply] <;> rfl
    rw [← abs_mul, ← det_mul, ← det_submatrix_equiv_self e, heq,det_fromBlocks_zero₂₁,det_one,mul_one]
end
end Astra
#print axioms Astra.project
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
