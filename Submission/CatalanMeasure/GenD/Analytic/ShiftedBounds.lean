/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Analytic.ShiftedMinor
public import Submission.CatalanMeasure.GenD.Analytic.DeltaSmall

@[expose] public section

namespace CatalanMeasure.GenD.Analytic

open Polynomial OAI.InternalCatalan Set Finset MeasureTheory Matrix Filter CatalanMeasure.Parametric
open scoped Topology BigOperators

noncomputable section

def shiftedWeight (P : Parameters) (N k : ℕ) {J : ℕ} (τ : Fin J → ℝ) (a : Fin J) : ℝ :=
  if hk : k < P.n N then
    ∑ j : Fin (P.n N), shiftedColumnBasis (P.n N) (1/4) j ⟨k,hk⟩ * restrictedWeight P N j τ a
  else 0

private theorem weight_mul (P : Parameters) (τ : (N : ℕ) → Fin ((P.n0 - P.g0)*N) → ℝ)
    (N : ℕ) (a : Fin ((P.n0 - P.g0)*N)) (k : Fin (P.n N)) :
    (Matrix.of (nodeAtomWeights P τ N) * shiftedColumnBasis (P.n N) (1/4)) a k =
      shiftedWeight P N k (τ N) a := by
  simp only [shiftedWeight, dif_pos k.isLt, Matrix.mul_apply, Matrix.of_apply, nodeAtomWeights]
  apply sum_congr rfl
  intro j _
  exact mul_comm _ _

def ShiftedPoint (P : Parameters) (Cc : ℝ)
    (τ : (N : ℕ) → Fin ((P.n0 - P.g0) * N) → ℝ) (G : ℝ → Prop) (target ρ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop, ∀ (p m : ℕ) (_hpm : p + m = P.n N)
      (E : Fin p → ℕ), Function.Injective E → (∀ i, E i < P.n N) →
      ∀ (x : Fin p → ℝ) (y : Fin m → ℝ) (s : Fin p → ℝ)
        (k : Fin m → ℕ) (a : Fin m → Fin ((P.n0 - P.g0) * N)),
      Function.Injective k → (∀ j, k j < P.n N) → (∀ j i, k j ≠ E i) →
      (∀ i, x i ∈ Ioo (-1 : ℝ) 1) → (∀ i, x i ≠ 0) →
      (∀ j, y j ∈ Ioo (-1 : ℝ) 1) → (∀ j, y j ≠ 0) → (∀ j, G (y j)) →
      (∀ i, s i ∈ Ioo (0 : ℝ) 1) → Function.Injective (Fin.append x y) → Function.Injective s →
      (∀ j, realCoordinateInv (y j) = τ N (a j)) →
      |CatalanMeasure.mixedDoubleWithAtoms (paramPinRowFun P N) (originalPolyAtoms P N y)
        (shiftedColFun P N E) paramPinKernel (realCoordinateInv ∘ x) s| *
        (∏ j, |shiftedWeight P N (k j) (τ N) (a j)|) ≤
      sheetPrefactor P N * (Cc * (N : ℝ)) ^ m *
        Real.exp (((P.n0 : ℝ) * (N : ℝ)) ^ 2 * (-target + Real.log 2 / 2 + ε) +
          ρ * N * m)

theorem shifted_point_of_sheets {target r w c₁ c₂ c₃ α₁ : ℝ} (P : Parameters)
    (hP : Admissible P) (Cw : ℝ) (hCw : 0 ≤ Cw) (δ : ℝ → ℝ)
    (τ : (N : ℕ) → Fin ((P.n0 - P.g0) * N) → ℝ) (G : ℝ → Prop)
    (Nd : ∀ (N m : ℕ), (Fin m → ℝ) → Prop)
    (hNd : ∀ N m (y : Fin m → ℝ) (a : Fin m → Fin ((P.n0 - P.g0) * N)), Function.Injective a →
      (∀ j, realCoordinateInv (y j) = τ N (a j)) → Nd N m y)
    (hfirst : FreeFirstBoundZ P G (3/4) δ target c₁) (hnear : FreeNearBoundZ P G Nd (3/4) δ target c₂ α₁)
    (hlarge : FreeLargeBoundZ P G (3/4) δ target c₃ α₁)
    (hc₁ : c₁ ≤ r) (hc₂ : c₂ ≤ r) (hc₃ : c₃ ≤ r)
    (hweights : ∀ᶠ N : ℕ in atTop, ∀ (k : ℕ), k < P.n N → ∀ (a : Fin ((P.n0 - P.g0) * N)),
      |(rowCommonFactor P N).eval (τ N a)| * |shiftedWeight P N k (τ N) a| ≤ Cw * (N : ℝ) * Real.exp ((w + δ (τ N a)) * N)) :
    ShiftedPoint P (5 * Cw) τ G target (r + w) := by
  intro ε hε
  filter_upwards [hfirst ε hε, hnear ε hε, hlarge ε hε, hweights, eventually_gt_atTop (0 : ℕ)]
    with N hfirst_N hnear_N hlarge_N hw hN p m hpm E hEi hEn x y s k a hki hkn hkE hx hx0 hy hy0
      hGy hs hzi hsi hcoord
  let β := fun j => shiftedWeight P N (k j) (τ N) (a j)
  let Q : Fin m → ℝ := fun j => Cw * N * Real.exp ((w + δ (realCoordinateInv (y j))) * N)
  have hweight (j : Fin m) :
      |(rowCommonFactor P N).eval (realCoordinateInv (y j))| * |β j| ≤ Q j := by
    have h := hw (k j) (hkn j) (a j)
    simp only [Q]
    rw [hcoord j]
    exact h
  have hbase := shifted_mixed_weight_le hP hN hpm
    E hEi hEn x y s β hx hx0 hy hy0 hs hweight
  have hxi : Function.Injective x := by
    intro i j hij
    exact Fin.castAdd_injective _ _ (hzi (by simpa using hij))
  have hai : Function.Injective a := by
    intro i j hij
    have h1 := hcoord i
    have h2 := hcoord j
    rw [hij] at h1
    have h3 : realCoordinateInv (y i) = realCoordinateInv (y j) := h1.trans h2.symm
    have hyij : y i = y j := by
      rw [← realCoordinate_left_inverse (hy i), h3, realCoordinate_left_inverse (hy j)]
    exact Fin.natAdd_injective _ _ (hzi (by simpa using hyij))
  have hNdy : Nd N m y := hNd N m y a hai hcoord
  have h5 : (1 : ℝ) ≤ 5 ^ m := one_le_pow₀ (by norm_num)
  have hH : 0 ≤ sheetPrefactor P N := by unfold sheetPrefactor; positivity
  have hF : (3 / 2 : ℝ) ^ P.n N * (P.n N : ℝ) ^ ((P.n N : ℝ) / 2) ≤ sheetPrefactor P N := by
    unfold sheetPrefactor
    exact le_add_of_nonneg_right (by positivity)
  have hI : (1 + 10 * Real.exp 12 * (P.n N : ℝ)) ^ P.n N ≤ sheetPrefactor P N := by
    unfold sheetPrefactor
    exact le_add_of_nonneg_left (by positivity)
  have hNm : (0 : ℝ) ≤ N * m := by positivity
  set D : ℝ := ∑ j, δ (realCoordinateInv (y j)) with hD
  have hp : (∏ l, (1 + (3/4) * s l)) ^ m * markedSheetFree P N hpm x y s ≤
      (5 : ℝ) ^ m * sheetPrefactor P N *
        Real.exp (((P.n0 : ℝ) * (N : ℝ)) ^ 2 * (-target + Real.log 2 / 2 + ε) + r * N * m -
          N * D) := by
    by_cases hcase : -1 < ∑ i : Fin (p + m), paramCaseField P N (Fin.append x y i)
    · have hh := hfirst_N p m hpm x y s hx hx0 hy hy0 hGy hs hxi hsi hcase
      apply hh.trans
      apply mul_le_mul
      · exact hF.trans (le_mul_of_one_le_left hH h5)
      · apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_right hc₁ hNm]
      · exact (Real.exp_pos _).le
      · positivity
    · have hcase' := le_of_not_gt hcase
      by_cases hmm : (m : ℝ) ≤ α₁ * (P.n N : ℝ)
      · have hh := hnear_N p m hpm x y s hmm hx hx0 hy hy0 hGy hNdy hs hzi hsi hcase'
        apply hh.trans
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hI (pow_nonneg (by norm_num) _)
        · apply Real.exp_le_exp.mpr
          nlinarith only [mul_le_mul_of_nonneg_right hc₂ hNm]
        · exact (Real.exp_pos _).le
        · positivity
      · have hh := hlarge_N p m hpm x y s (le_of_not_ge hmm) hx hx0 hy hy0 hGy hs hzi hsi hcase'
        apply hh.trans
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hI (pow_nonneg (by norm_num) _)
        · apply Real.exp_le_exp.mpr
          nlinarith only [mul_le_mul_of_nonneg_right hc₃ hNm]
        · exact (Real.exp_pos _).le
        · positivity
  have hQ0 : ∀ j, 0 ≤ Q j := fun j => by simp only [Q]; positivity
  have hQ : 0 ≤ ∏ j, Q j := prod_nonneg fun j _ => hQ0 j
  have hprodQ : ∏ j, Q j = (Cw * (N : ℝ)) ^ m * Real.exp (w * N * m + N * D) := by
    simp only [Q]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum, hD]
    congr 2
    rw [← Finset.sum_mul, Finset.sum_add_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    ring
  have hc : (5 : ℝ) ^ m * (Cw * (N : ℝ)) ^ m = (5 * Cw * (N : ℝ)) ^ m := by
    rw [← mul_pow]
    congr 1
    ring
  have he : Real.exp (((P.n0 : ℝ) * (N : ℝ)) ^ 2 *
      (-target + Real.log 2 / 2 + ε) + r * N * m - N * D) *
      Real.exp (w * N * m + N * D) =
      Real.exp (((P.n0 : ℝ) * (N : ℝ)) ^ 2 *
        (-target + Real.log 2 / 2 + ε) + (r + w) * N * m) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (∏ l, (1 + (3/4) * s l)) ^ m * (markedSheetFree P N hpm x y s * ∏ j, Q j) := hbase
    _ = ((∏ l, (1 + (3/4) * s l)) ^ m * markedSheetFree P N hpm x y s) * ∏ j, Q j := by ring
    _ ≤ ((5 : ℝ) ^ m * sheetPrefactor P N *
        Real.exp (((P.n0 : ℝ) * (N : ℝ)) ^ 2 * (-target + Real.log 2 / 2 + ε) +
          r * N * m - N * D)) * ∏ j, Q j := mul_le_mul_of_nonneg_right hp hQ
    _ = sheetPrefactor P N * ((5 : ℝ) ^ m * (Cw * (N : ℝ)) ^ m) *
        (Real.exp (((P.n0 : ℝ) * (N : ℝ)) ^ 2 * (-target + Real.log 2 / 2 + ε) +
          r * N * m - N * D) * Real.exp (w * N * m + N * D)) := by
      rw [hprodQ]
      ring
    _ = _ := by rw [hc, he]


theorem shifted_atom_det (P : Parameters) (Cc : ℝ) (hCc : 0 ≤ Cc)
    (τ : (N : ℕ) → Fin ((P.n0 - P.g0) * N) → ℝ) (G : ℝ → Prop)
    (hτinj : ∀ N, Function.Injective (τ N))
    (hτmem : ∀ N i, τ N i ∈ Ioo (-1 : ℝ) 1)
    (hτzero : ∀ N i, τ N i ≠ 0)
    (hτG : ∀ N i, G (realCoordinate (τ N i))) (target ρ : ℝ)
    (hpoint : ShiftedPoint P Cc τ G target ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ f : Fin (P.n N) → Option (Fin ((P.n0 - P.g0) * N)),
      (∏ k, (f k).elim 1 (fun a => |shiftedWeight P N k (τ N) a|)) *
        |(CatalanMeasure.atomMatrix (realBaseMatrix P N * shiftedColumnBasis (P.n N) (1/4)) (nodeAtomVectors P τ N) f).det| ≤
      atomBaseBoundAt P target N ε * ∏ k, (f k).elim 1 (fun _ => atomColumnCost Cc ρ N) := by
  filter_upwards [hpoint ε hε,
    eventually_gt_atTop (0 : ℕ)] with N hbound hN f
  classical
  let Pr : Fin (P.n N) → Prop := fun k => f k = none
  have hpm : Fintype.card {k // Pr k} + Fintype.card {k // ¬ Pr k} = P.n N := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have := Fintype.card_subtype_le Pr
    rw [Fintype.card_fin] at this
    omega
  set p := Fintype.card {k // Pr k} with hp
  set m := Fintype.card {k // ¬ Pr k} with hm
  let e : Fin (p+m) ≃ Fin (P.n N) :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (Fintype.equivFin {k // Pr k}).symm
      (Fintype.equivFin {k // ¬ Pr k}).symm)).trans (Equiv.sumCompl Pr)
  have he1 : ∀ i : Fin p, f (e (Fin.castAdd m i)) = none := by
    intro i
    have h : e (Fin.castAdd m i) = ((Fintype.equivFin {k // Pr k}).symm i).val := by
      simp only [e, Equiv.trans_apply]
      rw [finSumFinEquiv_symm_apply_castAdd]
      rfl
    rw [h]
    exact ((Fintype.equivFin {k // Pr k}).symm i).property
  have he2 : ∀ j : Fin m, f (e (Fin.natAdd p j)) ≠ none := by
    intro j
    have h : e (Fin.natAdd p j) = ((Fintype.equivFin {k // ¬ Pr k}).symm j).val := by
      simp only [e, Equiv.trans_apply]
      rw [finSumFinEquiv_symm_apply_natAdd]
      rfl
    rw [h]
    exact ((Fintype.equivFin {k // ¬ Pr k}).symm j).property
  let E : Fin p → ℕ := fun i => (e (Fin.castAdd m i)).val
  have hE : Function.Injective E := by
    intro i j hij
    exact Fin.castAdd_injective _ _ (e.injective (Fin.ext hij))
  have hEn : ∀ i, E i < P.n N := fun i => (e (Fin.castAdd m i)).isLt
  let av : Fin m → Fin ((P.n0 - P.g0) * N) := fun j =>
    Classical.choose (Option.ne_none_iff_exists'.mp (he2 j))
  have hav (j : Fin m) : f (e (Fin.natAdd p j)) = some (av j) :=
    Classical.choose_spec (Option.ne_none_iff_exists'.mp (he2 j))
  have hR : 0 ≤ atomBaseBoundAt P target N ε *
      ∏ k, (f k).elim 1 (fun _ => atomColumnCost Cc ρ N) := by
    apply mul_nonneg
    · unfold atomBaseBoundAt sheetPrefactor
      positivity
    · apply prod_nonneg
      intro k _
      cases f k <;> dsimp [atomColumnCost] <;> positivity
  by_cases hai : Function.Injective av
  swap
  · have hex : ∃ i j, av i = av j ∧ i ≠ j := by
      by_contra hh
      apply hai
      intro i j hij
      by_contra hne
      exact hh ⟨i, j, hij, hne⟩
    obtain ⟨i, j, hij, hne⟩ := hex
    have hcol : e (Fin.natAdd p i) ≠ e (Fin.natAdd p j) := by
      intro h
      exact hne (Fin.natAdd_injective _ _ (e.injective h))
    have hd : (CatalanMeasure.atomMatrix (realBaseMatrix P N * shiftedColumnBasis (P.n N) (1/4))
        (nodeAtomVectors P τ N) f).det = 0 := by
      apply Matrix.det_zero_of_column_eq hcol
      intro r
      simp only [CatalanMeasure.atomMatrix, Matrix.of_apply, hav, Option.elim, hij]
    rw [hd, abs_zero, mul_zero]
    exact hR
  let kv : Fin m → ℕ := fun j => (e (Fin.natAdd p j)).val
  let yv : Fin m → ℝ := fun j => realCoordinate (τ N (av j))
  have hyv : ∀ j, yv j ∈ Ioo (-1 : ℝ) 1 :=
    fun j => realCoordinate_mem (hτmem N (av j))
  have hcoord (j : Fin m) : realCoordinateInv (yv j) =
      τ N (av j) :=
    realCoordinate_right_inverse (hτmem N (av j))
  have hyv0 : ∀ j, yv j ≠ 0 := by
    intro j hj
    have hz := hcoord j
    rw [hj] at hz
    exact hτzero N (av j)
      (by simpa [realCoordinateInv] using hz.symm)
  have hyi : Function.Injective yv := by
    intro i j hij
    apply hai
    apply hτinj N
    rw [← hcoord i, ← hcoord j, hij]
  have hmat : (CatalanMeasure.atomMatrix (realBaseMatrix P N * shiftedColumnBasis (P.n N) (1/4))
      (nodeAtomVectors P τ N) f).submatrix (finCongr hpm) e =
      CatalanMeasure.mixedMatrixWithAtoms realPlaceMeasure (volume.restrict (Ioo (0 : ℝ) 1))
        (paramPinRowFun P N) (originalPolyAtoms P N yv)
        (shiftedColFun P N E) paramPinKernel := by
    ext r c
    refine Fin.addCases (fun i => ?_) (fun j => ?_) c
    · simp only [Matrix.submatrix_apply, CatalanMeasure.atomMatrix, Matrix.of_apply, he1 i,
        Option.elim, CatalanMeasure.mixedMatrixWithAtoms, Fin.addCases_left]
      rw [shifted_base_entry]
      congr 1
      funext z
      simp only [paramPinRowFun, shiftedColFun, paramPinKernel, E, finCongr_apply, Fin.val_cast]
      ring
    · simp only [Matrix.submatrix_apply, CatalanMeasure.atomMatrix, Matrix.of_apply, hav j,
        Option.elim, CatalanMeasure.mixedMatrixWithAtoms, Fin.addCases_right,
        nodeAtomVectors, originalPolyAtoms, finCongr_apply, Fin.val_cast]
      rw [hcoord j]
  have hint : ∀ (r : Fin (p+m)) (i : Fin p), Integrable
      (fun z : ℝ × ℝ => paramPinRowFun P N r z.1 *
        (shiftedColFun P N E i z.2 * paramPinKernel z.1 z.2))
      (realPlaceMeasure.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    intro r i
    refine (integrable_realPlaceRow P N r.val (shiftedFilter P N (E i) (1/4))).congr
      (Filter.Eventually.of_forall fun z => ?_)
    simp only [paramPinRowFun, shiftedColFun, paramPinKernel]
    ring
  let W : ℝ := ∏ j, |shiftedWeight P N (kv j) (τ N) (av j)|
  let Bd : ℝ := sheetPrefactor P N * (Cc*(N : ℝ))^m *
    Real.exp (((P.n0 : ℝ) * (N : ℝ)) ^ 2*(-target+Real.log 2/2+ε)+ρ*N*m)
  have hW : 0 ≤ W := prod_nonneg (fun j _ => abs_nonneg _)
  have hae : ∀ᵐ w ∂CatalanMeasure.pairMeasure realPlaceMeasure
      (volume.restrict (Ioo (0 : ℝ) 1)) p,
      |CatalanMeasure.mixedDoubleWithAtoms (paramPinRowFun P N)
        (originalPolyAtoms P N yv) (shiftedColFun P N E) paramPinKernel w.1 w.2| * W ≤ Bd := by
    filter_upwards [ae_marked_atom_geometry p yv hyi] with w hw
    rcases hw with ⟨ht, ht0, hx, hx0, hs, hzi, hsi⟩
    let x : Fin p → ℝ := realCoordinate ∘ w.1
    have htx : w.1 = realCoordinateInv ∘ x := by
      funext i
      exact (realCoordinate_right_inverse (ht i)).symm
    rw [htx]
    have hkv : Function.Injective kv := by
      intro i j hij
      exact Fin.natAdd_injective _ _ (e.injective (Fin.ext hij))
    have hkE : ∀ j i, kv j ≠ E i := by
      intro j i h
      have := e.injective (Fin.ext h)
      have h2 := congrArg Fin.val this
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h2
      have := i.isLt
      omega
    exact hbound p m hpm E hE hEn x yv w.2 kv av hkv (fun j => (e (Fin.natAdd p j)).isLt) hkE
      hx hx0 hyv hyv0 (fun j => hτG N (av j)) hs hzi hsi hcoord
  have hdet := CatalanMeasure.abs_det_mixedMatrixWithAtoms_mul_weight_le
    realPlaceMeasure (volume.restrict (Ioo (0 : ℝ) 1)) (paramPinRowFun P N)
    (originalPolyAtoms P N yv) (shiftedColFun P N E) paramPinKernel hW hint hae
  rw [← hmat, abs_det_submatrix_equiv, pairMeasure_real_univ] at hdet
  have hprodW : (∏ k, (f k).elim 1 (fun a => |shiftedWeight P N k (τ N) a|)) = W := by
    rw [← e.prod_comp, Fin.prod_univ_add]
    simp only [he1, Option.elim, prod_const_one, one_mul]
    apply prod_congr rfl
    intro j _
    simp only [hav, Option.elim, W, kv]
  rw [hprodW]
  let c := atomColumnCost Cc ρ N
  have hprod : (∏ k, (f k).elim 1 (fun _ => c)) = c^m := by
    have hh : ∀ k, (f k).elim 1 (fun _ => c) = if Pr k then 1 else c := by
      intro k
      simp only [Pr]
      rcases f k with _ | a <;> simp
    simp_rw [hh]
    rw [prod_ite, prod_const_one, one_mul, prod_const, hm, Fintype.card_subtype]
  rw [hprod]
  have h2p : (2 : ℝ)^p ≤ (2 : ℝ)^(P.n N) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hBd : 0 ≤ Bd := by unfold Bd sheetPrefactor; positivity
  calc
    W * |(CatalanMeasure.atomMatrix (realBaseMatrix P N * shiftedColumnBasis (P.n N) (1/4)) (nodeAtomVectors P τ N) f).det| ≤
        Bd * 2^p := by simpa only [mul_comm] using hdet
    _ ≤ Bd * 2^(P.n N) := mul_le_mul_of_nonneg_left h2p hBd
    _ = _ := by
      unfold Bd atomBaseBoundAt c atomColumnCost
      have he (a b : ℝ) : Real.exp (a+b*(m : ℝ)) = Real.exp a * (Real.exp b)^m := by
        rw [Real.exp_add, ← Real.exp_nat_mul]
        congr 1
        ring
      rw [he]
      simp only [mul_pow]
      ring


end
end CatalanMeasure.GenD.Analytic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
