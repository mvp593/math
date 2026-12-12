/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Sheets
namespace Astra
open Polynomial OAI.InternalCatalan Set Finset MeasureTheory Matrix Filter CatalanMeasure.Parametric
open CatalanMeasure CatalanMeasure.GenD.Analytic
open scoped Topology BigOperators
noncomputable section

theorem border_bound (P : Parameters)
    (τ : (N : ℕ) → Fin (J P N) → ℝ) (G : ℝ → Prop)
    (hτinj : ∀ N, Function.Injective (τ N)) (hτmem : ∀ N i, τ N i ∈ Ioo (-1 : ℝ) 1)
    (hτzero : ∀ N i, τ N i ≠ 0) (hτG : ∀ N i, G (realCoordinate (τ N i))) (target ρ : ℝ)
    (hpoint : Point P τ G target ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m (a : Fin m → Fin (J P N)), Function.Injective a →
    |border (realBaseMatrix P N) (pickU (of (nodeAtomVectors P τ N)) a) (nodesW P τ N a)| ≤
      atomBaseBoundAt P target N ε * (atomColumnCost 5 ρ N)^m := by
  filter_upwards [hpoint ε hε] with N hbound m a hai
  classical
  have hm : m ≤ P.n N := by
    have hc := Fintype.card_le_of_injective a hai
    rw [Fintype.card_fin,Fintype.card_fin] at hc
    exact hc.trans (Nat.mul_le_mul_right N (Nat.sub_le _ _))
  let p := P.n N - m
  have hpm : p+m = P.n N := Nat.sub_add_cancel hm
  let y : Fin m → ℝ := fun j => realCoordinate (τ N (a j))
  have hy : ∀ j, y j ∈ Ioo (-1 : ℝ) 1 := fun j => realCoordinate_mem (hτmem N (a j))
  have hcoord (j : Fin m) : realCoordinateInv (y j) = τ N (a j) :=
    realCoordinate_right_inverse (hτmem N (a j))
  have hy0 : ∀ j, y j ≠ 0 := by
    intro j hj
    have hz := hcoord j
    rw [hj] at hz
    exact hτzero N (a j) (by simpa [realCoordinateInv] using hz.symm)
  have hyi : Function.Injective y := by
    intro i j hij
    apply hai; apply hτinj N
    rw [← hcoord i, ← hcoord j, hij]
  let Bd : ℝ := sheetPrefactor P N * (5*(N : ℝ))^m *
    Real.exp (((P.n0 : ℝ) * (N : ℝ)) ^ 2*(-target+Real.log 2/2+ε)+ρ*N*m)
  have hBd : 0 ≤ Bd := by unfold Bd sheetPrefactor; positivity
  have he : Bd * (pairMeasure realPlaceMeasure (volume.restrict (Ioo (0:ℝ) 1)) p).real Set.univ ≤
      atomBaseBoundAt P target N ε * (atomColumnCost 5 ρ N)^m := by
    rw [pairMeasure_real_univ]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show p ≤ P.n N by omega)) hBd).trans_eq ?_
    unfold Bd atomBaseBoundAt atomColumnCost
    have he (a b : ℝ) : Real.exp (a+b*(m : ℝ)) = Real.exp a * (Real.exp b)^m := by
      rw [Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
    rw [he]; simp only [mul_pow]; ring
  refine le_trans (mixed_bound hpm _ _ _ _ _ (paramPinRowFun P N) (originalPolyAtoms P N y)
    (allG P N) paramPinKernel Bd hBd ?_ ?_ ?_ ?_) he
  · intro r j
    simp only [pickU,submatrix_apply,of_apply,id,nodeAtomVectors,originalPolyAtoms,finCongr_apply,Fin.val_cast,hcoord]
  · intro r k
    change realEntry P N r k = _
    rw [realEntry_eq_realPlace_product]
    congr 1; funext z
    simp only [paramPinRowFun,allG,paramPinColFun,paramPinKernel]; ring
  · intro r k
    refine (integrable_realPlaceRow P N r.val (Parametric.filteredColumn P N k)).congr
      (Filter.Eventually.of_forall fun z => ?_)
    simp only [paramPinRowFun,allG,paramPinColFun,paramPinKernel]; ring
  · filter_upwards [ae_marked_atom_geometry p y hyi] with w hw
    rcases hw with ⟨ht, ht0, hx, hx0, hs, hzi, hsi⟩
    let x : Fin p → ℝ := realCoordinate ∘ w.1
    have htx : w.1 = realCoordinateInv ∘ x := by
      funext i; exact (realCoordinate_right_inverse (ht i)).symm
    rw [htx]
    exact hbound p m hpm x y w.2 a hai hx hx0 hy hy0 (fun j => hτG N (a j)) hs hzi hsi hcoord

theorem delta_small (P : Parameters) (hP : Admissible P)
    (τ : (N : ℕ) → Fin (J P N) → ℝ) (G : ℝ → Prop)
    (hinj : ∀ N, Function.Injective (τ N)) (hmem : ∀ N i, τ N i ∈ Ioo (-1:ℝ) 1)
    (hzero : ∀ N i, τ N i ≠ 0) (hG : ∀ N i, G (realCoordinate (τ N i)))
    (target ρ : ℝ) (hpt : Point P τ G target ρ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
      |x-catalan| ≤ Real.exp (-(ρ*N)) →
        |aeval x (deltaPoly P N)| ≤ Real.exp (-(((P.n0:ℝ)^2*(target-Real.log 2/2)-ε)*(N:ℝ)^2)) := by
  intro ε hε
  have hn0 : (0:ℝ) < P.n0 := by exact_mod_cast hP.1
  let e := ε / (3*(P.n0:ℝ)^2)
  have he : 0 < e := by dsimp [e]; positivity
  filter_upwards [border_bound P τ G hinj hmem hzero hG target ρ hpt he,
    sheet_prefactor_eventually P hP.1 he, joint_factor_of_cost_eventually P hP.1 5 (by norm_num) ρ he,
    eventually_gt_atTop (0 : ℕ)] with N hd hp hf hN x hx
  let M := atomBaseBoundAt P target N e
  let c := atomColumnCost 5 ρ N
  let δ := x-catalan
  have hM : 0 ≤ M := by dsimp [M, atomBaseBoundAt, sheetPrefactor]; positivity
  have hc : 0 ≤ c := by dsimp [c, atomColumnCost]; positivity
  let size := ((P.n0 : ℝ)*(N : ℝ))^2
  have hmain : |aeval x (deltaPoly P N)| ≤ M * Real.exp (e*size) := by
    rw [node_delta_matrix_eq P hP τ hinj hzero (fun N i => (hmem N i).2.ne) hN x]
    refine (perturb_le (realBaseMatrix P N) (of (nodeAtomVectors P τ N)) (of (nodeAtomWeights P τ N))
      δ M c hc hd).trans (mul_le_mul_of_nonneg_left (le_trans ?_ (hf δ hx)) hM)
    change (1+|δ| * c)^J P N ≤ (1+(J P N : ℝ)*(|δ| * c))^P.n N
    by_cases hj : J P N = 0
    · simp [hj]
    have hj1 : 1 ≤ (J P N : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    exact (pow_le_pow_left₀ (by positivity) (add_le_add_right
      (le_mul_of_one_le_left (by positivity : 0 ≤ |δ| * c) hj1) 1) _).trans
      (pow_le_pow_right₀ (by exact le_add_of_nonneg_right (by positivity))
        (Nat.mul_le_mul_right N (Nat.sub_le _ _)))
  refine hmain.trans ?_
  dsimp only [M, atomBaseBoundAt, size]
  calc
    _ ≤ (Real.exp (e*((P.n0:ℝ)*N)^2) * Real.exp (((P.n0:ℝ)*N)^2*(-target+Real.log 2/2+e))) *
          Real.exp (e*((P.n0:ℝ)*N)^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [e]; field_simp; ring
end
end Astra
#print axioms Astra.delta_small
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
