/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.OptNet
namespace Astra.Tri
open Set Filter CatalanMeasure.GenD.Signed.RouteI.TerminalC CatalanMeasure.GenD.Signed.RouteI.T4Instance
  CatalanMeasure.GenD.Signed.RouteI.T4LeafDefs
  CatalanMeasure.GenD.Signed.RouteI.T4LeafAll CatalanMeasure.GenD.Signed.RouteI.ShiftGAsm
  CatalanMeasure.GenD.Signed.RouteI.ShiftGSecond CatalanMeasure.GenD.Signed.RouteI.ShiftGFirst
  CatalanMeasure.GenD CatalanMeasure.GenD.D58 CatalanMeasure.GenD.Signed.RouteI.UnsignedInstance
  CatalanMeasure.GenD.Signed.RouteI CatalanMeasure.GenD.Signed.RouteI.CompletedGas
  CatalanMeasure.GenD.Signed.RouteI.CapFields CatalanMeasure.GenD.Signed.RouteI.CapSourceData
  CatalanMeasure.GenD.Signed.RouteI.Family
  CatalanMeasure.GenD.Signed.PhysicalPick OAI.InternalCatalan CatalanMeasure.GenD.Analytic CatalanMeasure.Parametric

noncomputable section

open Measure270
open CatalanMeasure.GenD.Signed.RouteI.AnchorE2
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
open CatalanMeasure.GenD.Signed.RouteI.IntervalNodesData Finset Polynomial
private theorem marked_weighted_laurent_expansion {n g : ℕ}
    (z : Fin n → ℝ) (marked : Fin n → Bool) {w M : ℝ}
    (hw : 0 ≤ w) (hM : 0 ≤ M)
    (hV : ∀ t : Fin n → Bool,
      w * |(Matrix.of fun i r : Fin n =>
        if t i && marked i && decide (0 ≤ z i) then z i ^ ((r : ℤ) - g)
        else actualLaurentEntry g r (z i)).det| ≤ M) :
    w * |(markedLaurentMatrix g z marked).det| ≤
      M * ∏ i, (if marked i then (5 : ℝ) else 1) := by
  by_cases hw0 : w = 0
  · simp only [hw0, zero_mul]
    exact mul_nonneg hM (prod_nonneg fun i _ => by split_ifs <;> norm_num)
  have hwpos : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
  have hb := marked_laurent_det_bound z marked (M := M / w) (div_nonneg hM hw)
    (fun t => (le_div_iff₀ hwpos).mpr (by simpa [mul_comm] using hV t))
  have hh := mul_le_mul_of_nonneg_left hb hw
  change w * |(markedLaurentMatrix g z marked).det| ≤ _ at hh
  calc
    _ ≤ w * (M / w * ∏ i, (if marked i then (5 : ℝ) else 1)) := hh
    _ = _ := by field_simp

private theorem marked_sheet_product_uncast {P : Parameters} {N p m : ℕ}
    (hpm : p + m = P.n N) (x : Fin p → ℝ) (y : Fin m → ℝ) (s : Fin p → ℝ) :
    markedSheetProduct P N hpm x y s =
      ((∏ i, (1 + s i)) ^ m * (∏ j, paramRowNodeWeight P N (y j)) *
        paramPinPrincipal P N x s /
          ∏ j, |(rowCommonFactor P N).eval (realCoordinateInv (y j))|) *
      |(markedLaurentMatrix (P.g N) (Fin.append x y)
        (Fin.addCases (fun _ => false) (fun _ => true))).det| := by
  let z : Fin (P.n N) → ℝ := fun i => Fin.append x y (Fin.cast hpm.symm i)
  let marked : Fin (P.n N) → Bool := fun i =>
    Fin.addCases (fun _ => false) (fun _ => true) (Fin.cast hpm.symm i)
  have hm : (markedLaurentMatrix (P.g N) z marked).submatrix
      (finCongr hpm) (finCongr hpm) =
      markedLaurentMatrix (P.g N) (Fin.append x y)
        (Fin.addCases (fun _ => false) (fun _ => true)) := by
    ext i r
    simp [markedLaurentMatrix, z, marked]
  have hd := Matrix.abs_det_submatrix_equiv_equiv (finCongr hpm) (finCongr hpm)
    (markedLaurentMatrix (P.g N) z marked)
  rw [hm] at hd
  unfold markedSheetProduct
  change _ * |(markedLaurentMatrix (P.g N) z marked).det| * _ * _ / _ = _
  rw [← hd]
  ring


theorem free_selected_mom {P : Parameters} {G : ℝ → Prop} {target cost ζ : ℝ} {δ : ℝ → ℝ}
    (hζ : 0 ≤ ζ) {Q' : Test}
    (hselected : SelectedFreeProductCostOnRestr P ζ δ target cost G Q') :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ (p m : ℕ) (hpm : p + m = P.n N)
      (x : Fin p → ℝ) (y : Fin m → ℝ) (s : Fin p → ℝ),
      (∀ i, x i ∈ Ioo (-1 : ℝ) 1) → (∀ i, x i ≠ 0) →
      (∀ j, y j ∈ Ioo (-1 : ℝ) 1) → (∀ j, y j ≠ 0) → (∀ j, G (y j)) → Q' N p m x y s →
      (∀ i, s i ∈ Ioo (0 : ℝ) 1) → Function.Injective (Fin.append x y) → Function.Injective s →
      (∑ i : Fin (p + m), paramCaseField P N (Fin.append x y i)) ≤ -1 →
      (∏ l, (1 + ζ * s l)) ^ m * markedSheetFree P N hpm x y s ≤
        5 ^ m * (1 + 10 * Real.exp 12 * (P.n N : ℝ)) ^ P.n N *
          Real.exp (((P.n0 : ℝ) * N) ^ 2 * (-target + Real.log 2 / 2 + ε) + cost * N * m -
            N * ∑ j, δ (realCoordinateInv (y j))) := by
  intro ε hε
  filter_upwards [hselected ε hε] with N he
  intro p m hpm x y s hx hx0 hy hy0 hyG hQ hs hzi hsi hcase
  classical
  let w : ℝ := (∏ j, paramRowNodeWeight P N (y j))*paramPinPrincipal P N x s /
    ∏ j, |(rowCommonFactor P N).eval (realCoordinateInv (y j))|
  let Z : ℝ := (∏ l, (1 + ζ * s l)) ^ m
  let marked : Fin (p+m) → Bool := Fin.addCases (fun _ => false) (fun _ => true)
  let M := (1+10*Real.exp 12*(P.n N:ℝ))^P.n N *
    Real.exp (((P.n0:ℝ)*N)^2*(-target+Real.log 2/2+ε)+cost*N*m -
      N * ∑ j, δ (realCoordinateInv (y j)))
  have hw : 0≤w := by
    dsimp only [w]
    exact div_nonneg (mul_nonneg
      (prod_nonneg fun i _ => paramRowNodeWeight_nonneg P N (hy i))
      (paramPinPrincipal_nonneg P N x s hx hs))
      (prod_nonneg fun i _ => abs_nonneg _)
  have hZ : 0 < Z :=
    pow_pos (prod_pos fun i _ => by nlinarith [(hs i).1, (hs i).2]) _
  have hM : 0≤M := by dsimp [M]; positivity
  have hV : ∀ sel : Fin (p+m) → Bool,
      (Z*w)*|(Matrix.of fun i r : Fin (p+m) =>
        if sel i && marked i && decide (0≤Fin.append x y i) then
          Fin.append x y i ^ ((r:ℤ)-P.g N)
        else actualLaurentEntry (P.g N) r (Fin.append x y i)).det|≤M := fun sel => by
    have := he p m hpm x y s hx hx0 hy hy0 hyG hs hzi hsi hcase hQ sel
    rw [mul_assoc]
    exact this
  have hbound := marked_weighted_laurent_expansion (Fin.append x y) marked
    (mul_nonneg hZ.le hw) hM hV
  have hcost : (∏ i : Fin (p+m), if marked i then (5:ℝ) else 1)=5^m := by
    simp [marked,Fin.prod_univ_add]
  rw [hcost] at hbound
  have hSpos : 0<(∏ i,(1+s i))^m :=
    pow_pos (prod_pos fun i _ => by linarith [(hs i).1]) _
  have hfree : markedSheetFree P N hpm x y s =
      w*|(markedLaurentMatrix (P.g N) (Fin.append x y) marked).det| := by
    apply mul_left_cancel₀ hSpos.ne'
    rw [←markedSheetProduct_eq_pow_mul_free,marked_sheet_product_uncast]
    dsimp only [w]
    ring
  rw [hfree]
  calc
    _ = (Z*w)*|(markedLaurentMatrix (P.g N) (Fin.append x y) marked).det| := by
        dsimp only [Z]; ring
    _ ≤ M*5^m := hbound
    _ = _ := by dsimp [M]; ring
def Cheap (ι : Option Mode) (P : Parameters) (G : ℝ → Prop)
    (ζ : ℝ) (δ : ℝ → ℝ) (target c alpha1 : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ (p m : ℕ) (hpm : p + m = P.n N)
      (x : Fin p → ℝ) (y : Fin m → ℝ) (s : Fin p → ℝ),
      (m : ℝ) ≤ alpha1 * (P.n N : ℝ) →
      (∀ i, x i ∈ Set.Ioo (-1 : ℝ) 1) → (∀ i, x i ≠ 0) →
      (∀ j, y j ∈ Set.Ioo (-1 : ℝ) 1) → (∀ j, y j ≠ 0) → (∀ j, G (y j)) → accept ι N m s →
      (∀ i, s i ∈ Set.Ioo (0 : ℝ) 1) →
      Function.Injective (Fin.append x y) → Function.Injective s →
      (∑ i : Fin (p + m), paramCaseField P N (Fin.append x y i)) ≤ -1 →
      (∏ l, (1 + ζ * s l)) ^ m * markedSheetFree P N hpm x y s ≤
        5 ^ m * (1 + 10 * Real.exp 12 * (P.n N : ℝ)) ^ P.n N *
          Real.exp (((P.n0 : ℝ) * N) ^ 2 * (-target + Real.log 2 / 2 + ε) + c * N * m -
            N * ∑ j, δ (realCoordinateInv (y j)))

theorem sheet (ev : Column.Evidence) (ι : Option Mode) : Cheap ι P58 Gd (3/4) δc (T296+16781998/100000000000) (58*tunedCost-(gain ι:ℝ)) alpha296 := by
  rw [T296_tQ, show 58*tunedCost-(gain ι:ℝ) = 58 * ((c2Q : ℝ) + (lit ι).σ) by
    rcases ι with _|(_|_) <;> norm_num [tunedCost,c2Q,lit,gain,saving]]
  have hlow : Low ι (Allowed ι) := low_all ι (fun _ _ _ _ _ _ h => h.1)
  have h := selectedFree_of_lowOrPick (Shape58.adm (P := P58)) (by norm_num : (0:ℝ) ≤ 3/4) hlow (cmp_all ev ι)
  intro ε hε
  filter_upwards [free_selected_mom (by norm_num : (0:ℝ) ≤ 3/4) h ε hε, eventually_gt_atTop 0] with N he hN
  intro p m hpm x y s hm hx hx0 hy hy0 hyG hg hs hzi hsi hcase
  have hN' : (0:ℝ) < P58.n N := by exact_mod_cast n_pos (Shape58.adm (P := P58)) hN
  exact he p m hpm x y s hx hx0 hy hy0 hyG ⟨⟨div_nonneg (Nat.cast_nonneg _) hN'.le,
    (div_le_iff₀ hN').mpr hm⟩,hg⟩ hs hzi hsi hcase

theorem unshifted (ev : Column.Evidence) (Nd : ∀ (N m : ℕ), (Fin m → ℝ) → Prop) :
    FreeNearBoundZ P58 Gd Nd (3/4) δc (T296+16781998/100000000000) (58*tunedCost) alpha296 := by
  intro ε hε
  have hh := sheet ev none ε hε
  rw [show 58*tunedCost-(gain none:ℝ) = 58*tunedCost by norm_num [gain]] at hh
  filter_upwards [hh] with N h p m hpm x y s hm hx hx0 hy hy0 hyG _ hs hzi hsi hcase
  exact h p m hpm x y s hm hx hx0 hy hy0 hyG trivial hs hzi hsi hcase

#print axioms unshifted
#print axioms sheet
end
end Astra.Tri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
