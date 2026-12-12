/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Sheets
import Submission.Astra.ChordOuter
import Submission.Astra.ChordSheet
namespace Astra
open Polynomial OAI.InternalCatalan Set Finset MeasureTheory Matrix Filter CatalanMeasure.Parametric
open CatalanMeasure CatalanMeasure.GenD.Analytic
open scoped Topology BigOperators
noncomputable section

instance : Fintype Tri.Mode := ⟨{.low, .med}, fun i => by cases i <;> simp⟩

theorem of_three_regions {target ρ c₁ c₂ c₃ α₁ : ℝ} (P : Parameters)
    (hP : Admissible P) (δ : ℝ → ℝ)
    (τ : (N : ℕ) → Fin ((P.n0 - P.g0) * N) → ℝ) (G : ℝ → Prop)
    (Nd : ∀ (N m : ℕ), (Fin m → ℝ) → Prop)
    (hNd : ∀ N m (y : Fin m → ℝ) (a : Fin m → Fin ((P.n0 - P.g0) * N)), Function.Injective a →
      (∀ j, realCoordinateInv (y j) = τ N (a j)) → Nd N m y)
    (hfirst : FreeFirstBoundZ P G (3/4) δ target c₁) (hnear : FreeNearBoundZ P G Nd (3/4) δ target c₂ α₁)
    (hcheap : ∀ ι, Tri.Cheap (some ι) P G (3/4) δ target (c₂-Tri.saving ι) α₁)
    (hlarge : FreeLargeBoundZ P G (3/4) δ target c₃ α₁)
    {c₄ : ℝ} (hfirst_far : Far.First P G (3/4) δ target c₄)
    (hlarge_far : FreeLargeBoundZ P G (3/4) δ target c₄ (1/5))
    (hweights : ∀ᶠ N : ℕ in atTop, ∀ (p m : ℕ) (hpm : p+m=P.n N)
      (x : Fin p → ℝ) (y : Fin m → ℝ) (s : Fin p → ℝ) (a : Fin m → Fin (J P N)),
      (∀ i, x i ∈ Ioo (-1 : ℝ) 1) → (∀ i, x i ≠ 0) →
      (∀ j, y j ∈ Ioo (-1 : ℝ) 1) → (∀ j, y j ≠ 0) →
      (∀ i, s i ∈ Ioo (0 : ℝ) 1) → Function.Injective x → Function.Injective s →
      (∀ j, realCoordinateInv (y j) = τ N (a j)) →
      ∃ (w : ℝ) (t : Fin p → ℝ), (∀ i, t i ∈ Ioo (0 : ℝ) 1) ∧ Function.Injective t ∧
        ((m:ℝ) ≤ 11/50 * P.n N → c₁ ≤ ρ-w) ∧
        ((m:ℝ) ≤ α₁ * P.n N → c₂ ≤ ρ-w ∨ ∃ ι, Tri.Good ι N m t ∧ c₂-Tri.saving ι ≤ ρ-w) ∧
        (¬(m:ℝ) ≤ α₁ * P.n N → (m:ℝ) ≤ 11/50 * P.n N → c₃ ≤ ρ-w) ∧
        c₄ ≤ ρ-w ∧
        |joint hpm (paramPinRowFun P N) (originalPolyAtoms P N y) (allG P N) paramPinKernel
          (nodesW P τ N a) (realCoordinateInv ∘ x) s| ≤
        phys t ^ m * (markedSheetFree P N hpm x y t *
          ∏ j, (N:ℝ) * Real.exp ((w + δ (realCoordinateInv (y j))) * N))) :
    Point P τ G target ρ := by
  intro ε hε
  filter_upwards [hfirst ε hε, hnear ε hε, eventually_all.mpr (fun ι => hcheap ι ε hε), hlarge ε hε, hfirst_far ε hε,hlarge_far ε hε,hweights, eventually_gt_atTop (0 : ℕ)]
    with N hfirst_N hnear_N hcheap_N hlarge_N hf_N hl_N hw hN p m hpm x y s a hai hx hx0 hy hy0 hGy hs hzi hsi hcoord
  have hxi : Function.Injective x := by
    intro i j hij
    exact Fin.castAdd_injective _ _ (hzi (by simpa using hij))
  obtain ⟨w,t,ht,hti,hc₁,hc₂,hc₃,hc₄,hb⟩ := hw p m hpm x y s a hx hx0 hy hy0 hs hxi hsi hcoord
  let r := ρ-w
  let Cw : ℝ := 1
  have hCw : 0 ≤ Cw := zero_le_one
  let Q : Fin m → ℝ := fun j => Cw * N * Real.exp ((w + δ (realCoordinateInv (y j))) * N)
  have hbase : |joint hpm (paramPinRowFun P N) (originalPolyAtoms P N y) (allG P N) paramPinKernel
          (nodesW P τ N a) (realCoordinateInv ∘ x) s| ≤ phys t ^ m *
      (markedSheetFree P N hpm x y t * ∏ j, Q j) := by simpa only [Q,Cw,one_mul] using hb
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
  have hp : (∏ l, (1 + (3/4) * t l)) ^ m * markedSheetFree P N hpm x y t ≤
      (5 : ℝ) ^ m * sheetPrefactor P N *
        Real.exp (((P.n0 : ℝ) * (N : ℝ)) ^ 2 * (-target + Real.log 2 / 2 + ε) + r * N * m -
          N * D) := by
    by_cases hmcut : (m:ℝ) ≤ 11/50 * P.n N
    · by_cases hcase : -1 < ∑ i : Fin (p + m), paramCaseField P N (Fin.append x y i)
      · have hh := hfirst_N p m hpm x y t hx hx0 hy hy0 hGy ht hxi hti hcase
        apply hh.trans
        apply mul_le_mul
        · exact hF.trans (le_mul_of_one_le_left hH h5)
        · apply Real.exp_le_exp.mpr
          dsimp only [r]; nlinarith only [mul_le_mul_of_nonneg_right (hc₁ hmcut) hNm]
        · exact (Real.exp_pos _).le
        · positivity
      · have hcase' := le_of_not_gt hcase
        by_cases hmm : (m : ℝ) ≤ α₁ * (P.n N : ℝ)
        · rcases hc₂ hmm with hprice | ⟨ι,hg,hprice⟩
          · apply (hnear_N p m hpm x y t hmm hx hx0 hy hy0 hGy hNdy ht hzi hti hcase').trans
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hI (pow_nonneg (by norm_num) _)
            · apply Real.exp_le_exp.mpr
              dsimp only [r]; nlinarith only [mul_le_mul_of_nonneg_right hprice hNm]
            · exact (Real.exp_pos _).le
            · positivity
          · apply (hcheap_N ι p m hpm x y t hmm hx hx0 hy hy0 hGy hg ht hzi hti hcase').trans
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hI (pow_nonneg (by norm_num) _)
            · apply Real.exp_le_exp.mpr
              dsimp only [r]; nlinarith only [mul_le_mul_of_nonneg_right hprice hNm]
            · exact (Real.exp_pos _).le
            · positivity
        · have hh := hlarge_N p m hpm x y t (le_of_not_ge hmm) hx hx0 hy hy0 hGy ht hzi hti hcase'
          apply hh.trans
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hI (pow_nonneg (by norm_num) _)
          · apply Real.exp_le_exp.mpr
            dsimp only [r]; nlinarith only [mul_le_mul_of_nonneg_right (hc₃ hmm hmcut) hNm]
          · exact (Real.exp_pos _).le
          · positivity
    · by_cases hcase : -1 < ∑ i : Fin (p + m), paramCaseField P N (Fin.append x y i)
      · have hh := hf_N p m hpm x y t (le_of_not_ge hmcut) hx hx0 hy hy0 hGy ht hxi hti hcase
        apply hh.trans
        apply mul_le_mul
        · exact hF.trans (le_mul_of_one_le_left hH h5)
        · apply Real.exp_le_exp.mpr
          dsimp only [r]; nlinarith only [mul_le_mul_of_nonneg_right hc₄ hNm]
        · exact (Real.exp_pos _).le
        · positivity
      · have hcase' := le_of_not_gt hcase
        have hh := hl_N p m hpm x y t (by linarith [Nat.cast_nonneg (α:=ℝ) (P.n N)]) hx hx0 hy hy0 hGy ht hzi hti hcase'
        apply hh.trans
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hI (pow_nonneg (by norm_num) _)
        · apply Real.exp_le_exp.mpr
          dsimp only [r]; nlinarith only [mul_le_mul_of_nonneg_right hc₄ hNm]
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
    _ ≤ (∏ l, (1 + (3/4) * t l)) ^ m * (markedSheetFree P N hpm x y t * ∏ j, Q j) := hbase
    _ = ((∏ l, (1 + (3/4) * t l)) ^ m * markedSheetFree P N hpm x y t) * ∏ j, Q j := by ring
    _ ≤ ((5 : ℝ) ^ m * sheetPrefactor P N *
        Real.exp (((P.n0 : ℝ) * (N : ℝ)) ^ 2 * (-target + Real.log 2 / 2 + ε) +
          r * N * m - N * D)) * ∏ j, Q j := mul_le_mul_of_nonneg_right hp hQ
    _ = sheetPrefactor P N * ((5 : ℝ) ^ m * (Cw * (N : ℝ)) ^ m) *
        (Real.exp (((P.n0 : ℝ) * (N : ℝ)) ^ 2 * (-target + Real.log 2 / 2 + ε) +
          r * N * m - N * D) * Real.exp (w * N * m + N * D)) := by
      rw [hprodQ]
      ring
    _ = _ := by rw [hc, he, show r+w = ρ by dsimp [r]; ring, show Cw = 1 from rfl, mul_one]


end
end Astra
#print axioms Astra.of_three_regions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
