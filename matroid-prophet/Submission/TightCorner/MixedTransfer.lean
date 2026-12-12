/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.MixedLayer

namespace TightCorner.Zen
open OAI.MatroidProphet OAI.MatroidProphet.Pivots Finset
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (D : ℕ → Set α) (G : ℕ → Finset α)
variable (h : ℕ) (p : ℝ)
variable (hG : Pairwise (fun i j => Disjoint (G i) (G j)))
variable (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

private theorem split_parities (f : ℤ → ℕ) :
    (∑ i ∈ range (pathHorizon h-1), f (-(i:ℤ))) ≤
      (∑ b ∈ parityPoints (activation h) 0, f b) + (∑ b ∈ parityPoints (activation h) 1, f b) := by
  have hd : Disjoint (parityPoints (activation h) 0) (parityPoints (activation h) 1) := by
    rw [disjoint_left]
    intro b h0 h1
    have hz : b%2 = 0 := ((mem_parityPoints _ _ _).mp h0).2.2
    have ho : b%2 = 1 := ((mem_parityPoints _ _ _).mp h1).2.2
    omega
  let g := fun i : ℕ => -(i:ℤ)
  have hi : Function.Injective g := by intro i j hij; unfold g at hij; omega
  rw [← sum_union hd, ← sum_image (f := f) (s := range (pathHorizon h-1)) hi.injOn]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  intro b hb
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hb
  rw [mem_union,mem_parityPoints,mem_parityPoints]
  have := mem_range.mp hi'
  unfold pathHorizon at this
  dsimp [g,activation]
  omega

private theorem before_bound (C T : Finset α) :
    (∑ i ∈ range (pathHorizon h-1), (beforeRank M hE κ D G h C T (-(i:ℤ)) : ℝ)) ≤
    2 * fairParityExpectation (fun a => (finalRankStatistic M hE κ D (mask G C) (mask G T) h (h+1)
      (G h) C T (boolParity a) : ℝ)) := by
  have he (a : Fin 2) : (∑ b ∈ parityPoints (activation h) a, beforeRank M hE κ D G h C T b) =
      finalRankStatistic M hE κ D (mask G C) (mask G T) h (h+1) (G h) C T a := by
    rw [sum_parityPoints]
    apply sum_congr rfl
    intro b _
    unfold beforeRank
    rw [unobservedBirthRegion_eq_nominalLayer M hE κ _ _ h _ _ a b]
  have hh := split_parities h (beforeRank M hE κ D G h C T)
  rw [he,he] at hh
  rw [fairParityExpectation,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact_mod_cast hh

include hG hp0 hp1 in
theorem mixed_transfer (Y : Finset α) (hY : ∀ e ∈ Y, e ∉ D h → e ∈ G h) :
    let q := fun _ : α => p
    p / 4 * bitsExpectation q univ (fun C => ((misses M hE κ D (mask G C) h Y (mask G C h)).card : ℝ)) ≤
    bitsExpectation q univ (fun C => bitsExpectation q univ (fun T => fairParityExpectation (fun a =>
      (finalRankStatistic M hE κ D (mask G C) (mask G T) h (h+1) (G h) C T (boolParity a) : ℝ)))) := by
  intro q
  have hm := miss_mixed M hE κ D G q h Y hG (fun _ => hp0) (fun _ => hp1) (G h) hY
  have hr := bitsExpectation_mono q (fun _ => hp0) (fun _ => hp1) univ (fun C _ =>
    bitsExpectation_mono q (fun _ => hp0) (fun _ => hp1) univ (fun T _ => before_bound M hE κ D G h C T))
  have hl := sum_le_sum (fun i hi => one_layer M hE κ D G h p hG hp0 hp1 i hi)
  rw [← mul_sum] at hl
  simp_rw [bitsExpectation_sum q univ (range (pathHorizon h-1))] at hm hr
  simp only [bitsExpectation_mul_left] at hr
  unfold q at hm hr ⊢
  linear_combination p/4 * hm + hl/2 + hr/2

end
end TightCorner.Zen
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
