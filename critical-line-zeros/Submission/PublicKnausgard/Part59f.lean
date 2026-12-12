/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part59e
section Src_Distinct67_WPF_MomDirichlet
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MA
theorem beta_nat (m k : ℕ) (z : ℝ) :
    ∫ x in (0:ℝ)..z, x ^ m * (z - x) ^ k =
      (m.factorial : ℝ) * k.factorial / (m + k + 1).factorial * z ^ (m + k + 1) := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [Nat.factorial_succ]
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  | succ k ih =>
    have hd1 : ∀ x ∈ Set.uIcc (0:ℝ) z, HasDerivAt (fun x => (z - x) ^ (k + 1))
        (-((k + 1 : ℝ) * (z - x) ^ k)) x := by
      intro x _
      have := (hasDerivAt_pow (k + 1) (z - x)).comp x ((hasDerivAt_id x).const_sub z)
      refine this.congr_deriv ?_
      simp
    have hd2 : ∀ x ∈ Set.uIcc (0:ℝ) z, HasDerivAt (fun x : ℝ => x ^ (m + 1) / (m + 1)) (x ^ m) x := by
      intro x _
      have := (hasDerivAt_pow (m + 1) x).div_const ((m : ℝ) + 1)
      refine this.congr_deriv ?_
      have : ((m : ℝ) + 1) ≠ 0 := by positivity
      simp only [add_tsub_cancel_right]
      push_cast
      field_simp
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd1 hd2
      (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero k), zero_mul, ne_eq, add_eq_zero, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_div, mul_zero, sub_zero, zero_sub] at h
    have e1 : (∫ x in (0:ℝ)..z, x ^ m * (z - x) ^ (k + 1)) = ∫ x in (0:ℝ)..z, (z - x) ^ (k + 1) * x ^ m := by
      congr 1; funext x; ring
    have e2 : (∫ x in (0:ℝ)..z, -((k + 1 : ℝ) * (z - x) ^ k) * (x ^ (m + 1) / (m + 1))) =
        -((k + 1 : ℝ) / (m + 1)) * ∫ x in (0:ℝ)..z, x ^ (m + 1) * (z - x) ^ k := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext x; ring
    rw [e1, h, e2, ih (m + 1)]
    rw [show m + 1 + k + 1 = m + (k + 1) + 1 by ring]
    rw [Nat.factorial_succ m, Nat.factorial_succ k]
    have : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
theorem conv_pow (m k : ℕ) (φ : ℝ → ℝ) (hφ : Measurable φ) (C R : ℝ) (hC : ∀ y, |φ y| ≤ C)
    (hR : ∀ y, R < y → φ y = 0) :
    ∫ x in Set.Ici (0:ℝ), x ^ m * ∫ y in Set.Ici (0:ℝ), y ^ k * φ (x + y) =
      (m.factorial : ℝ) * k.factorial / (m + k + 1).factorial *
        ∫ z in Set.Ici (0:ℝ), z ^ (m + k + 1) * φ z := by
  set G : ℝ → ℝ → ℝ := fun x z => if 0 ≤ x ∧ x ≤ z then x ^ m * ((z - x) ^ k * φ z) else 0 with hG
  have hin : ∀ x, ∫ y in Set.Ici (0:ℝ), y ^ k * φ (x + y) =
      ∫ z, if x ≤ z then (z - x) ^ k * φ z else 0 := by
    intro x
    rw [← integral_indicator measurableSet_Ici, ← integral_sub_right_eq_self _ x]
    congr 1; funext z
    by_cases hz : x ≤ z
    · rw [Set.indicator_of_mem (show z - x ∈ Set.Ici 0 from sub_nonneg.mpr hz), if_pos hz]
      simp
    · rw [Set.indicator_of_notMem (show z - x ∉ Set.Ici 0 from fun h => hz (sub_nonneg.mp h)), if_neg hz]
  have h1 : ∫ x in Set.Ici (0:ℝ), x ^ m * ∫ y in Set.Ici (0:ℝ), y ^ k * φ (x + y) = ∫ x, ∫ z, G x z := by
    rw [← integral_indicator measurableSet_Ici]
    congr 1; funext x
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ici 0 from hx), hin x, ← integral_const_mul]
      congr 1; funext z
      by_cases hz : x ≤ z
      · simp [G, hx, hz]
      · simp [G, hz]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ici 0 from hx)]
      simp [G, hx]
  have hR0 : ∀ x z, G x z ≠ 0 → 0 ≤ x ∧ x ≤ max R 0 ∧ 0 ≤ z ∧ z ≤ max R 0 := by
    intro x z h
    simp only [G] at h
    split_ifs at h with hxz
    · have hφz : φ z ≠ 0 := fun h0 => h (by rw [h0]; ring)
      have hz : z ≤ R := by
        by_contra hc
        exact hφz (hR z (not_le.mp hc))
      exact ⟨hxz.1, le_max_of_le_left (hxz.2.trans hz), hxz.1.trans hxz.2, le_max_of_le_left hz⟩
    · exact absurd rfl h
  have hint : Integrable (Function.uncurry G) (volume.prod volume) := by
    set R' := max R 0
    set B : Set (ℝ × ℝ) := Set.Icc (0, 0) (R', R')
    have hgi : Integrable (B.indicator fun _ => R' ^ m * (R' ^ k * C)) (volume.prod volume) :=
      (integrableOn_const (C := R' ^ m * (R' ^ k * C)) (isCompact_Icc.measure_lt_top).ne).integrable_indicator
        measurableSet_Icc
    have hmeas : Measurable (Function.uncurry G) := by
      have hs : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} :=
        (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_fst measurable_snd)
      refine Measurable.ite hs ?_ measurable_const
      exact (measurable_fst.pow_const m).mul (((measurable_snd.sub measurable_fst).pow_const k).mul
        (hφ.comp measurable_snd))
    refine Integrable.mono' hgi hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    by_cases h0 : Function.uncurry G p = 0
    · rw [h0, norm_zero]
      by_cases hp : p ∈ B
      · rw [Set.indicator_of_mem hp]
        have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
        have hR' : 0 ≤ R' := le_max_right _ _
        positivity
      · rw [Set.indicator_of_notMem hp]
    · obtain ⟨hx0, hxR, hz0, hzR⟩ := hR0 p.1 p.2 h0
      have hp : p ∈ B := ⟨⟨hx0, hz0⟩, ⟨hxR, hzR⟩⟩
      rw [Set.indicator_of_mem hp, Real.norm_eq_abs]
      simp only [Function.uncurry, G] at h0 ⊢
      split_ifs at h0 ⊢ with hxz
      · rw [abs_mul, abs_mul]
        have hxz' : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hxz.2
        have hzx : p.2 - p.1 ≤ R' := by linarith
        refine mul_le_mul ?_ (mul_le_mul ?_ (hC _) (abs_nonneg _) ?_) (by positivity) ?_
        · rw [abs_pow, abs_of_nonneg hx0]; exact pow_le_pow_left₀ hx0 hxR m
        · rw [abs_pow, abs_of_nonneg hxz']; exact pow_le_pow_left₀ hxz' hzx k
        · exact pow_nonneg (le_max_right _ _) k
        · exact pow_nonneg (le_max_right _ _) m
      · exact absurd rfl h0
  have h2 : ∀ z, ∫ x, G x z = if 0 ≤ z then (m.factorial : ℝ) * k.factorial / (m + k + 1).factorial *
      (z ^ (m + k + 1) * φ z) else 0 := by
    intro z
    have e : (fun x => G x z) = (Set.Icc 0 z).indicator (fun x => x ^ m * (z - x) ^ k * φ z) := by
      funext x
      simp only [G, Set.indicator, Set.mem_Icc]
      split_ifs <;> ring
    rw [e, integral_indicator measurableSet_Icc]
    split_ifs with hz
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hz, intervalIntegral.integral_mul_const,
        beta_nat]
      ring
    · rw [Set.Icc_eq_empty (by simpa using hz), Measure.restrict_empty, integral_zero_measure]
  rw [h1, integral_integral_swap hint, ← integral_indicator measurableSet_Ici, ← integral_const_mul]
  congr 1; funext z
  rw [h2 z]
  by_cases hz : 0 ≤ z
  · rw [if_pos hz, Set.indicator_of_mem (show z ∈ Set.Ici 0 from hz)]
  · rw [if_neg hz, Set.indicator_of_notMem (show z ∉ Set.Ici 0 from hz), mul_zero]
end Distinct67.WPF.MA
namespace Distinct67.WPF.Raw
theorem dirichlet_sum (d : ℕ) (n : Fin (d + 1) → ℕ) (φ : ℝ → ℝ) (hφ : Measurable φ) (hb : ∃ C, ∀ y, |φ y| ≤ C)
    (hs : ∃ R, ∀ y, R < y → φ y = 0) :
    ∫ v in Set.Ici (0 : Fin (d + 1) → ℝ), (∏ i, v i ^ n i) * φ (∑ i, v i) =
      (∏ i, ((n i).factorial : ℝ)) / (((∑ i, n i) + d).factorial : ℝ) *
        ∫ y in Set.Ici (0 : ℝ), y ^ ((∑ i, n i) + d) * φ y := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨R, hR⟩ := hs
  induction d generalizing φ C R with
  | zero =>
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, mul_one, add_zero]
    rw [div_self (by positivity), one_mul]
    have hp := volume_preserving_funUnique (Fin 1) ℝ
    have hpre : Set.Ici (0 : Fin 1 → ℝ) = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ici 0 := by
      ext v
      simp only [Set.mem_Ici, Set.mem_preimage, MeasurableEquiv.funUnique_apply, Pi.le_def, Pi.zero_apply]
      constructor
      · intro h; exact h _
      · intro h i; rw [Subsingleton.elim i default]; exact h
    rw [hpre]
    exact hp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) (fun y => y ^ n 0 * φ y) _
  | succ d ih =>
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) => ℝ) 0 with he
    have hp : MeasurePreserving e volume (volume.prod volume) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d + 2) => (volume : Measure ℝ)) 0
    set F : (Fin (d + 2) → ℝ) → ℝ := fun v => (∏ i, v i ^ n i) * φ (∑ i, v i) with hF
    have hFe : ∀ p : ℝ × (Fin (d + 1) → ℝ), F (e.symm p) =
        p.1 ^ n 0 * ((∏ j, p.2 j ^ n j.succ) * φ (p.1 + ∑ j, p.2 j)) := by
      intro p
      simp only [F, he, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
      simp [Fin.prod_univ_succ, Fin.sum_univ_succ, mul_assoc]
    have hpre : Set.Ici (0 : Fin (d + 2) → ℝ) = e ⁻¹' (Set.Ici 0 ×ˢ Set.Ici 0) := by
      ext v
      simp only [Set.mem_Ici, Set.mem_preimage, Set.mem_prod, he, MeasurableEquiv.piFinSuccAbove_apply,
        Pi.le_def, Pi.zero_apply]
      constructor
      · intro h; exact ⟨h 0, fun j => h _⟩
      · intro h i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact h.1
        · exact h.2 j
    have hint : IntegrableOn F (Set.Ici 0) := by
      set R' := max R 0
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
      have hG : IntegrableOn ((Set.Ici (0 : Fin (d + 2) → ℝ)).indicator F) (Set.Ici 0) := by
        refine integrableOn_Ici_of_bdd (C := R' ^ (∑ i, n i) * C) (R := R') ?_ (fun v hv => ?_) (fun v hv => ?_)
        · refine (Measurable.indicator ?_ measurableSet_Ici).aestronglyMeasurable
          exact (Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _).mul
            (hφ.comp (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))
        · by_cases hv0 : v ∈ Set.Ici 0
          · rw [Set.indicator_of_mem hv0]
            simp only [F, abs_mul, Finset.abs_prod, abs_pow]
            refine mul_le_mul ?_ (hC _) (abs_nonneg _) (by positivity)
            rw [← Finset.prod_pow_eq_pow_sum]
            exact Finset.prod_le_prod (fun i _ => by positivity) fun i _ =>
              pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_nonneg (hv i).1]; exact (hv i).2) _
          · rw [Set.indicator_of_notMem hv0, abs_zero]; positivity
        · have hv0 : v ∈ Set.Ici 0 := by
            by_contra h; exact hv (Set.indicator_of_notMem h _)
          rw [Set.indicator_of_mem hv0] at hv
          have hφv : φ (∑ i, v i) ≠ 0 := fun h0 => hv (by simp only [F, h0, mul_zero])
          have hsum : ∑ i, v i ≤ R := by
            by_contra hc; exact hφv (hR _ (not_le.mp hc))
          intro i
          refine ⟨hv0 i, le_max_of_le_left (le_trans ?_ hsum)⟩
          exact Finset.single_le_sum (fun j _ => hv0 j) (Finset.mem_univ i)
      exact (integrableOn_congr_fun (fun v hv => Set.indicator_of_mem hv F) measurableSet_Ici).mp hG
    have hint' : IntegrableOn (fun p => F (e.symm p)) (Set.Ici 0 ×ˢ Set.Ici 0) (volume.prod volume) := by
      rw [← hp.integrableOn_comp_preimage e.measurableEmbedding, ← hpre]
      convert hint using 1
      funext v; simp
    have step1 : ∫ v in Set.Ici (0 : Fin (d + 2) → ℝ), F v =
        ∫ x in Set.Ici (0:ℝ), ∫ u in Set.Ici (0 : Fin (d + 1) → ℝ), F (e.symm (x, u)) := by
      rw [← setIntegral_prod _ hint', ← hp.setIntegral_preimage_emb e.measurableEmbedding, ← hpre]
      simp
    have step2 : ∀ x, ∫ u in Set.Ici (0 : Fin (d + 1) → ℝ), F (e.symm (x, u)) =
        x ^ n 0 * ((∏ j : Fin (d + 1), ((n j.succ).factorial : ℝ)) / (((∑ j : Fin (d + 1), n j.succ) + d).factorial : ℝ) *
          ∫ y in Set.Ici (0 : ℝ), y ^ ((∑ j : Fin (d + 1), n j.succ) + d) * φ (x + y)) := by
      intro x
      simp only [hFe]
      rw [integral_const_mul]
      congr 1
      exact ih (fun j => n j.succ) (fun y => φ (x + y)) (hφ.comp (measurable_const_add x)) C (fun y => hC _)
        (R - x) (fun y hy => hR _ (by linarith))
    rw [step1]
    simp only [step2]
    have step3 : ∀ x, x ^ n 0 * ((∏ j : Fin (d + 1), ((n j.succ).factorial : ℝ)) / (((∑ j : Fin (d + 1), n j.succ) + d).factorial : ℝ) *
          ∫ y in Set.Ici (0 : ℝ), y ^ ((∑ j : Fin (d + 1), n j.succ) + d) * φ (x + y)) =
        (∏ j : Fin (d + 1), ((n j.succ).factorial : ℝ)) / (((∑ j : Fin (d + 1), n j.succ) + d).factorial : ℝ) *
          (x ^ n 0 * ∫ y in Set.Ici (0 : ℝ), y ^ ((∑ j : Fin (d + 1), n j.succ) + d) * φ (x + y)) := fun x => by ring
    simp only [step3]
    rw [integral_const_mul, MA.conv_pow _ _ φ hφ C R hC hR]
    have hP : ∏ i, ((n i).factorial : ℝ) = (n 0).factorial * ∏ j : Fin (d + 1), ((n j.succ).factorial : ℝ) :=
      Fin.prod_univ_succ _
    have hS : ∑ i, n i = n 0 + ∑ j : Fin (d + 1), n j.succ := Fin.sum_univ_succ _
    rw [hP, hS]
    rw [show n 0 + ((∑ j : Fin (d + 1), n j.succ) + d) + 1 = n 0 + ∑ j : Fin (d + 1), n j.succ + (d + 1) by ring]
    have h1 : (((∑ j : Fin (d + 1), n j.succ) + d).factorial : ℝ) ≠ 0 := by positivity
    field_simp
end Distinct67.WPF.Raw
end
end Src_Distinct67_WPF_MomDirichlet
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
