/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part60l
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomAASDir
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MAA
open Distinct67.WPF.Raw (setIntegral_Ici_comp_perm setIntegral_Ici_prod dirichlet_sum)
def ce (m : ℕ) : ℕ := if m = 0 then 0 else 2 * m
structure Nice {K : ℕ} (Φ : (Fin K → ℝ) → ℝ) : Prop where
  meas : Measurable Φ
  bdd : ∃ C, ∀ s, (∀ k, 0 ≤ s k) → |Φ s| ≤ C
  supp : ∃ R, ∀ s, (∀ k, 0 ≤ s k) → Φ s ≠ 0 → ∀ k, s k ≤ R
def Dop {K : ℕ} (m : Fin K → ℕ) (Φ : (Fin K → ℝ) → ℝ) : ℝ :=
  ∫ t in Set.Ici (0 : Fin K → ℝ), (∏ k, nw (ce (m k)) (t k)) * Φ (fun k => sv (ce (m k)) (t k))
theorem measurable_svv {K : ℕ} (E : Fin K → ℕ) : Measurable fun t : Fin K → ℝ => fun k => sv (E k) (t k) :=
  Measurable.of_eval fun k => (measurable_sv _).comp (measurable_pi_apply k)
theorem dop_integrable {K : ℕ} (m : Fin K → ℕ) {Φ : (Fin K → ℝ) → ℝ} (hΦ : Nice Φ) :
    IntegrableOn (fun t : Fin K → ℝ => (∏ k, nw (ce (m k)) (t k)) * Φ (fun k => sv (ce (m k)) (t k)))
      (Set.Ici 0) := by
  obtain ⟨C, hC⟩ := hΦ.bdd
  obtain ⟨R, hR⟩ := hΦ.supp
  refine integrableOn_nw (fun k => ce (m k)) (G := fun t => Φ (fun k => sv (ce (m k)) (t k)))
    (hΦ.meas.comp (measurable_svv _)) (C := C) (B := max 1 R) (le_max_left _ _)
    (fun x hx => hC _ fun k => sv_nonneg _ (hx k)) (fun x hx hne k hk => ?_)
  have := hR _ (fun k => sv_nonneg _ (hx k)) hne k
  rw [sv_of_ne hk] at this
  exact this.trans (le_max_right _ _)
theorem conv1 (φ : ℝ → ℝ) (hφ : Measurable φ) {C R : ℝ} (hC : ∀ z, 0 ≤ z → |φ z| ≤ C)
    (hR : ∀ z, 0 ≤ z → φ z ≠ 0 → z ≤ R) (a : ℕ) :
    ∫ x in Set.Ici (0 : ℝ), x ^ a * ∫ v in Set.Ici (0 : ℝ), v * φ (x + v) =
      (a.factorial : ℝ) / ((a + 2).factorial : ℝ) * ∫ y in Set.Ici (0 : ℝ), y ^ (a + 2) * φ y := by
  set φ' : ℝ → ℝ := fun z => if 0 ≤ z then φ z else 0 with hφ'
  have hm' : Measurable φ' := Measurable.ite measurableSet_Ici hφ measurable_const
  have hb' : ∃ C, ∀ y, |φ' y| ≤ C := ⟨max C 0, fun y => by
    simp only [hφ']; split_ifs with h
    · exact (hC y h).trans (le_max_left _ _)
    · simp⟩
  have hs' : ∃ R', ∀ y, R' < y → φ' y = 0 := ⟨max R 0, fun y hy => by
    simp only [hφ']
    split_ifs with h
    · by_contra hne
      have := hR y h hne
      linarith [le_max_left R 0]
    · rfl⟩
  have hD : ∫ v in Set.Ici (0 : Fin 2 → ℝ), (v 0 ^ a * v 1 ^ 1) * φ' (v 0 + v 1) =
      (a.factorial : ℝ) / ((a + 2).factorial : ℝ) * ∫ y in Set.Ici (0 : ℝ), y ^ (a + 1 + 1) * φ' y := by
    have h := dirichlet_sum 1 ![a, 1] φ' hm' hb' hs'
    have e1 : (∑ i, ![a, 1] i) + 1 = a + 1 + 1 := by simp [Fin.sum_univ_succ]
    have e2 : (∏ i, ((![a, 1] i).factorial : ℝ)) = a.factorial := by simp [Fin.prod_univ_succ]
    rw [e1, e2] at h
    rw [show a + 2 = a + 1 + 1 by ring, ← h]
    congr 1
    funext v
    simp [Fin.sum_univ_succ, Fin.prod_univ_succ]
  have hint : IntegrableOn (fun v : Fin 2 → ℝ => (v 0 ^ a * v 1 ^ 1) * φ' (v 0 + v 1)) (Set.Ici 0) := by
    obtain ⟨C', hC'⟩ := hb'
    refine integrableOn_box ((((measurable_pi_apply 0).pow_const a).mul ((measurable_pi_apply 1).pow_const 1)).mul
      (hm'.comp ((measurable_pi_apply 0).add (measurable_pi_apply 1)))) (C := (max R 0) ^ a * (max R 0) ^ 1 * C')
      (R := max R 0) (fun x hx => ?_) (fun x hx hne i => ?_)
    · rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (hx 0).1, abs_of_nonneg (hx 1).1]
      have h0 : 0 ≤ (max R 0) := le_max_right _ _
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (hx 0).1 (hx 0).2 a) (pow_le_pow_left₀ (hx 1).1 (hx 1).2 1)
        (pow_nonneg (hx 1).1 _) (pow_nonneg h0 _)) (hC' _) (abs_nonneg _) (by positivity)
    · have h1 : φ' (x 0 + x 1) ≠ 0 := right_ne_zero_of_mul hne
      have h2 : x 0 + x 1 ≤ max R 0 := by
        by_contra h
        exact h1 (by
          simp only [hφ']
          split_ifs with h3
          · by_contra h4
            have := hR _ h3 h4
            exact h (by linarith [le_max_left R 0])
          · rfl)
      have := hx 0; have := hx 1
      fin_cases i
      · show x 0 ≤ max R 0; linarith
      · show x 1 ≤ max R 0; linarith
  rw [split0 _ hint] at hD
  have hin : ∀ x : ℝ, ∫ y in Set.Ici (0 : Fin 1 → ℝ), ((Fin.cons x y : Fin 2 → ℝ) 0 ^ a *
      (Fin.cons x y : Fin 2 → ℝ) 1 ^ 1) * φ' ((Fin.cons x y : Fin 2 → ℝ) 0 + (Fin.cons x y : Fin 2 → ℝ) 1) =
      x ^ a * ∫ v in Set.Ici (0 : ℝ), v * φ' (x + v) := by
    intro x
    have := setIntegral_Ici_prod (r := 1) (fun _ v => v * φ' (x + v))
    simp only [Fin.prod_univ_one] at this
    rw [← this, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ => ?_
    simp only [Fin.cons_zero, Fin.cons_one, pow_one]
    ring
  simp_rw [hin] at hD
  have e1 : ∫ x in Set.Ici (0 : ℝ), x ^ a * ∫ v in Set.Ici (0 : ℝ), v * φ' (x + v) =
      ∫ x in Set.Ici (0 : ℝ), x ^ a * ∫ v in Set.Ici (0 : ℝ), v * φ (x + v) := by
    refine setIntegral_congr_fun measurableSet_Ici fun x hx => ?_
    congr 1
    refine setIntegral_congr_fun measurableSet_Ici fun v hv => ?_
    simp only [hφ', Set.mem_Ici] at hx hv ⊢
    rw [if_pos (by linarith)]
  have e2 : ∫ y in Set.Ici (0 : ℝ), y ^ (a + 1 + 1) * φ' y = ∫ y in Set.Ici (0 : ℝ), y ^ (a + 2) * φ y := by
    refine setIntegral_congr_fun measurableSet_Ici fun y hy => ?_
    simp only [hφ', Set.mem_Ici] at hy ⊢
    rw [if_pos hy]
  rw [e1, e2] at hD
  rw [hD]
theorem step1 (φ : ℝ → ℝ) (hφ : Measurable φ) {C R : ℝ} (hC : ∀ z, 0 ≤ z → |φ z| ≤ C)
    (hR : ∀ z, 0 ≤ z → φ z ≠ 0 → z ≤ R) (n : ℕ) :
    ∫ x in Set.Ici (0 : ℝ), nw (ce n) x * ∫ v in Set.Ici (0 : ℝ), v * φ (sv (ce n) x + v) =
      ∫ x in Set.Ici (0 : ℝ), nw (ce (n + 1)) x * φ (sv (ce (n + 1)) x) := by
  cases n with
  | zero =>
    simp only [ce, if_true, nw, sv, zero_add, Nat.succ_ne_zero, if_false, mul_one]
    rw [integral_mul_const, int_ind_one, one_mul]
    simp
  | succ n =>
    have h1 : ce (n + 1) = (2 * n + 1) + 1 := by simp [ce]; ring
    have h2 : ce (n + 1 + 1) = (2 * n + 3) + 1 := by simp [ce]; ring
    rw [h1, h2]
    simp only [nw, sv, Nat.succ_ne_zero, if_false]
    have hc := conv1 φ hφ hC hR (2 * n + 1)
    simp_rw [div_mul_eq_mul_div, integral_div, hc]
    rw [show 2 * n + 1 + 2 = 2 * n + 3 by ring]
    have : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
def addAt {K : ℕ} (s : Fin K → ℝ) (k0 : Fin K) (v : ℝ) : Fin K → ℝ := fun k => s k + if k0 = k then v else 0
def psi {K : ℕ} (Φ : (Fin K → ℝ) → ℝ) (k0 : Fin K) (s : Fin K → ℝ) : ℝ :=
  ∫ v in Set.Ici (0 : ℝ), v * Φ (addAt s k0 v)
theorem measurable_addAt {K : ℕ} (k0 : Fin K) :
    Measurable fun p : (Fin K → ℝ) × ℝ => addAt p.1 k0 p.2 := by
  refine Measurable.of_eval fun k => ?_
  by_cases h : k0 = k
  · simp only [addAt, h, if_true]
    exact ((measurable_pi_apply k).comp measurable_fst).add measurable_snd
  · simp only [addAt, h, if_false, add_zero]
    exact (measurable_pi_apply k).comp measurable_fst
theorem addAt_nonneg {K : ℕ} {s : Fin K → ℝ} (hs : ∀ k, 0 ≤ s k) (k0 : Fin K) {v : ℝ} (hv : 0 ≤ v) (k : Fin K) :
    0 ≤ addAt s k0 v k := by
  unfold addAt; split_ifs <;> linarith [hs k]
theorem le_addAt {K : ℕ} (s : Fin K → ℝ) (k0 : Fin K) {v : ℝ} (hv : 0 ≤ v) (k : Fin K) : s k ≤ addAt s k0 v k := by
  unfold addAt; split_ifs <;> linarith
theorem psi_nice {K : ℕ} {Φ : (Fin K → ℝ) → ℝ} (hΦ : Nice Φ) (k0 : Fin K) : Nice (psi Φ k0) := by
  obtain ⟨C, hC⟩ := hΦ.bdd
  obtain ⟨R, hR⟩ := hΦ.supp
  have hzero : ∀ s : Fin K → ℝ, (∀ k, 0 ≤ s k) → ∀ v, 0 ≤ v → max R 0 < v → v * Φ (addAt s k0 v) = 0 := by
    intro s hs v hv hvR
    by_contra hne
    have h1 := hR _ (fun k => addAt_nonneg hs k0 hv k) (right_ne_zero_of_mul hne) k0
    simp only [addAt, if_true] at h1
    linarith [hs k0, le_max_left R 0]
  refine ⟨?_, ⟨max R 0 * max C 0 * max R 0, fun s hs => ?_⟩, ⟨R, fun s hs hne k => ?_⟩⟩
  · have hm : Measurable fun p : (Fin K → ℝ) × ℝ => p.2 * Φ (addAt p.1 k0 p.2) :=
      measurable_snd.mul (hΦ.meas.comp (measurable_addAt k0))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ici (0 : ℝ)))).measurable
  · unfold psi
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Icc (0 : ℝ) (max R 0)) measurableSet_Ici
      Set.Icc_subset_Ici_self (fun v hv => by
        obtain ⟨hv1, hv2⟩ := hv
        simp only [Set.mem_Ici] at hv1
        simp only [Set.mem_Icc, not_and, not_le] at hv2
        exact hzero s hs v hv1 (hv2 hv1))]
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : ℝ) (max R 0))
      (f := fun v => v * Φ (addAt s k0 v)) (C := max R 0 * max C 0) measure_Icc_lt_top (fun v hv => by
        obtain ⟨hv1, hv2⟩ := hv
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hv1]
        exact mul_le_mul hv2 ((hC _ fun k => addAt_nonneg hs k0 hv1 k).trans (le_max_left _ _)) (abs_nonneg _)
          (le_max_right _ _))
    rw [Real.norm_eq_abs, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [le_max_right R 0]),
      sub_zero] at h
    exact h
  · have : ∃ v, 0 ≤ v ∧ v * Φ (addAt s k0 v) ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (setIntegral_eq_zero_of_forall_eq_zero fun v hv => h v hv)
    obtain ⟨v, hv, hne'⟩ := this
    exact (le_addAt s k0 hv k).trans (hR _ (fun k => addAt_nonneg hs k0 hv k) (right_ne_zero_of_mul hne') k)
theorem insertNth_sv {K : ℕ} (E : Fin (K + 1) → ℕ) (k0 : Fin (K + 1)) (x : ℝ) (y : Fin K → ℝ) :
    (fun k => sv (E k) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) =
      (Fin.insertNth k0 (sv (E k0) x) (fun j => sv (E (k0.succAbove j)) (y j)) : Fin (K + 1) → ℝ) := by
  funext k
  refine Fin.succAboveCases k0 ?_ (fun j => ?_) k
  · simp [Fin.insertNth_apply_same]
  · simp [Fin.insertNth_apply_succAbove]
theorem addAt_insertNth {K : ℕ} (k0 : Fin (K + 1)) (a : ℝ) (b : Fin K → ℝ) (v : ℝ) :
    addAt (Fin.insertNth k0 a b) k0 v = Fin.insertNth k0 (a + v) b := by
  funext k
  refine Fin.succAboveCases k0 ?_ (fun j => ?_) k
  · simp [addAt, Fin.insertNth_apply_same]
  · simp [addAt, Fin.insertNth_apply_succAbove, (Fin.succAbove_ne k0 j).symm]
theorem measurable_insertNth {K : ℕ} (k0 : Fin (K + 1)) (b : Fin K → ℝ) :
    Measurable fun z : ℝ => (Fin.insertNth k0 z b : Fin (K + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) k0).symm.measurable.comp
    (measurable_id.prodMk measurable_const)
theorem insertNth_nonneg {K : ℕ} (k0 : Fin (K + 1)) {z : ℝ} (hz : 0 ≤ z) {b : Fin K → ℝ} (hb : ∀ j, 0 ≤ b j)
    (k : Fin (K + 1)) : 0 ≤ (Fin.insertNth k0 z b : Fin (K + 1) → ℝ) k := by
  refine Fin.succAboveCases k0 ?_ (fun j => ?_) k
  · simpa [Fin.insertNth_apply_same] using hz
  · simpa [Fin.insertNth_apply_succAbove] using hb j
theorem dop_step {K : ℕ} (m : Fin (K + 1) → ℕ) {Φ : (Fin (K + 1) → ℝ) → ℝ} (hΦ : Nice Φ) (k0 : Fin (K + 1)) :
    Dop m (psi Φ k0) = Dop (fun k => m k + if k0 = k then 1 else 0) Φ := by
  set m' : Fin (K + 1) → ℕ := fun k => m k + if k0 = k then 1 else 0 with hm'
  have hm0 : m' k0 = m k0 + 1 := by simp [hm']
  have hmj : ∀ j, m' (k0.succAbove j) = m (k0.succAbove j) := fun j => by
    simp [hm', (Fin.succAbove_ne k0 j).symm]
  obtain ⟨C, hC⟩ := hΦ.bdd
  obtain ⟨R, hR⟩ := hΦ.supp
  rw [Dop, Dop, splitAt' k0 _ (dop_integrable m (psi_nice hΦ k0)), splitAt' k0 _ (dop_integrable m' hΦ)]
  refine setIntegral_congr_fun measurableSet_Ici fun y hy => ?_
  simp only [Set.mem_Ici] at hy
  set b : Fin K → ℝ := fun j => sv (ce (m (k0.succAbove j))) (y j) with hb
  have hb0 : ∀ j, 0 ≤ b j := fun j => sv_nonneg _ (hy j)
  set P : ℝ := ∏ j, nw (ce (m (k0.succAbove j))) (y j) with hP
  have hφ : Measurable fun z => Φ (Fin.insertNth k0 z b) := hΦ.meas.comp (measurable_insertNth k0 b)
  have hstep := step1 (fun z => Φ (Fin.insertNth k0 z b)) hφ (C := C) (R := R)
    (fun z hz => hC _ (insertNth_nonneg k0 hz hb0)) (fun z hz hne => by
      have := hR _ (insertNth_nonneg k0 hz hb0) hne k0
      simpa [Fin.insertNth_apply_same] using this) (m k0)
  have e1 : ∀ x, (∏ k, nw (ce (m k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) *
      psi Φ k0 (fun k => sv (ce (m k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) =
      P * (nw (ce (m k0)) x * ∫ v in Set.Ici (0 : ℝ), v * Φ (Fin.insertNth k0 (sv (ce (m k0)) x + v) b)) := by
    intro x
    rw [Fin.prod_univ_succAbove _ k0, insertNth_sv (fun k => ce (m k)) k0]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, psi, addAt_insertNth]
    ring
  have e2 : ∀ x, (∏ k, nw (ce (m' k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) *
      Φ (fun k => sv (ce (m' k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) =
      P * (nw (ce (m k0 + 1)) x * Φ (Fin.insertNth k0 (sv (ce (m k0 + 1)) x) b)) := by
    intro x
    rw [Fin.prod_univ_succAbove _ k0, insertNth_sv (fun k => ce (m' k)) k0]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hm0, hmj]
    ring
  calc (∫ x in Set.Ici (0 : ℝ), (∏ k, nw (ce (m k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) *
        psi Φ k0 (fun k => sv (ce (m k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)))
      = ∫ x in Set.Ici (0 : ℝ), P * (nw (ce (m k0)) x *
          ∫ v in Set.Ici (0 : ℝ), v * Φ (Fin.insertNth k0 (sv (ce (m k0)) x + v) b)) := by
        congr 1; funext x; exact e1 x
    _ = P * ∫ x in Set.Ici (0 : ℝ), nw (ce (m k0 + 1)) x * Φ (Fin.insertNth k0 (sv (ce (m k0 + 1)) x) b) := by
        rw [integral_const_mul, hstep]
    _ = ∫ x in Set.Ici (0 : ℝ), (∏ k, nw (ce (m' k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) *
          Φ (fun k => sv (ce (m' k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) := by
        rw [← integral_const_mul]; congr 1; funext x; exact (e2 x).symm
def cellSum {r K : ℕ} (c : Fin r → Fin K) (u : Fin r → ℝ) : Fin K → ℝ := fun k => ∑ i, if c i = k then u i else 0
def cellSize {r K : ℕ} (c : Fin r → Fin K) : Fin K → ℕ := fun k => ∑ i, if c i = k then 1 else 0
theorem cellSum_nonneg {r K : ℕ} (c : Fin r → Fin K) {u : Fin r → ℝ} (hu : ∀ i, 0 ≤ u i) (k : Fin K) :
    0 ≤ cellSum c u k :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hu i]
theorem le_cellSum {r K : ℕ} (c : Fin r → Fin K) {u : Fin r → ℝ} (hu : ∀ i, 0 ≤ u i) (i : Fin r) :
    u i ≤ cellSum c u (c i) := by
  unfold cellSum
  have := Finset.single_le_sum (f := fun j => if c j = c i then u j else 0) (fun j _ => by
    split_ifs <;> simp [hu j]) (Finset.mem_univ i)
  simpa using this
theorem measurable_cellSum {r K : ℕ} (c : Fin r → Fin K) : Measurable (cellSum c) := by
  refine Measurable.of_eval fun k => Finset.measurable_sum _ fun i _ => ?_
  by_cases h : c i = k
  · simp only [h, if_true]; exact measurable_pi_apply i
  · simp only [h, if_false]; exact measurable_const
theorem mcd_integrable {r K : ℕ} (c : Fin r → Fin K) {Φ : (Fin K → ℝ) → ℝ} (hΦ : Nice Φ) :
    IntegrableOn (fun u : Fin r → ℝ => (∏ i, u i) * Φ (cellSum c u)) (Set.Ici 0) := by
  obtain ⟨C, hC⟩ := hΦ.bdd
  obtain ⟨R, hR⟩ := hΦ.supp
  refine integrableOn_box ((Finset.measurable_prod _ fun i _ => measurable_pi_apply i).mul
    (hΦ.meas.comp (measurable_cellSum c))) (C := (max R 0) ^ r * C) (R := max R 0) (fun x hx => ?_)
    (fun x hx hne i => ?_)
  · rw [abs_mul, Finset.abs_prod]
    have h1 : ∏ i, |x i| ≤ (max R 0) ^ r := by
      calc ∏ i, |x i| ≤ ∏ _i : Fin r, max R 0 :=
            Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by rw [abs_of_nonneg (hx i).1]; exact (hx i).2
        _ = (max R 0) ^ r := by simp [Finset.prod_const]
    exact mul_le_mul h1 (hC _ (cellSum_nonneg c fun i => (hx i).1)) (abs_nonneg _)
      (pow_nonneg (le_max_right _ _) _)
  · exact (le_cellSum c hx i).trans ((hR _ (cellSum_nonneg c hx) (right_ne_zero_of_mul hne) (c i)).trans
      (le_max_left _ _))
theorem cellSum_snoc {r K : ℕ} (c : Fin (r + 1) → Fin K) (u : Fin r → ℝ) (v : ℝ) :
    cellSum c (Fin.snoc u v) = addAt (cellSum (fun i => c (Fin.castSucc i)) u) (c (Fin.last r)) v := by
  funext k
  simp only [cellSum, addAt, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
theorem cellSize_succ {r K : ℕ} (c : Fin (r + 1) → Fin K) :
    cellSize c = fun k => cellSize (fun i => c (Fin.castSucc i)) k + if c (Fin.last r) = k then 1 else 0 := by
  funext k
  simp only [cellSize, Fin.sum_univ_castSucc]
theorem Dop_zero {K : ℕ} (Φ : (Fin K → ℝ) → ℝ) : Dop (fun _ => 0) Φ = Φ 0 := by
  have h1 : ∀ t : Fin K → ℝ, (∏ k, nw (ce 0) (t k)) * Φ (fun k => sv (ce 0) (t k)) =
      Φ 0 * ∏ k, (fun _ (x : ℝ) => ind (x ≤ 1)) k (t k) := fun t => by
    have : (fun k => sv (ce 0) (t k)) = 0 := by funext k; simp [ce, sv]
    rw [this]; simp [ce, nw]; ring
  rw [Dop]
  simp_rw [h1]
  rw [integral_const_mul, setIntegral_Ici_prod (fun _ x => ind (x ≤ 1))]
  simp [int_ind_one]
theorem mcd {K : ℕ} : ∀ (r : ℕ) (c : Fin r → Fin K) (Φ : (Fin K → ℝ) → ℝ), Nice Φ →
    ∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) * Φ (cellSum c u) = Dop (cellSize c) Φ := by
  intro r
  induction r with
  | zero =>
    intro c Φ _
    have hc : cellSize c = fun _ => 0 := by funext k; simp [cellSize]
    have hs : ∀ u : Fin 0 → ℝ, cellSum c u = 0 := fun u => by funext k; simp [cellSum, Finset.univ_eq_empty]
    rw [hc, Dop_zero]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, hs]
    have := setIntegral_Ici_prod (r := 0) (fun _ _ => (1 : ℝ))
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at this
    rw [integral_const, smul_eq_mul]
    have h2 : (volume.restrict (Set.Ici (0 : Fin 0 → ℝ))).real Set.univ = 1 := by
      have h3 := integral_const (μ := volume.restrict (Set.Ici (0 : Fin 0 → ℝ))) (1 : ℝ)
      rw [smul_eq_mul, mul_one] at h3
      rw [← h3, this]
    rw [h2, one_mul]
  | succ r ih =>
    intro c Φ hΦ
    cases K with
    | zero => exact (c 0).elim0
    | succ K =>
      rw [splitLast _ (mcd_integrable c hΦ)]
      have h1 : ∀ u : Fin r → ℝ, ∫ v in Set.Ici (0 : ℝ), (∏ i, (Fin.snoc u v : Fin (r + 1) → ℝ) i) *
          Φ (cellSum c (Fin.snoc u v)) = (∏ i, u i) * psi Φ (c (Fin.last r)) (cellSum (fun i => c (Fin.castSucc i)) u) := by
        intro u
        simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, cellSum_snoc, psi]
        rw [← integral_const_mul]
        congr 1
        funext v
        ring
      simp_rw [h1]
      rw [ih _ _ (psi_nice hΦ _), dop_step _ hΦ, cellSize_succ]
end Distinct67.WPF.MAA
end
end Src_Distinct67_WPF_MomAASDir
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
