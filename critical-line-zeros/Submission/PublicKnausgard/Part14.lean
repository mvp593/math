/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part13
import Lean
section Src_BHB_MainT2_Elem

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

namespace EL

theorem inj_upper : Function.Injective (fun p : ℕ × ℕ => (p.1, p.1 + 1 + p.2)) := by
  rintro ⟨m, i⟩ ⟨m', i'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1
  have : i = i' := by omega
  rw [this]

theorem inj_lower : Function.Injective (fun p : ℕ × ℕ => (p.1 + 1 + p.2, p.1)) := by
  rintro ⟨m, i⟩ ⟨m', i'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h2
  have : i = i' := by omega
  rw [this]

theorem inj_diag : Function.Injective (fun m : ℕ => (m, m)) := fun a b h => by
  simpa using congrArg Prod.fst h

end EL

theorem summable_hyperbola_pieces {f : ℕ → ℕ → ℂ} (hf : Summable (Function.uncurry f)) :
    Summable (fun m : ℕ => ∑' i : ℕ, f m (m + 1 + i)) ∧
    Summable (fun j : ℕ => ∑' i : ℕ, f (j + 1 + i) j) ∧
    Summable (fun m : ℕ => f m m) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (hf.comp_injective EL.inj_upper).prod
  · exact (hf.comp_injective EL.inj_lower).prod
  · exact hf.comp_injective EL.inj_diag

theorem tsum_hyperbola_split {f : ℕ → ℕ → ℂ} (hf : Summable (Function.uncurry f)) :
    ∑' m : ℕ, ∑' j : ℕ, f m j
      = ∑' m : ℕ, ∑' i : ℕ, f m (m + 1 + i) + ∑' j : ℕ, ∑' i : ℕ, f (j + 1 + i) j
        + ∑' m : ℕ, f m m := by
  set F : ℕ × ℕ → ℂ := Function.uncurry f with hF
  set A : Set (ℕ × ℕ) := {p | p.1 < p.2} with hA
  set B : Set (ℕ × ℕ) := {p | p.2 < p.1} with hB
  set D : Set (ℕ × ℕ) := {p | p.1 = p.2} with hD
  have hsplit : ∀ p, F p = A.indicator F p + B.indicator F p + D.indicator F p := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · have ha : p ∈ A := h
      have hb : p ∉ B := by simp only [hB, Set.mem_ofPred_eq]; omega
      have hd : p ∉ D := by simp only [hD, Set.mem_ofPred_eq]; omega
      rw [Set.indicator_of_mem ha, Set.indicator_of_notMem hb, Set.indicator_of_notMem hd]
      simp
    · have ha : p ∉ A := by simp only [hA, Set.mem_ofPred_eq]; omega
      have hb : p ∉ B := by simp only [hB, Set.mem_ofPred_eq]; omega
      have hd : p ∈ D := h
      rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem hb, Set.indicator_of_mem hd]
      simp
    · have ha : p ∉ A := by simp only [hA, Set.mem_ofPred_eq]; omega
      have hb : p ∈ B := h
      have hd : p ∉ D := by simp only [hD, Set.mem_ofPred_eq]; omega
      rw [Set.indicator_of_notMem ha, Set.indicator_of_mem hb, Set.indicator_of_notMem hd]
      simp
  have h1 : ∑' p, A.indicator F p = ∑' m : ℕ, ∑' i : ℕ, f m (m + 1 + i) := by
    rw [← EL.inj_upper.tsum_eq (f := A.indicator F)]
    · have : (fun c : ℕ × ℕ => A.indicator F (c.1, c.1 + 1 + c.2))
          = fun c : ℕ × ℕ => F (c.1, c.1 + 1 + c.2) := by
        funext c
        exact Set.indicator_of_mem (show (c.1, c.1 + 1 + c.2) ∈ A by
          simp only [hA, Set.mem_ofPred_eq]; omega) _
      rw [this]
      exact (hf.comp_injective EL.inj_upper).tsum_prod
    · intro p hp
      have hpA : p ∈ A := by
        by_contra h
        exact hp (Set.indicator_of_notMem h _)
      have hlt : p.1 < p.2 := hpA
      refine ⟨(p.1, p.2 - p.1 - 1), ?_⟩
      ext
      · rfl
      · simp only; omega
  have h2 : ∑' p, B.indicator F p = ∑' j : ℕ, ∑' i : ℕ, f (j + 1 + i) j := by
    rw [← EL.inj_lower.tsum_eq (f := B.indicator F)]
    · have : (fun c : ℕ × ℕ => B.indicator F (c.1 + 1 + c.2, c.1))
          = fun c : ℕ × ℕ => F (c.1 + 1 + c.2, c.1) := by
        funext c
        exact Set.indicator_of_mem (show (c.1 + 1 + c.2, c.1) ∈ B by
          simp only [hB, Set.mem_ofPred_eq]; omega) _
      rw [this]
      exact (hf.comp_injective EL.inj_lower).tsum_prod
    · intro p hp
      have hpB : p ∈ B := by
        by_contra h
        exact hp (Set.indicator_of_notMem h _)
      have hlt : p.2 < p.1 := hpB
      refine ⟨(p.2, p.1 - p.2 - 1), ?_⟩
      ext
      · simp only; omega
      · rfl
  have h3 : ∑' p, D.indicator F p = ∑' m : ℕ, f m m := by
    rw [← EL.inj_diag.tsum_eq (f := D.indicator F)]
    · refine tsum_congr fun m => ?_
      exact Set.indicator_of_mem (show (m, m) ∈ D from rfl) _
    · intro p hp
      have hpD : p ∈ D := by
        by_contra h
        exact hp (Set.indicator_of_notMem h _)
      have heq : p.1 = p.2 := hpD
      exact ⟨p.1, Prod.ext rfl heq⟩
  calc ∑' m : ℕ, ∑' j : ℕ, f m j = ∑' p, F p := (hf.tsum_prod).symm
    _ = ∑' p, (A.indicator F p + B.indicator F p + D.indicator F p) := tsum_congr hsplit
    _ = _ := by
        rw [Summable.tsum_add ((hf.indicator A).add (hf.indicator B)) (hf.indicator D),
          Summable.tsum_add (hf.indicator A) (hf.indicator B), h1, h2, h3]

theorem norm_one_sub_e (α : ℝ) : ‖1 - e α‖ = 2 * |Real.sin (π * α)| := by
  have h1 : (1 : ℂ) - e α
      = cexp (((π * α : ℝ) : ℂ) * I) * (-2 * I * ((Real.sin (π * α) : ℝ) : ℂ)) := by
    unfold BHB.e
    rw [Complex.ofReal_sin, Complex.sin]
    have h2 : cexp (2 * π * I * α)
        = cexp (((π * α : ℝ) : ℂ) * I) * cexp (((π * α : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h3 : cexp (((π * α : ℝ) : ℂ) * I) * cexp (-((π * α : ℝ) : ℂ) * I) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [h2]
    linear_combination (-1 : ℂ) * h3
      + (cexp (((π * α : ℝ) : ℂ) * I) * cexp (-((π * α : ℝ) : ℂ) * I)
          - cexp (((π * α : ℝ) : ℂ) * I) * cexp (((π * α : ℝ) : ℂ) * I)) * Complex.I_mul_I
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_I, Real.norm_eq_abs]
  norm_num

theorem norm_sum_e_le {α : ℝ} (hα : Real.sin (π * α) ≠ 0) (a : ℝ) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, e ((a + i) * α)‖ ≤ 1 / |Real.sin (π * α)| := by
  have hpos : 0 < |Real.sin (π * α)| := abs_pos.mpr hα
  have hne : e α ≠ 1 := by
    intro h
    have := norm_one_sub_e α
    rw [h, sub_self, norm_zero] at this
    linarith
  have hpow : ∀ i : ℕ, e ((a + i) * α) = e (a * α) * e α ^ i := by
    intro i
    rw [add_mul, BHB.e_add]
    congr 1
    unfold BHB.e
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hpow]
  rw [← Finset.mul_sum, geom_sum_eq hne, norm_mul, BHB.norm_e, one_mul, norm_div]
  have h1 : ‖e α ^ N - 1‖ ≤ 2 := by
    calc ‖e α ^ N - 1‖ ≤ ‖e α ^ N‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, BHB.norm_e]; norm_num
  have h2 : ‖e α - 1‖ = 2 * |Real.sin (π * α)| := by rw [← norm_neg, neg_sub, norm_one_sub_e]
  rw [h2, div_le_div_iff₀ (by positivity) hpos]
  nlinarith

namespace EL

theorem intervalIntegrable_of_Ioi {g : ℝ → ℝ} {a x y : ℝ} (hg : IntegrableOn g (Set.Ioi a))
    (hax : a ≤ x) (hxy : x ≤ y) : IntervalIntegrable g volume x y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
  exact hg.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hax))

theorem integral_le_Ioi {g : ℝ → ℝ} {a x y : ℝ} (hg : IntegrableOn g (Set.Ioi a))
    (hg0 : ∀ t, a < t → 0 ≤ g t) (hax : a ≤ x) (hxy : x ≤ y) :
    ∫ t in x..y, g t ≤ ∫ t in Set.Ioi a, g t := by
  rw [intervalIntegral.integral_of_le hxy]
  refine setIntegral_mono_set hg ?_ ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => hg0 t ht)
  · exact LE.le.eventuallyLE (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hax))

theorem abs_sub_le_integral {f f' : ℝ → ℝ} {a x y : ℝ}
    (hf : ∀ t : ℝ, a ≤ t → HasDerivAt f (f' t) t) (hf' : IntegrableOn f' (Set.Ioi a))
    (hax : a ≤ x) (hxy : x ≤ y) : |f y - f x| ≤ ∫ t in x..y, |f' t| := by
  have hii : IntervalIntegrable f' volume x y := intervalIntegrable_of_Ioi hf' hax hxy
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := f') (a := x) (b := y)
    (fun t ht => hf t (by rw [Set.uIcc_of_le hxy] at ht; linarith [ht.1])) hii
  rw [← h]
  have h2 := intervalIntegral.norm_integral_le_integral_norm (f := f') (μ := volume) hxy
  simpa only [Real.norm_eq_abs] using h2

end EL

theorem abel_tsum_le {f f' : ℝ → ℝ} {J : ℕ} {α : ℝ} (hα : Real.sin (π * α) ≠ 0)
    (hf : ∀ x : ℝ, (J : ℝ) + 1 ≤ x → HasDerivAt f (f' x) x)
    (hf' : IntegrableOn f' (Set.Ioi ((J : ℝ) + 1)))
    (hs : Summable (fun i : ℕ => f ((J : ℝ) + 1 + i))) :
    ‖∑' i : ℕ, (f ((J : ℝ) + 1 + i) : ℂ) * e (((J : ℝ) + 1 + i) * α)‖
      ≤ 1 / |Real.sin (π * α)| * ∫ x in Set.Ioi ((J : ℝ) + 1), |f' x| := by
  set S : ℝ := 1 / |Real.sin (π * α)| with hS
  have hSpos : 0 ≤ S := by positivity
  set g : ℕ → ℝ := fun i => f ((J : ℝ) + 1 + i) with hg
  set c : ℕ → ℂ := fun i => e (((J : ℝ) + 1 + i) * α) with hc
  set I0 : ℝ := ∫ x in Set.Ioi ((J : ℝ) + 1), |f' x| with hI0
  set a : ℕ → ℝ := fun i => (J : ℝ) + 1 + i with ha
  have ha_mono : ∀ i : ℕ, a i ≤ a (i + 1) := by intro i; simp only [ha]; push_cast; linarith
  have ha_ge : ∀ i : ℕ, (J : ℝ) + 1 ≤ a i := by
    intro i; simp only [ha]; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
  have hE : ∀ n : ℕ, ‖∑ i ∈ Finset.range n, c i‖ ≤ S := fun n => norm_sum_e_le hα ((J:ℝ)+1) n
  have hsum : Summable (fun i : ℕ => (g i : ℂ) * c i) := by
    refine Summable.of_norm_bounded hs.abs (fun i => ?_)
    rw [norm_mul, BHB.norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hV : ∀ i : ℕ, |g (i + 1) - g i| ≤ ∫ t in (a i)..(a (i + 1)), |f' t| := fun i =>
    EL.abs_sub_le_integral hf hf' (ha_ge i) (ha_mono i)
  have hpart : ∀ n : ℕ, ‖∑ i ∈ Finset.range n, (g i : ℂ) * c i‖ ≤ S * (|g (n - 1)| + I0) := by
    intro n
    have h1 : ∑ i ∈ Finset.range n, (g i : ℂ) * c i = ∑ i ∈ Finset.range n, g i • c i :=
      Finset.sum_congr rfl fun i _ => (Complex.real_smul).symm
    rw [h1, Finset.sum_range_by_parts]
    have hint : ∑ i ∈ Finset.range (n - 1), |g (i + 1) - g i| ≤ I0 := by
      calc ∑ i ∈ Finset.range (n - 1), |g (i + 1) - g i|
          ≤ ∑ i ∈ Finset.range (n - 1), ∫ t in (a i)..(a (i + 1)), |f' t| :=
            Finset.sum_le_sum fun i _ => hV i
        _ = ∫ t in (a 0)..(a (n - 1)), |f' t| :=
            intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
              EL.intervalIntegrable_of_Ioi hf'.abs (ha_ge k) (ha_mono k)
        _ ≤ I0 := EL.integral_le_Ioi hf'.abs (fun t _ => abs_nonneg _) (ha_ge 0)
            (by simp only [ha]; push_cast; have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    calc ‖g (n - 1) • ∑ i ∈ Finset.range n, c i
          - ∑ i ∈ Finset.range (n - 1), (g (i + 1) - g i) • ∑ j ∈ Finset.range (i + 1), c j‖
        ≤ ‖g (n - 1) • ∑ i ∈ Finset.range n, c i‖
          + ‖∑ i ∈ Finset.range (n - 1), (g (i + 1) - g i) • ∑ j ∈ Finset.range (i + 1), c j‖ :=
          norm_sub_le _ _
      _ ≤ |g (n - 1)| * S + ∑ i ∈ Finset.range (n - 1), |g (i + 1) - g i| * S := by
          refine add_le_add ?_ ?_
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hE n) (abs_nonneg _)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hE _) (abs_nonneg _)
      _ ≤ |g (n - 1)| * S + I0 * S := by
          rw [← Finset.sum_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hint hSpos)
      _ = S * (|g (n - 1)| + I0) := by ring
  have hlim1 := (hsum.hasSum.tendsto_sum_nat).norm
  have hlim2 : Tendsto (fun n : ℕ => S * (|g (n - 1)| + I0)) atTop (nhds (S * (|(0:ℝ)| + I0))) := by
    have h0 : Tendsto (fun n : ℕ => g (n - 1)) atTop (nhds 0) :=
      hs.tendsto_atTop_zero.comp (tendsto_sub_atTop_nat 1)
    exact ((h0.abs).add_const I0).const_mul S
  have hfin := le_of_tendsto_of_tendsto' hlim1 hlim2 hpart
  rw [abs_zero, zero_add] at hfin
  exact hfin

namespace EL

theorem step_sub_integral_le {f f' : ℝ → ℝ} {a₀ a b : ℝ}
    (hf : ∀ t : ℝ, a₀ ≤ t → HasDerivAt f (f' t) t)
    (hfi : IntegrableOn f (Set.Ioi a₀)) (hf' : IntegrableOn f' (Set.Ioi a₀))
    (ha : a₀ ≤ a) (hb : b = a + 1) :
    |f b - ∫ x in a..b, f x| ≤ ∫ t in a..b, |f' t| := by
  have hab : a ≤ b := by linarith
  have hfii : IntervalIntegrable f volume a b := intervalIntegrable_of_Ioi hfi ha hab
  have hf'ii : IntervalIntegrable (fun t => |f' t|) volume a b :=
    intervalIntegrable_of_Ioi hf'.abs ha hab
  have h1 : f b - ∫ x in a..b, f x = ∫ x in a..b, (f b - f x) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hfii,
      intervalIntegral.integral_const, hb]
    simp
  rw [h1]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := ∫ t in a..b, |f' t|) (f := fun x => f b - f x) (fun x hx => by
      rw [Set.uIoc_of_le hab] at hx
      rw [Real.norm_eq_abs]
      refine (abs_sub_le_integral hf hf' (ha.trans hx.1.le) hx.2).trans ?_
      refine intervalIntegral.integral_mono_interval hx.1.le hx.2 le_rfl ?_ hf'ii
      exact Filter.Eventually.of_forall fun t => abs_nonneg _)
  rw [Real.norm_eq_abs] at h2
  refine h2.trans (le_of_eq ?_)
  rw [hb]; simp

end EL

theorem sum_sub_integral_le {f f' : ℝ → ℝ} {J : ℕ}
    (hf : ∀ x : ℝ, (J : ℝ) ≤ x → HasDerivAt f (f' x) x)
    (hfi : IntegrableOn f (Set.Ioi (J : ℝ))) (hf' : IntegrableOn f' (Set.Ioi (J : ℝ))) :
    Summable (fun i : ℕ => f ((J : ℝ) + 1 + i)) ∧
    |∑' i : ℕ, f ((J : ℝ) + 1 + i) - ∫ x in Set.Ioi (J : ℝ), f x|
      ≤ ∫ x in Set.Ioi (J : ℝ), |f' x| := by
  set a : ℕ → ℝ := fun i => (J : ℝ) + i with ha
  have ha0 : a 0 = (J : ℝ) := by simp [ha]
  have ha_succ : ∀ i : ℕ, a (i + 1) = a i + 1 := by intro i; simp only [ha]; push_cast; ring
  have ha_mono : ∀ i : ℕ, a i ≤ a (i + 1) := by intro i; rw [ha_succ]; linarith
  have ha_ge : ∀ i : ℕ, (J : ℝ) ≤ a i := by
    intro i; simp only [ha]; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
  have hga : ∀ i : ℕ, f ((J : ℝ) + 1 + i) = f (a (i + 1)) := by
    intro i; simp only [ha]; congr 1; push_cast; ring
  set I0 : ℝ := ∫ x in Set.Ioi (J : ℝ), |f' x| with hI0
  have hd : ∀ i : ℕ, |f (a (i + 1)) - ∫ x in (a i)..(a (i + 1)), f x|
      ≤ ∫ t in (a i)..(a (i + 1)), |f' t| := fun i =>
    EL.step_sub_integral_le hf hfi hf' (ha_ge i) (ha_succ i)
  have hsumV : ∀ n : ℕ, ∑ i ∈ Finset.range n, ∫ t in (a i)..(a (i + 1)), |f' t| ≤ I0 := by
    intro n
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
      EL.intervalIntegrable_of_Ioi hf'.abs (ha_ge k) (ha_mono k)]
    exact EL.integral_le_Ioi hf'.abs (fun t _ => abs_nonneg _) (ha_ge 0)
      (by rw [ha0]; exact ha_ge n)
  have hsumU : ∀ n : ℕ, ∑ i ∈ Finset.range n, ∫ t in (a i)..(a (i + 1)), |f t|
      ≤ ∫ x in Set.Ioi (J : ℝ), |f x| := by
    intro n
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
      EL.intervalIntegrable_of_Ioi hfi.abs (ha_ge k) (ha_mono k)]
    exact EL.integral_le_Ioi hfi.abs (fun t _ => abs_nonneg _) (ha_ge 0)
      (by rw [ha0]; exact ha_ge n)
  have hsummable : Summable (fun i : ℕ => f ((J : ℝ) + 1 + i)) := by
    refine Summable.of_abs ?_
    refine summable_of_sum_range_le (c := (∫ x in Set.Ioi (J : ℝ), |f x|) + I0)
      (fun i => abs_nonneg _) (fun n => ?_)
    calc ∑ i ∈ Finset.range n, |f ((J : ℝ) + 1 + i)|
        ≤ ∑ i ∈ Finset.range n, ((∫ t in (a i)..(a (i + 1)), |f t|)
            + ∫ t in (a i)..(a (i + 1)), |f' t|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hga i]
          have h1 := hd i
          have h2 : |∫ x in (a i)..(a (i + 1)), f x| ≤ ∫ t in (a i)..(a (i + 1)), |f t| := by
            have := intervalIntegral.norm_integral_le_integral_norm (f := f) (μ := volume)
              (ha_mono i)
            simpa only [Real.norm_eq_abs] using this
          have h3 : |f (a (i + 1))| ≤ |f (a (i + 1)) - ∫ x in (a i)..(a (i + 1)), f x|
              + |∫ x in (a i)..(a (i + 1)), f x| := by
            have := abs_add_le (f (a (i + 1)) - ∫ x in (a i)..(a (i + 1)), f x)
              (∫ x in (a i)..(a (i + 1)), f x)
            simpa using this
          linarith
      _ ≤ (∫ x in Set.Ioi (J : ℝ), |f x|) + I0 := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (hsumU n) (hsumV n)
  refine ⟨hsummable, ?_⟩
  have hpart : ∀ n : ℕ, |∑ i ∈ Finset.range n, f ((J : ℝ) + 1 + i) - ∫ x in (a 0)..(a n), f x|
      ≤ I0 := by
    intro n
    rw [← intervalIntegral.sum_integral_adjacent_intervals (f := f) (a := a) fun k _ =>
      EL.intervalIntegrable_of_Ioi hfi (ha_ge k) (ha_mono k), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hsumV n)
    rw [hga i]
    exact hd i
  have hlim1 : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f ((J : ℝ) + 1 + i)) atTop
      (nhds (∑' i : ℕ, f ((J : ℝ) + 1 + i))) := hsummable.hasSum.tendsto_sum_nat
  have hlim2 : Tendsto (fun n : ℕ => ∫ x in (a 0)..(a n), f x) atTop
      (nhds (∫ x in Set.Ioi (J : ℝ), f x)) := by
    rw [ha0]
    refine intervalIntegral_tendsto_integral_Ioi (J : ℝ) hfi ?_
    exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact le_of_tendsto' ((hlim1.sub hlim2).abs) hpart

theorem sin_ne_zero_of_not_dvd {a₁ q m : ℕ} (hq : 1 ≤ q) (hc : Nat.Coprime a₁ q) (hm : ¬ q ∣ m) :
    Real.sin (π * ((m : ℝ) * a₁ / q)) ≠ 0 := by
  intro h
  rw [Real.sin_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have h1 : (n : ℝ) * q = (m : ℝ) * a₁ := by
    have hpi := Real.pi_ne_zero
    have h2 : π * ((n : ℝ) * q) = π * ((m : ℝ) * a₁) := by
      have : π * ((m : ℝ) * a₁) = π * ((m : ℝ) * a₁ / q) * q := by field_simp
      rw [this, ← hn]; ring
    exact mul_left_cancel₀ hpi h2
  have h2 : (n * q : ℤ) = ((m * a₁ : ℕ) : ℤ) := by exact_mod_cast h1
  have h3 : (q : ℤ) ∣ ((m * a₁ : ℕ) : ℤ) := ⟨n, by rw [← h2]; ring⟩
  have h4 : q ∣ m * a₁ := Int.natCast_dvd_natCast.mp h3
  exact hm (hc.symm.dvd_of_dvd_mul_right h4)

namespace EL

theorem inv_sin_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 / |Real.sin (π * x)| ≤ 1 / (2 * x) + 1 / (2 * (1 - x)) := by
  have hpi := Real.pi_pos
  rcases le_total x (1 / 2) with h | h
  · have h1 : 2 * x ≤ Real.sin (π * x) := by
      have := Real.mul_le_sin (x := π * x) (by positivity) (by nlinarith)
      have h2 : 2 / π * (π * x) = 2 * x := by field_simp
      linarith
    have hpos : 0 < Real.sin (π * x) := by linarith
    rw [abs_of_pos hpos]
    have h3 : 1 / Real.sin (π * x) ≤ 1 / (2 * x) :=
      one_div_le_one_div_of_le (by linarith) h1
    have h4 : 0 ≤ 1 / (2 * (1 - x)) := by
      have : 0 < 2 * (1 - x) := by linarith
      positivity
    linarith
  · have h1 : 2 * (1 - x) ≤ Real.sin (π * x) := by
      have := Real.mul_le_sin (x := π * (1 - x)) (by nlinarith) (by nlinarith)
      have h2 : 2 / π * (π * (1 - x)) = 2 * (1 - x) := by field_simp
      have h3 : Real.sin (π * (1 - x)) = Real.sin (π * x) := by
        rw [show π * (1 - x) = π - π * x by ring, Real.sin_pi_sub]
      linarith
    have hpos : 0 < Real.sin (π * x) := by linarith
    rw [abs_of_pos hpos]
    have h3 : 1 / Real.sin (π * x) ≤ 1 / (2 * (1 - x)) :=
      one_div_le_one_div_of_le (by linarith) h1
    have h4 : 0 ≤ 1 / (2 * x) := by positivity
    linarith

theorem abs_sin_mod (n q : ℕ) (hq : 1 ≤ q) :
    |Real.sin (π * ((n : ℝ) / q))| = |Real.sin (π * (((n % q : ℕ) : ℝ) / q))| := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have h1 : (n : ℝ) = ((n % q : ℕ) : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div n q).symm
  have h2 : π * ((n : ℝ) / q) = π * (((n % q : ℕ) : ℝ) / q) + ((n / q : ℕ) : ℝ) * π := by
    rw [h1]
    field_simp
  rw [h2, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

end EL

theorem sum_inv_sin_le {q : ℕ} (hq : 1 ≤ q) :
    ∑ r ∈ Finset.Icc 1 (q - 1), 1 / |Real.sin (π * ((r : ℝ) / q))| ≤ q * (1 + Real.log q) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hterm : ∀ r ∈ Finset.Icc 1 (q - 1), 1 / |Real.sin (π * ((r : ℝ) / q))|
      ≤ (q : ℝ) / 2 * (1 / (r : ℝ)) + (q : ℝ) / 2 * (1 / ((q : ℝ) - r)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.1
    have hrq : (r : ℝ) < q := by exact_mod_cast (by omega : r < q)
    have h := EL.inv_sin_le (x := (r : ℝ) / q) (by positivity) (by rw [div_lt_one hq0]; exact hrq)
    refine h.trans (le_of_eq ?_)
    have h1 : (q : ℝ) - r ≠ 0 := by linarith
    field_simp
  have hrefl : ∑ r ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / ((q : ℝ) - r)
      = ∑ r ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / r := by
    refine Finset.sum_nbij' (fun r => q - r) (fun r => q - r) ?_ ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr; rw [Nat.cast_sub (by omega)]
  have hharm : ∑ r ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / r = ((harmonic (q - 1) : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    exact Finset.sum_congr rfl fun r _ => one_div _
  have hH : ((harmonic (q - 1) : ℚ) : ℝ) ≤ 1 + Real.log q := by
    refine (harmonic_le_one_add_log (q - 1)).trans ?_
    rcases Nat.eq_or_lt_of_le hq with h | h
    · subst h; simp
    · have h1 : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
      have h2 : ((q - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q 1
      have := Real.log_le_log h1 h2
      linarith
  calc ∑ r ∈ Finset.Icc 1 (q - 1), 1 / |Real.sin (π * ((r : ℝ) / q))|
      ≤ ∑ r ∈ Finset.Icc 1 (q - 1),
          ((q : ℝ) / 2 * (1 / (r : ℝ)) + (q : ℝ) / 2 * (1 / ((q : ℝ) - r))) :=
        Finset.sum_le_sum hterm
    _ = (q : ℝ) * ((harmonic (q - 1) : ℚ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrefl, hharm]; ring
    _ ≤ q * (1 + Real.log q) := mul_le_mul_of_nonneg_left hH hq0.le

theorem sum_block_inv_sin {a₁ q : ℕ} (hq : 1 ≤ q) (hc : Nat.Coprime a₁ q) (i : ℕ) :
    ∑ m ∈ Finset.Ioo (i * q) ((i + 1) * q), 1 / |Real.sin (π * ((m : ℝ) * a₁ / q))|
      = ∑ r ∈ Finset.Icc 1 (q - 1), 1 / |Real.sin (π * ((r : ℝ) / q))| := by
  have hmaps : ∀ m ∈ Finset.Ioo (i * q) ((i + 1) * q), (m * a₁) % q ∈ Finset.Icc 1 (q - 1) := by
    intro m hm
    rw [Finset.mem_Ioo] at hm
    rw [Finset.mem_Icc]
    have hlt : (m * a₁) % q < q := Nat.mod_lt _ (by omega)
    have hne : (m * a₁) % q ≠ 0 := by
      intro h0
      have hdvd : q ∣ m * a₁ := Nat.dvd_of_mod_eq_zero h0
      obtain ⟨t, ht⟩ := hc.symm.dvd_of_dvd_mul_right hdvd
      rw [ht, mul_comm q t] at hm
      have h1 : i < t := lt_of_mul_lt_mul_right hm.1 (Nat.zero_le _)
      have h2 : t < i + 1 := lt_of_mul_lt_mul_right hm.2 (Nat.zero_le _)
      omega
    omega
  have hinj : Set.InjOn (fun m => (m * a₁) % q) (Finset.Ioo (i * q) ((i + 1) * q) : Set ℕ) := by
    intro m hm m' hm' h
    simp only [Finset.coe_Ioo, Set.mem_Ioo] at hm hm'
    simp only at h
    have hmod : m ≡ m' [MOD q] :=
      Nat.ModEq.cancel_right_of_coprime (c := a₁) (Nat.coprime_comm.mp hc) h
    have hd : m / q = i := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hd' : m' / q = i := Nat.div_eq_of_lt_le (by omega) (by omega)
    have e1 := Nat.mod_add_div m q
    have e2 := Nat.mod_add_div m' q
    rw [hd] at e1
    rw [hd'] at e2
    have hmm : m % q = m' % q := hmod
    omega
  have hsurj : Set.SurjOn (fun m => (m * a₁) % q) (Finset.Ioo (i * q) ((i + 1) * q) : Set ℕ)
      (Finset.Icc 1 (q - 1) : Set ℕ) := by
    refine Finset.surjOn_of_injOn_of_card_le _ hmaps hinj ?_
    rw [Nat.card_Icc, Nat.card_Ioo, add_mul]
    omega
  refine Finset.sum_nbij (fun m => (m * a₁) % q) hmaps hinj hsurj ?_
  intro m _
  have := EL.abs_sin_mod (m * a₁) q hq
  push_cast at this
  rw [this]

namespace EL

theorem sum_step_le {w : ℝ → ℝ} (hw : AntitoneOn w (Set.Ici 1)) (hw0 : ∀ x : ℝ, 1 ≤ x → 0 ≤ w x)
    (hwi : IntegrableOn w (Set.Ioi 1)) {a d : ℝ} (ha : 1 ≤ a) (hd : 0 < d) (N : ℕ) :
    ∑ i ∈ Finset.range N, d * w (a + ((i : ℝ) + 1) * d) ≤ ∫ x in Set.Ioi (1 : ℝ), w x := by
  set p : ℕ → ℝ := fun k => a + (k : ℝ) * d with hp
  have hp_succ : ∀ k : ℕ, p (k + 1) = p k + d := by intro k; simp only [hp]; push_cast; ring
  have hp_mono : ∀ k : ℕ, p k ≤ p (k + 1) := by intro k; rw [hp_succ]; linarith
  have hp_ge : ∀ k : ℕ, 1 ≤ p k := by
    intro k
    simp only [hp]
    have : (0 : ℝ) ≤ (k : ℝ) * d := by positivity
    linarith
  have hii : ∀ k : ℕ, IntervalIntegrable w volume (p k) (p (k + 1)) := fun k =>
    intervalIntegrable_of_Ioi hwi (hp_ge k) (hp_mono k)
  have hterm : ∀ i : ℕ, d * w (a + ((i : ℝ) + 1) * d) ≤ ∫ x in (p i)..(p (i + 1)), w x := by
    intro i
    have h1 : a + ((i : ℝ) + 1) * d = p (i + 1) := by simp only [hp]; push_cast; ring
    rw [h1]
    have h2 : d * w (p (i + 1)) = ∫ _x in (p i)..(p (i + 1)), w (p (i + 1)) := by
      rw [intervalIntegral.integral_const, hp_succ]; simp
    rw [h2]
    refine intervalIntegral.integral_mono_on (hp_mono i) intervalIntegrable_const (hii i) ?_
    intro x hx
    exact hw (Set.mem_Ici.mpr ((hp_ge i).trans hx.1)) (Set.mem_Ici.mpr (hp_ge (i + 1))) hx.2
  have hp0N : p 0 ≤ p N := by
    simp only [hp]
    have : (0 : ℝ) ≤ (N : ℝ) * d := by positivity
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith
  calc ∑ i ∈ Finset.range N, d * w (a + ((i : ℝ) + 1) * d)
      ≤ ∑ i ∈ Finset.range N, ∫ x in (p i)..(p (i + 1)), w x :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ∫ x in (p 0)..(p N), w x :=
        intervalIntegral.sum_integral_adjacent_intervals fun k _ => hii k
    _ ≤ ∫ x in Set.Ioi (1 : ℝ), w x :=
        integral_le_Ioi hwi (fun t ht => hw0 t ht.le) (hp_ge 0) hp0N

theorem sum_progression_le {w : ℝ → ℝ} (hw : AntitoneOn w (Set.Ici 1))
    (hw0 : ∀ x : ℝ, 1 ≤ x → 0 ≤ w x) (hwi : IntegrableOn w (Set.Ioi 1)) {a d : ℝ} (ha : 1 ≤ a)
    (hd : 0 < d) (N : ℕ) :
    ∑ i ∈ Finset.range N, w (a + (i : ℝ) * d) ≤ w 1 + 1 / d * ∫ x in Set.Ioi (1 : ℝ), w x := by
  have hI0nn : 0 ≤ ∫ x in Set.Ioi (1 : ℝ), w x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx => hw0 x (le_of_lt hx)
  have hw1 : 0 ≤ w 1 := hw0 1 le_rfl
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have h0 : w a ≤ w 1 := hw (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha
    have h1 := sum_step_le hw hw0 hwi ha hd M
    have h2 : ∑ n ∈ Finset.range M, w (a + ((n + 1 : ℕ) : ℝ) * d)
        = 1 / d * ∑ i ∈ Finset.range M, d * w (a + ((i : ℝ) + 1) * d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast
      field_simp
    rw [h2]
    have h3 : 1 / d * ∑ i ∈ Finset.range M, d * w (a + ((i : ℝ) + 1) * d)
        ≤ 1 / d * ∫ x in Set.Ioi (1 : ℝ), w x := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith

end EL

theorem tsum_nonprincipal_le {a₁ q : ℕ} (hq : 1 ≤ q) (hc : Nat.Coprime a₁ q) {w : ℝ → ℝ}
    (hw : AntitoneOn w (Set.Ici 1)) (hw0 : ∀ x : ℝ, 1 ≤ x → 0 ≤ w x)
    (hwi : IntegrableOn w (Set.Ioi 1)) :
    Summable (fun m : ℕ =>
      if q ∣ m then 0 else w m / |Real.sin (π * ((m : ℝ) * a₁ / q))|) ∧
    ∑' m : ℕ, (if q ∣ m then 0 else w m / |Real.sin (π * ((m : ℝ) * a₁ / q))|)
      ≤ (1 + Real.log q) * (q * w 1 + ∫ x in Set.Ioi (1 : ℝ), w x) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set I0 := ∫ x in Set.Ioi (1 : ℝ), w x with hI0
  have hI0nn : 0 ≤ I0 :=
    setIntegral_nonneg measurableSet_Ioi fun x hx => hw0 x (le_of_lt hx)
  have hw1 : 0 ≤ w 1 := hw0 1 le_rfl
  set t : ℕ → ℝ := fun m =>
    if q ∣ m then 0 else w m / |Real.sin (π * ((m : ℝ) * a₁ / q))| with ht
  have htnn : ∀ m, 0 ≤ t m := by
    intro m
    simp only [ht]
    split_ifs with h
    · exact le_rfl
    · have hm : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · exact absurd (h0 ▸ dvd_zero q) h
        · exact h0
      exact div_nonneg (hw0 _ (by exact_mod_cast hm)) (abs_nonneg _)
  set S0 := ∑ r ∈ Finset.Icc 1 (q - 1), 1 / |Real.sin (π * ((r : ℝ) / q))| with hS0
  have hS0nn : 0 ≤ S0 := Finset.sum_nonneg fun r _ => by positivity
  have hS0le : S0 ≤ q * (1 + Real.log q) := sum_inv_sin_le hq
  have hblock : ∀ i : ℕ, ∑ m ∈ Finset.Ico (i * q) ((i + 1) * q), t m
      ≤ w ((1 : ℝ) + (i : ℝ) * q) * S0 := by
    intro i
    have hlt : i * q < (i + 1) * q := by rw [add_mul]; omega
    rw [← Finset.Ioo_insert_left hlt, Finset.sum_insert Finset.left_notMem_Ioo]
    have h0 : t (i * q) = 0 := by
      simp only [ht]
      rw [if_pos (Dvd.intro_left i rfl)]
    rw [h0, zero_add, hS0, ← sum_block_inv_sin hq hc i, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Ioo] at hm
    have hnd : ¬ q ∣ m := by
      rintro ⟨s, hs⟩
      rw [hs, mul_comm q s] at hm
      have h1 : i < s := lt_of_mul_lt_mul_right hm.1 (Nat.zero_le _)
      have h2 : s < i + 1 := lt_of_mul_lt_mul_right hm.2 (Nat.zero_le _)
      omega
    simp only [ht]
    rw [if_neg hnd, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : (1 : ℝ) + (i : ℝ) * q ≤ m := by exact_mod_cast (by omega : 1 + i * q ≤ m)
    have h2 : (1 : ℝ) ≤ (1 : ℝ) + (i : ℝ) * q := by
      have : (0 : ℝ) ≤ (i : ℝ) * q := by positivity
      linarith
    exact hw (Set.mem_Ici.mpr h2) (Set.mem_Ici.mpr (h2.trans h1)) h1
  have hdecomp : ∀ N : ℕ, ∑ m ∈ Finset.range (N * q), t m
      = ∑ i ∈ Finset.range N, ∑ m ∈ Finset.Ico (i * q) ((i + 1) * q), t m := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih,
        Finset.sum_range_add_sum_Ico _ (by rw [add_mul]; omega : N * q ≤ (N + 1) * q)]
  have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range N, t m ≤ (1 + Real.log q) * (q * w 1 + I0) := by
    intro N
    calc ∑ m ∈ Finset.range N, t m ≤ ∑ m ∈ Finset.range (N * q), t m :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.le_mul_of_pos_right N hq)) fun m _ _ => htnn m
      _ = ∑ i ∈ Finset.range N, ∑ m ∈ Finset.Ico (i * q) ((i + 1) * q), t m := hdecomp N
      _ ≤ ∑ i ∈ Finset.range N, w ((1 : ℝ) + (i : ℝ) * q) * S0 :=
          Finset.sum_le_sum fun i _ => hblock i
      _ = (∑ i ∈ Finset.range N, w ((1 : ℝ) + (i : ℝ) * q)) * S0 := by rw [Finset.sum_mul]
      _ ≤ (w 1 + 1 / (q : ℝ) * I0) * (q * (1 + Real.log q)) := by
          refine mul_le_mul (EL.sum_progression_le hw hw0 hwi le_rfl hq0 N) hS0le hS0nn ?_
          positivity
      _ = (1 + Real.log q) * (q * w 1 + I0) := by field_simp
  exact ⟨summable_of_sum_range_le htnn hpart, Real.tsum_le_of_sum_range_le htnn hpart⟩

theorem tsum_multiples_le {q : ℕ} (hq : 1 ≤ q) {w : ℝ → ℝ}
    (hw : AntitoneOn w (Set.Ici 1)) (hw0 : ∀ x : ℝ, 1 ≤ x → 0 ≤ w x)
    (hwi : IntegrableOn w (Set.Ioi 1)) :
    Summable (fun n : ℕ => w ((q : ℝ) * ((n : ℝ) + 1))) ∧
    ∑' n : ℕ, w ((q : ℝ) * ((n : ℝ) + 1)) ≤ w 1 + 1 / (q : ℝ) * ∫ x in Set.Ioi (1 : ℝ), w x := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hnn : ∀ n : ℕ, 0 ≤ w ((q : ℝ) * ((n : ℝ) + 1)) := fun n =>
    hw0 _ (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, w ((q : ℝ) * ((n : ℝ) + 1))
      ≤ w 1 + 1 / (q : ℝ) * ∫ x in Set.Ioi (1 : ℝ), w x := by
    intro N
    have h := EL.sum_progression_le hw hw0 hwi hq1 hq0 N
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    ring
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

end BHB.M2
end
end Src_BHB_MainT2_Elem

section Src_BHB_MainT2_HypVar

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

namespace HV

theorem dom_deriv {f g G : ℝ → ℝ} {a l : ℝ} (hf : ContinuousOn f (Set.Ioi a))
    (hderiv : ∀ x ∈ Set.Ici a, HasDerivAt G (g x) x) (hdom : ∀ x ∈ Set.Ioi a, |f x| ≤ g x)
    (hG : Tendsto G atTop (nhds l)) :
    IntegrableOn f (Set.Ioi a) ∧ ∫ x in Set.Ioi a, |f x| ≤ l - G a := by
  have hpos : ∀ x ∈ Set.Ioi a, 0 ≤ g x := fun x hx => le_trans (abs_nonneg _) (hdom x hx)
  have hgi : IntegrableOn g (Set.Ioi a) := integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hG
  have hfi : IntegrableOn f (Set.Ioi a) := by
    refine Integrable.mono' hgi (hf.aestronglyMeasurable measurableSet_Ioi) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
      rw [Real.norm_eq_abs]; exact hdom x hx)
  refine ⟨hfi, ?_⟩
  rw [← integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hG]
  exact setIntegral_mono_on hfi.abs hgi measurableSet_Ioi hdom

theorem hasDerivAt_invpow {b : ℝ} (hb : 0 < b) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t : ℝ => -(1 / (b * ((n : ℝ) + 1)) / (1 + b * t) ^ (n + 1)))
      (1 / (1 + b * t) ^ (n + 2)) t := by
  have hpos : 0 < 1 + b * t := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1 + b * t) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add 1
  have h2 := ((h1.fun_pow (n + 1)).fun_inv (pow_pos hpos _).ne').const_mul
    (-(1 / (b * ((n : ℝ) + 1))))
  have h3 : (fun t : ℝ => -(1 / (b * ((n : ℝ) + 1)) / (1 + b * t) ^ (n + 1)))
      = fun t : ℝ => -(1 / (b * ((n : ℝ) + 1))) * ((1 + b * t) ^ (n + 1))⁻¹ := by
    funext t
    rw [div_eq_mul_inv, neg_mul]
  rw [h3]
  refine h2.congr_deriv ?_
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem tendsto_invpow {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Tendsto (fun t : ℝ => -(1 / (b * ((n : ℝ) + 1)) / (1 + b * t) ^ (n + 1))) atTop (nhds 0) := by
  have h1 : Tendsto (fun t : ℝ => 1 + b * t) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop hb)
  have h2 : Tendsto (fun t : ℝ => (1 + b * t) ^ (n + 1)) atTop atTop :=
    (tendsto_pow_atTop (Nat.succ_ne_zero n)).comp h1
  have h3 := (tendsto_inv_atTop_zero.comp h2).const_mul (-(1 / (b * ((n : ℝ) + 1))))
  rw [mul_zero] at h3
  refine h3.congr fun t => ?_
  show -(1 / (b * ((n : ℝ) + 1))) * ((1 + b * t) ^ (n + 1))⁻¹ = _
  rw [div_eq_mul_inv (1 / (b * ((n : ℝ) + 1))), neg_mul]

theorem dom_invpow {f : ℝ → ℝ} {A b τ : ℝ} (hb : 0 < b) (n : ℕ) (hτ : 0 ≤ τ)
    (hf : ContinuousOn f (Set.Ioi τ))
    (hdom : ∀ t ∈ Set.Ioi τ, |f t| ≤ A / (1 + b * t) ^ (n + 2)) :
    IntegrableOn f (Set.Ioi τ) ∧
    ∫ t in Set.Ioi τ, |f t| ≤ A / (b * ((n : ℝ) + 1)) / (1 + b * τ) ^ (n + 1) := by
  have h := dom_deriv (f := f) (g := fun t : ℝ => A * (1 / (1 + b * t) ^ (n + 2)))
    (G := fun t : ℝ => A * -(1 / (b * ((n : ℝ) + 1)) / (1 + b * t) ^ (n + 1))) (a := τ) (l := A * 0)
    hf (fun x hx => (hasDerivAt_invpow hb n (le_trans hτ hx)).const_mul A)
    (fun x hx => by rw [mul_one_div]; exact hdom x hx) ((tendsto_invpow hb n).const_mul A)
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  ring

theorem dom_two {f g₁ G₁ g₂ G₂ : ℝ → ℝ} {a₀ a b l : ℝ} (ha : a₀ ≤ a) (hab : a₀ ≤ b)
    (hf : ContinuousOn f (Set.Ioi a))
    (h₁ : ∀ x ∈ Set.Icc a₀ b, HasDerivAt G₁ (g₁ x) x) (hg₁ : ∀ x ∈ Set.Ioc a₀ b, 0 ≤ g₁ x)
    (h₂ : ∀ x ∈ Set.Ici b, HasDerivAt G₂ (g₂ x) x) (hg₂ : ∀ x ∈ Set.Ioi b, 0 ≤ g₂ x)
    (hG₂ : Tendsto G₂ atTop (nhds l))
    (hd₁ : ∀ x ∈ Set.Ioi a, x ≤ b → |f x| ≤ g₁ x)
    (hd₂ : ∀ x ∈ Set.Ioi a, b < x → |f x| ≤ g₂ x) :
    IntegrableOn f (Set.Ioi a) ∧ ∫ x in Set.Ioi a, |f x| ≤ (G₁ b - G₁ a₀) + (l - G₂ b) := by
  classical
  have hc₁ : ContinuousOn G₁ (Set.Icc a₀ b) :=
    fun x hx => (h₁ x hx).continuousAt.continuousWithinAt
  have hi₁ : IntegrableOn g₁ (Set.Ioc a₀ b) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hc₁ (fun x hx => h₁ x ⟨hx.1.le, hx.2.le⟩)
      (fun x hx => hg₁ x ⟨hx.1, hx.2.le⟩)
  have hI₁ : ∫ x in Set.Ioc a₀ b, g₁ x = G₁ b - G₁ a₀ := by
    rw [← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc₁
      (fun x hx => h₁ x ⟨hx.1.le, hx.2.le⟩)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi₁)
  have hi₂ : IntegrableOn g₂ (Set.Ioi b) := integrableOn_Ioi_deriv_of_nonneg' h₂ hg₂ hG₂
  have hI₂ : ∫ x in Set.Ioi b, g₂ x = l - G₂ b :=
    integral_Ioi_of_hasDerivAt_of_nonneg' h₂ hg₂ hG₂
  have hm₁ : Set.EqOn g₁ (fun x => if x ≤ b then g₁ x else g₂ x) (Set.Ioc a₀ b) :=
    fun x hx => by simp only [if_pos hx.2]
  have hm₂ : Set.EqOn g₂ (fun x => if x ≤ b then g₁ x else g₂ x) (Set.Ioi b) :=
    fun x hx => by simp only [if_neg (not_le.mpr (Set.mem_Ioi.mp hx))]
  have him₁ : IntegrableOn (fun x => if x ≤ b then g₁ x else g₂ x) (Set.Ioc a₀ b) :=
    hi₁.congr_fun hm₁ measurableSet_Ioc
  have him₂ : IntegrableOn (fun x => if x ≤ b then g₁ x else g₂ x) (Set.Ioi b) :=
    hi₂.congr_fun hm₂ measurableSet_Ioi
  have him : IntegrableOn (fun x => if x ≤ b then g₁ x else g₂ x) (Set.Ioi a₀) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hab]
    exact him₁.union him₂
  have hIm : ∫ x in Set.Ioi a₀, (if x ≤ b then g₁ x else g₂ x)
      = (G₁ b - G₁ a₀) + (l - G₂ b) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hab,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi him₁ him₂,
      ← setIntegral_congr_fun measurableSet_Ioc hm₁, ← setIntegral_congr_fun measurableSet_Ioi hm₂,
      hI₁, hI₂]
  have hm0 : ∀ x ∈ Set.Ioi a₀, 0 ≤ (if x ≤ b then g₁ x else g₂ x) := by
    intro x hx
    by_cases hxb : x ≤ b
    · rw [if_pos hxb]
      exact hg₁ x ⟨hx, hxb⟩
    · rw [if_neg hxb]
      exact hg₂ x (not_le.mp hxb)
  have hdm : ∀ x ∈ Set.Ioi a, |f x| ≤ (if x ≤ b then g₁ x else g₂ x) := by
    intro x hx
    by_cases hxb : x ≤ b
    · rw [if_pos hxb]
      exact hd₁ x hx hxb
    · rw [if_neg hxb]
      exact hd₂ x hx (not_le.mp hxb)
  have hsub : Set.Ioi a ⊆ Set.Ioi a₀ := Set.Ioi_subset_Ioi ha
  have hfi : IntegrableOn f (Set.Ioi a) := by
    refine Integrable.mono' (him.mono_set hsub) (hf.aestronglyMeasurable measurableSet_Ioi) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
      rw [Real.norm_eq_abs]; exact hdm x hx)
  refine ⟨hfi, ?_⟩
  calc ∫ x in Set.Ioi a, |f x|
      ≤ ∫ x in Set.Ioi a, (if x ≤ b then g₁ x else g₂ x) :=
        setIntegral_mono_on hfi.abs (him.mono_set hsub) measurableSet_Ioi hdm
    _ ≤ ∫ x in Set.Ioi a₀, (if x ≤ b then g₁ x else g₂ x) :=
        setIntegral_mono_set him ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hm0))
          hsub.eventuallyLE
    _ = (G₁ b - G₁ a₀) + (l - G₂ b) := hIm

theorem one_add_log_sq_le {y : ℝ} (hy : 1 ≤ y) : (1 + Real.log y) ^ 2 ≤ 4 * y := by
  have hy0 : 0 ≤ y := by linarith
  have hs1 : 1 ≤ Real.sqrt y := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hy
  have h1 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_sqrt hy0]
    ring
  have h2 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have h3 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h4 : 1 + Real.log y ≤ 2 * Real.sqrt y := by linarith
  calc (1 + Real.log y) ^ 2 ≤ (2 * Real.sqrt y) ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
    _ = 4 * y := by rw [mul_pow, Real.sq_sqrt hy0]; norm_num

theorem abs_al_le_log {T : ℝ} (hT : 8 ≤ T) {β c : ℝ} (hβ : 1 / T ≤ β)
    (hc : |c| ≤ Real.log T) {j x : ℝ} (hj : 1 ≤ j) (hx : j ≤ x) :
    |al c x| ≤ 48 * Real.log T ^ 2 * (1 + 2 * π * β * j * x / T) := by
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hx1 : 1 ≤ x := le_trans hj hx
  have hx0 : 0 < x := by linarith
  have hj0 : 0 < j := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hs : 0 < 2 * π * β * j * x / T := by positivity
  have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  have hβT : 1 ≤ β * T := by rwa [div_le_iff₀ hT0] at hβ

  have h1 : x ≤ 2 * π * β * j * x / T * T ^ 2 := by
    have h3 : (1 : ℝ) * 1 * 1 ≤ 2 * π * (β * T) * j :=
      mul_le_mul (mul_le_mul h2pi hβT (by norm_num) (by linarith)) hj (by norm_num)
        (by positivity)
    have h4 : 2 * π * β * j * x / T * T ^ 2 = (2 * π * (β * T) * j) * x := by
      field_simp
    rw [h4]
    nlinarith
  have h5 : Real.log x ≤ Real.log (2 + 2 * π * β * j * x / T) + 2 * Real.log T := by
    calc Real.log x ≤ Real.log (2 * π * β * j * x / T * T ^ 2) := Real.log_le_log hx0 h1
      _ = Real.log (2 * π * β * j * x / T) + 2 * Real.log T := by
          rw [Real.log_mul hs.ne' (by positivity), Real.log_pow]
          norm_num
      _ ≤ Real.log (2 + 2 * π * β * j * x / T) + 2 * Real.log T := by
          have := Real.log_le_log hs (by linarith : 2 * π * β * j * x / T
            ≤ 2 + 2 * π * β * j * x / T)
          linarith
  have h6 : 0 ≤ Real.log (2 + 2 * π * β * j * x / T) := Real.log_nonneg (by linarith)
  have h7 := one_add_log_sq_le (by linarith : (1 : ℝ) ≤ 2 + 2 * π * β * j * x / T)
  have hal : |al c x| ≤ Real.log x * (Real.log x + Real.log T) := by
    unfold al
    rw [abs_mul, abs_of_nonneg hlx]
    refine mul_le_mul_of_nonneg_left ?_ hlx
    calc |Real.log x + c| ≤ |Real.log x| + |c| := abs_add_le _ _
      _ ≤ Real.log x + Real.log T := by rw [abs_of_nonneg hlx]; linarith

  have h8 : Real.log x ≤ 2 * Real.log T * (1 + Real.log (2 + 2 * π * β * j * x / T)) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * Real.log T - 1) h6]
  have h9 : Real.log x + Real.log T
      ≤ 3 * Real.log T * (1 + Real.log (2 + 2 * π * β * j * x / T)) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * Real.log T - 1) h6]
  calc |al c x| ≤ Real.log x * (Real.log x + Real.log T) := hal
    _ ≤ (2 * Real.log T * (1 + Real.log (2 + 2 * π * β * j * x / T)))
        * (3 * Real.log T * (1 + Real.log (2 + 2 * π * β * j * x / T))) :=
        mul_le_mul h8 h9 (by linarith) (by positivity)
    _ = 6 * Real.log T ^ 2 * (1 + Real.log (2 + 2 * π * β * j * x / T)) ^ 2 := by ring
    _ ≤ 6 * Real.log T ^ 2 * (4 * (2 + 2 * π * β * j * x / T)) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ ≤ 48 * Real.log T ^ 2 * (1 + 2 * π * β * j * x / T) := by
        have : 0 ≤ Real.log T ^ 2 * (2 * π * β * j * x / T) := by positivity
        nlinarith

theorem abs_al_le_real (c : ℝ) {x : ℝ} (hx : 1 ≤ x) : |al c x| ≤ (1 + |c|) * x ^ 2 := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < x)
    linarith
  have h2 : |Real.log x + c| ≤ x + |c| := by
    calc |Real.log x + c| ≤ |Real.log x| + |c| := abs_add_le _ _
      _ ≤ x + |c| := by rw [abs_of_nonneg h0]; linarith
  have h3 : 0 ≤ |c| * (x * (x - 1)) :=
    mul_nonneg (abs_nonneg c) (mul_nonneg (by linarith) (by linarith))
  unfold al
  rw [abs_mul, abs_of_nonneg h0]
  calc Real.log x * |Real.log x + c| ≤ x * (x + |c|) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
    _ ≤ (1 + |c|) * x ^ 2 := by nlinarith

theorem continuousAt_al (c : ℝ) {x : ℝ} (hx : x ≠ 0) : ContinuousAt (al c) x := by
  unfold al
  exact (Real.continuousAt_log hx).mul ((Real.continuousAt_log hx).add continuousAt_const)

theorem norm_vterm (F : ℝ → ℝ) (β c : ℝ) (m j : ℕ) :
    ‖vterm F β c m j‖ = |al c m| * |F (2 * π * β * m * j)| := by
  unfold vterm
  rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]

theorem div_pow_le {K v w : ℝ} (hK : 0 ≤ K) (hv : 0 ≤ v) (hvw : v ≤ w) {p q : ℕ} (hpq : p ≤ q) :
    K / (1 + w) ^ q ≤ K / (1 + v) ^ p := by
  refine div_le_div_of_nonneg_left hK (by positivity) ?_
  calc (1 + v) ^ p ≤ (1 + w) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
    _ ≤ (1 + w) ^ q := pow_le_pow_right₀ (by linarith) hpq

theorem v_le {β T m x : ℝ} (hβ : 0 ≤ β) (hT : 0 < T) (hm : 0 ≤ m) (hx : m ≤ x) :
    β * m ^ 2 / T ≤ 2 * π * β * m * x / T := by
  have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  have h1 : β * m ^ 2 ≤ β * m * x := by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (mul_nonneg hβ hm)
  have h2 : β * m * x ≤ 2 * π * β * m * x := by
    have h3 : 0 ≤ β * m * x := mul_nonneg (mul_nonneg hβ hm) (le_trans hm hx)
    calc β * m * x = 1 * (β * m * x) := by ring
      _ ≤ 2 * π * (β * m * x) := mul_le_mul_of_nonneg_right h2pi h3
      _ = 2 * π * β * m * x := by ring
  exact div_le_div_of_nonneg_right (h1.trans h2) hT.le

end HV

theorem HypW.zero {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) : F 0 = 0 := by
  have h0 := h.bound_sq 0 le_rfl
  have h1 : K * (0 / T) ^ 2 = 0 := by simp
  rw [h1] at h0
  exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))

theorem HypW.K_nonneg {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) : 0 ≤ K := by
  have h0 := h.bound 0 le_rfl
  have h1 : K / (1 + 0 / T) ^ 5 = K := by simp
  rw [h1] at h0
  exact le_trans (abs_nonneg _) h0

theorem HypW.hasDerivAt {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (t : ℝ) :
    HasDerivAt F (deriv F t) t :=
  (h.contDiff.differentiable (by norm_num) t).hasDerivAt

theorem HypW.continuous_deriv {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) : Continuous (deriv F) :=
  h.contDiff.continuous_deriv (by norm_num)

theorem HypW.integrableOn {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) :
    IntegrableOn F (Set.Ioi 0) := by
  have hb : (0 : ℝ) < 1 / T := by positivity
  refine (HV.dom_invpow (f := F) (A := K) hb 3 le_rfl h.contDiff.continuous.continuousOn ?_).1
  intro t ht
  have h1 := h.bound t (le_of_lt ht)
  rwa [show 1 / T * t = t / T by ring]

theorem hasDerivAt_row {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (β : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => F (2 * π * β * m * x))
      (2 * π * β * m * deriv F (2 * π * β * m * x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * π * β * m * x) (2 * π * β * m) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * π * β * (m : ℝ))
  exact ((h.hasDerivAt (2 * π * β * m * x)).comp x h1).congr_deriv (by ring)

def dcol (F : ℝ → ℝ) (β c : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (2 * Real.log x + c) / x * F (2 * π * β * j * x)
    + al c x * (2 * π * β * j * deriv F (2 * π * β * j * x))

theorem hasDerivAt_col {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (β c : ℝ) (j : ℕ) {x : ℝ}
    (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => al c x * F (2 * π * β * j * x)) (dcol F β c j x) x := by
  have h1 := Real.hasDerivAt_log hx.ne'
  have h2 := (h1.fun_mul (h1.add_const c)).fun_mul (hasDerivAt_row h β j x)
  unfold dcol al
  refine h2.congr_deriv ?_
  field_simp
  ring

theorem integrableOn_row {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {β : ℝ}
    (hβ : 0 < β) {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun x : ℝ => F (2 * π * β * m * x)) (Set.Ioi (m : ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine (HV.dom_invpow (f := fun x : ℝ => F (2 * π * β * m * x)) (A := K)
    (b := 2 * π * β * m / T) (by positivity) 3 hm'.le ?_ ?_).1
  · exact (h.contDiff.continuous.comp (continuous_const.mul continuous_id)).continuousOn
  · intro x hx
    have hx0 : 0 ≤ x := le_trans hm'.le (le_of_lt hx)
    have h1 := h.bound (2 * π * β * m * x) (by positivity)
    rwa [show 2 * π * β * m / T * x = 2 * π * β * m * x / T by ring]

theorem integrableOn_col {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {β : ℝ}
    (hβ : 0 < β) (c : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    IntegrableOn (fun x : ℝ => al c x * F (2 * π * β * j * x)) (Set.Ioi (j : ℝ)) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hK := h.K_nonneg
  have ha : 0 < 2 * π * β * j := by positivity
  have hb : 0 < 2 * π * β * j / T := by positivity
  refine (HV.dom_invpow (f := fun x : ℝ => al c x * F (2 * π * β * j * x))
    (A := (1 + |c|) * (T / (2 * π * β * j)) ^ 2 * K)
    (b := 2 * π * β * j / T) hb 1 (by linarith) ?_ ?_).1
  · intro x hx
    have hx0 : x ≠ 0 := by
      have : (j : ℝ) < x := hx
      linarith
    exact ((HV.continuousAt_al c hx0).mul
      (h.contDiff.continuous.comp (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt
  · intro x hx
    have hx1 : 1 ≤ x := le_trans hj' (le_of_lt hx)
    have hD : 0 < 1 + 2 * π * β * j / T * x := by positivity
    have h1 := h.bound (2 * π * β * j * x) (by positivity)
    rw [show 2 * π * β * j * x / T = 2 * π * β * j / T * x by ring] at h1
    have h2 := HV.abs_al_le_real c hx1
    have h3 : x ^ 2 ≤ (T / (2 * π * β * j)) ^ 2 * (1 + 2 * π * β * j / T * x) ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by linarith) ?_ 2
      have h4 : T / (2 * π * β * j) * (1 + 2 * π * β * j / T * x) = T / (2 * π * β * j) + x := by
        field_simp
      rw [h4]
      have : 0 ≤ T / (2 * π * β * j) := by positivity
      linarith
    rw [abs_mul]
    calc |al c x| * |F (2 * π * β * j * x)|
        ≤ ((1 + |c|) * ((T / (2 * π * β * j)) ^ 2 * (1 + 2 * π * β * j / T * x) ^ 2))
          * (K / (1 + 2 * π * β * j / T * x) ^ 5) :=
          mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) h1 (abs_nonneg _)
            (by positivity)
      _ = (1 + |c|) * (T / (2 * π * β * j)) ^ 2 * K / (1 + 2 * π * β * j / T * x) ^ 3 := by
          field_simp

theorem abs_al_le (c : ℝ) (m : ℕ) : |al c m| ≤ (1 + |c|) * (m : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [al]
  · exact HV.abs_al_le_real c (by exact_mod_cast hm)

theorem vterm_zero_left (F : ℝ → ℝ) (β c : ℝ) (j : ℕ) : vterm F β c 0 j = 0 := by
  simp [vterm, al]

theorem vterm_zero_right {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (β c : ℝ) (m : ℕ) :
    vterm F β c m 0 = 0 := by
  simp [vterm, h.zero]

theorem summable_vterm {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (c : ℝ) : Summable (Function.uncurry (vterm F β c)) := by
  have hK := h.K_nonneg
  have hA0 : 0 ≤ (1 + |c|) * K * (T / (2 * π * β)) ^ 5 := by positivity
  have hs : Summable (fun p : ℕ × ℕ => (1 + |c|) * K * (T / (2 * π * β)) ^ 5
      * (1 / (p.1 : ℝ) ^ 3 * (1 / (p.2 : ℝ) ^ 5))) :=
    (Summable.mul_of_nonneg (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 5))
      (fun n => by positivity) (fun n => by positivity)).mul_left _
  refine Summable.of_norm_bounded hs ?_
  rintro ⟨m, j⟩
  show ‖vterm F β c m j‖ ≤ (1 + |c|) * K * (T / (2 * π * β)) ^ 5
      * (1 / (m : ℝ) ^ 3 * (1 / (j : ℝ) ^ 5))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [vterm_zero_left, norm_zero]
    positivity
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [vterm_zero_right h, norm_zero]
    positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [HV.norm_vterm]
  have ht : 0 < 2 * π * β * m * j := by positivity
  have h1 := h.bound _ ht.le
  have h2 := abs_al_le c m
  have h3 : K / (1 + 2 * π * β * m * j / T) ^ 5 ≤ K / (2 * π * β * m * j / T) ^ 5 := by
    refine div_le_div_of_nonneg_left hK (by positivity) ?_
    refine pow_le_pow_left₀ (by positivity) ?_ 5
    linarith
  calc |al c m| * |F (2 * π * β * m * j)|
      ≤ ((1 + |c|) * (m : ℝ) ^ 2) * (K / (2 * π * β * m * j / T) ^ 5) :=
        mul_le_mul h2 (h1.trans h3) (abs_nonneg _) (by positivity)
    _ = (1 + |c|) * K * (T / (2 * π * β)) ^ 5 * (1 / (m : ℝ) ^ 3 * (1 / (j : ℝ) ^ 5)) := by
        field_simp

theorem summable_rowS {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (c : ℝ) : Summable (rowS F β c) :=
  (summable_hyperbola_pieces (summable_vterm h hT hβ c)).1

theorem summable_colS {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (c : ℝ) : Summable (colS F β c) :=
  (summable_hyperbola_pieces (summable_vterm h hT hβ c)).2.1

theorem summable_diag {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (c : ℝ) : Summable (fun m : ℕ => vterm F β c m m) :=
  (summable_hyperbola_pieces (summable_vterm h hT hβ c)).2.2

theorem Vp_split {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (c : ℝ) :
    Vp F β c = ∑' m : ℕ, rowS F β c m + ∑' j : ℕ, colS F β c j + diagS F β c :=
  tsum_hyperbola_split (summable_vterm h hT hβ c)

theorem wfun_nonneg {W β T : ℝ} (hW : 0 ≤ W) (hβ : 0 ≤ β) (hT : 0 < T) (x : ℝ) :
    0 ≤ wfun W β T x := by
  unfold wfun
  have : 0 ≤ β * x ^ 2 / T := by positivity
  positivity

theorem wfun_one_le {W β T : ℝ} (hW : 0 ≤ W) (hβ : 0 ≤ β) (hT : 0 < T) : wfun W β T 1 ≤ W := by
  unfold wfun
  have h1 : (1 : ℝ) ≤ 1 + β * 1 ^ 2 / T := by
    have : 0 ≤ β * 1 ^ 2 / T := by positivity
    linarith
  exact div_le_self hW h1

theorem wfun_antitoneOn {W β T : ℝ} (hW : 0 ≤ W) (hβ : 0 ≤ β) (hT : 0 < T) :
    AntitoneOn (wfun W β T) (Set.Ici 1) := by
  intro x hx y _ hxy
  have hx1 : (1 : ℝ) ≤ x := hx
  have h1 : β * x ^ 2 / T ≤ β * y ^ 2 / T := by
    have : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by linarith) hxy 2
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hβ) hT.le
  have h2 : 0 ≤ β * x ^ 2 / T := by positivity
  unfold wfun
  exact div_le_div_of_nonneg_left hW (by linarith) (by linarith)

theorem integral_wfun_le {W β T : ℝ} (hW : 0 ≤ W) (hβ : 0 < β) (hT : 0 < T) :
    IntegrableOn (wfun W β T) (Set.Ioi 1) ∧
    ∫ x in Set.Ioi (1 : ℝ), wfun W β T x ≤ 2 * W * Real.sqrt (T / β) := by
  have hs0 : 0 < Real.sqrt (β / T) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (β / T) ^ 2 = β / T := Real.sq_sqrt (by positivity)
  have hfun : wfun W β T
      = fun x : ℝ => W * (fun y : ℝ => (1 + y ^ 2)⁻¹) (Real.sqrt (β / T) * x) := by
    funext x
    unfold wfun
    simp only
    rw [mul_pow, hsq, div_eq_mul_inv W]
    congr 2
    ring
  have hi0 : IntegrableOn (fun x : ℝ => (fun y : ℝ => (1 + y ^ 2)⁻¹) (Real.sqrt (β / T) * x))
      (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun y : ℝ => (1 + y ^ 2)⁻¹) 0 hs0).mpr
      integrable_inv_one_add_sq.integrableOn
  have hi : IntegrableOn (wfun W β T) (Set.Ioi 0) := by
    rw [hfun]
    exact hi0.const_mul W
  have hint : ∫ x in Set.Ioi (0 : ℝ), wfun W β T x = W * ((Real.sqrt (β / T))⁻¹ * (π / 2)) := by
    rw [hfun, integral_const_mul,
      integral_comp_mul_left_Ioi (fun y : ℝ => (1 + y ^ 2)⁻¹) 0 hs0, mul_zero,
      integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, smul_eq_mul]
  refine ⟨hi.mono_set (Set.Ioi_subset_Ioi zero_le_one), ?_⟩
  have hinv : (Real.sqrt (β / T))⁻¹ = Real.sqrt (T / β) := by
    rw [← Real.sqrt_inv, inv_div]
  calc ∫ x in Set.Ioi (1 : ℝ), wfun W β T x
      ≤ ∫ x in Set.Ioi (0 : ℝ), wfun W β T x :=
        setIntegral_mono_set hi (ae_of_all _ fun x => wfun_nonneg hW hβ.le hT x)
          (Set.Ioi_subset_Ioi zero_le_one).eventuallyLE
    _ = W * ((Real.sqrt (β / T))⁻¹ * (π / 2)) := hint
    _ ≤ 2 * W * Real.sqrt (T / β) := by
        rw [hinv]
        have h4 : 0 ≤ W * Real.sqrt (T / β) := mul_nonneg hW (Real.sqrt_nonneg _)
        nlinarith [Real.pi_le_four]

theorem abs_al_mul_le {T : ℝ} (hT : 8 ≤ T) {β c : ℝ} (hβ : 1 / T ≤ β)
    (hc : |c| ≤ Real.log T) {m : ℕ} (hm : 1 ≤ m) :
    |al c m| / (1 + β * (m : ℝ) ^ 2 / T) ^ 3 ≤ 6 * Real.log T ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl0 : 0 ≤ Real.log m := Real.log_nonneg hm'
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hv : 0 ≤ β * (m : ℝ) ^ 2 / T := by positivity
  have hD : 1 ≤ 1 + β * (m : ℝ) ^ 2 / T := by linarith
  have hal : |al c m| ≤ Real.log m * (Real.log m + Real.log T) := by
    unfold al
    rw [abs_mul, abs_of_nonneg hl0]
    refine mul_le_mul_of_nonneg_left ?_ hl0
    calc |Real.log m + c| ≤ |Real.log m| + |c| := abs_add_le _ _
      _ ≤ Real.log m + Real.log T := by rw [abs_of_nonneg hl0]; linarith
  rw [div_le_iff₀ (by positivity)]
  rcases le_or_gt (m : ℝ) (T ^ 2) with h1 | h1
  · have h2 : Real.log m ≤ 2 * Real.log T := by
      calc Real.log m ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) h1
        _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    have h3 : (1 : ℝ) ≤ (1 + β * (m : ℝ) ^ 2 / T) ^ 3 := one_le_pow₀ hD
    calc |al c m| ≤ Real.log m * (Real.log m + Real.log T) := hal
      _ ≤ (2 * Real.log T) * (2 * Real.log T + Real.log T) :=
          mul_le_mul h2 (by linarith) (by linarith) (by linarith)
      _ = 6 * Real.log T ^ 2 := by ring
      _ ≤ 6 * Real.log T ^ 2 * (1 + β * (m : ℝ) ^ 2 / T) ^ 3 :=
          le_mul_of_one_le_right (by positivity) h3
  · have hTT : T ≤ T ^ 2 := by nlinarith
    have h2 : Real.log T ≤ Real.log m := Real.log_le_log hT0 (by linarith)
    have h3 : Real.log m ≤ m := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < m)
      linarith
    have h4 : (m : ℝ) ≤ 1 + β * (m : ℝ) ^ 2 / T := by
      have h5 : (m : ℝ) ^ 2 / T ^ 2 ≤ β * (m : ℝ) ^ 2 / T := by
        have h6 : 1 ≤ β * T := by rwa [div_le_iff₀ hT0] at hβ
        rw [div_le_div_iff₀ (by positivity) hT0]
        have h7 : (m : ℝ) ^ 2 * T * 1 ≤ (m : ℝ) ^ 2 * T * (β * T) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
        nlinarith
      have h8 : (m : ℝ) ≤ (m : ℝ) ^ 2 / T ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    have h5 : (m : ℝ) ^ 3 ≤ (1 + β * (m : ℝ) ^ 2 / T) ^ 3 := pow_le_pow_left₀ (by linarith) h4 3
    have h6 : Real.log m * (Real.log m + Real.log T) ≤ (m : ℝ) * ((m : ℝ) + m) :=
      mul_le_mul h3 (by linarith) (by linarith) (by linarith)
    have h7 : (m : ℝ) * ((m : ℝ) + m) ≤ 2 * (m : ℝ) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
    have h8 : (1 : ℝ) ≤ Real.log T ^ 2 := one_le_pow₀ hL
    have h9 : 0 ≤ (m : ℝ) ^ 3 := by positivity
    calc |al c m| ≤ Real.log m * (Real.log m + Real.log T) := hal
      _ ≤ 2 * (m : ℝ) ^ 3 := h6.trans h7
      _ ≤ 6 * Real.log T ^ 2 * (1 + β * (m : ℝ) ^ 2 / T) ^ 3 := by nlinarith

theorem HV.al_mul_wfun {T : ℝ} (hT : 8 ≤ T) {β c : ℝ} (hβ : 1 / T ≤ β)
    (hc : |c| ≤ Real.log T) {m : ℕ} (hm : 1 ≤ m) {K Y : ℝ} (hK : 0 ≤ K)
    (hY : Y ≤ K / (1 + β * (m : ℝ) ^ 2 / T) ^ 4) :
    |al c m| * Y ≤ wfun (6 * K * Real.log T ^ 2) β T m := by
  have hT0 : 0 < T := by linarith
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hv : 0 ≤ β * (m : ℝ) ^ 2 / T := by positivity
  have hD : 0 < 1 + β * (m : ℝ) ^ 2 / T := by linarith
  unfold wfun
  calc |al c m| * Y ≤ |al c m| * (K / (1 + β * (m : ℝ) ^ 2 / T) ^ 4) :=
        mul_le_mul_of_nonneg_left hY (abs_nonneg _)
    _ = (|al c m| / (1 + β * (m : ℝ) ^ 2 / T) ^ 3) * (K / (1 + β * (m : ℝ) ^ 2 / T)) := by
        field_simp
    _ ≤ (6 * Real.log T ^ 2) * (K / (1 + β * (m : ℝ) ^ 2 / T)) :=
        mul_le_mul_of_nonneg_right (abs_al_mul_le hT hβ hc hm) (by positivity)
    _ = 6 * K * Real.log T ^ 2 / (1 + β * (m : ℝ) ^ 2 / T) := by ring

theorem variation_row_le : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ β c : ℝ, 1 / T ≤ β → β ≤ T → |c| ≤ Real.log T → ∀ m : ℕ, 1 ≤ m →
      IntegrableOn (fun x : ℝ => 2 * π * β * m * deriv F (2 * π * β * m * x)) (Set.Ioi (m : ℝ)) ∧
      |al c m| * ∫ x in Set.Ioi (m : ℝ), |2 * π * β * m * deriv F (2 * π * β * m * x)|
        ≤ wfun (Cw * K * Real.log T ^ 2) β T m := by
  refine ⟨6, 8, by norm_num, ?_⟩
  intro T hT K F h β c hβ1 _ hc m hm
  have hT0 : 0 < T := by linarith
  have hK := h.K_nonneg
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ha : 0 < 2 * π * β * m := by positivity
  have h0 := HV.dom_invpow (f := fun x : ℝ => 2 * π * β * m * deriv F (2 * π * β * m * x))
    (A := 2 * π * β * m * (K / T)) (b := 2 * π * β * m / T) (by positivity) 3 hm'.le
    (continuous_const.mul (h.continuous_deriv.comp (continuous_const.mul continuous_id))).continuousOn
    (fun x hx => by
      have hx0 : 0 ≤ x := le_trans hm'.le (le_of_lt hx)
      have h1 := h.dbound (2 * π * β * m * x) (by positivity)
      rw [abs_mul, abs_of_pos ha, show 2 * π * β * m / T * x = 2 * π * β * m * x / T by ring,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h1 ha.le)
  refine ⟨h0.1, ?_⟩
  refine HV.al_mul_wfun hT hβ1 hc hm hK (h0.2.trans ?_)
  rw [show 2 * π * β * m * (K / T) / (2 * π * β * m / T * (((3 : ℕ) : ℝ) + 1)) = K / 4 by
      push_cast
      field_simp
      ring,
    show 2 * π * β * m / T * m = 2 * π * β * m * m / T by ring]
  have hv : 0 ≤ β * (m : ℝ) ^ 2 / T := by positivity
  have hw := HV.v_le hβ0.le hT0 hm'.le (le_refl (m : ℝ))
  calc K / 4 / (1 + 2 * π * β * m * m / T) ^ (3 + 1)
      ≤ K / (1 + 2 * π * β * m * m / T) ^ (3 + 1) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ K / (1 + β * (m : ℝ) ^ 2 / T) ^ 4 := HV.div_pow_le hK hv hw (le_refl 4)

theorem variation_col_first_le : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ β c : ℝ, 1 / T ≤ β → β ≤ T → |c| ≤ Real.log T → ∀ j : ℕ, 1 ≤ j →
      IntegrableOn (fun x : ℝ => (2 * Real.log x + c) / x * F (2 * π * β * j * x))
        (Set.Ioi (j : ℝ)) ∧
      ∫ x in Set.Ioi (j : ℝ), |(2 * Real.log x + c) / x * F (2 * π * β * j * x)|
        ≤ 7 * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 2 := by
  refine ⟨max 8 (Real.exp 3), ?_⟩
  intro T hT K F h β c hβ1 _ hc j hj
  have hT8 : 8 ≤ T := le_trans (le_max_left _ _) hT
  have hT0 : 0 < T := by linarith
  have hL : 3 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 3) (le_trans (le_max_right _ _) hT)
    rwa [Real.log_exp] at this
  have hK := h.K_nonneg
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hv : 0 ≤ β * (j : ℝ) ^ 2 / T := by positivity
  have hβT : 1 ≤ β * T := by rwa [div_le_iff₀ hT0] at hβ1

  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = max (T / (β * j)) 1 := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ le_max_right _ _
  have hx₀X : T / (β * j) ≤ X := hX ▸ le_max_left _ _
  have hX0 : 0 < X := by linarith
  have hXT : X ≤ T ^ 2 := by
    rw [hX]
    refine max_le ?_ (by nlinarith)
    rw [div_le_iff₀ (by positivity)]
    have h6 : (1 : ℝ) * 1 ≤ β * T * j := mul_le_mul hβT hj' (by norm_num) (by positivity)
    nlinarith
  have hlX0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlX : Real.log X ≤ 2 * Real.log T := by
    calc Real.log X ≤ Real.log (T ^ 2) := Real.log_le_log hX0 hXT
      _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ, Cst = K / (1 + β * (j : ℝ) ^ 2 / T) ^ 2 := ⟨_, rfl⟩
  have hCst0 : 0 ≤ Cst := by rw [hCst]; positivity
  have hFc : Continuous F := h.contDiff.continuous

  have hbase : ∀ x : ℝ, (j : ℝ) < x →
      |(2 * Real.log x + c) / x * F (2 * π * β * j * x)|
        ≤ Cst * ((2 * Real.log x + Real.log T) / x) / (1 + β * j * x / T) ^ 3 := by
    intro x hx
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hu : 0 ≤ β * j * x / T := by positivity
    have hvu : β * (j : ℝ) ^ 2 / T ≤ β * j * x / T := by
      refine div_le_div_of_nonneg_right ?_ hT0.le
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hx.le (by positivity)
    have hu2 : β * j * x / T ≤ 2 * π * β * j * x / T := by
      have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
      have h3 : 0 ≤ β * j * x := by positivity
      refine div_le_div_of_nonneg_right ?_ hT0.le
      calc β * j * x = 1 * (β * j * x) := by ring
        _ ≤ 2 * π * (β * j * x) := mul_le_mul_of_nonneg_right h2pi h3
        _ = 2 * π * β * j * x := by ring
    have h1 := h.bound (2 * π * β * j * x) (by positivity)
    have h2 : |2 * Real.log x + c| ≤ 2 * Real.log x + Real.log T := by
      calc |2 * Real.log x + c| ≤ |2 * Real.log x| + |c| := abs_add_le _ _
        _ ≤ 2 * Real.log x + Real.log T := by
            rw [abs_of_nonneg (by linarith)]
            linarith
    have h3 : K / (1 + 2 * π * β * j * x / T) ^ 5 ≤ Cst / (1 + β * j * x / T) ^ 3 := by
      rw [hCst, div_div]
      refine div_le_div_of_nonneg_left hK (by positivity) ?_
      calc (1 + β * (j : ℝ) ^ 2 / T) ^ 2 * (1 + β * j * x / T) ^ 3
          ≤ (1 + β * j * x / T) ^ 2 * (1 + β * j * x / T) ^ 3 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2)
              (by positivity)
        _ = (1 + β * j * x / T) ^ 5 := by ring
        _ ≤ (1 + 2 * π * β * j * x / T) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
    rw [abs_mul, abs_div, abs_of_pos hx0]
    calc |2 * Real.log x + c| / x * |F (2 * π * β * j * x)|
        ≤ (2 * Real.log x + Real.log T) / x * (Cst / (1 + β * j * x / T) ^ 3) :=
          mul_le_mul (div_le_div_of_nonneg_right h2 hx0.le) (h1.trans h3) (abs_nonneg _)
            (div_nonneg (by linarith) hx0.le)
      _ = Cst * ((2 * Real.log x + Real.log T) / x) / (1 + β * j * x / T) ^ 3 := by ring
  have h0 := HV.dom_two (f := fun x : ℝ => (2 * Real.log x + c) / x * F (2 * π * β * j * x))
    (g₁ := fun x : ℝ => Cst * ((2 * Real.log x + Real.log T) / x))
    (G₁ := fun x : ℝ => Cst * (Real.log x ^ 2 + Real.log T * Real.log x))
    (g₂ := fun x : ℝ => Cst * ((5 * Real.log T + 2) * X ^ 2 / x ^ 3))
    (G₂ := fun x : ℝ => Cst * (-((5 * Real.log T + 2) * X ^ 2 / 2) * (x ^ 2)⁻¹))
    (a₀ := 1) (a := j) (b := X) (l := Cst * (-((5 * Real.log T + 2) * X ^ 2 / 2) * 0))
    hj' hX1 ?cont ?d1 ?p1 ?d2 ?p2 ?lim ?dom1 ?dom2
  case cont =>
    intro x hx
    have hx0 : x ≠ 0 := by
      have : (j : ℝ) < x := hx
      linarith
    exact (((((continuousAt_const.mul (Real.continuousAt_log hx0)).add continuousAt_const).div
      continuousAt_id hx0)).mul
      (hFc.comp (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt
  case d1 =>
    intro x hx
    have hx0 : x ≠ 0 := by
      have : 1 ≤ x := hx.1
      linarith
    have hl := Real.hasDerivAt_log hx0
    refine (((hl.fun_pow 2).fun_add (hl.const_mul (Real.log T))).const_mul Cst).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
  case p1 =>
    intro x hx
    have hx1 : 1 < x := hx.1
    have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    exact mul_nonneg hCst0 (div_nonneg (by linarith) (by linarith))
  case d2 =>
    intro x hx
    have hx1 : X ≤ x := hx
    have hx0 : x ≠ 0 := by linarith
    refine ((((hasDerivAt_pow 2 x).fun_inv (pow_ne_zero 2 hx0)).const_mul
      (-((5 * Real.log T + 2) * X ^ 2 / 2))).const_mul Cst).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
  case p2 =>
    intro x hx
    have hx1 : X < x := hx
    exact mul_nonneg hCst0 (div_nonneg (mul_nonneg (by linarith) (sq_nonneg X))
      (pow_nonneg (by linarith) 3))
  case lim =>
    exact (((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).const_mul
      (-((5 * Real.log T + 2) * X ^ 2 / 2))).const_mul Cst)
  case dom1 =>
    intro x hx _
    have hx' : (j : ℝ) < x := hx
    have hx1 : 1 ≤ x := by linarith
    have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hu : 0 ≤ β * j * x / T := by positivity
    refine (hbase x hx').trans ?_
    exact div_le_self (mul_nonneg hCst0 (div_nonneg (by linarith) (by linarith)))
      (one_le_pow₀ (by linarith))
  case dom2 =>
    intro x hx hXx
    have hx' : (j : ℝ) < x := hx
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hu : 0 ≤ β * j * x / T := by positivity
    refine (hbase x hx').trans ?_
    have hr : 1 ≤ x / X := by
      rw [le_div_iff₀ hX0]
      linarith
    have hlog : 2 * Real.log x + Real.log T ≤ (5 * Real.log T + 2) * (x / X) := by
      have h1 : Real.log x = Real.log X + Real.log (x / X) := by
        rw [Real.log_div hx0.ne' hX0.ne']
        ring
      have h2 : Real.log (x / X) ≤ x / X - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h3 : 5 * Real.log T * 1 ≤ 5 * Real.log T * (x / X) :=
        mul_le_mul_of_nonneg_left hr (by linarith)
      linarith
    have hxX : x / X ≤ β * j * x / T := by
      rw [div_le_div_iff₀ hX0 hT0]
      have h4 : T ≤ X * (β * j) := by rwa [div_le_iff₀ (by positivity)] at hx₀X
      nlinarith
    have hpow : (x / X) ^ 3 ≤ (1 + β * j * x / T) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    calc Cst * ((2 * Real.log x + Real.log T) / x) / (1 + β * j * x / T) ^ 3
        ≤ Cst * ((5 * Real.log T + 2) * (x / X) / x) / (x / X) ^ 3 :=
          div_le_div₀ (mul_nonneg hCst0 (div_nonneg (mul_nonneg (by linarith) (by linarith))
            hx0.le)) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hx0.le) hCst0)
            (by positivity) hpow
      _ = Cst * ((5 * Real.log T + 2) * X ^ 2 / x ^ 3) := by
          field_simp
  refine ⟨h0.1, h0.2.trans ?_⟩
  show Cst * (Real.log X ^ 2 + Real.log T * Real.log X)
      - Cst * (Real.log 1 ^ 2 + Real.log T * Real.log 1)
      + (Cst * (-((5 * Real.log T + 2) * X ^ 2 / 2) * 0)
        - Cst * (-((5 * Real.log T + 2) * X ^ 2 / 2) * (X ^ 2)⁻¹))
      ≤ 7 * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 2
  have e1 : Cst * (Real.log X ^ 2 + Real.log T * Real.log X)
      - Cst * (Real.log 1 ^ 2 + Real.log T * Real.log 1)
      + (Cst * (-((5 * Real.log T + 2) * X ^ 2 / 2) * 0)
        - Cst * (-((5 * Real.log T + 2) * X ^ 2 / 2) * (X ^ 2)⁻¹))
      = Cst * (Real.log X ^ 2 + Real.log T * Real.log X + (5 * Real.log T + 2) / 2) := by
    rw [Real.log_one]
    field_simp
    ring
  have hin : Real.log X ^ 2 + Real.log T * Real.log X + (5 * Real.log T + 2) / 2
      ≤ 7 * Real.log T ^ 2 := by
    have h1 : Real.log X ^ 2 ≤ (2 * Real.log T) ^ 2 := pow_le_pow_left₀ hlX0 hlX 2
    have h2 : Real.log T * Real.log X ≤ Real.log T * (2 * Real.log T) :=
      mul_le_mul_of_nonneg_left hlX (by linarith)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log T - 3)
      (by linarith : (0 : ℝ) ≤ Real.log T)]
  rw [e1]
  calc Cst * (Real.log X ^ 2 + Real.log T * Real.log X + (5 * Real.log T + 2) / 2)
      ≤ Cst * (7 * Real.log T ^ 2) := mul_le_mul_of_nonneg_left hin hCst0
    _ = 7 * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 2 := by rw [hCst]; ring

theorem variation_col_second_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ β c : ℝ, 1 / T ≤ β → β ≤ T → |c| ≤ Real.log T → ∀ j : ℕ, 1 ≤ j →
      IntegrableOn (fun x : ℝ => al c x * (2 * π * β * j * deriv F (2 * π * β * j * x)))
        (Set.Ioi (j : ℝ)) ∧
      ∫ x in Set.Ioi (j : ℝ), |al c x * (2 * π * β * j * deriv F (2 * π * β * j * x))|
        ≤ C * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 3 := by
  refine ⟨16, 8, ?_⟩
  intro T hT K F h β c hβ1 _ hc j hj
  have hT0 : 0 < T := by linarith
  have hK := h.K_nonneg
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have ha : 0 < 2 * π * β * j := by positivity
  have hb : 0 < 2 * π * β * j / T := by positivity
  have h0 := HV.dom_invpow
    (f := fun x : ℝ => al c x * (2 * π * β * j * deriv F (2 * π * β * j * x)))
    (A := 48 * K * Real.log T ^ 2 * (2 * π * β * j / T)) (b := 2 * π * β * j / T) hb 2 hj0.le
    ?cont ?dom
  case cont =>
    intro x hx
    have hx0 : x ≠ 0 := by
      have : (j : ℝ) < x := hx
      linarith
    exact ((HV.continuousAt_al c hx0).mul (continuous_const.mul
      (h.continuous_deriv.comp (continuous_const.mul continuous_id))).continuousAt).continuousWithinAt
  case dom =>
    intro x hx
    have hjx : (j : ℝ) ≤ x := le_of_lt hx
    have hx0 : 0 < x := by linarith
    have h1 := h.dbound (2 * π * β * j * x) (by positivity)
    have h2 := HV.abs_al_le_log hT hβ1 hc hj' hjx
    have hs : 0 < 1 + 2 * π * β * j * x / T := by positivity
    rw [abs_mul, abs_mul, abs_of_pos ha,
      show 2 * π * β * j / T * x = 2 * π * β * j * x / T by ring]
    calc |al c x| * (2 * π * β * j * |deriv F (2 * π * β * j * x)|)
        ≤ (48 * Real.log T ^ 2 * (1 + 2 * π * β * j * x / T))
          * (2 * π * β * j * (K / T / (1 + 2 * π * β * j * x / T) ^ 5)) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 ha.le) (by positivity) (by positivity)
      _ = 48 * K * Real.log T ^ 2 * (2 * π * β * j / T) / (1 + 2 * π * β * j * x / T) ^ 4 := by
          field_simp
  refine ⟨h0.1, h0.2.trans ?_⟩
  rw [show 48 * K * Real.log T ^ 2 * (2 * π * β * j / T) / (2 * π * β * j / T * (((2 : ℕ) : ℝ) + 1))
      = 16 * K * Real.log T ^ 2 by
      push_cast
      field_simp
      ring,
    show 2 * π * β * j / T * j = 2 * π * β * j * j / T by ring]
  have hv : 0 ≤ β * (j : ℝ) ^ 2 / T := by positivity
  have hw := HV.v_le hβ0.le hT0 hj0.le (le_refl (j : ℝ))
  exact HV.div_pow_le (by positivity) hv hw (le_refl 3)

theorem variation_col_le : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ β c : ℝ, 1 / T ≤ β → β ≤ T → |c| ≤ Real.log T → ∀ j : ℕ, 1 ≤ j →
      IntegrableOn (dcol F β c j) (Set.Ioi (j : ℝ)) ∧
      ∫ x in Set.Ioi (j : ℝ), |dcol F β c j x| ≤ wfun (Cw * K * Real.log T ^ 2) β T j := by
  obtain ⟨T₁, h1⟩ := variation_col_first_le
  obtain ⟨C, T₂, h2⟩ := variation_col_second_le
  refine ⟨7 + |C|, max (max T₁ T₂) 1, by positivity, ?_⟩
  intro T hT K F h β c hβ1 hβ2 hc j hj
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  obtain ⟨hi1, hb1⟩ := h1 T hT1 K F h β c hβ1 hβ2 hc j hj
  obtain ⟨hi2, hb2⟩ := h2 T hT2 K F h β c hβ1 hβ2 hc j hj
  have hK := h.K_nonneg
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  have hv : 0 ≤ β * (j : ℝ) ^ 2 / T := by positivity
  have hD : 1 ≤ 1 + β * (j : ℝ) ^ 2 / T := by linarith
  have hKL : 0 ≤ K * Real.log T ^ 2 := by positivity
  have hsum : IntegrableOn (dcol F β c j) (Set.Ioi (j : ℝ)) := hi1.add hi2
  refine ⟨hsum, ?_⟩
  have e1 : 7 * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 2
      ≤ 7 * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) :=
    div_le_div_of_nonneg_left (by nlinarith) (by linarith) (le_self_pow₀ hD (by norm_num))
  have e2 : C * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 3
      ≤ |C| * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) := by
    calc C * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 3
        ≤ |C| * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 3 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_abs_self C) hKL
      _ ≤ |C| * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith)
            (le_self_pow₀ hD (by norm_num))
  calc ∫ x in Set.Ioi (j : ℝ), |dcol F β c j x|
      ≤ ∫ x in Set.Ioi (j : ℝ), (|(2 * Real.log x + c) / x * F (2 * π * β * j * x)|
          + |al c x * (2 * π * β * j * deriv F (2 * π * β * j * x))|) :=
        setIntegral_mono_on hsum.abs (hi1.abs.add hi2.abs) measurableSet_Ioi
          (fun x _ => abs_add_le _ _)
    _ = (∫ x in Set.Ioi (j : ℝ), |(2 * Real.log x + c) / x * F (2 * π * β * j * x)|)
        + ∫ x in Set.Ioi (j : ℝ), |al c x * (2 * π * β * j * deriv F (2 * π * β * j * x))| :=
        integral_add hi1.abs hi2.abs
    _ ≤ 7 * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 2
        + C * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 3 := add_le_add hb1 hb2
    _ ≤ 7 * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T)
        + |C| * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) := add_le_add e1 e2
    _ = wfun ((7 + |C|) * K * Real.log T ^ 2) β T j := by
        unfold wfun
        ring

theorem diag_term_le : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ β c : ℝ, 1 / T ≤ β → β ≤ T → |c| ≤ Real.log T → ∀ m : ℕ, 1 ≤ m →
      ‖vterm F β c m m‖ ≤ wfun (Cw * K * Real.log T ^ 2) β T m := by
  refine ⟨6, 8, by norm_num, ?_⟩
  intro T hT K F h β c hβ1 _ hc m hm
  have hT0 : 0 < T := by linarith
  have hK := h.K_nonneg
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [HV.norm_vterm]
  have h1 := h.bound (2 * π * β * m * m) (by positivity)
  have hv : 0 ≤ β * (m : ℝ) ^ 2 / T := by positivity
  have hw := HV.v_le hβ0.le hT0 hm'.le (le_refl (m : ℝ))
  exact HV.al_mul_wfun hT hβ1 hc hm hK
    (h1.trans (HV.div_pow_le hK hv hw (by norm_num : 4 ≤ 5)))

theorem PairOK.beta_pos {T : ℝ} {a₁ q : ℕ} (hp : PairOK T a₁ q) : 0 < (a₁ : ℝ) / q := by
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast hp.ha
  have h2 : (0 : ℝ) < q := by exact_mod_cast hp.hq
  positivity

theorem PairOK.beta_mem {T : ℝ} {a₁ q : ℕ} (hp : PairOK T a₁ q) :
    1 / T ≤ (a₁ : ℝ) / q ∧ (a₁ : ℝ) / q ≤ T ∧ |Real.log ((a₁ : ℝ) / q)| ≤ Real.log T := by
  have ha : (1 : ℝ) ≤ a₁ := by exact_mod_cast hp.ha
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hp.hq
  have haT := hp.haT
  have hqT := hp.hqT
  have hT : 0 < T := by linarith
  have h1 : 1 / T ≤ (a₁ : ℝ) / q := by
    rw [div_le_div_iff₀ hT (by linarith)]
    nlinarith
  have h2 : (a₁ : ℝ) / q ≤ T := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨h1, h2, ?_⟩
  rw [abs_le]
  constructor
  · have h3 := Real.log_le_log (by positivity) h1
    rwa [one_div, Real.log_inv] at h3
  · exact Real.log_le_log hp.beta_pos h2

end BHB.M2
end
end Src_BHB_MainT2_HypVar

section Src_BHB_MainT2_HypRows

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

theorem rowS_zero (F : ℝ → ℝ) (β c : ℝ) : rowS F β c 0 = 0 := by
  unfold rowS
  simp [vterm_zero_left]

theorem colS_zero {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (β c : ℝ) : colS F β c 0 = 0 := by
  unfold colS
  simp [vterm_zero_right h]

namespace HR

theorem rowS_eq (F : ℝ → ℝ) (β c : ℝ) (m : ℕ) :
    rowS F β c m = (al c m : ℂ) * ∑' i : ℕ,
      ((F (2 * π * β * m * ((m : ℝ) + 1 + i)) : ℝ) : ℂ)
        * e (((m : ℝ) + 1 + i) * (-((m : ℝ) * β))) := by
  unfold rowS vterm
  rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have h1 : ((m + 1 + i : ℕ) : ℝ) = (m : ℝ) + 1 + i := by push_cast; ring
  have h2 : -(((m : ℝ) + 1 + i) * m * β) = ((m : ℝ) + 1 + i) * (-((m : ℝ) * β)) := by ring
  rw [h1, h2]
  ring

theorem colS_eq (F : ℝ → ℝ) (β c : ℝ) (j : ℕ) :
    colS F β c j = ∑' i : ℕ,
      ((al c ((j : ℝ) + 1 + i) * F (2 * π * β * j * ((j : ℝ) + 1 + i)) : ℝ) : ℂ)
        * e (((j : ℝ) + 1 + i) * (-((j : ℝ) * β))) := by
  unfold colS vterm
  refine tsum_congr fun i => ?_
  have h1 : ((j + 1 + i : ℕ) : ℝ) = (j : ℝ) + 1 + i := by push_cast; ring
  have h2 : -((j : ℝ) * ((j : ℝ) + 1 + i) * β) = ((j : ℝ) + 1 + i) * (-((j : ℝ) * β)) := by ring
  have h3 : 2 * π * β * ((j : ℝ) + 1 + i) * j = 2 * π * β * j * ((j : ℝ) + 1 + i) := by ring
  rw [h1, h2, h3]
  push_cast
  ring

theorem e_principal {m : ℕ} {β : ℝ} {N : ℕ} (hN : (m : ℝ) * β = N) (J i : ℕ) :
    e (((J : ℝ) + 1 + i) * (-((m : ℝ) * β))) = 1 := by
  rw [hN]
  have h : ((J : ℝ) + 1 + i) * (-(N : ℝ)) = ((-(((J + 1 + i) * N : ℕ) : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [h, e_intCast]

theorem norm_rowS_le_gen : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ β c : ℝ, 1 / T ≤ β → β ≤ T → |c| ≤ Real.log T → ∀ m : ℕ, 1 ≤ m →
      Real.sin (π * ((m : ℝ) * β)) ≠ 0 →
      ‖rowS F β c m‖
        ≤ wfun (Cw * K * Real.log T ^ 2) β T m / |Real.sin (π * ((m : ℝ) * β))| := by
  obtain ⟨Cw, T₀, hCw, hv⟩ := variation_row_le
  refine ⟨Cw, max T₀ 1, hCw, fun T hT K F hF β c hβ1 hβ2 hc m hm hsin => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  obtain ⟨hint, hvar⟩ := hv T (le_trans (le_max_left _ _) hT) K F hF β c hβ1 hβ2 hc m hm
  have hder : ∀ x : ℝ, HasDerivAt (fun x : ℝ => F (2 * π * β * m * x))
      (2 * π * β * m * deriv F (2 * π * β * m * x)) x := hasDerivAt_row hF β m
  have hfi := integrableOn_row hF hT0 hβ0 hm
  have hsum := (sum_sub_integral_le (J := m) (fun x _ => hder x) hfi hint).1
  have hα : Real.sin (π * (-((m : ℝ) * β))) ≠ 0 := by
    rw [mul_neg, Real.sin_neg]
    exact neg_ne_zero.mpr hsin
  have habs : |Real.sin (π * (-((m : ℝ) * β)))| = |Real.sin (π * ((m : ℝ) * β))| := by
    rw [mul_neg, Real.sin_neg, abs_neg]
  have hsub : Set.Ioi ((m : ℝ) + 1) ⊆ Set.Ioi (m : ℝ) := Set.Ioi_subset_Ioi (by linarith)
  have habel := abel_tsum_le (J := m) hα (fun x _ => hder x) (hint.mono_set hsub) hsum
  rw [habs] at habel
  have hmono : ∫ x in Set.Ioi ((m : ℝ) + 1), |2 * π * β * m * deriv F (2 * π * β * m * x)|
      ≤ ∫ x in Set.Ioi (m : ℝ), |2 * π * β * m * deriv F (2 * π * β * m * x)| :=
    setIntegral_mono_set hint.abs (Eventually.of_forall fun x => abs_nonneg _)
      (Eventually.of_forall hsub)
  have hpos : 0 < |Real.sin (π * ((m : ℝ) * β))| := abs_pos.mpr hsin
  rw [rowS_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |al c m| * ‖∑' i : ℕ, ((F (2 * π * β * m * ((m : ℝ) + 1 + i)) : ℝ) : ℂ)
          * e (((m : ℝ) + 1 + i) * (-((m : ℝ) * β)))‖
      ≤ |al c m| * (1 / |Real.sin (π * ((m : ℝ) * β))|
          * ∫ x in Set.Ioi ((m : ℝ) + 1), |2 * π * β * m * deriv F (2 * π * β * m * x)|) :=
        mul_le_mul_of_nonneg_left habel (abs_nonneg _)
    _ ≤ |al c m| * (1 / |Real.sin (π * ((m : ℝ) * β))|
          * ∫ x in Set.Ioi (m : ℝ), |2 * π * β * m * deriv F (2 * π * β * m * x)|) := by
        gcongr
    _ = (|al c m| * ∫ x in Set.Ioi (m : ℝ), |2 * π * β * m * deriv F (2 * π * β * m * x)|)
          / |Real.sin (π * ((m : ℝ) * β))| := by ring
    _ ≤ wfun (Cw * K * Real.log T ^ 2) β T m / |Real.sin (π * ((m : ℝ) * β))| :=
        div_le_div_of_nonneg_right hvar hpos.le

theorem norm_colS_le_gen : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ β c : ℝ, 1 / T ≤ β → β ≤ T → |c| ≤ Real.log T → ∀ j : ℕ, 1 ≤ j →
      Real.sin (π * ((j : ℝ) * β)) ≠ 0 →
      ‖colS F β c j‖
        ≤ wfun (Cw * K * Real.log T ^ 2) β T j / |Real.sin (π * ((j : ℝ) * β))| := by
  obtain ⟨Cw, T₀, hCw, hv⟩ := variation_col_le
  refine ⟨Cw, max T₀ 1, hCw, fun T hT K F hF β c hβ1 hβ2 hc j hj hsin => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  obtain ⟨hint, hvar⟩ := hv T (le_trans (le_max_left _ _) hT) K F hF β c hβ1 hβ2 hc j hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hder : ∀ x : ℝ, (j : ℝ) ≤ x →
      HasDerivAt (fun x : ℝ => al c x * F (2 * π * β * j * x)) (dcol F β c j x) x :=
    fun x hx => hasDerivAt_col hF β c j (lt_of_lt_of_le hj0 hx)
  have hfi := integrableOn_col hF hT0 hβ0 c hj
  have hsum := (sum_sub_integral_le (J := j) hder hfi hint).1
  have hα : Real.sin (π * (-((j : ℝ) * β))) ≠ 0 := by
    rw [mul_neg, Real.sin_neg]
    exact neg_ne_zero.mpr hsin
  have habs : |Real.sin (π * (-((j : ℝ) * β)))| = |Real.sin (π * ((j : ℝ) * β))| := by
    rw [mul_neg, Real.sin_neg, abs_neg]
  have hsub : Set.Ioi ((j : ℝ) + 1) ⊆ Set.Ioi (j : ℝ) := Set.Ioi_subset_Ioi (by linarith)
  have habel := abel_tsum_le (J := j) hα (fun x hx => hder x (by linarith))
    (hint.mono_set hsub) hsum
  rw [habs] at habel
  have hmono : ∫ x in Set.Ioi ((j : ℝ) + 1), |dcol F β c j x|
      ≤ ∫ x in Set.Ioi (j : ℝ), |dcol F β c j x| :=
    setIntegral_mono_set hint.abs (Eventually.of_forall fun x => abs_nonneg _)
      (Eventually.of_forall hsub)
  have hpos : 0 < |Real.sin (π * ((j : ℝ) * β))| := abs_pos.mpr hsin
  rw [colS_eq]
  calc ‖∑' i : ℕ, ((al c ((j : ℝ) + 1 + i) * F (2 * π * β * j * ((j : ℝ) + 1 + i)) : ℝ) : ℂ)
          * e (((j : ℝ) + 1 + i) * (-((j : ℝ) * β)))‖
      ≤ 1 / |Real.sin (π * ((j : ℝ) * β))|
          * ∫ x in Set.Ioi ((j : ℝ) + 1), |dcol F β c j x| := habel
    _ ≤ 1 / |Real.sin (π * ((j : ℝ) * β))| * ∫ x in Set.Ioi (j : ℝ), |dcol F β c j x| := by
        gcongr
    _ = (∫ x in Set.Ioi (j : ℝ), |dcol F β c j x|) / |Real.sin (π * ((j : ℝ) * β))| := by ring
    _ ≤ wfun (Cw * K * Real.log T ^ 2) β T j / |Real.sin (π * ((j : ℝ) * β))| :=
        div_le_div_of_nonneg_right hvar hpos.le

theorem rowS_principal_gen : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ β c : ℝ, 1 / T ≤ β → β ≤ T → |c| ≤ Real.log T → ∀ m : ℕ, 1 ≤ m →
      ∀ N : ℕ, (m : ℝ) * β = N →
      ‖rowS F β c m - ((al c m * ∫ x in Set.Ioi (m : ℝ), F (2 * π * β * m * x) : ℝ) : ℂ)‖
        ≤ wfun (Cw * K * Real.log T ^ 2) β T m := by
  obtain ⟨Cw, T₀, hCw, hv⟩ := variation_row_le
  refine ⟨Cw, max T₀ 1, hCw, fun T hT K F hF β c hβ1 hβ2 hc m hm N hN => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  obtain ⟨hint, hvar⟩ := hv T (le_trans (le_max_left _ _) hT) K F hF β c hβ1 hβ2 hc m hm
  have hder : ∀ x : ℝ, HasDerivAt (fun x : ℝ => F (2 * π * β * m * x))
      (2 * π * β * m * deriv F (2 * π * β * m * x)) x := hasDerivAt_row hF β m
  have hfi := integrableOn_row hF hT0 hβ0 hm
  obtain ⟨-, hdiff⟩ := sum_sub_integral_le (J := m) (fun x _ => hder x) hfi hint
  have hrow : rowS F β c m
      = ((al c m * ∑' i : ℕ, F (2 * π * β * m * ((m : ℝ) + 1 + i)) : ℝ) : ℂ) := by
    rw [rowS_eq, Complex.ofReal_mul, Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun i => ?_
    rw [e_principal hN, mul_one]
  rw [hrow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)).trans hvar

theorem colS_principal_gen : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ β c : ℝ, 1 / T ≤ β → β ≤ T → |c| ≤ Real.log T → ∀ j : ℕ, 1 ≤ j →
      ∀ N : ℕ, (j : ℝ) * β = N →
      ‖colS F β c j - ((∫ x in Set.Ioi (j : ℝ), al c x * F (2 * π * β * j * x) : ℝ) : ℂ)‖
        ≤ wfun (Cw * K * Real.log T ^ 2) β T j := by
  obtain ⟨Cw, T₀, hCw, hv⟩ := variation_col_le
  refine ⟨Cw, max T₀ 1, hCw, fun T hT K F hF β c hβ1 hβ2 hc j hj N hN => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  obtain ⟨hint, hvar⟩ := hv T (le_trans (le_max_left _ _) hT) K F hF β c hβ1 hβ2 hc j hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hder : ∀ x : ℝ, (j : ℝ) ≤ x →
      HasDerivAt (fun x : ℝ => al c x * F (2 * π * β * j * x)) (dcol F β c j x) x :=
    fun x hx => hasDerivAt_col hF β c j (lt_of_lt_of_le hj0 hx)
  have hfi := integrableOn_col hF hT0 hβ0 c hj
  obtain ⟨-, hdiff⟩ := sum_sub_integral_le (J := j) hder hfi hint
  have hcol : colS F β c j
      = ((∑' i : ℕ, al c ((j : ℝ) + 1 + i) * F (2 * π * β * j * ((j : ℝ) + 1 + i)) : ℝ) : ℂ) := by
    rw [colS_eq, Complex.ofReal_tsum]
    refine tsum_congr fun i => ?_
    rw [e_principal hN, mul_one]
  rw [hcol, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hdiff.trans hvar

theorem rowS_principal_c : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q → ∀ c : ℝ, |c| ≤ Real.log T → ∀ n : ℕ, 1 ≤ n →
      ‖rowS F ((a₁ : ℝ) / q) c (q * n)
          - ((al c ((q : ℝ) * n)
              * ∫ x in Set.Ioi ((q : ℝ) * n), F (2 * π * a₁ * n * x) : ℝ) : ℂ)‖
        ≤ wfun (Cw * K * Real.log T ^ 2) ((a₁ : ℝ) / q) T ((q : ℝ) * n) := by
  obtain ⟨Cw, T₀, hCw, h⟩ := rowS_principal_gen
  refine ⟨Cw, T₀, hCw, fun T hT K F hF a₁ q hp c hc n hn => ?_⟩
  obtain ⟨hb1, hb2, -⟩ := hp.beta_mem
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hp.hq
    linarith
  have hm : 1 ≤ q * n := Nat.mul_pos hp.hq hn
  have hN : ((q * n : ℕ) : ℝ) * ((a₁ : ℝ) / q) = ((n * a₁ : ℕ) : ℝ) := by
    push_cast
    field_simp
  have key := h T hT K F hF _ c hb1 hb2 hc (q * n) hm (n * a₁) hN
  have h2 : ∀ x : ℝ, 2 * π * ((a₁ : ℝ) / q) * ((q * n : ℕ) : ℝ) * x = 2 * π * a₁ * n * x := by
    intro x
    push_cast
    field_simp
  simp only [h2] at key
  simpa only [Nat.cast_mul] using key

theorem colS_principal_c : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q → ∀ c : ℝ, |c| ≤ Real.log T → ∀ n : ℕ, 1 ≤ n →
      ‖colS F ((a₁ : ℝ) / q) c (q * n)
          - ((∫ x in Set.Ioi ((q : ℝ) * n), al c x * F (2 * π * a₁ * n * x) : ℝ) : ℂ)‖
        ≤ wfun (Cw * K * Real.log T ^ 2) ((a₁ : ℝ) / q) T ((q : ℝ) * n) := by
  obtain ⟨Cw, T₀, hCw, h⟩ := colS_principal_gen
  refine ⟨Cw, T₀, hCw, fun T hT K F hF a₁ q hp c hc n hn => ?_⟩
  obtain ⟨hb1, hb2, -⟩ := hp.beta_mem
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hp.hq
    linarith
  have hm : 1 ≤ q * n := Nat.mul_pos hp.hq hn
  have hN : ((q * n : ℕ) : ℝ) * ((a₁ : ℝ) / q) = ((n * a₁ : ℕ) : ℝ) := by
    push_cast
    field_simp
  have key := h T hT K F hF _ c hb1 hb2 hc (q * n) hm (n * a₁) hN
  have h2 : ∀ x : ℝ, 2 * π * ((a₁ : ℝ) / q) * ((q * n : ℕ) : ℝ) * x = 2 * π * a₁ * n * x := by
    intro x
    push_cast
    field_simp
  simp only [h2] at key
  simpa only [Nat.cast_mul] using key

theorem nonprincipal_abstract {r : ℕ → ℂ} {v : ℕ → ℝ} {q : ℕ}
    (hv : Summable (fun m : ℕ => if q ∣ m then 0 else v m))
    (hb : ∀ m : ℕ, ¬ q ∣ m → ‖r m‖ ≤ v m) :
    ‖∑' m : ℕ, if q ∣ m then (0 : ℂ) else r m‖ ≤ ∑' m : ℕ, if q ∣ m then 0 else v m := by
  have hle : ∀ m : ℕ, ‖if q ∣ m then (0 : ℂ) else r m‖ ≤ if q ∣ m then 0 else v m := by
    intro m
    by_cases h : q ∣ m
    · simp [h]
    · simpa [h] using hb m h
  have hn : Summable (fun m : ℕ => ‖if q ∣ m then (0 : ℂ) else r m‖) :=
    Summable.of_nonneg_of_le (fun m => norm_nonneg _) hle hv
  exact (norm_tsum_le_tsum_norm hn).trans (Summable.tsum_le_tsum hle hn hv)

theorem principal_abstract {r : ℕ → ℂ} {a u : ℕ → ℝ} {q : ℕ} (hq : 1 ≤ q) (hr : Summable r)
    (hr0 : r 0 = 0) (ha0 : a 0 = 0) (hu : Summable u)
    (hb : ∀ n : ℕ, ‖r (q * (n + 1)) - (a (n + 1) : ℂ)‖ ≤ u n) :
    Summable a ∧
    ‖(∑' m : ℕ, if q ∣ m then r m else 0) - ((∑' n : ℕ, a n : ℝ) : ℂ)‖ ≤ ∑' n : ℕ, u n := by
  have hinj : Function.Injective (fun n : ℕ => q * n) :=
    mul_right_injective₀ (by omega : q ≠ 0)
  have hrq : Summable (fun n : ℕ => r (q * n)) := hr.comp_injective hinj
  have hd1 : Summable (fun n : ℕ => r (q * (n + 1)) - (a (n + 1) : ℂ)) :=
    Summable.of_norm_bounded hu hb
  have hd : Summable (fun n : ℕ => r (q * n) - (a n : ℂ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => r (q * n) - (a n : ℂ)) 1).mp hd1
  have hac : Summable (fun n : ℕ => (a n : ℂ)) :=
    (hrq.sub hd).congr fun n => by ring
  have ha : Summable a := Complex.summable_ofReal.mp hac
  refine ⟨ha, ?_⟩
  have hsupp : Function.support (fun m : ℕ => if q ∣ m then r m else 0)
      ⊆ Set.range (fun n : ℕ => q * n) := by
    intro m hm
    by_cases h : q ∣ m
    · obtain ⟨k, rfl⟩ := h
      exact ⟨k, rfl⟩
    · exact absurd (by simp [h]) (Function.mem_support.mp hm)
  have e1 : (∑' m : ℕ, if q ∣ m then r m else 0) = ∑' n : ℕ, r (q * n) := by
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr fun n => ?_
    simp
  have hd0 : r (q * 0) - (a 0 : ℂ) = 0 := by simp [hr0, ha0]
  rw [e1, Complex.ofReal_tsum, ← hrq.tsum_sub hac]
  calc ‖∑' n : ℕ, (r (q * n) - (a n : ℂ))‖
      ≤ ∑' n : ℕ, ‖r (q * n) - (a n : ℂ)‖ := norm_tsum_le_tsum_norm hd.norm
    _ = ‖r (q * 0) - (a 0 : ℂ)‖ + ∑' n : ℕ, ‖r (q * (n + 1)) - (a (n + 1) : ℂ)‖ :=
        hd.norm.tsum_eq_zero_add
    _ = ∑' n : ℕ, ‖r (q * (n + 1)) - (a (n + 1) : ℂ)‖ := by rw [hd0, norm_zero, zero_add]
    _ ≤ ∑' n : ℕ, u n := Summable.tsum_le_tsum hb hd1.norm hu

theorem multiples_bound {T W β : ℝ} (hT : 0 < T) (hW : 0 ≤ W) (hβ : 0 < β) {q : ℕ}
    (hq : 1 ≤ q) :
    Summable (fun n : ℕ => wfun W β T ((q : ℝ) * ((n : ℝ) + 1))) ∧
    ∑' n : ℕ, wfun W β T ((q : ℝ) * ((n : ℝ) + 1)) ≤ 2 * W * (1 + Real.sqrt (T / β)) := by
  obtain ⟨hi, hI⟩ := integral_wfun_le hW hβ hT
  obtain ⟨hs, hle⟩ := tsum_multiples_le hq (wfun_antitoneOn hW hβ.le hT)
    (fun x _ => wfun_nonneg hW hβ.le hT x) hi
  refine ⟨hs, hle.trans ?_⟩
  have h1 := wfun_one_le hW hβ.le hT
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hS : 0 ≤ Real.sqrt (T / β) := Real.sqrt_nonneg _
  have hI0 : 0 ≤ ∫ x in Set.Ioi (1 : ℝ), wfun W β T x :=
    setIntegral_nonneg measurableSet_Ioi (fun x _ => wfun_nonneg hW hβ.le hT x)
  have h2 : 1 / (q : ℝ) * ∫ x in Set.Ioi (1 : ℝ), wfun W β T x
      ≤ 1 * (2 * W * Real.sqrt (T / β)) := by
    refine mul_le_mul ?_ hI hI0 zero_le_one
    rw [div_le_one (by linarith)]
    exact hq1
  have h3 : 2 * W * (1 + Real.sqrt (T / β)) = 2 * W + 2 * W * Real.sqrt (T / β) := by ring
  linarith

theorem rows_principal_c : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q → ∀ c : ℝ, |c| ≤ Real.log T →
      Summable (fun n : ℕ =>
        al c ((q : ℝ) * n) * ∫ x in Set.Ioi ((q : ℝ) * n), F (2 * π * a₁ * n * x)) ∧
      ‖(∑' m : ℕ, if q ∣ m then rowS F ((a₁ : ℝ) / q) c m else 0) - (I1 F a₁ q c : ℂ)‖
        ≤ C * K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁)) := by
  obtain ⟨Cw, T₀, hCw, h⟩ := rowS_principal_c
  refine ⟨2 * Cw, max T₀ 3, fun T hT K F hF a₁ q hp c hc => ?_⟩
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hK : 0 ≤ K := hF.K_nonneg
  have hβ := hp.beta_pos
  have hW : 0 ≤ Cw * K * Real.log T ^ 2 := by positivity
  obtain ⟨hs, hle⟩ := multiples_bound hT0 hW hβ hp.hq
  have hmain := principal_abstract (r := rowS F ((a₁ : ℝ) / q) c)
    (a := fun n : ℕ =>
      al c ((q : ℝ) * n) * ∫ x in Set.Ioi ((q : ℝ) * n), F (2 * π * a₁ * n * x))
    hp.hq (summable_rowS hF hT0 hβ c) (rowS_zero F _ c) (by simp [al]) hs
    (fun n => by
      have := h T (le_trans (le_max_left _ _) hT) K F hF a₁ q hp c hc (n + 1) (by omega)
      simpa only [Nat.cast_add, Nat.cast_one] using this)
  refine ⟨hmain.1, ?_⟩
  unfold I1
  refine hmain.2.trans (hle.trans (le_of_eq ?_))
  rw [div_div_eq_mul_div]
  ring

theorem cols_principal_c : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q → ∀ c : ℝ, |c| ≤ Real.log T →
      Summable (fun n : ℕ =>
        ∫ x in Set.Ioi ((q : ℝ) * n), al c x * F (2 * π * a₁ * n * x)) ∧
      ‖(∑' j : ℕ, if q ∣ j then colS F ((a₁ : ℝ) / q) c j else 0) - (I2 F a₁ q c : ℂ)‖
        ≤ C * K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁)) := by
  obtain ⟨Cw, T₀, hCw, h⟩ := colS_principal_c
  refine ⟨2 * Cw, max T₀ 3, fun T hT K F hF a₁ q hp c hc => ?_⟩
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hK : 0 ≤ K := hF.K_nonneg
  have hβ := hp.beta_pos
  have hW : 0 ≤ Cw * K * Real.log T ^ 2 := by positivity
  obtain ⟨hs, hle⟩ := multiples_bound hT0 hW hβ hp.hq
  have hmain := principal_abstract (r := colS F ((a₁ : ℝ) / q) c)
    (a := fun n : ℕ => ∫ x in Set.Ioi ((q : ℝ) * n), al c x * F (2 * π * a₁ * n * x))
    hp.hq (summable_colS hF hT0 hβ c) (colS_zero hF _ c) (by simp [hF.zero]) hs
    (fun n => by
      have := h T (le_trans (le_max_left _ _) hT) K F hF a₁ q hp c hc (n + 1) (by omega)
      simpa only [Nat.cast_add, Nat.cast_one] using this)
  refine ⟨hmain.1, ?_⟩
  unfold I2
  refine hmain.2.trans (hle.trans (le_of_eq ?_))
  rw [div_div_eq_mul_div]
  ring

end HR

theorem norm_rowS_le : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q → ∀ m : ℕ, 1 ≤ m → ¬ q ∣ m →
      ‖rowS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m‖
        ≤ wfun (Cw * K * Real.log T ^ 2) ((a₁ : ℝ) / q) T m
          / |Real.sin (π * ((m : ℝ) * a₁ / q))| := by
  obtain ⟨Cw, T₀, hCw, h⟩ := HR.norm_rowS_le_gen
  refine ⟨Cw, T₀, hCw, fun T hT K F hF a₁ q hp m hm hqm => ?_⟩
  obtain ⟨hb1, hb2, hb3⟩ := hp.beta_mem
  have hs := sin_ne_zero_of_not_dvd hp.hq hp.cop hqm
  have e1 : (m : ℝ) * ((a₁ : ℝ) / q) = (m : ℝ) * a₁ / q := by ring
  have key := h T hT K F hF _ _ hb1 hb2 hb3 m hm (by rw [e1]; exact hs)
  rwa [e1] at key

theorem norm_colS_le : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q → ∀ j : ℕ, 1 ≤ j → ¬ q ∣ j →
      ‖colS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) j‖
        ≤ wfun (Cw * K * Real.log T ^ 2) ((a₁ : ℝ) / q) T j
          / |Real.sin (π * ((j : ℝ) * a₁ / q))| := by
  obtain ⟨Cw, T₀, hCw, h⟩ := HR.norm_colS_le_gen
  refine ⟨Cw, T₀, hCw, fun T hT K F hF a₁ q hp j hj hqj => ?_⟩
  obtain ⟨hb1, hb2, hb3⟩ := hp.beta_mem
  have hs := sin_ne_zero_of_not_dvd hp.hq hp.cop hqj
  have e1 : (j : ℝ) * ((a₁ : ℝ) / q) = (j : ℝ) * a₁ / q := by ring
  have key := h T hT K F hF _ _ hb1 hb2 hb3 j hj (by rw [e1]; exact hs)
  rwa [e1] at key

theorem nonprincipal_bound {T W : ℝ} (hT : 3 ≤ T) (hW : 0 ≤ W) {a₁ q : ℕ}
    (hp : PairOK T a₁ q) :
    (1 + Real.log q) * (q * W + 2 * W * Real.sqrt (T / ((a₁ : ℝ) / q)))
      ≤ 4 * W * Real.log T * (q + Real.sqrt (T * q / a₁)) := by
  have hL := one_le_log hT
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hp.hq
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hlq : Real.log q ≤ Real.log T := Real.log_le_log (by linarith) hp.hqT
  rw [div_div_eq_mul_div]
  have hS : 0 ≤ Real.sqrt (T * q / a₁) := Real.sqrt_nonneg _
  have h1 : 1 + Real.log q ≤ 2 * Real.log T := by linarith
  have hqW : 0 ≤ (q : ℝ) * W := mul_nonneg (by linarith) hW
  have h2 : (q : ℝ) * W + 2 * W * Real.sqrt (T * q / a₁)
      ≤ 2 * W * ((q : ℝ) + Real.sqrt (T * q / a₁)) := by
    have h3 : 2 * W * ((q : ℝ) + Real.sqrt (T * q / a₁))
        = 2 * ((q : ℝ) * W) + 2 * W * Real.sqrt (T * q / a₁) := by ring
    linarith
  have h4 : 0 ≤ (q : ℝ) * W + 2 * W * Real.sqrt (T * q / a₁) := by positivity
  calc (1 + Real.log q) * ((q : ℝ) * W + 2 * W * Real.sqrt (T * q / a₁))
      ≤ 2 * Real.log T * (2 * W * ((q : ℝ) + Real.sqrt (T * q / a₁))) :=
        mul_le_mul h1 h2 h4 (by linarith)
    _ = 4 * W * Real.log T * (q + Real.sqrt (T * q / a₁)) := by ring

namespace HR

theorem nonprincipal_sum_le {T W : ℝ} (hT : 3 ≤ T) (hW : 0 ≤ W) {a₁ q : ℕ}
    (hp : PairOK T a₁ q) :
    Summable (fun m : ℕ => if q ∣ m then 0
      else wfun W ((a₁ : ℝ) / q) T m / |Real.sin (π * ((m : ℝ) * a₁ / q))|) ∧
    ∑' m : ℕ, (if q ∣ m then 0
      else wfun W ((a₁ : ℝ) / q) T m / |Real.sin (π * ((m : ℝ) * a₁ / q))|)
      ≤ 4 * W * Real.log T * (q + Real.sqrt (T * q / a₁)) := by
  have hT0 : 0 < T := by linarith
  have hβ := hp.beta_pos
  obtain ⟨hi, hI⟩ := integral_wfun_le hW hβ hT0
  obtain ⟨hs, hle⟩ := tsum_nonprincipal_le hp.hq hp.cop (wfun_antitoneOn hW hβ.le hT0)
    (fun x _ => wfun_nonneg hW hβ.le hT0 x) hi
  refine ⟨hs, hle.trans (le_trans ?_ (nonprincipal_bound hT hW hp))⟩
  have h1 := wfun_one_le hW hβ.le hT0
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hp.hq
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ hI) (by linarith)
  exact mul_le_mul_of_nonneg_left h1 (by linarith)

end HR

theorem rows_nonprincipal_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q →
      ‖∑' m : ℕ, if q ∣ m then (0 : ℂ) else rowS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m‖
        ≤ C * K * Real.log T ^ 3 * (q + Real.sqrt (T * q / a₁)) := by
  obtain ⟨Cw, T₀, hCw, h⟩ := norm_rowS_le
  refine ⟨4 * Cw, max T₀ 3, fun T hT K F hF a₁ q hp => ?_⟩
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hK : 0 ≤ K := hF.K_nonneg
  have hW : 0 ≤ Cw * K * Real.log T ^ 2 := by positivity
  obtain ⟨hs, hle⟩ := HR.nonprincipal_sum_le hT3 hW hp
  have hmain := HR.nonprincipal_abstract
    (r := rowS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))) hs
    (fun m hm => h T (le_trans (le_max_left _ _) hT) K F hF a₁ q hp m
      (Nat.pos_of_ne_zero fun h0 => hm (h0 ▸ dvd_zero q)) hm)
  refine hmain.trans (hle.trans (le_of_eq ?_))
  ring

theorem cols_nonprincipal_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q →
      ‖∑' j : ℕ, if q ∣ j then (0 : ℂ) else colS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) j‖
        ≤ C * K * Real.log T ^ 3 * (q + Real.sqrt (T * q / a₁)) := by
  obtain ⟨Cw, T₀, hCw, h⟩ := norm_colS_le
  refine ⟨4 * Cw, max T₀ 3, fun T hT K F hF a₁ q hp => ?_⟩
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hK : 0 ≤ K := hF.K_nonneg
  have hW : 0 ≤ Cw * K * Real.log T ^ 2 := by positivity
  obtain ⟨hs, hle⟩ := HR.nonprincipal_sum_le hT3 hW hp
  have hmain := HR.nonprincipal_abstract
    (r := colS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))) hs
    (fun j hj => h T (le_trans (le_max_left _ _) hT) K F hF a₁ q hp j
      (Nat.pos_of_ne_zero fun h0 => hj (h0 ▸ dvd_zero q)) hj)
  refine hmain.trans (hle.trans (le_of_eq ?_))
  ring

theorem rows_principal_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q →
      ‖(∑' m : ℕ, if q ∣ m then rowS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m else 0)
          - (I1 F a₁ q (Real.log ((a₁ : ℝ) / q)) : ℂ)‖
        ≤ C * K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁)) := by
  obtain ⟨C, T₀, h⟩ := HR.rows_principal_c
  exact ⟨C, T₀, fun T hT K F hF a₁ q hp => (h T hT K F hF a₁ q hp _ hp.beta_mem.2.2).2⟩

theorem cols_principal_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q →
      ‖(∑' j : ℕ, if q ∣ j then colS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) j else 0)
          - (I2 F a₁ q (Real.log ((a₁ : ℝ) / q)) : ℂ)‖
        ≤ C * K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁)) := by
  obtain ⟨C, T₀, h⟩ := HR.cols_principal_c
  exact ⟨C, T₀, fun T hT K F hF a₁ q hp => (h T hT K F hF a₁ q hp _ hp.beta_mem.2.2).2⟩

theorem diagS_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q →
      ‖diagS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))‖
        ≤ C * K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁)) := by
  obtain ⟨Cw, T₀, hCw, h⟩ := diag_term_le
  refine ⟨2 * Cw, max T₀ 3, fun T hT K F hF a₁ q hp => ?_⟩
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hK : 0 ≤ K := hF.K_nonneg
  have hβ := hp.beta_pos
  obtain ⟨hb1, hb2, hb3⟩ := hp.beta_mem
  have hW : 0 ≤ Cw * K * Real.log T ^ 2 := by positivity
  obtain ⟨hs, hle⟩ := HR.multiples_bound hT0 hW hβ (le_refl 1)
  have hsd := (summable_diag hF hT0 hβ (Real.log ((a₁ : ℝ) / q))).norm
  have hterm : ∀ n : ℕ,
      ‖vterm F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) (n + 1) (n + 1)‖
        ≤ wfun (Cw * K * Real.log T ^ 2) ((a₁ : ℝ) / q) T (((1 : ℕ) : ℝ) * ((n : ℝ) + 1)) := by
    intro n
    have := h T (le_trans (le_max_left _ _) hT) K F hF _ _ hb1 hb2 hb3 (n + 1) (by omega)
    simpa only [Nat.cast_add, Nat.cast_one, one_mul] using this
  unfold diagS
  calc ‖∑' m : ℕ, vterm F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m m‖
      ≤ ∑' m : ℕ, ‖vterm F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m m‖ :=
        norm_tsum_le_tsum_norm hsd
    _ = ‖vterm F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) 0 0‖
          + ∑' n : ℕ, ‖vterm F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) (n + 1) (n + 1)‖ :=
        hsd.tsum_eq_zero_add
    _ = ∑' n : ℕ, ‖vterm F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) (n + 1) (n + 1)‖ := by
        rw [vterm_zero_left, norm_zero, zero_add]
    _ ≤ ∑' n : ℕ, wfun (Cw * K * Real.log T ^ 2) ((a₁ : ℝ) / q) T
          (((1 : ℕ) : ℝ) * ((n : ℝ) + 1)) :=
        Summable.tsum_le_tsum hterm
          ((summable_nat_add_iff (f := fun m : ℕ =>
            ‖vterm F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m m‖) 1).mpr hsd) hs
    _ ≤ 2 * (Cw * K * Real.log T ^ 2) * (1 + Real.sqrt (T / ((a₁ : ℝ) / q))) := hle
    _ = 2 * Cw * K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁)) := by
        rw [div_div_eq_mul_div]
        ring

theorem tsum_split_dvd {f : ℕ → ℂ} (hf : Summable f) (q : ℕ) :
    ∑' m : ℕ, f m = (∑' m : ℕ, if q ∣ m then (0 : ℂ) else f m)
      + ∑' m : ℕ, if q ∣ m then f m else 0 := by
  have h1 : Summable (fun m : ℕ => if q ∣ m then (0 : ℂ) else f m) := by
    refine Summable.of_norm_bounded (hf.norm) fun m => ?_
    by_cases h : q ∣ m <;> simp [h]
  have h2 : Summable (fun m : ℕ => if q ∣ m then f m else 0) := by
    refine Summable.of_norm_bounded (hf.norm) fun m => ?_
    by_cases h : q ∣ m <;> simp [h]
  rw [← h1.tsum_add h2]
  refine tsum_congr fun m => ?_
  by_cases h : q ∣ m <;> simp [h]

theorem Vp_sub_I_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q →
      ‖Vp F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))
          - ((I1 F a₁ q (Real.log ((a₁ : ℝ) / q)) + I2 F a₁ q (Real.log ((a₁ : ℝ) / q)) : ℝ) : ℂ)‖
        ≤ C * K * Real.log T ^ 3 * (q + Real.sqrt (T * q / a₁)) := by
  obtain ⟨C₁, T₁, h₁⟩ := rows_nonprincipal_le
  obtain ⟨C₂, T₂, h₂⟩ := cols_nonprincipal_le
  obtain ⟨C₃, T₃, h₃⟩ := rows_principal_le
  obtain ⟨C₄, T₄, h₄⟩ := cols_principal_le
  obtain ⟨C₅, T₅, h₅⟩ := diagS_le
  refine ⟨|C₁| + |C₂| + |C₃| + |C₄| + |C₅|, max (max (max T₁ T₂) (max T₃ T₄)) (max T₅ 3),
    fun T hT K F hF a₁ q hp => ?_⟩
  have hTa : max (max T₁ T₂) (max T₃ T₄) ≤ T := le_trans (le_max_left _ _) hT
  have hTb : max T₅ 3 ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTa
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTa
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTa
  have hT4 : T₄ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTa
  have hT5 : T₅ ≤ T := le_trans (le_max_left _ _) hTb
  have hT6 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hTb
  have hT0 : 0 < T := by linarith
  have hK : 0 ≤ K := hF.K_nonneg
  have hL : 1 ≤ Real.log T := one_le_log hT6
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one hL
  have hβ := hp.beta_pos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hp.hq
  have hS : 0 ≤ Real.sqrt (T * q / a₁) := Real.sqrt_nonneg _
  have r1 := tsum_split_dvd (summable_rowS hF hT0 hβ (Real.log ((a₁ : ℝ) / q))) q
  have r2 := tsum_split_dvd (summable_colS hF hT0 hβ (Real.log ((a₁ : ℝ) / q))) q
  have a1 := h₁ T hT1 K F hF a₁ q hp
  have a2 := h₂ T hT2 K F hF a₁ q hp
  have a3 := h₃ T hT3 K F hF a₁ q hp
  have a4 := h₄ T hT4 K F hF a₁ q hp
  have a5 := h₅ T hT5 K F hF a₁ q hp
  rw [Vp_split hF hT0 hβ, r1, r2]
  have e : (∑' m : ℕ, if q ∣ m then (0 : ℂ)
          else rowS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m)
        + (∑' m : ℕ, if q ∣ m then rowS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m else 0)
        + ((∑' j : ℕ, if q ∣ j then (0 : ℂ)
            else colS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) j)
          + ∑' j : ℕ, if q ∣ j then colS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) j else 0)
        + diagS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))
        - ((I1 F a₁ q (Real.log ((a₁ : ℝ) / q)) + I2 F a₁ q (Real.log ((a₁ : ℝ) / q)) : ℝ) : ℂ)
      = (∑' m : ℕ, if q ∣ m then (0 : ℂ)
          else rowS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m)
        + (∑' j : ℕ, if q ∣ j then (0 : ℂ)
            else colS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) j)
        + ((∑' m : ℕ, if q ∣ m then rowS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m else 0)
          - (I1 F a₁ q (Real.log ((a₁ : ℝ) / q)) : ℂ))
        + ((∑' j : ℕ, if q ∣ j then colS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) j else 0)
          - (I2 F a₁ q (Real.log ((a₁ : ℝ) / q)) : ℂ))
        + diagS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) := by
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
  have hM : 0 ≤ K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)) := by positivity
  have hsmall : K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁))
      ≤ K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)) := by
    have h23 : Real.log T ^ 2 ≤ Real.log T ^ 3 := pow_le_pow_right₀ hL (by norm_num)
    have hA : K * Real.log T ^ 2 ≤ K * Real.log T ^ 3 := mul_le_mul_of_nonneg_left h23 hK
    have hB : 1 + Real.sqrt (T * q / a₁) ≤ (q : ℝ) + Real.sqrt (T * q / a₁) := by linarith
    exact mul_le_mul hA hB (by positivity) (by positivity)
  have big : ∀ (C x : ℝ), x ≤ C * K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)) →
      x ≤ |C| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁))) := by
    intro C x hx
    refine hx.trans ?_
    calc C * K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁))
        = C * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁))) := by ring
      _ ≤ |C| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁))) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hM
  have small : ∀ (C x : ℝ), x ≤ C * K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁)) →
      x ≤ |C| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁))) := by
    intro C x hx
    refine hx.trans ?_
    calc C * K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁))
        = C * (K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁))) := by ring
      _ ≤ |C| * (K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁))) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁))) :=
          mul_le_mul_of_nonneg_left hsmall (abs_nonneg _)
  calc _ ≤ |C₁| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)))
          + |C₂| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)))
          + |C₃| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)))
          + |C₄| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)))
          + |C₅| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁))) :=
        add_le_add (add_le_add (add_le_add (add_le_add (big _ _ a1) (big _ _ a2))
          (small _ _ a3)) (small _ _ a4)) (small _ _ a5)
    _ = (|C₁| + |C₂| + |C₃| + |C₄| + |C₅|) * K * Real.log T ^ 3
          * ((q : ℝ) + Real.sqrt (T * q / a₁)) := by ring

end BHB.M2

end
end Src_BHB_MainT2_HypRows

section Src_BHB_MainT2_Stieltjes

open MeasureTheory Filter Topology
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

def flog (i : ℕ) (t : ℝ) : ℝ := Real.log t ^ i / t

def dflog (i : ℕ) (t : ℝ) : ℝ := ((i : ℝ) * Real.log t ^ (i - 1) - Real.log t ^ i) / t ^ 2

theorem hasDerivAt_flog (i : ℕ) {t : ℝ} (ht : 0 < t) : HasDerivAt (flog i) (dflog i t) t := by
  have h := ((Real.hasDerivAt_log ht.ne').fun_pow i).fun_div (hasDerivAt_id t) ht.ne'
  have he : dflog i t
      = ((i : ℝ) * Real.log t ^ (i - 1) * t⁻¹ * id t - Real.log t ^ i * 1) / id t ^ 2 := by
    unfold dflog
    simp only [id]
    field_simp
  rw [he]
  exact h

theorem abs_dflog_le {i : ℕ} (hi : i ≤ 2) {t : ℝ} (ht : 1 ≤ t) :
    |dflog i t| ≤ (1 + Real.log t) ^ i / t ^ 2 := by
  have hl : 0 ≤ Real.log t := Real.log_nonneg ht
  have ht2 : (0 : ℝ) < t ^ 2 := by positivity
  unfold dflog
  rw [abs_div, abs_of_pos ht2]
  refine div_le_div_of_nonneg_right ?_ ht2.le
  interval_cases i
  · simp
  · simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, pow_one]
    rw [abs_le]
    constructor <;> linarith
  · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (Real.log t)]

namespace ST

def Gad (c0 c1 c2 t : ℝ) : ℝ := -(c0 + c1 * Real.log t + c2 * Real.log t ^ 2) / t

theorem hasDerivAt_Gad (c0 c1 c2 : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Gad c0 c1 c2)
      (((c0 - c1) + (c1 - 2 * c2) * Real.log t + c2 * Real.log t ^ 2) / t ^ 2) t := by
  have hl := Real.hasDerivAt_log ht.ne'
  have h := ((((hasDerivAt_const t c0).fun_add (hl.const_mul c1)).fun_add
    ((hl.fun_pow 2).const_mul c2)).fun_neg).fun_div (hasDerivAt_id t) ht.ne'
  have he : ((c0 - c1) + (c1 - 2 * c2) * Real.log t + c2 * Real.log t ^ 2) / t ^ 2
      = (-(0 + c1 * t⁻¹ + c2 * (((2 : ℕ) : ℝ) * Real.log t ^ (2 - 1) * t⁻¹)) * id t
          - -(c0 + c1 * Real.log t + c2 * Real.log t ^ 2) * 1) / id t ^ 2 := by
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  rw [he]
  exact h

theorem tendsto_Gad (c0 c1 c2 : ℝ) : Tendsto (Gad c0 c1 c2) atTop (𝓝 0) := by
  have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h := (((h0.const_mul c0).add (h1.const_mul c1)).add (h2.const_mul c2)).neg
  simp only [mul_zero, add_zero, neg_zero, one_mul, pow_zero, pow_one] at h
  refine h.congr (fun t => ?_)
  unfold Gad
  ring

theorem integral_Gad {c0 c1 c2 a : ℝ} (ha : 0 < a)
    (hnn : ∀ t ∈ Set.Ioi a,
      0 ≤ ((c0 - c1) + (c1 - 2 * c2) * Real.log t + c2 * Real.log t ^ 2) / t ^ 2) :
    IntegrableOn
      (fun t : ℝ => ((c0 - c1) + (c1 - 2 * c2) * Real.log t + c2 * Real.log t ^ 2) / t ^ 2)
      (Set.Ioi a) ∧
    ∫ t in Set.Ioi a, ((c0 - c1) + (c1 - 2 * c2) * Real.log t + c2 * Real.log t ^ 2) / t ^ 2
      = (c0 + c1 * Real.log a + c2 * Real.log a ^ 2) / a := by
  have hderiv : ∀ t ∈ Set.Ici a, HasDerivAt (Gad c0 c1 c2)
      (((c0 - c1) + (c1 - 2 * c2) * Real.log t + c2 * Real.log t ^ 2) / t ^ 2) t :=
    fun t ht => hasDerivAt_Gad c0 c1 c2 (lt_of_lt_of_le ha ht)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn (tendsto_Gad c0 c1 c2), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn (tendsto_Gad c0 c1 c2)]
  unfold Gad
  ring

end ST

theorem integral_one_add_log_pow_le {i : ℕ} (hi : i ≤ 2) {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun t : ℝ => (1 + Real.log t) ^ i / t ^ 2) (Set.Ioi a) ∧
    ∫ t in Set.Ioi a, (1 + Real.log t) ^ i / t ^ 2 ≤ 5 * (1 + Real.log a) ^ i / a := by
  have ha0 : 0 < a := by linarith
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha

  obtain ⟨c0, c1, c2, hfun, hval⟩ : ∃ c0 c1 c2 : ℝ,
      (∀ t : ℝ, (1 + Real.log t) ^ i / t ^ 2
        = ((c0 - c1) + (c1 - 2 * c2) * Real.log t + c2 * Real.log t ^ 2) / t ^ 2) ∧
      c0 + c1 * Real.log a + c2 * Real.log a ^ 2 ≤ 5 * (1 + Real.log a) ^ i := by
    interval_cases i
    · exact ⟨1, 0, 0, fun t => by ring, by norm_num⟩
    · exact ⟨2, 1, 0, fun t => by ring, by linarith⟩
    · exact ⟨5, 4, 1, fun t => by ring, by nlinarith [sq_nonneg (Real.log a)]⟩
  have hnn : ∀ t ∈ Set.Ioi a,
      0 ≤ ((c0 - c1) + (c1 - 2 * c2) * Real.log t + c2 * Real.log t ^ 2) / t ^ 2 := by
    intro t ht
    rw [← hfun t]
    have hlt : 0 ≤ Real.log t := Real.log_nonneg (le_trans ha (le_of_lt ht))
    positivity
  obtain ⟨hint, heq⟩ := ST.integral_Gad ha0 hnn
  have hfun' : (fun t : ℝ => (1 + Real.log t) ^ i / t ^ 2)
      = fun t : ℝ => ((c0 - c1) + (c1 - 2 * c2) * Real.log t + c2 * Real.log t ^ 2) / t ^ 2 :=
    funext hfun
  rw [hfun']
  refine ⟨hint, ?_⟩
  rw [heq, div_le_div_iff_of_pos_right ha0]
  exact hval

namespace ST

theorem integral_flog_gen (i : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, flog i t = (Real.log b ^ (i + 1) - Real.log a ^ (i + 1)) / ((i : ℝ) + 1) := by
  have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t => Real.log t ^ (i + 1) / ((i : ℝ) + 1)) (flog i t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have h := ((Real.hasDerivAt_log ht0.ne').fun_pow (i + 1)).div_const ((i : ℝ) + 1)
    have he : flog i t = ((i + 1 : ℕ) : ℝ) * Real.log t ^ (i + 1 - 1) * t⁻¹ / ((i : ℝ) + 1) := by
      unfold flog
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp
    rw [he]
    exact h
  have hint : IntervalIntegrable (flog i) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact (hasDerivAt_flog i (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

theorem continuousOn_dflog (i : ℕ) : ContinuousOn (fun t => dflog i t) (Set.Ioi (0 : ℝ)) := by
  unfold dflog
  have hl : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
    Real.continuousOn_log.mono (fun t ht => ne_of_gt ht)
  exact ((continuousOn_const.mul (hl.pow _)).sub (hl.pow _)).div (continuousOn_id.pow 2)
    (fun t ht => pow_ne_zero 2 (ne_of_gt ht))

theorem continuousOn_gmaj (i : ℕ) :
    ContinuousOn (fun t : ℝ => (1 + Real.log t) ^ i / t ^ 2) (Set.Ioi (0 : ℝ)) := by
  have hl : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
    Real.continuousOn_log.mono (fun t ht => ne_of_gt ht)
  exact ((continuousOn_const.add hl).pow _).div (continuousOn_id.pow 2)
    (fun t ht => pow_ne_zero 2 (ne_of_gt ht))

theorem abs_sub_integral_le {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) (hcont : ContinuousOn f' (Set.Icc a b)) :
    |f b * (b - a) - ∫ t in a..b, f t| ≤ (b - a) * ∫ t in a..b, |f' t| := by
  have hfc : ContinuousOn f (Set.Icc a b) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hfi : IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have habs : IntervalIntegrable (fun t => |f' t|) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hcont.abs
  have h1 : f b * (b - a) - ∫ t in a..b, f t = ∫ t in a..b, (f b - f t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hfi,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h1]
  have h2 : ∀ t ∈ Set.uIoc a b, ‖f b - f t‖ ≤ ∫ s in a..b, |f' s| := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have h3 : ∫ s in t..b, f' s = f b - f t := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro s hs
        rw [Set.uIcc_of_le ht.2] at hs
        exact hderiv s ⟨le_trans ht.1.le hs.1, hs.2⟩
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le ht.2]
        exact hcont.mono (Set.Icc_subset_Icc ht.1.le le_rfl)
    rw [← h3, Real.norm_eq_abs]
    calc |∫ s in t..b, f' s| ≤ ∫ s in t..b, |f' s| :=
          intervalIntegral.abs_integral_le_integral_abs ht.2
      _ ≤ ∫ s in a..b, |f' s| :=
          intervalIntegral.integral_mono_interval ht.1.le ht.2 le_rfl
            (Eventually.of_forall (fun s => abs_nonneg (f' s))) habs
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const h2
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h4
  linarith

def aseq (i : ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, Real.log n ^ i / n - Real.log N ^ (i + 1) / ((i : ℝ) + 1)

theorem aseq_succ_sub (i : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    aseq i (N + 1) - aseq i N
      = flog i ((N : ℝ) + 1) * (((N : ℝ) + 1) - N) - ∫ t in (N : ℝ)..((N : ℝ) + 1), flog i t := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [integral_flog_gen i hN0 (by linarith)]
  unfold aseq flog
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast
  ring

theorem abs_aseq_succ_sub_le {i : ℕ} (hi : i ≤ 2) {N : ℕ} (hN : 1 ≤ N) :
    |aseq i (N + 1) - aseq i N|
      ≤ ∫ t in (N : ℝ)..((N : ℝ) + 1), (1 + Real.log t) ^ i / t ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hle : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
  have hsub : Set.Icc (N : ℝ) ((N : ℝ) + 1) ⊆ Set.Ioi (0 : ℝ) :=
    fun t ht => lt_of_lt_of_le (by linarith) ht.1
  rw [aseq_succ_sub i hN]
  have h := abs_sub_integral_le (f := flog i) (f' := fun t => dflog i t) hle
    (fun t ht => hasDerivAt_flog i (hsub ht)) ((continuousOn_dflog i).mono hsub)
  refine le_trans h ?_
  rw [show ((N : ℝ) + 1 - N) = 1 by ring, one_mul]
  apply intervalIntegral.integral_mono_on hle
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    exact ((continuousOn_dflog i).mono hsub).abs
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    exact (continuousOn_gmaj i).mono hsub
  · intro t ht
    exact abs_dflog_le hi (le_trans hN1 ht.1)

theorem abs_aseq_sub_le_integral {i : ℕ} (hi : i ≤ 2) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    |aseq i M - aseq i N| ≤ ∫ t in (N : ℝ)..(M : ℝ), (1 + Real.log t) ^ i / t ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
    have hii : ∀ a b : ℝ, 0 < a → a ≤ b →
        IntervalIntegrable (fun t : ℝ => (1 + Real.log t) ^ i / t ^ 2) volume a b := by
      intro a b ha hab
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hab]
      exact (continuousOn_gmaj i).mono (fun t ht => lt_of_lt_of_le ha ht.1)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hii N M hN0 hNM') (hii M ((M : ℝ) + 1) (by linarith) (by linarith))
    have hstep := abs_aseq_succ_sub_le hi (le_trans hN hNM)
    have htri : |aseq i (M + 1) - aseq i N|
        ≤ |aseq i (M + 1) - aseq i M| + |aseq i M - aseq i N| := by
      have := abs_add_le (aseq i (M + 1) - aseq i M) (aseq i M - aseq i N)
      rwa [sub_add_sub_cancel] at this
    push_cast
    rw [← hadd]
    linarith

theorem abs_aseq_sub_le {i : ℕ} (hi : i ≤ 2) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    |aseq i M - aseq i N| ≤ 5 * (1 + Real.log N) ^ i / N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  obtain ⟨hint, hval⟩ := integral_one_add_log_pow_le hi hN1
  refine le_trans (abs_aseq_sub_le_integral hi hN hNM) (le_trans ?_ hval)
  rw [intervalIntegral.integral_of_le hNM']
  refine setIntegral_mono_set hint ?_ (Set.Ioc_subset_Ioi_self).eventuallyLE
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall (fun t ht => ?_)
  have hlt : 0 ≤ Real.log t := Real.log_nonneg (le_trans hN1 (le_of_lt ht))
  simp only [Pi.zero_apply]
  positivity

theorem tendsto_majorant (i : ℕ) :
    Tendsto (fun N : ℕ => 5 * (1 + Real.log N) ^ i / (N : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 5 * (1 + Real.log x) ^ i / x) atTop (𝓝 0) := by
    have hsum : ∀ x : ℝ, 5 * (1 + Real.log x) ^ i / x
        = ∑ m ∈ Finset.range (i + 1), 5 * ((i.choose m : ℝ) * (Real.log x ^ m / (1 * x + 0))) := by
      intro x
      rw [add_comm 1 (Real.log x), add_pow, mul_div_assoc, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp only [one_pow, mul_one, one_mul, add_zero]
      ring
    have hlim : Tendsto (fun x : ℝ =>
        ∑ m ∈ Finset.range (i + 1), 5 * ((i.choose m : ℝ) * (Real.log x ^ m / (1 * x + 0))))
        atTop (𝓝 (∑ m ∈ Finset.range (i + 1), 5 * ((i.choose m : ℝ) * 0))) := by
      refine tendsto_finsetSum _ (fun m _ => ?_)
      exact ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero).const_mul _).const_mul _
    simp only [mul_zero, Finset.sum_const_zero] at hlim
    exact hlim.congr (fun x => (hsum x).symm)
  exact h.comp tendsto_natCast_atTop_atTop

theorem cauchySeq_aseq {i : ℕ} (hi : i ≤ 2) : CauchySeq (aseq i) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hev := (tendsto_majorant i).eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := (hev.and (eventually_ge_atTop 1)).exists
  refine ⟨N, fun M hM => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_aseq_sub_le hi hN.2 hM) hN.1

end ST

theorem tendsto_stj {i : ℕ} (hi : i ≤ 2) :
    Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.Icc 1 N, Real.log n ^ i / n - Real.log N ^ (i + 1) / ((i : ℝ) + 1))
      atTop (𝓝 (stj i)) := by
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (ST.cauchySeq_aseq hi)
  have hl' : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.Icc 1 N, Real.log n ^ i / n - Real.log N ^ (i + 1) / ((i : ℝ) + 1))
      atTop (𝓝 l) := hl
  have hst : stj i = l := hl'.limUnder_eq
  rw [hst]
  exact hl'

theorem sum_log_pow_div_nat {i : ℕ} (hi : i ≤ 2) {N : ℕ} (hN : 1 ≤ N) :
    |∑ n ∈ Finset.Icc 1 N, Real.log n ^ i / n
        - (Real.log N ^ (i + 1) / ((i : ℝ) + 1) + stj i)|
      ≤ 5 * (1 + Real.log N) ^ i / N := by
  have hlim : Tendsto (fun M : ℕ => |ST.aseq i M - ST.aseq i N|) atTop
      (𝓝 |stj i - ST.aseq i N|) :=
    (((tendsto_stj hi).sub_const (ST.aseq i N)).abs : _)
  have hle : |stj i - ST.aseq i N| ≤ 5 * (1 + Real.log N) ^ i / N :=
    le_of_tendsto hlim ((eventually_ge_atTop N).mono (fun M hM => ST.abs_aseq_sub_le hi hN hM))
  have he : ∑ n ∈ Finset.Icc 1 N, Real.log n ^ i / n
      - (Real.log N ^ (i + 1) / ((i : ℝ) + 1) + stj i) = -(stj i - ST.aseq i N) := by
    unfold ST.aseq
    ring
  rw [he, abs_neg]
  exact hle

theorem sum_log_pow_div {i : ℕ} (hi : i ≤ 2) {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log n ^ i / n
        - (Real.log x ^ (i + 1) / ((i : ℝ) + 1) + stj i)|
      ≤ 12 * (1 + Real.log x) ^ i / x := by
  have hx0 : 0 < x := by linarith
  set N : ℕ := ⌊x⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.floor_pos.mpr hx
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hNhalf : x ≤ 2 * (N : ℝ) := by linarith
  have hv : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hvu : Real.log N ≤ Real.log x := Real.log_le_log hN0 hNx
  have hu : 0 ≤ Real.log x := le_trans hv hvu
  have hnat := sum_log_pow_div_nat hi hN

  have hdiff : Real.log x - Real.log N ≤ 2 / x := by
    have h1 : Real.log x - Real.log N = Real.log (x / N) := (Real.log_div hx0.ne' hN0.ne').symm
    have h2 : Real.log (x / N) ≤ x / N - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 hN0)
    have h3 : x / N - 1 ≤ 1 / N := by
      rw [div_sub_one hN0.ne', div_le_div_iff_of_pos_right hN0]
      linarith
    have h4 : 1 / (N : ℝ) ≤ 2 / x := by
      rw [div_le_div_iff₀ hN0 hx0]
      linarith
    linarith
  have hdiff0 : 0 ≤ Real.log x - Real.log N := by linarith

  have hmain : |Real.log x ^ (i + 1) / ((i : ℝ) + 1) - Real.log N ^ (i + 1) / ((i : ℝ) + 1)|
      ≤ Real.log x ^ i * (Real.log x - Real.log N) := by
    have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have hge : 0 ≤ Real.log x ^ (i + 1) - Real.log N ^ (i + 1) :=
      sub_nonneg.mpr (pow_le_pow_left₀ hv hvu _)
    rw [abs_of_nonneg hge]
    interval_cases i
    · simp
    · norm_num
      nlinarith [mul_nonneg hdiff0 hv]
    · norm_num
      nlinarith [mul_nonneg hdiff0 hv, mul_nonneg hdiff0 (mul_nonneg hv hv),
        mul_nonneg hdiff0 (mul_nonneg hu hv), mul_nonneg hdiff0 (mul_nonneg hu hu),
        mul_nonneg (mul_nonneg hdiff0 hdiff0) hu, mul_nonneg (mul_nonneg hdiff0 hdiff0) hv]

  have hpow : (1 + Real.log N) ^ i ≤ (1 + Real.log x) ^ i :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hpow' : Real.log x ^ i ≤ (1 + Real.log x) ^ i := pow_le_pow_left₀ hu (by linarith) _
  have hP : 0 ≤ (1 + Real.log x) ^ i := by positivity
  have hA : 5 * (1 + Real.log N) ^ i / N ≤ 10 * (1 + Real.log x) ^ i / x := by
    rw [div_le_div_iff₀ hN0 hx0]
    nlinarith [mul_nonneg hP (sub_nonneg.mpr hNhalf), mul_le_mul_of_nonneg_right hpow hx0.le]
  have hB : Real.log x ^ i * (Real.log x - Real.log N) ≤ 2 * (1 + Real.log x) ^ i / x := by
    calc Real.log x ^ i * (Real.log x - Real.log N)
        ≤ (1 + Real.log x) ^ i * (2 / x) := mul_le_mul hpow' hdiff hdiff0 hP
      _ = 2 * (1 + Real.log x) ^ i / x := by ring
  have hsplit : ∑ n ∈ Finset.Icc 1 N, Real.log n ^ i / n
        - (Real.log x ^ (i + 1) / ((i : ℝ) + 1) + stj i)
      = (∑ n ∈ Finset.Icc 1 N, Real.log n ^ i / n
          - (Real.log N ^ (i + 1) / ((i : ℝ) + 1) + stj i))
        - (Real.log x ^ (i + 1) / ((i : ℝ) + 1) - Real.log N ^ (i + 1) / ((i : ℝ) + 1)) := by
    ring
  rw [hsplit]
  refine le_trans (abs_sub _ _) ?_
  have hfin : 10 * (1 + Real.log x) ^ i / x + 2 * (1 + Real.log x) ^ i / x
      = 12 * (1 + Real.log x) ^ i / x := by ring
  linarith

end BHB.M2
end
end Src_BHB_MainT2_Stieltjes

section Src_BHB_MainT2_HypMainAux

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2.HM

theorem two_add_abs_log_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    2 + |Real.log s| ≤ 2 / Real.sqrt s := by
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have h1 : Real.log (Real.sqrt s) = Real.log s / 2 := Real.log_sqrt hs.le
  have h2 : Real.log ((Real.sqrt s)⁻¹) ≤ (Real.sqrt s)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv, h1] at h2
  have h3 : Real.log s ≤ 0 := Real.log_nonpos hs.le hs1
  rw [abs_of_nonpos h3, div_eq_mul_inv]
  linarith

theorem two_add_abs_log_le' {s : ℝ} (hs : 1 ≤ s) : 2 + |Real.log s| ≤ 1 + s := by
  have h0 : 0 ≤ Real.log s := Real.log_nonneg hs
  have h1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hs)
  rw [abs_of_nonneg h0]
  linarith

theorem log_two_pi_nonneg : 0 ≤ Real.log (2 * π) :=
  Real.log_nonneg (by linarith [Real.pi_gt_three])

theorem log_two_pi_le : Real.log (2 * π) ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h3 := Real.pi_lt_d2
  rw [h2]
  nlinarith

theorem abs_log_div_two_pi_le {t : ℝ} (ht : 0 < t) :
    |Real.log (t / (2 * π))| ≤ |Real.log t| + 2 := by
  rw [Real.log_div ht.ne' (by positivity)]
  calc |Real.log t - Real.log (2 * π)| ≤ |Real.log t| + |Real.log (2 * π)| := abs_sub _ _
    _ ≤ |Real.log t| + 2 := by
        rw [abs_of_nonneg log_two_pi_nonneg]
        linarith [log_two_pi_le]

theorem abs_al_le_real (c : ℝ) {x : ℝ} (hx : 1 ≤ x) : |al c x| ≤ (1 + |c|) * x ^ 2 := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x := by
    linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hx)]
  unfold al
  rw [abs_mul, abs_of_nonneg h0]
  have h2 : |Real.log x + c| ≤ x + |c| := by
    calc |Real.log x + c| ≤ |Real.log x| + |c| := abs_add_le _ _
      _ ≤ x + |c| := by rw [abs_of_nonneg h0]; linarith
  have h3 : x + |c| ≤ (1 + |c|) * x := by nlinarith [abs_nonneg c]
  calc Real.log x * |Real.log x + c| ≤ x * ((1 + |c|) * x) :=
        mul_le_mul h1 (h2.trans h3) (abs_nonneg _) (by linarith)
    _ = (1 + |c|) * x ^ 2 := by ring

theorem sq_mul_log_cube_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    s ^ 2 * (2 + |Real.log s|) ^ 3 ≤ 8 := by
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hr1 : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1
  have hsr : s = Real.sqrt s ^ 2 := (Real.sq_sqrt hs.le).symm
  have h := two_add_abs_log_le hs hs1
  have h0 : 0 ≤ 2 + |Real.log s| := by positivity
  calc s ^ 2 * (2 + |Real.log s|) ^ 3 ≤ s ^ 2 * (2 / Real.sqrt s) ^ 3 := by gcongr
    _ = (Real.sqrt s ^ 2) ^ 2 * (2 / Real.sqrt s) ^ 3 := by rw [← hsr]
    _ = 8 * Real.sqrt s := by field_simp; ring
    _ ≤ 8 := by linarith

theorem sq_mul_log_sq_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    s ^ 2 * (2 + |Real.log s|) ^ 2 / Real.sqrt s ≤ 4 := by
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hr1 : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1
  have hsr : s = Real.sqrt s ^ 2 := (Real.sq_sqrt hs.le).symm
  have h := two_add_abs_log_le hs hs1
  have h0 : 0 ≤ 2 + |Real.log s| := by positivity
  calc s ^ 2 * (2 + |Real.log s|) ^ 2 / Real.sqrt s
      ≤ s ^ 2 * (2 / Real.sqrt s) ^ 2 / Real.sqrt s := by gcongr
    _ = (Real.sqrt s ^ 2) ^ 2 * (2 / Real.sqrt s) ^ 2 / Real.sqrt s := by rw [← hsr]
    _ = 4 * Real.sqrt s := by field_simp; ring
    _ ≤ 4 := by linarith

theorem log_sq_div_le {s : ℝ} (hs : 1 ≤ s) :
    (2 + |Real.log s|) ^ 2 / (1 + s) ^ 5 / Real.sqrt s ≤ (1 + s ^ 2)⁻¹ := by
  have hs0 : 0 < s := by linarith
  have hr1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr hs
  have h := two_add_abs_log_le' hs
  have h0 : 0 ≤ 2 + |Real.log s| := by positivity
  calc (2 + |Real.log s|) ^ 2 / (1 + s) ^ 5 / Real.sqrt s
      ≤ (1 + s) ^ 2 / (1 + s) ^ 5 / 1 := by gcongr
    _ = ((1 + s) ^ 3)⁻¹ := by field_simp
    _ ≤ (1 + s ^ 2)⁻¹ := by
        apply inv_anti₀ (by positivity)
        nlinarith [pow_pos hs0 3]

theorem integrableOn_of_le_inv {g : ℝ → ℝ} {T M : ℝ} (hT : 0 < T)
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hb : ∀ t : ℝ, 0 < t → |g t| ≤ M * (1 + (t / T) ^ 2)⁻¹) :
    IntegrableOn g (Set.Ioi 0) ∧ ∫ t in Set.Ioi (0 : ℝ), |g t| ≤ M * T * (π / 2) := by
  have hmaj : Integrable (fun t : ℝ => M * (1 + (t / T) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_div hT.ne').const_mul M
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖g t‖ ≤ M * (1 + (t / T) ^ 2)⁻¹ :=
    ae_restrict_of_forall_mem measurableSet_Ioi
      (fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht)
  have hint : IntegrableOn g (Set.Ioi 0) := Integrable.mono' hmaj.integrableOn hg hae
  refine ⟨hint, ?_⟩
  have h1 : ∫ t in Set.Ioi (0 : ℝ), |g t| ≤ ∫ t in Set.Ioi (0 : ℝ), M * (1 + (t / T) ^ 2)⁻¹ :=
    setIntegral_mono_on hint.abs hmaj.integrableOn measurableSet_Ioi (fun t ht => hb t ht)
  have h2 : ∫ t in Set.Ioi (0 : ℝ), M * (1 + (t / T) ^ 2)⁻¹ = M * T * (π / 2) := by
    rw [integral_const_mul]
    have h3 := MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ => (1 + x ^ 2)⁻¹) 0
      (inv_pos.mpr hT)
    simp only [mul_zero, inv_inv, smul_eq_mul] at h3
    rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero] at h3
    have h4 : (fun t : ℝ => (1 + (t / T) ^ 2)⁻¹) = fun t : ℝ => (1 + (T⁻¹ * t) ^ 2)⁻¹ := by
      funext t
      rw [div_eq_inv_mul]
    rw [h4, h3]
    ring
  linarith

theorem cube_mul_le {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {t : ℝ} (ht : 0 < t) :
    t ^ 3 * |F t| ≤ K * T ^ 3 * (1 + (t / T) ^ 2)⁻¹ := by
  have hK := h.K_nonneg
  have hb := h.bound t ht.le
  have hs0 : 0 < t / T := div_pos ht hT
  have hts : t = T * (t / T) := by field_simp
  set s := t / T with hs
  have h5 : s ^ 3 / (1 + s) ^ 5 ≤ (1 + s ^ 2)⁻¹ := by
    rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have : (1 + s) ^ 5 = s ^ 3 * (1 + s ^ 2) + (1 + 5 * s + 10 * s ^ 2 + 9 * s ^ 3 + 5 * s ^ 4) := by
      ring
    rw [this]
    have : 0 ≤ 1 + 5 * s + 10 * s ^ 2 + 9 * s ^ 3 + 5 * s ^ 4 := by positivity
    linarith
  calc t ^ 3 * |F t| ≤ t ^ 3 * (K / (1 + s) ^ 5) := by gcongr
    _ = K * T ^ 3 * (s ^ 3 / (1 + s) ^ 5) := by rw [hts]; ring
    _ ≤ K * T ^ 3 * (1 + s ^ 2)⁻¹ := by gcongr

theorem integrableOn_cube_mul {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => t ^ 3 * |F t|) (Set.Ioi 0) := by
  refine (integrableOn_of_le_inv hT (M := K * T ^ 3) ?_ ?_).1
  · exact ((continuous_id.pow 3).mul h.contDiff.continuous.abs).aestronglyMeasurable
  · intro t ht
    rw [abs_mul, abs_abs, abs_of_pos (by positivity : (0 : ℝ) < t ^ 3)]
    exact cube_mul_le h hT ht

theorem sqrt_pointwise {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 3 ≤ T) {t : ℝ} (ht : 0 < t) :
    |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t
      ≤ 8 * K * Real.log T ^ 2 / Real.sqrt T * (1 + (t / T) ^ 2)⁻¹ := by
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT
  have hK := h.K_nonneg
  have hs0 : 0 < t / T := div_pos ht hT0
  have hts : t = T * (t / T) := by field_simp
  have hF1 := h.bound_sq t ht.le
  have hF2 := h.bound t ht.le
  set s := t / T with hs
  have hlog : Real.log t = Real.log T + Real.log s := by
    rw [hts, Real.log_mul hT0.ne' hs0.ne']
  have hsqrt : Real.sqrt t = Real.sqrt T * Real.sqrt s := by
    rw [hts, Real.sqrt_mul hT0.le]
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  have h1 : Real.log T + |Real.log t| ≤ Real.log T * (2 + |Real.log s|) := by
    have : |Real.log t| ≤ Real.log T + |Real.log s| := by
      rw [hlog]
      calc |Real.log T + Real.log s| ≤ |Real.log T| + |Real.log s| := abs_add_le _ _
        _ = Real.log T + |Real.log s| := by rw [abs_of_nonneg (by linarith)]
    nlinarith [abs_nonneg (Real.log s)]
  have h2 : (Real.log T + |Real.log t|) ^ 2 ≤ Real.log T ^ 2 * (2 + |Real.log s|) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hKL : 0 ≤ K * Real.log T ^ 2 / Real.sqrt T := by positivity
  rw [hsqrt]
  rcases le_total s 1 with hs1 | hs1
  · have hstar := sq_mul_log_sq_le hs0 hs1
    have hone : (1 : ℝ) ≤ 2 * (1 + s ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      nlinarith
    calc |F t| * (Real.log T + |Real.log t|) ^ 2 / (Real.sqrt T * Real.sqrt s)
        ≤ (K * s ^ 2) * (Real.log T ^ 2 * (2 + |Real.log s|) ^ 2)
            / (Real.sqrt T * Real.sqrt s) := by gcongr
      _ = K * Real.log T ^ 2 / Real.sqrt T * (s ^ 2 * (2 + |Real.log s|) ^ 2 / Real.sqrt s) := by
          field_simp
      _ ≤ K * Real.log T ^ 2 / Real.sqrt T * (4 * (2 * (1 + s ^ 2)⁻¹)) := by
          gcongr
          linarith
      _ = 8 * K * Real.log T ^ 2 / Real.sqrt T * (1 + s ^ 2)⁻¹ := by ring
  · have hstar := log_sq_div_le hs1
    have hinv : 0 ≤ (1 + s ^ 2)⁻¹ := by positivity
    calc |F t| * (Real.log T + |Real.log t|) ^ 2 / (Real.sqrt T * Real.sqrt s)
        ≤ (K / (1 + s) ^ 5) * (Real.log T ^ 2 * (2 + |Real.log s|) ^ 2)
            / (Real.sqrt T * Real.sqrt s) := by gcongr
      _ = K * Real.log T ^ 2 / Real.sqrt T
            * ((2 + |Real.log s|) ^ 2 / (1 + s) ^ 5 / Real.sqrt s) := by
          field_simp
      _ ≤ K * Real.log T ^ 2 / Real.sqrt T * (1 + s ^ 2)⁻¹ := by gcongr
      _ ≤ 8 * K * Real.log T ^ 2 / Real.sqrt T * (1 + s ^ 2)⁻¹ := by
          have : K * Real.log T ^ 2 / Real.sqrt T ≤ 8 * K * Real.log T ^ 2 / Real.sqrt T := by
            have e : 8 * K * Real.log T ^ 2 / Real.sqrt T
                = 8 * (K * Real.log T ^ 2 / Real.sqrt T) := by ring
            rw [e]
            linarith
          exact mul_le_mul_of_nonneg_right this hinv

theorem low_pointwise {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 7 ≤ T) {τ : ℝ} (hτ1 : 1 ≤ τ)
    (hτ2 : τ ≤ 7 * T ^ 2) {t : ℝ} (ht0 : 0 < t) (htτ : t ≤ τ) :
    |F t| * (Real.log T + |Real.log t|) ^ 3 ≤ 64 * K * Real.log T ^ 3 * τ ^ 2 / T ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hK := h.K_nonneg
  have hF : |F t| ≤ K * (t / T) ^ 2 := h.bound_sq t ht0.le
  rcases le_total t 1 with ht1 | ht1
  · have h1 : Real.log T + |Real.log t| ≤ Real.log T * (2 + |Real.log t|) := by
      nlinarith [abs_nonneg (Real.log t)]
    have hstar := sq_mul_log_cube_le ht0 ht1
    have hKL : 0 ≤ K * Real.log T ^ 3 / T ^ 2 := by positivity
    calc |F t| * (Real.log T + |Real.log t|) ^ 3
        ≤ (K * (t / T) ^ 2) * (Real.log T * (2 + |Real.log t|)) ^ 3 := by gcongr
      _ = K * Real.log T ^ 3 / T ^ 2 * (t ^ 2 * (2 + |Real.log t|) ^ 3) := by
          field_simp
      _ ≤ K * Real.log T ^ 3 / T ^ 2 * 8 := by gcongr
      _ ≤ K * Real.log T ^ 3 / T ^ 2 * (64 * τ ^ 2) := by
          gcongr
          nlinarith
      _ = 64 * K * Real.log T ^ 3 * τ ^ 2 / T ^ 2 := by ring
  · have hlt : |Real.log t| ≤ 3 * Real.log T := by
      rw [abs_of_nonneg (Real.log_nonneg ht1)]
      calc Real.log t ≤ Real.log (T ^ 3) := Real.log_le_log ht0 (by nlinarith)
        _ = 3 * Real.log T := by rw [Real.log_pow]; norm_num
    have h4 : Real.log T + |Real.log t| ≤ 4 * Real.log T := by linarith
    calc |F t| * (Real.log T + |Real.log t|) ^ 3
        ≤ (K * (t / T) ^ 2) * (4 * Real.log T) ^ 3 := by gcongr
      _ ≤ (K * (τ / T) ^ 2) * (4 * Real.log T) ^ 3 := by gcongr
      _ = 64 * K * Real.log T ^ 3 * τ ^ 2 / T ^ 2 := by ring

theorem log_cube_pointwise {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {t : ℝ}
    (ht : 0 < t) :
    |F t| * (1 + |Real.log t|) ^ 3
      ≤ K * (8 / T ^ 2 * (1 + 1 / T ^ 2) + T ^ 3) * (1 + (t / T) ^ 2)⁻¹ := by
  have hK := h.K_nonneg
  have hinv : 0 < (1 + (t / T) ^ 2)⁻¹ := by positivity
  rcases le_total t 1 with ht1 | ht1
  · have hF : |F t| ≤ K * (t / T) ^ 2 := h.bound_sq t ht.le
    have hstar := sq_mul_log_cube_le ht ht1
    have hle : 1 + |Real.log t| ≤ 2 + |Real.log t| := by linarith
    have hone : (1 : ℝ) ≤ (1 + 1 / T ^ 2) * (1 + (t / T) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), div_pow]
      have : t ^ 2 / T ^ 2 ≤ 1 / T ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith
      linarith
    have hKT : 0 ≤ K / T ^ 2 := by positivity
    calc |F t| * (1 + |Real.log t|) ^ 3
        ≤ (K * (t / T) ^ 2) * (2 + |Real.log t|) ^ 3 := by gcongr
      _ = K / T ^ 2 * (t ^ 2 * (2 + |Real.log t|) ^ 3) := by field_simp
      _ ≤ K / T ^ 2 * 8 := by gcongr
      _ ≤ K / T ^ 2 * (8 * ((1 + 1 / T ^ 2) * (1 + (t / T) ^ 2)⁻¹)) := by
          apply mul_le_mul_of_nonneg_left _ hKT
          linarith
      _ = K * (8 / T ^ 2 * (1 + 1 / T ^ 2)) * (1 + (t / T) ^ 2)⁻¹ := by ring
      _ ≤ K * (8 / T ^ 2 * (1 + 1 / T ^ 2) + T ^ 3) * (1 + (t / T) ^ 2)⁻¹ := by
          gcongr
          have : 0 ≤ T ^ 3 := by positivity
          linarith
  · have hF : |F t| ≤ K / (1 + t / T) ^ 5 := h.bound t ht.le
    have hs0 : 0 < t / T := div_pos ht hT
    have hts : t = T * (t / T) := by field_simp
    have hlog : 1 + |Real.log t| ≤ T * (1 + t / T) := by
      have := two_add_abs_log_le' ht1
      have e : T * (1 + t / T) = T + t := by field_simp
      rw [e]
      linarith
    set s := t / T with hs
    have h5 : (1 + s) ^ 3 / (1 + s) ^ 5 ≤ (1 + s ^ 2)⁻¹ := by
      have e : (1 + s) ^ 3 / (1 + s) ^ 5 = ((1 + s) ^ 2)⁻¹ := by field_simp
      rw [e]
      apply inv_anti₀ (by positivity)
      nlinarith
    calc |F t| * (1 + |Real.log t|) ^ 3
        ≤ (K / (1 + s) ^ 5) * (T * (1 + s)) ^ 3 := by gcongr
      _ = K * T ^ 3 * ((1 + s) ^ 3 / (1 + s) ^ 5) := by ring
      _ ≤ K * T ^ 3 * (1 + s ^ 2)⁻¹ := by gcongr
      _ ≤ K * (8 / T ^ 2 * (1 + 1 / T ^ 2) + T ^ 3) * (1 + s ^ 2)⁻¹ := by
          gcongr
          have : 0 ≤ 8 / T ^ 2 * (1 + 1 / T ^ 2) := by positivity
          nlinarith

theorem tonelli {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {a₁ q : ℕ}
    (ha : 1 ≤ a₁) (hq : 1 ≤ q) (φ : ℕ → ℝ → ℝ) (hφm : ∀ n, Measurable (φ n)) {A : ℝ} (hA : 0 ≤ A)
    (hφ : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 2 * π * a₁ * q * (n : ℝ) ^ 2 ≤ t → |φ n t| ≤ A * t ^ 2) :
    Summable (fun n : ℕ => (2 * π * a₁ * n)⁻¹
      * ∫ t in Set.Ioi (2 * π * a₁ * q * (n : ℝ) ^ 2), φ n t * F t) ∧
    ∑' n : ℕ, (2 * π * a₁ * n)⁻¹ * ∫ t in Set.Ioi (2 * π * a₁ * q * (n : ℝ) ^ 2), φ n t * F t
      = ∫ t in Set.Ioi (0 : ℝ), F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
          (2 * π * a₁ * n)⁻¹ * φ n t ∧
    IntegrableOn (fun t : ℝ => F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
      (2 * π * a₁ * n)⁻¹ * φ n t) (Set.Ioi 0) := by
  classical
  have h1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha
  have h2 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have h12 : (1 : ℝ) ≤ a₁ * q := one_le_mul_of_one_le_of_one_le h1 h2
  have hτ1 : 1 ≤ 2 * π * a₁ * q := by
    have e : 2 * π * a₁ * q = 2 * π * ((a₁ : ℝ) * q) := by ring
    rw [e]
    nlinarith
  let G : ℕ → ℝ → ℝ := fun n => Set.indicator (Set.Ici (2 * π * a₁ * q * (n : ℝ) ^ 2))
    (fun t => (2 * π * a₁ * n)⁻¹ * (φ n t * F t))
  have hG0 : ∀ t : ℝ, G 0 t = 0 := by
    intro t
    simp [G]
  have hGin : ∀ (n : ℕ) (t : ℝ), 2 * π * a₁ * q * (n : ℝ) ^ 2 ≤ t →
      G n t = (2 * π * a₁ * n)⁻¹ * (φ n t * F t) := fun n t ht =>
    Set.indicator_of_mem (Set.mem_Ici.mpr ht) _
  have hGout : ∀ (n : ℕ) (t : ℝ), t < 2 * π * a₁ * q * (n : ℝ) ^ 2 → G n t = 0 := fun n t ht =>
    Set.indicator_of_notMem (by simpa using ht) _
  have hHint := integrableOn_cube_mul h hT

  have hGb : ∀ n : ℕ, ∀ t : ℝ, 0 < t → |G n t| ≤ A / (n : ℝ) ^ 2 * (t ^ 3 * |F t|) := by
    intro n t ht
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hG0]
      simp
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rcases le_or_gt (2 * π * a₁ * q * (n : ℝ) ^ 2) t with hmem | hmem
    · rw [hGin n t hmem]
      have h1n : (1 : ℝ) ≤ a₁ * n := one_le_mul_of_one_le_of_one_le h1 hn1
      have hb1 : 1 ≤ 2 * π * a₁ * n := by
        have e : 2 * π * a₁ * n = 2 * π * ((a₁ : ℝ) * n) := by ring
        rw [e]
        nlinarith
      have hφ' := hφ n hn t hmem
      have hn2 : (n : ℝ) ^ 2 ≤ t := by nlinarith [sq_nonneg (n : ℝ)]
      rw [abs_mul, abs_mul, abs_inv, abs_of_pos (by positivity : 0 < 2 * π * a₁ * n)]
      have hF0 := abs_nonneg (F t)
      calc (2 * π * a₁ * n)⁻¹ * (|φ n t| * |F t|) ≤ 1 * ((A * t ^ 2) * |F t|) := by
            gcongr
            exact inv_le_one_of_one_le₀ hb1
        _ = A / (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * (t ^ 2 * |F t|)) := by field_simp
        _ ≤ A / (n : ℝ) ^ 2 * (t * (t ^ 2 * |F t|)) := by gcongr
        _ = A / (n : ℝ) ^ 2 * (t ^ 3 * |F t|) := by ring
    · rw [hGout n t hmem, abs_zero]
      positivity
  set μ := (volume : Measure ℝ).restrict (Set.Ioi 0) with hμ
  have hGm : ∀ n, AEStronglyMeasurable (G n) μ := fun n =>
    ((measurable_const.mul ((hφm n).mul h.contDiff.continuous.measurable)).indicator
      measurableSet_Ici).aestronglyMeasurable
  have hGint : ∀ n, Integrable (G n) μ := fun n =>
    Integrable.mono' (hHint.const_mul (A / (n : ℝ) ^ 2)) (hGm n)
      (ae_restrict_of_forall_mem measurableSet_Ioi
        (fun t ht => by rw [Real.norm_eq_abs]; exact hGb n t ht))
  have hS : Summable (fun n : ℕ => A / (n : ℝ) ^ 2) := by
    have := (Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two
    simpa [div_eq_mul_inv] using this.mul_left A
  have hsum : Summable (fun n : ℕ => ∫ t, ‖G n t‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) (fun n => ?_)
      (hS.mul_right (∫ t, t ^ 3 * |F t| ∂μ))
    calc ∫ t, ‖G n t‖ ∂μ ≤ ∫ t, A / (n : ℝ) ^ 2 * (t ^ 3 * |F t|) ∂μ := by
          refine integral_mono_ae (hGint n).norm (hHint.const_mul _) ?_
          exact ae_restrict_of_forall_mem measurableSet_Ioi
            (fun t ht => (Real.norm_eq_abs _).le.trans (hGb n t ht))
      _ = A / (n : ℝ) ^ 2 * ∫ t, t ^ 3 * |F t| ∂μ := by rw [integral_const_mul]
  have hHS := hasSum_integral_of_summable_integral_norm hGint hsum

  have hterm : ∀ n : ℕ, ∫ t, G n t ∂μ
      = (2 * π * a₁ * n)⁻¹ * ∫ t in Set.Ioi (2 * π * a₁ * q * (n : ℝ) ^ 2), φ n t * F t := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hG0]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpos : 0 < 2 * π * a₁ * q * (n : ℝ) ^ 2 := by positivity
      have hset : Set.Ioi (0 : ℝ) ∩ Set.Ici (2 * π * a₁ * q * (n : ℝ) ^ 2)
          = Set.Ici (2 * π * a₁ * q * (n : ℝ) ^ 2) :=
        Set.inter_eq_right.mpr (fun t ht => lt_of_lt_of_le hpos ht)
      rw [hμ, setIntegral_indicator measurableSet_Ici, hset, integral_Ici_eq_integral_Ioi,
        integral_const_mul]

  have hpt : ∀ t : ℝ, 0 < t → HasSum (fun n => G n t)
      (F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊, (2 * π * a₁ * n)⁻¹ * φ n t) := by
    intro t ht
    have hτpos : 0 < 2 * π * (q : ℝ) * a₁ := by positivity
    have hval : F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
          (2 * π * a₁ * n)⁻¹ * φ n t
        = ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊, G n t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hle : (n : ℝ) ≤ Real.sqrt (t / (2 * π * q * a₁)) :=
        (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp hn2
      have hsq : (n : ℝ) ^ 2 ≤ t / (2 * π * q * a₁) := (Real.le_sqrt' hn0).mp hle
      have hmem : 2 * π * a₁ * q * (n : ℝ) ^ 2 ≤ t := by
        rw [le_div_iff₀ hτpos] at hsq
        linarith
      rw [hGin n t hmem]
      ring
    rw [hval]
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact hG0 t
    · have hlt : ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊ < n := by
        by_contra hcon
        exact hn (Finset.mem_Icc.mpr ⟨hn0, not_lt.mp hcon⟩)
      have h3 : Real.sqrt (t / (2 * π * q * a₁)) < n := Nat.lt_of_floor_lt hlt
      have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
      have h4 : t / (2 * π * q * a₁) < (n : ℝ) ^ 2 := (Real.sqrt_lt' hn0').mp h3
      have h5 : t < 2 * π * a₁ * q * (n : ℝ) ^ 2 := by
        rw [div_lt_iff₀ hτpos] at h4
        linarith
      exact hGout n t h5
  have hint_eq : ∫ t, ∑' n, G n t ∂μ
      = ∫ t in Set.Ioi (0 : ℝ), F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
          (2 * π * a₁ * n)⁻¹ * φ n t :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hpt t ht).tsum_eq)
  refine ⟨?_, ?_, ?_⟩
  · have := hHS.summable
    simpa only [hterm] using this
  · rw [← hint_eq, ← hHS.tsum_eq]
    exact tsum_congr fun n => (hterm n).symm
  · have hmeas : AEStronglyMeasurable (fun t : ℝ => F t
        * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊, (2 * π * a₁ * n)⁻¹ * φ n t) μ :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun (N : ℕ) (t : ℝ) => ∑ n ∈ Finset.range N, G n t)
        (fun N => Finset.aestronglyMeasurable_fun_sum _ (fun n _ => hGm n))
        (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => (hpt t ht).tendsto_sum_nat))
    refine Integrable.mono' (hHint.const_mul (∑' n : ℕ, A / (n : ℝ) ^ 2)) hmeas ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    refine (hpt t ht).norm_le_of_bounded (hS.hasSum.mul_right (t ^ 3 * |F t|)) (fun n => ?_)
    rw [Real.norm_eq_abs]
    exact hGb n t ht

end BHB.M2.HM
end
end Src_BHB_MainT2_HypMainAux

section Src_BHB_MainT2_HypMain

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

theorem integral_row_subst {F : ℝ → ℝ} {a₁ q n : ℕ} (ha : 1 ≤ a₁) (hn : 1 ≤ n) :
    ∫ x in Set.Ioi ((q : ℝ) * n), F (2 * π * a₁ * n * x)
      = (2 * π * a₁ * n)⁻¹ * ∫ t in Set.Ioi (2 * π * a₁ * q * (n : ℝ) ^ 2), F t := by
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast ha
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : (0 : ℝ) < 2 * π * a₁ * n := by positivity
  have h := MeasureTheory.integral_comp_mul_left_Ioi F ((q : ℝ) * n) hb
  have e : 2 * π * a₁ * n * ((q : ℝ) * n) = 2 * π * a₁ * q * (n : ℝ) ^ 2 := by ring
  rw [h, smul_eq_mul, e]

theorem integral_col_subst {F : ℝ → ℝ} {a₁ q n : ℕ} (ha : 1 ≤ a₁) (hn : 1 ≤ n) (c : ℝ) :
    ∫ x in Set.Ioi ((q : ℝ) * n), al c x * F (2 * π * a₁ * n * x)
      = (2 * π * a₁ * n)⁻¹
        * ∫ t in Set.Ioi (2 * π * a₁ * q * (n : ℝ) ^ 2), al c (t / (2 * π * a₁ * n)) * F t := by
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast ha
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : (0 : ℝ) < 2 * π * a₁ * n := by positivity
  have h := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ => al c (t / (2 * π * a₁ * n)) * F t) ((q : ℝ) * n) hb
  have e : 2 * π * a₁ * n * ((q : ℝ) * n) = 2 * π * a₁ * q * (n : ℝ) ^ 2 := by ring
  have e2 : ∀ x : ℝ, 2 * π * a₁ * n * x / (2 * π * a₁ * n) = x := fun x => by field_simp
  simp only [e2] at h
  rw [h, smul_eq_mul, e]

theorem Qsum_eq_zero {a₁ q : ℕ} (c : ℝ) {t : ℝ} (ht : t < 2 * π * q * a₁) :
    Qsum a₁ q c t = 0 := by
  unfold Qsum
  have hfl : ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]
    have hnn : (0 : ℝ) ≤ 2 * π * q * a₁ := by positivity
    rcases hnn.eq_or_lt with h0 | h0
    · rw [← h0, div_zero, Real.sqrt_zero]
      norm_num
    · have h1 : t / (2 * π * q * a₁) < 1 := by
        rw [div_lt_one h0]
        exact ht
      exact (Real.sqrt_lt' one_pos).mpr (by simpa using h1)
  rw [hfl]
  simp

namespace HM

theorem I1_eq {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {a₁ q : ℕ}
    (ha : 1 ≤ a₁) (hq : 1 ≤ q) (c : ℝ) :
    I1 F a₁ q c = ∫ t in Set.Ioi (0 : ℝ),
        F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
          (2 * π * a₁ * n)⁻¹ * al c ((q : ℝ) * n) ∧
    IntegrableOn (fun t : ℝ => F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
      (2 * π * a₁ * n)⁻¹ * al c ((q : ℝ) * n)) (Set.Ioi 0) := by
  have h1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha
  have h2 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hton := tonelli h hT ha hq (fun n _ => al c ((q : ℝ) * n)) (fun n => measurable_const)
    (A := 1 + |c|) (by positivity) (by
      intro n hn t ht
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hqn : (1 : ℝ) ≤ q * n := one_le_mul_of_one_le_of_one_le h2 hn1
      have h1n : (1 : ℝ) ≤ a₁ * n := one_le_mul_of_one_le_of_one_le h1 hn1
      have hb1 : 1 ≤ 2 * π * a₁ * n := by
        have e : 2 * π * a₁ * n = 2 * π * ((a₁ : ℝ) * n) := by ring
        rw [e]
        nlinarith
      have hle : (q : ℝ) * n ≤ t := by
        calc (q : ℝ) * n ≤ (q * n) * (2 * π * a₁ * n) := le_mul_of_one_le_right (by linarith) hb1
          _ = 2 * π * a₁ * q * (n : ℝ) ^ 2 := by ring
          _ ≤ t := ht
      calc |al c ((q : ℝ) * n)| ≤ (1 + |c|) * ((q : ℝ) * n) ^ 2 := abs_al_le_real c hqn
        _ ≤ (1 + |c|) * t ^ 2 := by gcongr)
  obtain ⟨-, htsum, hint⟩ := hton
  refine ⟨?_, hint⟩
  rw [← htsum]
  unfold I1
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [al]
  · rw [integral_row_subst ha hn, integral_const_mul]
    ring

theorem I2_eq {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {a₁ q : ℕ}
    (ha : 1 ≤ a₁) (hq : 1 ≤ q) (c : ℝ) :
    I2 F a₁ q c = ∫ t in Set.Ioi (0 : ℝ),
        F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
          (2 * π * a₁ * n)⁻¹ * al c (t / (2 * π * a₁ * n)) ∧
    IntegrableOn (fun t : ℝ => F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
      (2 * π * a₁ * n)⁻¹ * al c (t / (2 * π * a₁ * n))) (Set.Ioi 0) := by
  have h1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha
  have h2 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hmeas : ∀ n : ℕ, Measurable (fun t : ℝ => al c (t / (2 * π * a₁ * n))) := by
    intro n
    have hal : Measurable (al c) := by
      unfold al
      exact Real.measurable_log.mul (Real.measurable_log.add_const c)
    exact hal.comp (measurable_id.div_const _)
  have hton := tonelli h hT ha hq (fun n t => al c (t / (2 * π * a₁ * n))) hmeas
    (A := 1 + |c|) (by positivity) (by
      intro n hn t ht
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hqn : (1 : ℝ) ≤ q * n := one_le_mul_of_one_le_of_one_le h2 hn1
      have h1n : (1 : ℝ) ≤ a₁ * n := one_le_mul_of_one_le_of_one_le h1 hn1
      have hb1 : 1 ≤ 2 * π * a₁ * n := by
        have e : 2 * π * a₁ * n = 2 * π * ((a₁ : ℝ) * n) := by ring
        rw [e]
        nlinarith
      have hb0 : 0 < 2 * π * a₁ * n := by linarith
      have ht0 : 0 ≤ t := le_trans (by positivity) ht
      have hx1 : 1 ≤ t / (2 * π * a₁ * n) := by
        rw [le_div_iff₀ hb0]
        calc 1 * (2 * π * a₁ * n) ≤ (q * n) * (2 * π * a₁ * n) :=
              mul_le_mul_of_nonneg_right hqn hb0.le
          _ = 2 * π * a₁ * q * (n : ℝ) ^ 2 := by ring
          _ ≤ t := ht
      have hxt : t / (2 * π * a₁ * n) ≤ t := div_le_self ht0 hb1
      calc |al c (t / (2 * π * a₁ * n))| ≤ (1 + |c|) * (t / (2 * π * a₁ * n)) ^ 2 :=
            abs_al_le_real c hx1
        _ ≤ (1 + |c|) * t ^ 2 := by gcongr)
  obtain ⟨-, htsum, hint⟩ := hton
  refine ⟨?_, hint⟩
  rw [← htsum]
  unfold I2
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h.zero]
  · rw [integral_col_subst ha hn c]

theorem Qsum_split {a₁ q : ℕ} (ha : 1 ≤ a₁) (c t : ℝ) :
    Qsum a₁ q c t = 2 * π * a₁
      * (∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
            (2 * π * a₁ * n)⁻¹ * al c ((q : ℝ) * n)
        + ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
            (2 * π * a₁ * n)⁻¹ * al c (t / (2 * π * a₁ * n))) := by
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast ha
  have hpi := Real.pi_pos
  unfold Qsum
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  field_simp

end HM

theorem integrableOn_mul_Qsum {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {a₁ q : ℕ}
    (ha : 1 ≤ a₁) (hq : 1 ≤ q) (c : ℝ) :
    IntegrableOn (fun t : ℝ => F t * Qsum a₁ q c t) (Set.Ioi 0) := by
  have hi1 := (HM.I1_eq h hT ha hq c).2
  have hi2 := (HM.I2_eq h hT ha hq c).2
  have e : (fun t : ℝ => F t * Qsum a₁ q c t)
      = fun t : ℝ => 2 * π * a₁
        * (F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
              (2 * π * a₁ * n)⁻¹ * al c ((q : ℝ) * n)
          + F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
              (2 * π * a₁ * n)⁻¹ * al c (t / (2 * π * a₁ * n))) := by
    funext t
    rw [HM.Qsum_split ha c t]
    ring
  rw [e]
  exact (hi1.add hi2).const_mul _

theorem I1_add_I2_eq {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {a₁ q : ℕ}
    (ha : 1 ≤ a₁) (hq : 1 ≤ q) (c : ℝ) :
    I1 F a₁ q c + I2 F a₁ q c
      = 1 / (2 * π * a₁) * ∫ t in Set.Ioi (0 : ℝ), F t * Qsum a₁ q c t := by
  obtain ⟨he1, hi1⟩ := HM.I1_eq h hT ha hq c
  obtain ⟨he2, hi2⟩ := HM.I2_eq h hT ha hq c
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast ha
  have hpi := Real.pi_pos
  rw [he1, he2, ← integral_add hi1 hi2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [HM.Qsum_split ha c t]
  field_simp

theorem Qsum_eq {a₁ q : ℕ} (ha : 1 ≤ a₁) (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
      = (Real.log q * Real.log a₁
          + (Real.log (t / (2 * π)) - Real.log a₁) * (Real.log (t / (2 * π)) - Real.log q))
          * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊, Real.log n ^ 0 / n
        - 2 * (Real.log (t / (2 * π)) - Real.log q - Real.log a₁)
          * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊, Real.log n ^ 1 / n
        + 2 * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊, Real.log n ^ 2 / n := by
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast ha
  have h2 : (0 : ℝ) < q := by exact_mod_cast hq
  have hpi := Real.pi_pos
  unfold Qsum
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have e1 : Real.log ((q : ℝ) * n) = Real.log q + Real.log n := Real.log_mul h2.ne' hn0.ne'
  have e2 : Real.log (t / (2 * π * a₁ * n))
      = Real.log (t / (2 * π)) - Real.log a₁ - Real.log n := by
    have e : t / (2 * π * a₁ * n) = t / (2 * π) / a₁ / n := by field_simp
    rw [e, Real.log_div (by positivity) hn0.ne', Real.log_div (by positivity) h1.ne']
  have e3 : Real.log ((a₁ : ℝ) / q) = Real.log a₁ - Real.log q := Real.log_div h1.ne' h2.ne'
  unfold al
  rw [e1, e2, e3]
  field_simp
  ring

theorem log_sqrt_xt {a₁ q : ℕ} (ha : 1 ≤ a₁) (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    Real.log (Real.sqrt (t / (2 * π * q * a₁)))
      = (Real.log (t / (2 * π)) - Real.log q - Real.log a₁) / 2 := by
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast ha
  have h2 : (0 : ℝ) < q := by exact_mod_cast hq
  have hpi := Real.pi_pos
  rw [Real.log_sqrt (by positivity)]
  have e : t / (2 * π * q * a₁) = t / (2 * π) / q / a₁ := by field_simp
  rw [e, Real.log_div (by positivity) h1.ne', Real.log_div (by positivity) h2.ne']

namespace HM

theorem E4_zero {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log n ^ 0 / n - (Real.log x + stj 0)| ≤ 12 / x := by
  have h := sum_log_pow_div (i := 0) (by norm_num) hx
  have e1 : Real.log x ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1) = Real.log x := by norm_num
  have e2 : 12 * (1 + Real.log x) ^ 0 / x = 12 / x := by norm_num
  rw [e1, e2] at h
  exact h

theorem E4_one {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log n ^ 1 / n - (Real.log x ^ 2 / 2 + stj 1)|
      ≤ 12 * (1 + Real.log x) / x := by
  have h := sum_log_pow_div (i := 1) (by norm_num) hx
  have e1 : Real.log x ^ (1 + 1) / (((1 : ℕ) : ℝ) + 1) = Real.log x ^ 2 / 2 := by norm_num
  have e2 : 12 * (1 + Real.log x) ^ 1 / x = 12 * (1 + Real.log x) / x := by rw [pow_one]
  rw [e1, e2] at h
  exact h

theorem E4_two {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log n ^ 2 / n - (Real.log x ^ 3 / 3 + stj 2)|
      ≤ 12 * (1 + Real.log x) ^ 2 / x := by
  have h := sum_log_pow_div (i := 2) (by norm_num) hx
  have e1 : Real.log x ^ (2 + 1) / (((2 : ℕ) : ℝ) + 1) = Real.log x ^ 3 / 3 := by norm_num
  rw [e1] at h
  exact h

theorem bracket_identity (l a b y S0 S1 S2 : ℝ) (hy : y = (l - a - b) / 2) :
    (a * b + (l - b) * (l - a)) * S0 - 2 * (l - a - b) * S1 + 2 * S2 - Br l a b
      = (a * b + (l - b) * (l - a)) * (S0 - (y + stj 0))
        - 2 * (l - a - b) * (S1 - (y ^ 2 / 2 + stj 1)) + 2 * (S2 - (y ^ 3 / 3 + stj 2)) := by
  unfold Br
  rw [hy]
  ring

theorem bracket_bound {L lt l a b y v R0 R1 R2 : ℝ} (hL : 1 ≤ L) (hlt : 0 ≤ lt)
    (hl : |l| ≤ lt + 2) (ha0 : 0 ≤ a) (haL : a ≤ L) (hb0 : 0 ≤ b) (hbL : b ≤ L)
    (hy : y = (l - a - b) / 2) (hy0 : 0 ≤ y) (hv : 0 ≤ v)
    (h0 : |R0| ≤ 12 * v) (h1 : |R1| ≤ 12 * (1 + y) * v) (h2 : |R2| ≤ 12 * (1 + y) ^ 2 * v) :
    |(a * b + (l - b) * (l - a)) * R0 - 2 * (l - a - b) * R1 + 2 * R2|
      ≤ 312 * (L + lt) ^ 2 * v := by
  set U := L + lt with hU
  have hU1 : 1 ≤ U := by linarith
  have hlU : |l| ≤ 2 * U := by linarith
  obtain ⟨hl1, hl2⟩ := abs_le.mp hlU
  have hΛ0 : 0 ≤ l - a - b := by linarith
  have hΛU : l - a - b ≤ 2 * U := by linarith
  have hyU : 1 + y ≤ 2 * U := by linarith
  have hlb : |l - b| ≤ 3 * U := abs_le.mpr ⟨by linarith, by linarith⟩
  have hla : |l - a| ≤ 3 * U := abs_le.mpr ⟨by linarith, by linarith⟩
  have hab : |a * b| ≤ U ^ 2 := by
    rw [abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0]
    calc a * b ≤ U * U := mul_le_mul (by linarith) (by linarith) hb0 (by linarith)
      _ = U ^ 2 := by ring
  have hX : |a * b + (l - b) * (l - a)| ≤ 10 * U ^ 2 := by
    calc |a * b + (l - b) * (l - a)| ≤ |a * b| + |(l - b) * (l - a)| := abs_add_le _ _
      _ ≤ U ^ 2 + (3 * U) * (3 * U) := by
          rw [abs_mul (l - b)]
          exact add_le_add hab (mul_le_mul hlb hla (abs_nonneg _) (by linarith))
      _ = 10 * U ^ 2 := by ring
  have hp1 : |(a * b + (l - b) * (l - a)) * R0| ≤ 120 * U ^ 2 * v := by
    rw [abs_mul]
    calc |a * b + (l - b) * (l - a)| * |R0| ≤ (10 * U ^ 2) * (12 * v) :=
          mul_le_mul hX h0 (abs_nonneg _) (by positivity)
      _ = 120 * U ^ 2 * v := by ring
  have hR1 : |R1| ≤ 24 * U * v := by
    calc |R1| ≤ 12 * (1 + y) * v := h1
      _ ≤ 12 * (2 * U) * v := by gcongr
      _ = 24 * U * v := by ring
  have hR2 : |R2| ≤ 48 * U ^ 2 * v := by
    calc |R2| ≤ 12 * (1 + y) ^ 2 * v := h2
      _ ≤ 12 * (2 * U) ^ 2 * v := by gcongr
      _ = 48 * U ^ 2 * v := by ring
  have hp2 : |2 * (l - a - b) * R1| ≤ 96 * U ^ 2 * v := by
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hΛ0]
    calc 2 * (l - a - b) * |R1| ≤ 2 * (2 * U) * (24 * U * v) := by gcongr
      _ = 96 * U ^ 2 * v := by ring
  have hp3 : |2 * R2| ≤ 96 * U ^ 2 * v := by
    rw [abs_mul, abs_two]
    linarith
  have htri : ∀ p1 p2 p3 : ℝ, |p1 - p2 + p3| ≤ |p1| + |p2| + |p3| := by
    intro p1 p2 p3
    rw [abs_le]
    constructor <;>
      linarith [neg_abs_le p1, le_abs_self p1, neg_abs_le p2, le_abs_self p2, neg_abs_le p3,
        le_abs_self p3]
  calc |(a * b + (l - b) * (l - a)) * R0 - 2 * (l - a - b) * R1 + 2 * R2|
      ≤ |(a * b + (l - b) * (l - a)) * R0| + |2 * (l - a - b) * R1| + |2 * R2| := htri _ _ _
    _ ≤ 120 * U ^ 2 * v + 96 * U ^ 2 * v + 96 * U ^ 2 * v := by linarith
    _ = 312 * U ^ 2 * v := by ring

theorem abs_Br_le_gen : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ l a b : ℝ, |a| ≤ L → |b| ≤ L →
    |Br l a b| ≤ C * (L + |l|) ^ 3 := by
  refine ⟨2 * (1 + |stj 0|) + 2 + 4 * |stj 1| + 2 * |stj 2|, by positivity,
    fun L hL l a b ha hb => ?_⟩
  have hl0 := abs_nonneg l
  set U := L + |l| with hU
  have hU1 : 1 ≤ U := by linarith
  have hU3 : U ≤ U ^ 3 := le_self_pow₀ hU1 (by norm_num)
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  have hl1 := neg_abs_le l
  have hl2 := le_abs_self l
  have hlb : |l - b| ≤ U := abs_le.mpr ⟨by linarith, by linarith⟩
  have hla : |l - a| ≤ U := abs_le.mpr ⟨by linarith, by linarith⟩
  have hab : |a * b| ≤ U ^ 2 := by
    rw [abs_mul]
    calc |a| * |b| ≤ U * U := mul_le_mul (by linarith) (by linarith) (abs_nonneg _) (by linarith)
      _ = U ^ 2 := by ring
  have hX : |a * b + (l - b) * (l - a)| ≤ 2 * U ^ 2 := by
    calc |a * b + (l - b) * (l - a)| ≤ |a * b| + |(l - b) * (l - a)| := abs_add_le _ _
      _ ≤ U ^ 2 + U * U := by
          rw [abs_mul (l - b)]
          exact add_le_add hab (mul_le_mul hlb hla (abs_nonneg _) (by linarith))
      _ = 2 * U ^ 2 := by ring
  have hZ : |l - a - b| ≤ 2 * U := abs_le.mpr ⟨by linarith, by linarith⟩
  have hY : |(l - a - b) / 2 + stj 0| ≤ (1 + |stj 0|) * U := by
    calc |(l - a - b) / 2 + stj 0| ≤ |(l - a - b) / 2| + |stj 0| := abs_add_le _ _
      _ ≤ U + |stj 0| * U := by
          rw [abs_div, abs_two]
          have : |stj 0| ≤ |stj 0| * U := le_mul_of_one_le_right (abs_nonneg _) hU1
          linarith
      _ = (1 + |stj 0|) * U := by ring
  have hp1 : |(a * b + (l - b) * (l - a)) * ((l - a - b) / 2 + stj 0)|
      ≤ 2 * (1 + |stj 0|) * U ^ 3 := by
    rw [abs_mul]
    calc |a * b + (l - b) * (l - a)| * |(l - a - b) / 2 + stj 0|
        ≤ (2 * U ^ 2) * ((1 + |stj 0|) * U) := mul_le_mul hX hY (abs_nonneg _) (by positivity)
      _ = 2 * (1 + |stj 0|) * U ^ 3 := by ring
  have hp2 : |(l - a - b) ^ 3 / 6| ≤ 2 * U ^ 3 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have h3 : |l - a - b| ^ 3 ≤ (2 * U) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hZ 3
    have h4 : (2 * U) ^ 3 = 8 * U ^ 3 := by ring
    have h5 : 0 ≤ U ^ 3 := by positivity
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hp3 : |2 * stj 1 * (l - a - b)| ≤ 4 * |stj 1| * U ^ 3 := by
    rw [abs_mul, abs_mul, abs_two]
    calc 2 * |stj 1| * |l - a - b| ≤ 2 * |stj 1| * (2 * U ^ 3) := by
          gcongr
          linarith
      _ = 4 * |stj 1| * U ^ 3 := by ring
  have hp4 : |2 * stj 2| ≤ 2 * |stj 2| * U ^ 3 := by
    rw [abs_mul, abs_two]
    have h1 : 1 ≤ U ^ 3 := one_le_pow₀ hU1
    nlinarith [abs_nonneg (stj 2)]
  have htri : ∀ p1 p2 p3 p4 : ℝ, |p1 - p2 - p3 + p4| ≤ |p1| + |p2| + |p3| + |p4| := by
    intro p1 p2 p3 p4
    rw [abs_le]
    constructor <;>
      linarith [neg_abs_le p1, le_abs_self p1, neg_abs_le p2, le_abs_self p2, neg_abs_le p3,
        le_abs_self p3, neg_abs_le p4, le_abs_self p4]
  unfold Br
  calc |(a * b + (l - b) * (l - a)) * ((l - a - b) / 2 + stj 0) - (l - a - b) ^ 3 / 6
          - 2 * stj 1 * (l - a - b) + 2 * stj 2|
      ≤ |(a * b + (l - b) * (l - a)) * ((l - a - b) / 2 + stj 0)| + |(l - a - b) ^ 3 / 6|
          + |2 * stj 1 * (l - a - b)| + |2 * stj 2| := htri _ _ _ _
    _ ≤ 2 * (1 + |stj 0|) * U ^ 3 + 2 * U ^ 3 + 4 * |stj 1| * U ^ 3 + 2 * |stj 2| * U ^ 3 := by
        linarith
    _ = (2 * (1 + |stj 0|) + 2 + 4 * |stj 1| + 2 * |stj 2|) * U ^ 3 := by ring

end HM

theorem Qsum_sub_Br_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ a₁ q : ℕ, PairOK T a₁ q →
    ∀ t : ℝ, 2 * π * q * a₁ ≤ t →
      |Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
          - Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
        ≤ C * (Real.log T + |Real.log t|) ^ 2 * Real.sqrt ((q : ℝ) * a₁ / t) := by
  refine ⟨936, 3, fun T hT a₁ q hp t ht => ?_⟩
  have hL : 1 ≤ Real.log T := one_le_log hT
  have h1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast hp.ha
  have h2 : (1 : ℝ) ≤ q := by exact_mod_cast hp.hq
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hτ : 0 < 2 * π * q * a₁ := by positivity
  have ht0 : 0 < t := lt_of_lt_of_le hτ ht
  have hx1 : 1 ≤ Real.sqrt (t / (2 * π * q * a₁)) := by
    rw [Real.one_le_sqrt, le_div_iff₀ hτ]
    linarith
  have hx0 : 0 < Real.sqrt (t / (2 * π * q * a₁)) := by linarith
  have hlx := log_sqrt_xt hp.ha hp.hq ht0
  have hE0 := HM.E4_zero hx1
  have hE1 := HM.E4_one hx1
  have hE2 := HM.E4_two hx1
  have hy0 : 0 ≤ Real.log (Real.sqrt (t / (2 * π * q * a₁))) := Real.log_nonneg hx1

  have hv : 1 / Real.sqrt (t / (2 * π * q * a₁)) ≤ 3 * Real.sqrt ((q : ℝ) * a₁ / t) := by
    rw [div_le_iff₀ hx0, mul_assoc, ← Real.sqrt_mul (by positivity)]
    have e : (q : ℝ) * a₁ / t * (t / (2 * π * q * a₁)) = 1 / (2 * π) := by field_simp
    rw [e]
    have h3 : (1 / 3 : ℝ) ≤ Real.sqrt (1 / (2 * π)) := by
      rw [Real.le_sqrt' (by norm_num)]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have ha0 : 0 ≤ Real.log q := Real.log_nonneg h2
  have haL : Real.log q ≤ Real.log T := Real.log_le_log (by linarith) hp.hqT
  have hb0 : 0 ≤ Real.log a₁ := Real.log_nonneg h1
  have hbL : Real.log a₁ ≤ Real.log T := Real.log_le_log (by linarith) hp.haT
  have hl := HM.abs_log_div_two_pi_le ht0
  rw [Qsum_eq hp.ha hp.hq ht0,
    HM.bracket_identity _ _ _ (Real.log (Real.sqrt (t / (2 * π * q * a₁)))) _ _ _ hlx]
  have hb := HM.bracket_bound (v := 1 / Real.sqrt (t / (2 * π * q * a₁))) hL
    (abs_nonneg (Real.log t)) hl ha0 haL hb0 hbL hlx hy0 (by positivity)
    (by rw [mul_one_div]; exact hE0) (by rw [mul_one_div]; exact hE1)
    (by rw [mul_one_div]; exact hE2)
  calc _ ≤ 312 * (Real.log T + |Real.log t|) ^ 2 * (1 / Real.sqrt (t / (2 * π * q * a₁))) := hb
    _ ≤ 312 * (Real.log T + |Real.log t|) ^ 2 * (3 * Real.sqrt ((q : ℝ) * a₁ / t)) := by gcongr
    _ = 936 * (Real.log T + |Real.log t|) ^ 2 * Real.sqrt ((q : ℝ) * a₁ / t) := by ring

theorem abs_Br_le : ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ l a b : ℝ, 0 ≤ a → a ≤ L → 0 ≤ b → b ≤ L →
    |Br l a b| ≤ C * (L + |l|) ^ 3 := by
  obtain ⟨C, -, hC⟩ := HM.abs_Br_le_gen
  exact ⟨C, fun L hL l a b ha haL hb hbL =>
    hC L hL l a b (by rw [abs_of_nonneg ha]; exact haL) (by rw [abs_of_nonneg hb]; exact hbL)⟩

theorem integral_HypW_sqrt_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K →
      IntegrableOn (fun t : ℝ => |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t)
        (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t
        ≤ C * K * Real.log T ^ 2 * Real.sqrt T := by
  refine ⟨4 * π, 3, fun T hT K F h => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT
  have hmeas : Measurable
      (fun t : ℝ => |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t) := by
    have hF : Measurable F := h.contDiff.continuous.measurable
    fun_prop
  have hnn : ∀ t : ℝ, 0 ≤ |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t := fun t => by
    positivity
  obtain ⟨hi, hI⟩ := HM.integrableOn_of_le_inv hT0 hmeas.aestronglyMeasurable
    (M := 8 * K * Real.log T ^ 2 / Real.sqrt T)
    (fun t ht => by rw [abs_of_nonneg (hnn t)]; exact HM.sqrt_pointwise h hT ht)
  refine ⟨hi, ?_⟩
  have e : ∫ t in Set.Ioi (0 : ℝ), |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t
      = ∫ t in Set.Ioi (0 : ℝ), |(|F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t)| :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => (abs_of_nonneg (hnn t)).symm
  rw [e]
  calc _ ≤ 8 * K * Real.log T ^ 2 / Real.sqrt T * T * (π / 2) := hI
    _ = 4 * π * K * Real.log T ^ 2 * (T / Real.sqrt T) := by ring
    _ = 4 * π * K * Real.log T ^ 2 * Real.sqrt T := by rw [Real.div_sqrt]

theorem integral_HypW_low_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ τ : ℝ, 1 ≤ τ → τ ≤ 7 * T ^ 2 →
      IntegrableOn (fun t : ℝ => |F t| * (Real.log T + |Real.log t|) ^ 3) (Set.Ioc 0 τ) ∧
      ∫ t in Set.Ioc (0 : ℝ) τ, |F t| * (Real.log T + |Real.log t|) ^ 3
        ≤ C * K * Real.log T ^ 3 * τ ^ 3 / T ^ 2 := by
  refine ⟨64, 7, fun T hT K F h τ hτ1 hτ2 => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hmeas : Measurable (fun t : ℝ => |F t| * (Real.log T + |Real.log t|) ^ 3) := by
    have hF : Measurable F := h.contDiff.continuous.measurable
    fun_prop
  have hnn : ∀ t : ℝ, 0 ≤ |F t| * (Real.log T + |Real.log t|) ^ 3 := fun t => by positivity
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) τ, ‖|F t| * (Real.log T + |Real.log t|) ^ 3‖
      ≤ 64 * K * Real.log T ^ 3 * τ ^ 2 / T ^ 2 := by
    intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn t)]
    exact HM.low_pointwise h hT hτ1 hτ2 ht.1 ht.2
  have hfin : volume (Set.Ioc (0 : ℝ) τ) < ⊤ := measure_Ioc_lt_top
  refine ⟨Measure.integrableOn_of_bounded hfin.ne hmeas.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc hpt), ?_⟩
  have h5 := norm_setIntegral_le_of_norm_le_const hfin hpt
  rw [Real.volume_real_Ioc_of_le (by linarith), sub_zero] at h5
  calc ∫ t in Set.Ioc (0 : ℝ) τ, |F t| * (Real.log T + |Real.log t|) ^ 3
      ≤ ‖∫ t in Set.Ioc (0 : ℝ) τ, |F t| * (Real.log T + |Real.log t|) ^ 3‖ :=
        Real.le_norm_self _
    _ ≤ 64 * K * Real.log T ^ 3 * τ ^ 2 / T ^ 2 * τ := h5
    _ = 64 * K * Real.log T ^ 3 * τ ^ 3 / T ^ 2 := by ring

theorem integrableOn_mul_Br {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) (a b : ℝ) :
    IntegrableOn (fun t : ℝ => F t * Br (Real.log (t / (2 * π))) a b) (Set.Ioi 0) := by
  obtain ⟨C, hC0, hC⟩ := HM.abs_Br_le_gen
  have hK := h.K_nonneg
  have hA := abs_nonneg a
  have hB := abs_nonneg b
  have hL1 : 1 ≤ 1 + |a| + |b| := by linarith
  have hmeas : Measurable (fun t : ℝ => F t * Br (Real.log (t / (2 * π))) a b) := by
    have hF : Measurable F := h.contDiff.continuous.measurable
    unfold Br
    fun_prop
  refine (HM.integrableOn_of_le_inv hT hmeas.aestronglyMeasurable
    (M := C * (3 + |a| + |b|) ^ 3 * (K * (8 / T ^ 2 * (1 + 1 / T ^ 2) + T ^ 3))) ?_).1
  intro t ht
  have hBr := hC (1 + |a| + |b|) hL1 (Real.log (t / (2 * π))) a b (by linarith) (by linarith)
  have hl := HM.abs_log_div_two_pi_le ht
  have hpt := HM.log_cube_pointwise h hT ht
  have hlt := abs_nonneg (Real.log t)
  have h3 : 1 + |a| + |b| + |Real.log (t / (2 * π))| ≤ (3 + |a| + |b|) * (1 + |Real.log t|) := by
    nlinarith
  have h4 : |Br (Real.log (t / (2 * π))) a b|
      ≤ C * ((3 + |a| + |b|) * (1 + |Real.log t|)) ^ 3 := by
    refine hBr.trans ?_
    gcongr
  rw [abs_mul]
  calc |F t| * |Br (Real.log (t / (2 * π))) a b|
      ≤ |F t| * (C * ((3 + |a| + |b|) * (1 + |Real.log t|)) ^ 3) := by gcongr
    _ = C * (3 + |a| + |b|) ^ 3 * (|F t| * (1 + |Real.log t|) ^ 3) := by ring
    _ ≤ C * (3 + |a| + |b|) ^ 3
          * (K * (8 / T ^ 2 * (1 + 1 / T ^ 2) + T ^ 3) * (1 + (t / T) ^ 2)⁻¹) := by gcongr
    _ = C * (3 + |a| + |b|) ^ 3 * (K * (8 / T ^ 2 * (1 + 1 / T ^ 2) + T ^ 3))
          * (1 + (t / T) ^ 2)⁻¹ := by ring

theorem I_sub_main_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q →
      |I1 F a₁ q (Real.log ((a₁ : ℝ) / q)) + I2 F a₁ q (Real.log ((a₁ : ℝ) / q))
          - 1 / (2 * π * a₁) * Jp F a₁ q|
        ≤ C * K * Real.log T ^ 3
          * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by
  obtain ⟨C₁, T₁, h₁⟩ := Qsum_sub_Br_le
  obtain ⟨C₂, h₂⟩ := abs_Br_le
  obtain ⟨C₃, T₃, h₃⟩ := integral_HypW_sqrt_le
  obtain ⟨C₄, T₄, h₄⟩ := integral_HypW_low_le
  refine ⟨|C₁| * |C₃| + 27 * |C₂| * |C₄| * (2 * π) ^ 2, max (max T₁ T₃) (max T₄ 3),
    fun T hT K F h a₁ q hp => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT4 : T₄ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT5 : 3 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT5
  have hK := h.K_nonneg
  have ha1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast hp.ha
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hp.hq
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hqa1 : (1 : ℝ) ≤ q * a₁ := one_le_mul_of_one_le_of_one_le hq1 ha1
  have hqaT : (q : ℝ) * a₁ ≤ T ^ 2 := by
    calc (q : ℝ) * a₁ ≤ T * T := mul_le_mul hp.hqT hp.haT (by linarith) hT0.le
      _ = T ^ 2 := by ring
  have hτe : 2 * π * q * a₁ = 2 * π * ((q : ℝ) * a₁) := by ring
  have hτ1 : 1 ≤ 2 * π * q * a₁ := by
    rw [hτe]
    nlinarith
  have hτ2 : 2 * π * q * a₁ ≤ 7 * T ^ 2 := by
    rw [hτe]
    nlinarith
  have ha0 : 0 ≤ Real.log q := Real.log_nonneg hq1
  have haL : Real.log q ≤ Real.log T := Real.log_le_log (by linarith) hp.hqT
  have hb0 : 0 ≤ Real.log a₁ := Real.log_nonneg ha1
  have hbL : Real.log a₁ ≤ Real.log T := Real.log_le_log (by linarith) hp.haT
  obtain ⟨hi3, hI3⟩ := h₃ T hT3 K F h
  obtain ⟨hi4, hI4⟩ := h₄ T hT4 K F h (2 * π * q * a₁) hτ1 hτ2
  have hiQ := integrableOn_mul_Qsum h hT0 hp.ha hp.hq (Real.log ((a₁ : ℝ) / q))
  have hiB := integrableOn_mul_Br h hT0 (Real.log q) (Real.log a₁)

  have hdiff : I1 F a₁ q (Real.log ((a₁ : ℝ) / q)) + I2 F a₁ q (Real.log ((a₁ : ℝ) / q))
        - 1 / (2 * π * a₁) * Jp F a₁ q
      = 1 / (2 * π * a₁) * ∫ t in Set.Ioi (0 : ℝ),
          (F t * Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
            - F t * Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)) := by
    rw [I1_add_I2_eq h hT0 hp.ha hp.hq, integral_sub hiQ hiB]
    unfold Jp
    ring

  have hmaj : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖F t * Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
          - F t * Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)‖
        ≤ 27 * |C₂| * Set.indicator (Set.Ioc 0 (2 * π * q * a₁))
              (fun t => |F t| * (Real.log T + |Real.log t|) ^ 3) t
          + |C₁| * Real.sqrt ((q : ℝ) * a₁)
              * (|F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hlt := abs_nonneg (Real.log t)
    have hg1 : 0 ≤ Set.indicator (Set.Ioc 0 (2 * π * q * a₁))
        (fun t => |F t| * (Real.log T + |Real.log t|) ^ 3) t :=
      Set.indicator_nonneg (fun t _ => by positivity) t
    have hg2 : 0 ≤ |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t := by positivity
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    rcases lt_or_ge t (2 * π * q * a₁) with hlt' | hge
    · rw [Qsum_eq_zero _ hlt', zero_sub, abs_neg,
        Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht0, hlt'.le⟩)]
      have hB := h₂ (Real.log T) hL (Real.log (t / (2 * π))) _ _ ha0 haL hb0 hbL
      have hl := HM.abs_log_div_two_pi_le ht0
      have h3 : Real.log T + |Real.log (t / (2 * π))| ≤ 3 * (Real.log T + |Real.log t|) := by
        linarith
      have hB' : |Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
          ≤ 27 * |C₂| * (Real.log T + |Real.log t|) ^ 3 := by
        have h0 : 0 ≤ (Real.log T + |Real.log (t / (2 * π))|) ^ 3 := by positivity
        calc |Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
            ≤ C₂ * (Real.log T + |Real.log (t / (2 * π))|) ^ 3 := hB
          _ ≤ |C₂| * (Real.log T + |Real.log (t / (2 * π))|) ^ 3 :=
              mul_le_mul_of_nonneg_right (le_abs_self _) h0
          _ ≤ |C₂| * (3 * (Real.log T + |Real.log t|)) ^ 3 := by gcongr
          _ = 27 * |C₂| * (Real.log T + |Real.log t|) ^ 3 := by ring
      have h5 : |F t| * |Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
          ≤ 27 * |C₂| * (|F t| * (Real.log T + |Real.log t|) ^ 3) := by
        calc |F t| * |Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
            ≤ |F t| * (27 * |C₂| * (Real.log T + |Real.log t|) ^ 3) := by gcongr
          _ = 27 * |C₂| * (|F t| * (Real.log T + |Real.log t|) ^ 3) := by ring
      have h6 : 0 ≤ |C₁| * Real.sqrt ((q : ℝ) * a₁)
          * (|F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t) := by positivity
      linarith
    · have hQ := h₁ T hT1 a₁ q hp t hge
      rw [Real.sqrt_div (by positivity)] at hQ
      have h0 : 0 ≤ (Real.log T + |Real.log t|) ^ 2
          * (Real.sqrt ((q : ℝ) * a₁) / Real.sqrt t) := by positivity
      have hQ' : |Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
            - Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
          ≤ |C₁| * ((Real.log T + |Real.log t|) ^ 2
            * (Real.sqrt ((q : ℝ) * a₁) / Real.sqrt t)) := by
        calc _ ≤ C₁ * (Real.log T + |Real.log t|) ^ 2
              * (Real.sqrt ((q : ℝ) * a₁) / Real.sqrt t) := hQ
          _ = C₁ * ((Real.log T + |Real.log t|) ^ 2
              * (Real.sqrt ((q : ℝ) * a₁) / Real.sqrt t)) := by ring
          _ ≤ |C₁| * ((Real.log T + |Real.log t|) ^ 2
              * (Real.sqrt ((q : ℝ) * a₁) / Real.sqrt t)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) h0
      have h5 : |F t| * |Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
            - Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
          ≤ |C₁| * Real.sqrt ((q : ℝ) * a₁)
            * (|F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t) := by
        calc _ ≤ |F t| * (|C₁| * ((Real.log T + |Real.log t|) ^ 2
              * (Real.sqrt ((q : ℝ) * a₁) / Real.sqrt t))) := by gcongr
          _ = |C₁| * Real.sqrt ((q : ℝ) * a₁)
              * (|F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t) := by ring
      have h6 : 0 ≤ 27 * |C₂| * Set.indicator (Set.Ioc 0 (2 * π * q * a₁))
          (fun t => |F t| * (Real.log T + |Real.log t|) ^ 3) t := by positivity
      linarith
  have hi4' : IntegrableOn (Set.indicator (Set.Ioc 0 (2 * π * q * a₁))
      (fun t => |F t| * (Real.log T + |Real.log t|) ^ 3)) (Set.Ioi 0) :=
    (hi4.integrable_indicator measurableSet_Ioc).integrableOn
  have hgint : IntegrableOn (fun t : ℝ =>
      27 * |C₂| * Set.indicator (Set.Ioc 0 (2 * π * q * a₁))
          (fun t => |F t| * (Real.log T + |Real.log t|) ^ 3) t
        + |C₁| * Real.sqrt ((q : ℝ) * a₁)
          * (|F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t)) (Set.Ioi 0) :=
    (hi4'.const_mul _).add (hi3.const_mul _)
  have hnorm := norm_integral_le_of_norm_le hgint (ae_restrict_of_forall_mem measurableSet_Ioi hmaj)
  have hset : Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 (2 * π * q * a₁) = Set.Ioc 0 (2 * π * q * a₁) :=
    Set.inter_eq_right.mpr (fun t ht => ht.1)
  rw [integral_add (hi4'.const_mul _) (hi3.const_mul _), integral_const_mul, integral_const_mul,
    setIntegral_indicator measurableSet_Ioc, hset, Real.norm_eq_abs] at hnorm

  have hI4' : ∫ t in Set.Ioc (0 : ℝ) (2 * π * q * a₁), |F t| * (Real.log T + |Real.log t|) ^ 3
      ≤ |C₄| * (K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2) := by
    have h0 : 0 ≤ K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2 := by positivity
    calc _ ≤ C₄ * K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2 := hI4
      _ = C₄ * (K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2) := by ring
      _ ≤ |C₄| * (K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
  have hI3' : ∫ t in Set.Ioi (0 : ℝ), |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t
      ≤ |C₃| * (K * Real.log T ^ 3 * Real.sqrt T) := by
    have h0 : 0 ≤ K * Real.log T ^ 2 * Real.sqrt T := by positivity
    have hL23 : Real.log T ^ 2 ≤ Real.log T ^ 3 := pow_le_pow_right₀ hL (by norm_num)
    calc _ ≤ C₃ * K * Real.log T ^ 2 * Real.sqrt T := hI3
      _ = C₃ * (K * Real.log T ^ 2 * Real.sqrt T) := by ring
      _ ≤ |C₃| * (K * Real.log T ^ 2 * Real.sqrt T) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ ≤ |C₃| * (K * Real.log T ^ 3 * Real.sqrt T) := by gcongr

  have hW : Real.sqrt ((q : ℝ) * a₁) * Real.sqrt T = a₁ * Real.sqrt (T * q / a₁) := by
    have e : T * q / a₁ = ((q : ℝ) * a₁ * T) / (a₁ : ℝ) ^ 2 := by field_simp
    rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity),
      ← Real.sqrt_mul (by positivity)]
    field_simp
  have ha0' : (0 : ℝ) < a₁ := by linarith
  have e3 : 1 / (2 * π * a₁) * (|C₁| * Real.sqrt ((q : ℝ) * a₁)
        * (|C₃| * (K * Real.log T ^ 3 * Real.sqrt T)))
      = 1 / (2 * π) * (|C₁| * |C₃| * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁))) := by
    have e : 1 / (2 * π * a₁) * (|C₁| * Real.sqrt ((q : ℝ) * a₁)
          * (|C₃| * (K * Real.log T ^ 3 * Real.sqrt T)))
        = 1 / (2 * π * a₁) * (|C₁| * |C₃| * (K * Real.log T ^ 3
          * (Real.sqrt ((q : ℝ) * a₁) * Real.sqrt T))) := by ring
    rw [e, hW]
    field_simp
  have e4 : 1 / (2 * π * a₁) * (27 * |C₂|
        * (|C₄| * (K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2)))
      = 27 * |C₂| * |C₄| * (2 * π) ^ 2
        * (K * Real.log T ^ 3 * ((q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) := by
    field_simp
  have hP1 : 0 ≤ |C₁| * |C₃| * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁)) := by positivity
  have hP2 : 0 ≤ |C₁| * |C₃| * (K * Real.log T ^ 3 * ((q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) := by
    positivity
  have hP3 : 0 ≤ 27 * |C₂| * |C₄| * (2 * π) ^ 2
      * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁)) := by positivity
  have h2π : 1 / (2 * π) * (|C₁| * |C₃| * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁)))
      ≤ |C₁| * |C₃| * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁)) := by
    have : 1 / (2 * π) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact mul_le_of_le_one_left hP1 this
  have hpos : (0 : ℝ) < 1 / (2 * π * a₁) := by positivity
  rw [hdiff, abs_mul, abs_of_pos hpos]
  calc 1 / (2 * π * a₁) * |∫ t in Set.Ioi (0 : ℝ),
          (F t * Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
            - F t * Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁))|
      ≤ 1 / (2 * π * a₁) * (27 * |C₂|
            * (|C₄| * (K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2))
          + |C₁| * Real.sqrt ((q : ℝ) * a₁) * (|C₃| * (K * Real.log T ^ 3 * Real.sqrt T))) := by
        gcongr
        refine hnorm.trans ?_
        gcongr
    _ = 27 * |C₂| * |C₄| * (2 * π) ^ 2
          * (K * Real.log T ^ 3 * ((q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2))
        + 1 / (2 * π) * (|C₁| * |C₃| * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁))) := by
        rw [mul_add, e3, e4]
    _ ≤ (|C₁| * |C₃| + 27 * |C₂| * |C₄| * (2 * π) ^ 2) * K * Real.log T ^ 3
          * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by
        have e5 : (|C₁| * |C₃| + 27 * |C₂| * |C₄| * (2 * π) ^ 2) * K * Real.log T ^ 3
              * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)
            = |C₁| * |C₃| * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁))
              + |C₁| * |C₃| * (K * Real.log T ^ 3 * ((q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2))
              + 27 * |C₂| * |C₄| * (2 * π) ^ 2
                * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁))
              + 27 * |C₂| * |C₄| * (2 * π) ^ 2
                * (K * Real.log T ^ 3 * ((q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) := by ring
        rw [e5]
        linarith

end BHB.M2
end
end Src_BHB_MainT2_HypMain

section Src_BHB_MainT2_PropA

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

theorem Vp_asymp : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q →
      ‖Vp F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))
          - ((1 / (2 * π * a₁) * Jp F a₁ q : ℝ) : ℂ)‖
        ≤ C * K * Real.log T ^ 3
          * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by
  obtain ⟨C₁, T₁, h₁⟩ := Vp_sub_I_le
  obtain ⟨C₂, T₂, h₂⟩ := I_sub_main_le
  refine ⟨|C₁| + |C₂|, max (max T₁ T₂) 3, fun T hT K F hF a₁ q hp => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hL : 0 ≤ Real.log T := le_trans zero_le_one (one_le_log hT3)
  have hK : 0 ≤ K := hF.K_nonneg
  have hS : 0 ≤ Real.sqrt (T * q / a₁) := Real.sqrt_nonneg _
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hE : 0 ≤ (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2 := by positivity
  have hKL : 0 ≤ K * Real.log T ^ 3 := by positivity
  have a1 := h₁ T hT1 K F hF a₁ q hp
  have a2 := h₂ T hT2 K F hF a₁ q hp
  have e : Vp F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))
        - ((1 / (2 * π * a₁) * Jp F a₁ q : ℝ) : ℂ)
      = (Vp F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))
          - ((I1 F a₁ q (Real.log ((a₁ : ℝ) / q)) + I2 F a₁ q (Real.log ((a₁ : ℝ) / q)) : ℝ) : ℂ))
        + ((I1 F a₁ q (Real.log ((a₁ : ℝ) / q)) + I2 F a₁ q (Real.log ((a₁ : ℝ) / q))
            - 1 / (2 * π * a₁) * Jp F a₁ q : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hX1 : 0 ≤ K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)) := by positivity
  have hX2 : 0 ≤ K * Real.log T ^ 3
      * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by positivity
  have hX3 : K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁))
      ≤ K * Real.log T ^ 3
        * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hKL
  have hX4 : K * Real.log T ^ 3
        * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)
      ≤ K * Real.log T ^ 3
        * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hKL
  calc _ ≤ C₁ * K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁))
          + C₂ * K * Real.log T ^ 3
            * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := add_le_add a1 a2
    _ = C₁ * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)))
          + C₂ * (K * Real.log T ^ 3
            * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) := by ring
    _ ≤ |C₁| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)))
          + |C₂| * (K * Real.log T ^ 3
            * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hX1)
          (mul_le_mul_of_nonneg_right (le_abs_self _) hX2)
    _ ≤ |C₁| * (K * Real.log T ^ 3
            * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2))
          + |C₂| * (K * Real.log T ^ 3
            * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hX3 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hX4 (abs_nonneg _))
    _ = (|C₁| + |C₂|) * K * Real.log T ^ 3
          * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by ring

namespace PA

def zterm (F : ℝ → ℝ) (β c : ℝ) (m : ℕ) (j : ℤ) : ℂ :=
  (al c m : ℂ) * e (-((j : ℝ) * m * β)) * (F (2 * π * β * m * j) : ℂ)

theorem zterm_nat (F : ℝ → ℝ) (β c : ℝ) (m n : ℕ) :
    zterm F β c m (n : ℤ) = vterm F β c m n := by
  simp only [zterm, vterm, Int.cast_natCast]

theorem zterm_neg (F : ℝ → ℝ) (β c : ℝ) (m n : ℕ) :
    zterm F β c m (-((n : ℤ) + 1))
      = (starRingEnd ℂ) (vterm (fun t : ℝ => F (-t)) β c m (n + 1)) := by
  simp only [zterm, vterm]
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, BHB.conj_e]
  have h1 : -((((-((n : ℤ) + 1) : ℤ) : ℝ)) * m * β) = -(-((((n + 1 : ℕ) : ℝ)) * m * β)) := by
    push_cast; ring
  have h2 : 2 * π * β * m * ((-((n : ℤ) + 1) : ℤ) : ℝ) = -(2 * π * β * m * ((n + 1 : ℕ) : ℝ)) := by
    push_cast; ring
  rw [h1, h2]

theorem inner_eq {F : ℝ → ℝ} {T K K' : ℝ} (h1 : HypW F T K) (h2 : HypW (fun t : ℝ => F (-t)) T K')
    (hT : 0 < T) {β : ℝ} (hβ : 0 < β) (c : ℝ) (m : ℕ) :
    Summable (zterm F β c m) ∧
    ∑' j : ℤ, zterm F β c m j
      = ∑' j : ℕ, vterm F β c m j
        + (starRingEnd ℂ) (∑' j : ℕ, vterm (fun t : ℝ => F (-t)) β c m j) := by
  have t1 : Summable (fun j : ℕ => vterm F β c m j) :=
    (summable_vterm h1 hT hβ c).prod_factor m
  have t2 : Summable (fun j : ℕ => vterm (fun t : ℝ => F (-t)) β c m j) :=
    (summable_vterm h2 hT hβ c).prod_factor m
  have t2' : Summable (fun n : ℕ => vterm (fun t : ℝ => F (-t)) β c m (n + 1)) :=
    (summable_nat_add_iff 1).mpr t2
  have u1 : Summable (fun n : ℕ => zterm F β c m (n : ℤ)) := by
    simp only [zterm_nat]
    exact t1
  have u2 : Summable (fun n : ℕ => zterm F β c m (-((n : ℤ) + 1))) := by
    simp only [zterm_neg]
    exact Complex.summable_conj.mpr t2'
  refine ⟨Summable.of_nat_of_neg_add_one u1 u2, ?_⟩
  rw [tsum_of_nat_of_neg_add_one u1 u2]
  simp only [zterm_nat, zterm_neg]
  rw [← Complex.conj_tsum, t2.tsum_eq_zero_add, vterm_zero_right h2, zero_add]

theorem summable_zterm {F : ℝ → ℝ} {T K K' : ℝ} (h1 : HypW F T K)
    (h2 : HypW (fun t : ℝ => F (-t)) T K') (hT : 0 < T) {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    (∀ m : ℕ, Summable (zterm F β c m)) ∧
    Summable (fun m : ℕ => ∑' j : ℤ, zterm F β c m j) := by
  refine ⟨fun m => (inner_eq h1 h2 hT hβ c m).1, ?_⟩
  simp only [(inner_eq h1 h2 hT hβ c _).2]
  exact ((summable_vterm h1 hT hβ c).prod).add
    (Complex.summable_conj.mpr (summable_vterm h2 hT hβ c).prod)

theorem summable_Vsum (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ β : ℝ, 0 < β →
    (∀ m : ℕ, Summable (fun j : ℤ => (al (Real.log β) m : ℂ) * e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ))) ∧
    Summable (fun m : ℕ => ∑' j : ℤ, (al (Real.log β) m : ℂ) * e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ)) := by
  obtain ⟨CH, T₂, -, h₂⟩ := hypW_H0 w
  refine ⟨max T₂ 1, fun T hT β hβ => ?_⟩
  have hT2 : T₂ ≤ T := le_trans (le_max_left _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  obtain ⟨hp1, hp2⟩ := h₂ T hT2
  exact summable_zterm hp1 hp2 hT0 hβ (Real.log β)

end PA

theorem Vsum_eq (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ β : ℝ, 0 < β →
    Vsum w T β = Vp (H0 w T) β (Real.log β)
      + (starRingEnd ℂ) (Vp (fun t : ℝ => H0 w T (-t)) β (Real.log β)) := by
  obtain ⟨CH, T₂, -, h₂⟩ := hypW_H0 w
  refine ⟨max T₂ 1, fun T hT β hβ => ?_⟩
  have hT2 : T₂ ≤ T := le_trans (le_max_left _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  obtain ⟨hp1, hp2⟩ := h₂ T hT2
  have s1 : Summable (fun m : ℕ => ∑' j : ℕ, vterm (H0 w T) β (Real.log β) m j) :=
    (summable_vterm hp1 hT0 hβ (Real.log β)).prod
  have s2 : Summable (fun m : ℕ =>
      ∑' j : ℕ, vterm (fun t : ℝ => H0 w T (-t)) β (Real.log β) m j) :=
    (summable_vterm hp2 hT0 hβ (Real.log β)).prod
  have e : Vsum w T β = ∑' m : ℕ, ∑' j : ℤ, PA.zterm (H0 w T) β (Real.log β) m j := rfl
  rw [e]
  simp only [(PA.inner_eq hp1 hp2 hT0 hβ (Real.log β) _).2]
  rw [Summable.tsum_add s1 (Complex.summable_conj.mpr s2), ← Complex.conj_tsum]
  rfl

theorem Jint_eq (w : Weight) {T : ℝ} (hT : 0 < T) (a₁ q : ℕ) :
    Jint w T a₁ q = Jp (H0 w T) a₁ q + Jp (fun t : ℝ => H0 w T (-t)) a₁ q := by
  have hint := integrable_H0_Br w hT (Real.log q) (Real.log a₁)
  have h1 : ∫ t in Set.Iic (0 : ℝ),
        H0 w T t * Br (Real.log (|t| / (2 * π))) (Real.log q) (Real.log a₁)
      = ∫ t in Set.Ioi (0 : ℝ),
        H0 w T (-t) * Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁) := by
    have h := integral_comp_neg_Ioi (0 : ℝ)
      (fun t => H0 w T t * Br (Real.log (|t| / (2 * π))) (Real.log q) (Real.log a₁))
    rw [neg_zero] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    simp only [abs_neg, abs_of_pos ht0]
  have h2 : ∫ t in Set.Ioi (0 : ℝ),
        H0 w T t * Br (Real.log (|t| / (2 * π))) (Real.log q) (Real.log a₁)
      = ∫ t in Set.Ioi (0 : ℝ),
        H0 w T t * Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    simp only [abs_of_pos ht0]
  unfold Jint Jp
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hint.integrableOn hint.integrableOn,
    h1, h2, add_comm]

theorem Vsum_asymp (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ a₁ q : ℕ, PairOK T a₁ q →
    ‖Vsum w T ((a₁ : ℝ) / q) - ((1 / (2 * π * a₁) * Jint w T a₁ q : ℝ) : ℂ)‖
      ≤ C * Real.log T ^ 4
        * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by
  obtain ⟨C₁, T₁, h₁⟩ := Vp_asymp
  obtain ⟨CH, T₂, hCH, h₂⟩ := hypW_H0 w
  obtain ⟨T₃, h₃⟩ := Vsum_eq w
  refine ⟨2 * (|C₁| * CH), max (max T₁ T₂) (max T₃ 3), fun T hT a₁ q hp => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT4 : (3 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  have hL : 0 ≤ Real.log T := le_trans zero_le_one (one_le_log hT4)
  obtain ⟨hp1, hp2⟩ := h₂ T hT2
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hE : 0 ≤ Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2 := by
    have := Real.sqrt_nonneg (T * q / a₁)
    positivity
  have a1 := h₁ T hT1 _ _ hp1 a₁ q hp
  have a2 := h₁ T hT1 _ _ hp2 a₁ q hp
  rw [h₃ T hT3 _ hp.beta_pos, Jint_eq w hT0]
  have e : Vp (H0 w T) ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))
        + (starRingEnd ℂ) (Vp (fun t : ℝ => H0 w T (-t)) ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)))
        - ((1 / (2 * π * a₁) * (Jp (H0 w T) a₁ q + Jp (fun t : ℝ => H0 w T (-t)) a₁ q) : ℝ) : ℂ)
      = (Vp (H0 w T) ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))
          - ((1 / (2 * π * a₁) * Jp (H0 w T) a₁ q : ℝ) : ℂ))
        + (starRingEnd ℂ) (Vp (fun t : ℝ => H0 w T (-t)) ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))
          - ((1 / (2 * π * a₁) * Jp (fun t : ℝ => H0 w T (-t)) a₁ q : ℝ) : ℂ)) := by
    rw [map_sub, Complex.conj_ofReal]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [RCLike.norm_conj]
  have hC : 0 ≤ |C₁| * (CH * Real.log T) * Real.log T ^ 3
      * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by positivity
  have b : ∀ x : ℝ, x ≤ C₁ * (CH * Real.log T) * Real.log T ^ 3
        * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) →
      x ≤ |C₁| * CH * Real.log T ^ 4
        * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by
    intro x hx
    refine hx.trans ?_
    have h5 : 0 ≤ CH * Real.log T * Real.log T ^ 3
        * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by positivity
    calc C₁ * (CH * Real.log T) * Real.log T ^ 3
          * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)
        = C₁ * (CH * Real.log T * Real.log T ^ 3
          * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) := by ring
      _ ≤ |C₁| * (CH * Real.log T * Real.log T ^ 3
          * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h5
      _ = |C₁| * CH * Real.log T ^ 4
          * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by ring
  have c1 := b _ a1
  have c2 := b _ a2
  calc _ ≤ |C₁| * CH * Real.log T ^ 4
            * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)
          + |C₁| * CH * Real.log T ^ 4
            * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) :=
        add_le_add c1 c2
    _ = 2 * (|C₁| * CH) * Real.log T ^ 4
          * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by ring

end BHB.M2
end
end Src_BHB_MainT2_PropA
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
