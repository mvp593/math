/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Alg
section Src_MarkedTap

open MeasureTheory Complex Polynomial
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace Distinct67.MarkedGram
structure MarkTerm where
  q : Polynomial ℝ
  kh : Polynomial ℝ
  q_zero : q.eval 0 = 0
  M0 : ℝ
  M1 : ℝ
  M2 : ℝ
  K0 : ℝ
  M0_nonneg : 0 ≤ M0
  M1_nonneg : 0 ≤ M1
  M2_nonneg : 0 ≤ M2
  K0_nonneg : 0 ≤ K0
  q_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |q.eval x| ≤ M0
  dq_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |q.derivative.eval x| ≤ M1
  ddq_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |q.derivative.derivative.eval x| ≤ M2
  kh_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |kh.eval t| ≤ K0
def MarkTerm.scale (c : ℝ) (t : MarkTerm) : MarkTerm where
  q := c • t.q
  kh := t.kh
  q_zero := by simp [t.q_zero]
  M0 := |c| * t.M0
  M1 := |c| * t.M1
  M2 := |c| * t.M2
  K0 := t.K0
  M0_nonneg := mul_nonneg (abs_nonneg c) t.M0_nonneg
  M1_nonneg := mul_nonneg (abs_nonneg c) t.M1_nonneg
  M2_nonneg := mul_nonneg (abs_nonneg c) t.M2_nonneg
  K0_nonneg := t.K0_nonneg
  q_bound := fun x hx => by
    simp only [eval_smul, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (t.q_bound x hx) (abs_nonneg c)
  dq_bound := fun x hx => by
    simp only [derivative_smul, eval_smul, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (t.dq_bound x hx) (abs_nonneg c)
  ddq_bound := fun x hx => by
    simp only [derivative_smul, eval_smul, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (t.ddq_bound x hx) (abs_nonneg c)
  kh_bound := t.kh_bound
def MarkTerm.weight (t : MarkTerm) : ℝ := t.K0 * (t.M0 + t.M1)
theorem MarkTerm.weight_nonneg (t : MarkTerm) : 0 ≤ t.weight :=
  mul_nonneg t.K0_nonneg (add_nonneg t.M0_nonneg t.M1_nonneg)
theorem MarkTerm.weight_scale (c : ℝ) (t : MarkTerm) :
    (t.scale c).weight = |c| * t.weight := by
  unfold MarkTerm.weight MarkTerm.scale
  ring
structure MarkedTap where
  f : Polynomial ℝ
  marks : List MarkTerm
  f_zero : f.eval 0 = 0
  fM0 : ℝ
  fM1 : ℝ
  fM2 : ℝ
  fM0_nonneg : 0 ≤ fM0
  fM1_nonneg : 0 ≤ fM1
  fM2_nonneg : 0 ≤ fM2
  f_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f.eval x| ≤ fM0
  df_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f.derivative.eval x| ≤ fM1
  ddf_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f.derivative.derivative.eval x| ≤ fM2
  norm_le : (fM0 + fM1) + 6 * (marks.map MarkTerm.weight).sum ≤ 1
abbrev MarkedTapOn (_θ : ℝ) : Type := MarkedTap
def bMarked (g : MarkedTap) (y : ℝ) (k : ℕ) : ℝ :=
  (μ k : ℝ) * (g.f.eval (Real.log (y / k) / Real.log y)
    - (g.marks.map fun t =>
        t.q.eval (Real.log (y / k) / Real.log y) *
          ∑ p ∈ k.primeFactors,
            (Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y)).sum)
theorem bMarked_eq_zero_of_not_squarefree (g : MarkedTap) (y : ℝ) {k : ℕ} (hk : ¬ Squarefree k) :
    bMarked g y k = 0 := by
  unfold bMarked
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hk]
  simp
theorem abs_list_sum_le : ∀ l : List ℝ, |l.sum| ≤ (l.map abs).sum
  | [] => by simp
  | a :: as => by
    simp only [List.sum_cons, List.map_cons]
    exact (abs_add_le a as.sum).trans (add_le_add le_rfl (abs_list_sum_le as))
theorem list_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
theorem list_sum_map_nonneg {α : Type*} (l : List α) (f : α → ℝ) (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
theorem sum_primeFactors_log_eq_of_squarefree {k : ℕ} (hk : Squarefree k) :
    ∑ p ∈ k.primeFactors, Real.log (p : ℝ) = Real.log (k : ℝ) := by
  have hk0 : k ≠ 0 := hk.ne_zero
  have hprod : ∏ p ∈ k.primeFactors, p = k := Nat.prod_primeFactors_of_squarefree hk
  have hne : ∀ p ∈ k.primeFactors, (p : ℝ) ≠ 0 := fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero
  rw [← Real.log_prod hne]
  congr 1
  rw [← Nat.cast_prod, hprod]
theorem norm_bMarked_le_one (g : MarkedTap) {y : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hky : (k : ℝ) ≤ y) :
    |bMarked g y k| ≤ 1 := by
  by_cases hsq : Squarefree k
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hy1 : 1 ≤ y := hk1'.trans hky
    by_cases hy_eq : y ≤ 1
    ·
      have hy_one : y = 1 := le_antisymm hy_eq hy1
      have hdiv0 : Real.log (y / k) / Real.log y = 0 := by
        rw [hy_one, Real.log_one, div_zero]
      have hsum0 : (g.marks.map fun t =>
          t.q.eval (Real.log (y / k) / Real.log y) *
            ∑ p ∈ k.primeFactors,
              (Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y)).sum
          = 0 := by
        have hz : ∀ t ∈ g.marks,
            t.q.eval (Real.log (y / k) / Real.log y) *
              ∑ p ∈ k.primeFactors,
                (Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) = 0 :=
          fun t _ => by rw [hdiv0, t.q_zero, zero_mul]
        have hle1 := list_sum_map_le g.marks _ (fun _ => (0 : ℝ)) (fun t ht => le_of_eq (hz t ht))
        have hle2 := list_sum_map_le g.marks (fun _ => (0 : ℝ)) _ (fun t ht => le_of_eq (hz t ht).symm)
        simp only [List.map_const', List.sum_replicate, smul_zero] at hle1 hle2
        linarith
      unfold bMarked
      rw [hsum0, hdiv0, g.f_zero, sub_zero, mul_zero, abs_zero]
      exact zero_le_one
    ·
      have hylt : 1 < y := lt_of_not_ge hy_eq
      have hy0 : 0 < y := by linarith
      have hly : 0 < Real.log y := Real.log_pos hylt
      set x : ℝ := Real.log (y / k) / Real.log y with hx_def
      have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (Real.log_nonneg ((one_le_div hk0).mpr hky)) hly.le, ?_⟩
        rw [div_le_one hly]
        exact Real.log_le_log (by positivity) (div_le_self hy0.le hk1')
      have hf : |g.f.eval x| ≤ g.fM0 := g.f_bound x hx
      have hmarks : |(g.marks.map fun t =>
            t.q.eval x * ∑ p ∈ k.primeFactors,
              (Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y)).sum|
          ≤ (g.marks.map fun t => t.M0 * t.K0).sum := by
        refine (abs_list_sum_le _).trans ?_
        rw [List.map_map]
        refine list_sum_map_le g.marks _ _ fun t _ => ?_
        dsimp only [Function.comp_apply]
        rw [abs_mul]
        have hq : |t.q.eval x| ≤ t.M0 := t.q_bound x hx
        have hinner : |∑ p ∈ k.primeFactors,
            (Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y)|
            ≤ t.K0 := by
          have h1 : |∑ p ∈ k.primeFactors,
                (Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y)|
              ≤ ∑ p ∈ k.primeFactors, (Real.log (p : ℝ) / Real.log y) * t.K0 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
            obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
            have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_prime.one_le
            have hpk : (p : ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd (by omega) hp_dvd
            have hpy : (p : ℝ) ≤ y := hpk.trans hky
            have htp_mem : Real.log (p : ℝ) / Real.log y ∈ Set.Icc (0 : ℝ) 1 := by
              refine ⟨div_nonneg (Real.log_nonneg hp1) hly.le, ?_⟩
              rw [div_le_one hly]
              exact Real.log_le_log (by linarith) hpy
            rw [abs_mul, abs_of_nonneg htp_mem.1]
            exact mul_le_mul_of_nonneg_left (t.kh_bound _ htp_mem) htp_mem.1
          have h2 : ∑ p ∈ k.primeFactors, (Real.log (p : ℝ) / Real.log y) * t.K0
              = (Real.log (k : ℝ) / Real.log y) * t.K0 := by
            rw [← Finset.sum_mul, ← Finset.sum_div, sum_primeFactors_log_eq_of_squarefree hsq]
          have h3 : Real.log (k : ℝ) / Real.log y ≤ 1 := by
            rw [div_le_one hly]
            exact Real.log_le_log hk0 hky
          calc _ ≤ (Real.log (k : ℝ) / Real.log y) * t.K0 := h2 ▸ h1
            _ ≤ 1 * t.K0 := mul_le_mul_of_nonneg_right h3 t.K0_nonneg
            _ = t.K0 := one_mul _
        exact mul_le_mul hq hinner (abs_nonneg _) t.M0_nonneg
      have htot : g.fM0 + (g.marks.map fun t => t.M0 * t.K0).sum ≤ 1 := by
        have hw : (g.marks.map fun t => t.M0 * t.K0).sum ≤ (g.marks.map MarkTerm.weight).sum :=
          list_sum_map_le g.marks _ _ fun t _ => by
            unfold MarkTerm.weight
            nlinarith [t.K0_nonneg, t.M1_nonneg]
        have hw0 : 0 ≤ (g.marks.map MarkTerm.weight).sum :=
          list_sum_map_nonneg g.marks _ fun t _ => t.weight_nonneg
        linarith [g.norm_le, g.fM1_nonneg]
      have hmu : |(μ k : ℝ)| ≤ 1 := by
        have h := @ArithmeticFunction.abs_moebius_le_one k
        exact_mod_cast h
      have hbody : |g.f.eval x - (g.marks.map fun t =>
            t.q.eval x * ∑ p ∈ k.primeFactors,
              (Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y)).sum| ≤ 1 := by
        refine (abs_sub _ _).trans ?_
        linarith
      unfold bMarked
      rw [abs_mul]
      calc |(μ k : ℝ)| * |g.f.eval x - _| ≤ 1 * 1 := mul_le_mul hmu hbody (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  · rw [bMarked_eq_zero_of_not_squarefree g y hsq, abs_zero]
    exact zero_le_one
theorem abs_bMarked_le_one_of_mem_Krange (g : MarkedTap) {θ T : ℝ} {k : ℕ}
    (hk : k ∈ BHB.Krange θ T) : |bMarked g (BHB.ymol θ T) k| ≤ 1 := by
  have hk' := BHB.MTP.SK.mem_Krange_real hk
  exact norm_bMarked_le_one g hk'.1 hk'.2
def avgMarkedTap (g₁ g₂ : MarkedTap) : MarkedTap where
  f := (1 / 2 : ℝ) • (g₁.f + g₂.f)
  marks := g₁.marks.map (MarkTerm.scale (1 / 2)) ++ g₂.marks.map (MarkTerm.scale (1 / 2))
  f_zero := by simp [g₁.f_zero, g₂.f_zero]
  fM0 := (g₁.fM0 + g₂.fM0) / 2
  fM1 := (g₁.fM1 + g₂.fM1) / 2
  fM2 := (g₁.fM2 + g₂.fM2) / 2
  fM0_nonneg := by linarith [g₁.fM0_nonneg, g₂.fM0_nonneg]
  fM1_nonneg := by linarith [g₁.fM1_nonneg, g₂.fM1_nonneg]
  fM2_nonneg := by linarith [g₁.fM2_nonneg, g₂.fM2_nonneg]
  f_bound := fun x hx => by
    simp only [eval_smul, eval_add, smul_eq_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h := (abs_add_le _ _).trans (add_le_add (g₁.f_bound x hx) (g₂.f_bound x hx))
    linarith
  df_bound := fun x hx => by
    simp only [derivative_smul, derivative_add, eval_smul, eval_add, smul_eq_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h := (abs_add_le _ _).trans (add_le_add (g₁.df_bound x hx) (g₂.df_bound x hx))
    linarith
  ddf_bound := fun x hx => by
    simp only [derivative_smul, derivative_add, eval_smul, eval_add, smul_eq_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h := (abs_add_le _ _).trans (add_le_add (g₁.ddf_bound x hx) (g₂.ddf_bound x hx))
    linarith
  norm_le := by
    have hmap : ∀ l : List MarkTerm,
        ((l.map (MarkTerm.scale (1 / 2))).map MarkTerm.weight).sum
          = (1 / 2 : ℝ) * (l.map MarkTerm.weight).sum := by
      intro l
      induction l with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, MarkTerm.weight_scale,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith
    rw [List.map_append, List.sum_append, hmap g₁.marks, hmap g₂.marks]
    linarith [g₁.norm_le, g₂.norm_le]
theorem bMarked_avgMarkedTap (g₁ g₂ : MarkedTap) (y : ℝ) (k : ℕ) :
    bMarked (avgMarkedTap g₁ g₂) y k = (bMarked g₁ y k + bMarked g₂ y k) / 2 := by
  have hsum_scale : ∀ l : List MarkTerm,
      ((l.map (MarkTerm.scale (1 / 2))).map fun t =>
          t.q.eval (Real.log (y / k) / Real.log y) *
            ∑ p ∈ k.primeFactors,
              (Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y)).sum
        = (1 / 2 : ℝ) * (l.map fun t =>
          t.q.eval (Real.log (y / k) / Real.log y) *
            ∑ p ∈ k.primeFactors,
              (Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, MarkTerm.scale, eval_smul, smul_eq_mul]
      linarith
  unfold bMarked avgMarkedTap
  simp only [eval_smul, eval_add, smul_eq_mul, List.map_append, List.sum_append]
  rw [hsum_scale g₁.marks, hsum_scale g₂.marks]
  ring
theorem abs_eval_X_pow_le_one (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(X ^ j : Polynomial ℝ).eval x| ≤ 1 := by
  simp only [eval_pow, eval_X, abs_of_nonneg (pow_nonneg hx.1 j)]
  exact pow_le_one₀ hx.1 hx.2
theorem abs_deriv_X_pow_le (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(X ^ j : Polynomial ℝ).derivative.eval x| ≤ j := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  simp only [derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X, abs_mul,
    abs_of_nonneg hj0, abs_of_nonneg (pow_nonneg hx.1 _)]
  calc (j : ℝ) * x ^ (j - 1) ≤ (j : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1 hx.2) hj0
    _ = j := mul_one _
theorem abs_dderiv_X_pow_le (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(X ^ j : Polynomial ℝ).derivative.derivative.eval x| ≤ (j : ℝ) * (j - 1 : ℕ) := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hj1 : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := Nat.cast_nonneg (j - 1)
  simp only [derivative_X_pow, derivative_C_mul, eval_mul, eval_C, eval_pow, eval_X, abs_mul,
    abs_of_nonneg hj0, abs_of_nonneg hj1, abs_of_nonneg (pow_nonneg hx.1 _)]
  calc (j : ℝ) * ((j - 1 : ℕ) * x ^ (j - 1 - 1))
      ≤ (j : ℝ) * ((j - 1 : ℕ) * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1 hx.2) hj1) hj0
    _ = (j : ℝ) * (j - 1 : ℕ) := by ring
def stdMonoTap (j : ℕ) (hj : 1 ≤ j) : MarkedTap where
  f := (1 / ((j : ℝ) + 1)) • X ^ j
  marks := []
  f_zero := by simp [zero_pow (by omega : j ≠ 0)]
  fM0 := 1 / ((j : ℝ) + 1)
  fM1 := (j : ℝ) / ((j : ℝ) + 1)
  fM2 := (j : ℝ) * (j - 1 : ℕ) / ((j : ℝ) + 1)
  fM0_nonneg := by positivity
  fM1_nonneg := by positivity
  fM2_nonneg := by positivity
  f_bound := fun x hx => by
    have hpos : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
    simp only [eval_smul, smul_eq_mul, abs_mul, abs_of_nonneg hpos]
    calc 1 / ((j : ℝ) + 1) * |(X ^ j : Polynomial ℝ).eval x|
        ≤ 1 / ((j : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left (abs_eval_X_pow_le_one j hx) hpos
      _ = 1 / ((j : ℝ) + 1) := mul_one _
  df_bound := fun x hx => by
    have hpos : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
    simp only [derivative_smul, eval_smul, smul_eq_mul, abs_mul, abs_of_nonneg hpos]
    calc 1 / ((j : ℝ) + 1) * |(X ^ j : Polynomial ℝ).derivative.eval x|
        ≤ 1 / ((j : ℝ) + 1) * j := mul_le_mul_of_nonneg_left (abs_deriv_X_pow_le j hx) hpos
      _ = (j : ℝ) / ((j : ℝ) + 1) := by ring
  ddf_bound := fun x hx => by
    have hpos : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
    simp only [derivative_smul, eval_smul, smul_eq_mul, abs_mul, abs_of_nonneg hpos]
    calc 1 / ((j : ℝ) + 1) * |(X ^ j : Polynomial ℝ).derivative.derivative.eval x|
        ≤ 1 / ((j : ℝ) + 1) * ((j : ℝ) * (j - 1 : ℕ)) :=
          mul_le_mul_of_nonneg_left (abs_dderiv_X_pow_le j hx) hpos
      _ = (j : ℝ) * (j - 1 : ℕ) / ((j : ℝ) + 1) := by ring
  norm_le := by
    have hne : (j : ℝ) + 1 ≠ 0 := by positivity
    simp only [List.map_nil, List.sum_nil, mul_zero, add_zero]
    rw [← add_div, add_comm, div_self hne]
def markedMonoTap (j c : ℕ) (hj : 1 ≤ j) (_hc : 1 ≤ c) : MarkedTap where
  f := 0
  marks := [{
    q := (1 / (6 * ((j : ℝ) + 1))) • X ^ j
    kh := X ^ (c - 1)
    q_zero := by simp [zero_pow (by omega : j ≠ 0)]
    M0 := 1 / (6 * ((j : ℝ) + 1))
    M1 := (j : ℝ) / (6 * ((j : ℝ) + 1))
    M2 := (j : ℝ) * (j - 1 : ℕ) / (6 * ((j : ℝ) + 1))
    K0 := 1
    M0_nonneg := by positivity
    M1_nonneg := by positivity
    M2_nonneg := by positivity
    K0_nonneg := zero_le_one
    q_bound := fun x hx => by
      have hpos : (0 : ℝ) ≤ 1 / (6 * ((j : ℝ) + 1)) := by positivity
      simp only [eval_smul, smul_eq_mul, abs_mul, abs_of_nonneg hpos]
      calc 1 / (6 * ((j : ℝ) + 1)) * |(X ^ j : Polynomial ℝ).eval x|
          ≤ 1 / (6 * ((j : ℝ) + 1)) * 1 :=
            mul_le_mul_of_nonneg_left (abs_eval_X_pow_le_one j hx) hpos
        _ = 1 / (6 * ((j : ℝ) + 1)) := mul_one _
    dq_bound := fun x hx => by
      have hpos : (0 : ℝ) ≤ 1 / (6 * ((j : ℝ) + 1)) := by positivity
      simp only [derivative_smul, eval_smul, smul_eq_mul, abs_mul, abs_of_nonneg hpos]
      calc 1 / (6 * ((j : ℝ) + 1)) * |(X ^ j : Polynomial ℝ).derivative.eval x|
          ≤ 1 / (6 * ((j : ℝ) + 1)) * j :=
            mul_le_mul_of_nonneg_left (abs_deriv_X_pow_le j hx) hpos
        _ = (j : ℝ) / (6 * ((j : ℝ) + 1)) := by ring
    ddq_bound := fun x hx => by
      have hpos : (0 : ℝ) ≤ 1 / (6 * ((j : ℝ) + 1)) := by positivity
      simp only [derivative_smul, eval_smul, smul_eq_mul, abs_mul, abs_of_nonneg hpos]
      calc 1 / (6 * ((j : ℝ) + 1)) * |(X ^ j : Polynomial ℝ).derivative.derivative.eval x|
          ≤ 1 / (6 * ((j : ℝ) + 1)) * ((j : ℝ) * (j - 1 : ℕ)) :=
            mul_le_mul_of_nonneg_left (abs_dderiv_X_pow_le j hx) hpos
        _ = (j : ℝ) * (j - 1 : ℕ) / (6 * ((j : ℝ) + 1)) := by ring
    kh_bound := fun t ht => abs_eval_X_pow_le_one (c - 1) ht
  }]
  f_zero := by simp
  fM0 := 0
  fM1 := 0
  fM2 := 0
  fM0_nonneg := le_rfl
  fM1_nonneg := le_rfl
  fM2_nonneg := le_rfl
  f_bound := fun _ _ => by simp
  df_bound := fun _ _ => by simp
  ddf_bound := fun _ _ => by simp
  norm_le := by
    have hne : (j : ℝ) + 1 ≠ 0 := by positivity
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      MarkTerm.weight, one_mul]
    have e : 6 * (1 / (6 * ((j : ℝ) + 1)) + (j : ℝ) / (6 * ((j : ℝ) + 1))) = 1 := by
      field_simp
      ring
    linarith
theorem bMarked_stdMonoTap_theta {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) (j : ℕ) (hj : 1 ≤ j) (k : ℕ) :
    bMarked (stdMonoTap j hj) (BHB.ymol θ T) k
      = (1 / (((j : ℝ) + 1) * θ ^ j)) * ((μ k : ℝ) * (θ - Real.log (k : ℝ) / Real.log T) ^ j) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [bMarked]
  · have hT0 : 0 < T := by linarith
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hkpos
    have hL : Real.log T ≠ 0 := (Real.log_pos hT).ne'
    have hθ0 : θ ≠ 0 := hθ.ne'
    have hy0 : 0 < BHB.ymol θ T := Real.rpow_pos_of_pos hT0 θ
    have hly : Real.log (BHB.ymol θ T) = θ * Real.log T := BHB.MT.log_ymol hT0 θ
    have hx : Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T)
        = (θ - Real.log (k : ℝ) / Real.log T) / θ := by
      rw [Real.log_div hy0.ne' hk0.ne', hly]
      field_simp
    unfold bMarked stdMonoTap
    simp only [List.map_nil, List.sum_nil, sub_zero, eval_smul, eval_pow, eval_X, smul_eq_mul]
    rw [hx, div_pow]
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
theorem bMarked_markedMonoTap_theta {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T)
    (j c : ℕ) (hj : 1 ≤ j) (hc : 1 ≤ c) (k : ℕ) :
    bMarked (markedMonoTap j c hj hc) (BHB.ymol θ T) k
      = -(1 / (6 * ((j : ℝ) + 1) * θ ^ (j + c)))
          * ((μ k : ℝ) * (θ - Real.log (k : ℝ) / Real.log T) ^ j
              * ∑ p ∈ k.primeFactors, (Real.log (p : ℝ) / Real.log T) ^ c) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [bMarked]
  · have hT0 : 0 < T := by linarith
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hkpos
    have hL : Real.log T ≠ 0 := (Real.log_pos hT).ne'
    have hθ0 : θ ≠ 0 := hθ.ne'
    have hy0 : 0 < BHB.ymol θ T := Real.rpow_pos_of_pos hT0 θ
    have hly : Real.log (BHB.ymol θ T) = θ * Real.log T := BHB.MT.log_ymol hT0 θ
    have hx : Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T)
        = (θ - Real.log (k : ℝ) / Real.log T) / θ := by
      rw [Real.log_div hy0.ne' hk0.ne', hly]
      field_simp
    have hsum : ∑ p ∈ k.primeFactors,
          (Real.log (p : ℝ) / Real.log (BHB.ymol θ T))
            * (Real.log (p : ℝ) / Real.log (BHB.ymol θ T)) ^ (c - 1)
        = (1 / θ ^ c) * ∑ p ∈ k.primeFactors, (Real.log (p : ℝ) / Real.log T) ^ c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hly]
      have hp : Real.log (p : ℝ) / (θ * Real.log T) = (Real.log (p : ℝ) / Real.log T) / θ := by
        field_simp
      rw [hp, ← pow_succ', Nat.sub_add_cancel hc, div_pow]
      ring
    unfold bMarked markedMonoTap
    simp only [eval_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      zero_sub, eval_smul, eval_pow, eval_X, smul_eq_mul]
    rw [hx, hsum, div_pow, pow_add]
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
def AAmPoly (P : Polynomial ℝ) (ly : ℝ) (lam : ℂ) (V : ℝ) : ℂ :=
  ((P.derivative.eval (V / ly) / ly : ℝ) : ℂ) + lam * ((P.eval (V / ly) : ℝ) : ℂ)
def QQmPoly (P : Polynomial ℝ) (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) : ℂ :=
  ((1 / ly : ℝ) : ℂ) * (((P.derivative.eval (V / ly) : ℝ) : ℂ)
    + ∫ s in (0 : ℝ)..V, ((P.derivative.eval ((V - s) / ly) : ℝ) : ℂ) * BHB.MTP.Dker ε α ν β w s)
def U0Pair (P₁ P₂ : Polynomial ℝ) (ly : ℝ) (ε α ν β w : ℂ) (s₁ s₂ : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(ly - max s₁ s₂),
    AAmPoly P₁ ly (ε + w) (ly - s₁ - t) * QQmPoly P₂ ly ε α ν β w (ly - s₂ - t)
def SSleadMU (t₁ : MarkTerm) (P₂ : Polynomial ℝ) (ly : ℝ) (ε α ν β w : ℂ) : ℂ :=
  ∫ v in (0 : ℝ)..ly,
    ((1 / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) *
      (exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q P₂ ly ε α ν β w v 0
        - U0Pair t₁.q P₂ ly ε α ν β w v v)
def SSleadUM (P₁ : Polynomial ℝ) (t₂ : MarkTerm) (ly : ℝ) (ε α ν β w : ℂ) : ℂ :=
  ∫ w' in (0 : ℝ)..ly,
    ((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ) *
      ((1 - BHB.MTP.msh ε α ν β w w') * U0Pair P₁ t₂.q ly ε α ν β w 0 w'
        - U0Pair P₁ t₂.q ly ε α ν β w w' w')
def SSleadMM (t₁ t₂ : MarkTerm) (ly : ℝ) (ε α ν β w : ℂ) : ℂ :=
  (∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..ly,
      ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
        * exp (-(ε + w) * (v : ℂ)) * (1 - BHB.MTP.msh ε α ν β w w')
        * U0Pair t₁.q t₂.q ly ε α ν β w v w')
  + (∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
      ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
        * (U0Pair t₁.q t₂.q ly ε α ν β w (v + w') (v + w')
            - exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q t₂.q ly ε α ν β w (v + w') w'
            - (1 - BHB.MTP.msh ε α ν β w w') * U0Pair t₁.q t₂.q ly ε α ν β w v (v + w')))
  + (∫ v in (0 : ℝ)..ly,
      ((1 / ly : ℝ) : ℂ) * ((v / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ)
        * ((t₂.kh.eval (v / ly) : ℝ) : ℂ)
        * U0Pair t₁.q t₂.q ly ε α ν β w v v)
def SSleadMarked (g : MarkedTap) (ly : ℝ) (ε α ν β w : ℂ) : ℂ :=
  U0Pair g.f g.f ly ε α ν β w 0 0
    + (g.marks.map fun t₁ => SSleadMU t₁ g.f ly ε α ν β w).sum
    + (g.marks.map fun t₂ => SSleadUM g.f t₂ ly ε α ν β w).sum
    + (g.marks.map fun t₁ => (g.marks.map fun t₂ => SSleadMM t₁ t₂ ly ε α ν β w).sum).sum
theorem norm_exp_le_two_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖exp z‖ ≤ 2 := by
  rw [Complex.norm_exp]
  have hre : z.re ≤ 1 / 2 := (Complex.re_le_norm z).trans hz
  have hlog2 := Real.log_two_gt_d9
  calc Real.exp z.re ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hre
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = 2 := Real.exp_log (by norm_num)
theorem norm_exp_neg_ew_le_two {ρ ly : ℝ} (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hw : ‖w‖ ≤ ρ) {v : ℝ} (hv : v ∈ Set.Icc 0 ly) :
    ‖exp (-(ε + w) * (v : ℂ))‖ ≤ 2 := by
  refine norm_exp_le_two_of_norm_le ?_
  rw [norm_mul, norm_neg, Complex.norm_of_nonneg hv.1]
  have h1 : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
  have h2 : ‖ε + w‖ * v ≤ 7 * ρ * ly :=
    mul_le_mul h1 hv.2 hv.1 (by positivity)
  linarith
theorem norm_one_sub_msh_le_ten {ρ ly : ℝ} (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {t : ℝ} (ht : t ∈ Set.Icc 0 ly) :
    ‖1 - BHB.MTP.msh ε α ν β w t‖ ≤ 10 := by
  have he : ∀ z : ℂ, ‖z‖ ≤ 7 * ρ → ‖exp (z * (t : ℂ))‖ ≤ 2 := by
    intro z hz
    refine norm_exp_le_two_of_norm_le ?_
    rw [norm_mul, Complex.norm_of_nonneg ht.1]
    have h1 : ‖z‖ * t ≤ 7 * ρ * ly := mul_le_mul hz ht.2 ht.1 (by positivity)
    linarith
  have b1 : ‖exp ((w - α) * (t : ℂ))‖ ≤ 2 := he _ ((norm_sub_le _ _).trans (by linarith))
  have b2 : ‖exp (w * (t : ℂ))‖ ≤ 2 := he _ (by linarith)
  have b3 : ‖exp ((w - ν - β) * (t : ℂ))‖ ≤ 2 :=
    he _ ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl |>.trans (by linarith)))
  have b4 : ‖exp ((w - ν) * (t : ℂ))‖ ≤ 2 := he _ ((norm_sub_le _ _).trans (by linarith))
  have b5 : ‖exp ((ε + w) * (t : ℂ))‖ ≤ 2 := he _ ((norm_add_le _ _).trans (by linarith))
  have eq : 1 - BHB.MTP.msh ε α ν β w t
      = (exp ((w - α) * (t : ℂ)) + exp (w * (t : ℂ)) + exp ((w - ν - β) * (t : ℂ)))
        - (exp ((w - ν) * (t : ℂ)) + exp ((ε + w) * (t : ℂ))) := by
    unfold BHB.MTP.msh
    ring
  rw [eq]
  have hL : ‖exp ((w - α) * (t : ℂ)) + exp (w * (t : ℂ)) + exp ((w - ν - β) * (t : ℂ))‖ ≤ 6 :=
    (norm_add_le _ _).trans (by linarith [norm_add_le (exp ((w - α) * (t : ℂ))) (exp (w * (t : ℂ)))])
  have hR : ‖exp ((w - ν) * (t : ℂ)) + exp ((ε + w) * (t : ℂ))‖ ≤ 4 :=
    (norm_add_le _ _).trans (by linarith)
  exact (norm_sub_le _ _).trans (by linarith)
theorem norm_AAmPoly_le {P : Polynomial ℝ} {M0 M1 ly : ℝ} (_hM0 : 0 ≤ M0) (_hM1 : 0 ≤ M1)
    (hP : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.eval x| ≤ M0)
    (hdP : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.derivative.eval x| ≤ M1)
    (hly : 0 < ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖AAmPoly P ly lam V‖ ≤ (M0 + M1) / ly := by
  have hx : V / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hV.1 hly.le, (div_le_one hly).2 hV.2⟩
  have hlam' : ‖lam‖ ≤ 1 / ly := (le_div_iff₀ hly).2 hlam
  have h1 : ‖((P.derivative.eval (V / ly) / ly : ℝ) : ℂ)‖ ≤ M1 / ly := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hly]
    exact div_le_div_of_nonneg_right (hdP _ hx) hly.le
  have h2 : ‖lam * ((P.eval (V / ly) : ℝ) : ℂ)‖ ≤ M0 / ly := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖lam‖ * |P.eval (V / ly)| ≤ (1 / ly) * M0 :=
          mul_le_mul hlam' (hP _ hx) (abs_nonneg _) (by positivity)
      _ = M0 / ly := by ring
  unfold AAmPoly
  refine (norm_add_le _ _).trans ?_
  rw [add_div]
  linarith
theorem norm_QQmPoly_le {P : Polynomial ℝ} {M1 ρ ly : ℝ} (hM1 : 0 ≤ M1)
    (hdP : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.derivative.eval x| ≤ M1)
    (hly : 0 < ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖QQmPoly P ly ε α ν β w V‖ ≤ 2 * M1 / ly := by
  have hx : V / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hV.1 hly.le, (div_le_one hly).2 hV.2⟩
  have h1 : ‖((P.derivative.eval (V / ly) : ℝ) : ℂ)‖ ≤ M1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hdP _ hx
  have hint : ‖∫ s in (0 : ℝ)..V,
      ((P.derivative.eval ((V - s) / ly) : ℝ) : ℂ) * BHB.MTP.Dker ε α ν β w s‖
      ≤ M1 * (20 * ρ) * V := by
    have h : ‖∫ s in (0 : ℝ)..V,
        ((P.derivative.eval ((V - s) / ly) : ℝ) : ℂ) * BHB.MTP.Dker ε α ν β w s‖
        ≤ M1 * (20 * ρ) * |V - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [Set.uIoc_of_le hV.1] at hs
      have hxs : (V - s) / ly ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hs.2]) hly.le, (div_le_one hly).2 (by linarith [hs.1, hV.2])⟩
      have hDs := BHB.MTP.norm_Dker_le hρ hρly hε hα hν hβ hw ⟨hs.1.le, hs.2.trans hV.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hdP _ hxs) hDs (norm_nonneg _) hM1
    rwa [sub_zero, abs_of_nonneg hV.1] at h
  have hρV : ρ * V ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hV.2 hρ.le).trans hρly
  have hsum : ‖((P.derivative.eval (V / ly) : ℝ) : ℂ)
      + ∫ s in (0 : ℝ)..V,
          ((P.derivative.eval ((V - s) / ly) : ℝ) : ℂ) * BHB.MTP.Dker ε α ν β w s‖ ≤ 2 * M1 := by
    refine (norm_add_le _ _).trans ?_
    nlinarith
  unfold QQmPoly
  rw [norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly)]
  calc 1 / ly * ‖_‖ ≤ 1 / ly * (2 * M1) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * M1 / ly := by ring
theorem norm_U0Pair_le {P₁ P₂ : Polynomial ℝ} {M0₁ M1₁ M1₂ ρ ly : ℝ}
    (hM0₁ : 0 ≤ M0₁) (hM1₁ : 0 ≤ M1₁) (hM1₂ : 0 ≤ M1₂)
    (hP₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P₁.eval x| ≤ M0₁)
    (hdP₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P₁.derivative.eval x| ≤ M1₁)
    (hdP₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P₂.derivative.eval x| ≤ M1₂)
    (hly : 0 < ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Icc 0 ly) (hs₂ : s₂ ∈ Set.Icc 0 ly) :
    ‖U0Pair P₁ P₂ ly ε α ν β w s₁ s₂‖ ≤ 2 * (M0₁ + M1₁) * M1₂ / ly := by
  have hlam : ‖ε + w‖ * ly ≤ 1 := by
    have h1 : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
    have h2 : ‖ε + w‖ * ly ≤ 7 * ρ * ly := mul_le_mul_of_nonneg_right h1 hly.le
    linarith
  have hhi0 : 0 ≤ ly - max s₁ s₂ := by
    have : max s₁ s₂ ≤ ly := max_le hs₁.2 hs₂.2
    linarith
  have hhi_le : ly - max s₁ s₂ ≤ ly := by
    have : 0 ≤ max s₁ s₂ := le_trans hs₁.1 (le_max_left _ _)
    linarith
  have hint : ‖∫ t in (0 : ℝ)..(ly - max s₁ s₂),
      AAmPoly P₁ ly (ε + w) (ly - s₁ - t) * QQmPoly P₂ ly ε α ν β w (ly - s₂ - t)‖
      ≤ (M0₁ + M1₁) / ly * (2 * M1₂ / ly) * |(ly - max s₁ s₂) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le hhi0] at ht
    have hV₁ : ly - s₁ - t ∈ Set.Icc 0 ly := by
      have h1 : s₁ ≤ max s₁ s₂ := le_max_left _ _
      exact ⟨by linarith [ht.2, h1], by linarith [hs₁.1, ht.1]⟩
    have hV₂ : ly - s₂ - t ∈ Set.Icc 0 ly := by
      have h2 : s₂ ≤ max s₁ s₂ := le_max_right _ _
      exact ⟨by linarith [ht.2, h2], by linarith [hs₂.1, ht.1]⟩
    rw [norm_mul]
    exact mul_le_mul (norm_AAmPoly_le hM0₁ hM1₁ hP₁ hdP₁ hly hlam hV₁)
      (norm_QQmPoly_le hM1₂ hdP₂ hly hρ hρly hε hα hν hβ hw hV₂)
      (norm_nonneg _) (by positivity)
  rw [sub_zero, abs_of_nonneg hhi0] at hint
  unfold U0Pair
  calc ‖∫ t in (0 : ℝ)..(ly - max s₁ s₂),
          AAmPoly P₁ ly (ε + w) (ly - s₁ - t) * QQmPoly P₂ ly ε α ν β w (ly - s₂ - t)‖
      ≤ (M0₁ + M1₁) / ly * (2 * M1₂ / ly) * (ly - max s₁ s₂) := hint
    _ ≤ (M0₁ + M1₁) / ly * (2 * M1₂ / ly) * ly :=
        mul_le_mul_of_nonneg_left hhi_le (by positivity)
    _ = 2 * (M0₁ + M1₁) * M1₂ / ly := by
        field_simp
theorem norm_SSleadMU_le (t₁ : MarkTerm) {P₂ : Polynomial ℝ} {M0₂ M1₂ ρ ly : ℝ}
    (hM0₂ : 0 ≤ M0₂) (hM1₂ : 0 ≤ M1₂)
    (hdP₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P₂.derivative.eval x| ≤ M1₂)
    (hly : 0 < ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) :
    ‖SSleadMU t₁ P₂ ly ε α ν β w‖ ≤ 6 * t₁.weight * (M0₂ + M1₂) / ly := by
  have hint : ‖∫ v in (0 : ℝ)..ly,
      ((1 / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) *
        (exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q P₂ ly ε α ν β w v 0
          - U0Pair t₁.q P₂ ly ε α ν β w v v)‖
      ≤ (1 / ly) * t₁.K0 * (3 * (2 * (t₁.M0 + t₁.M1) * M1₂ / ly)) * |ly - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [Set.uIoc_of_le hly.le] at hv
    have hv_mem : v ∈ Set.Icc 0 ly := ⟨hv.1.le, hv.2⟩
    have htv : v / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hv_mem.1 hly.le, (div_le_one hly).2 hv_mem.2⟩
    have h0 : (0 : ℝ) ∈ Set.Icc 0 ly := ⟨le_rfl, hly.le⟩
    have hU1 := norm_U0Pair_le t₁.M0_nonneg t₁.M1_nonneg hM1₂ t₁.q_bound t₁.dq_bound hdP₂
      hly hρ hρly hε hα hν hβ hw hv_mem h0
    have hU2 := norm_U0Pair_le t₁.M0_nonneg t₁.M1_nonneg hM1₂ t₁.q_bound t₁.dq_bound hdP₂
      hly hρ hρly hε hα hν hβ hw hv_mem hv_mem
    have hE := norm_exp_neg_ew_le_two hρ hρly hε hw hv_mem
    have hdiff : ‖exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q P₂ ly ε α ν β w v 0
        - U0Pair t₁.q P₂ ly ε α ν β w v v‖ ≤ 3 * (2 * (t₁.M0 + t₁.M1) * M1₂ / ly) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have hmul := mul_le_mul hE hU1 (norm_nonneg _) (by norm_num)
      linarith
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly),
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (t₁.kh_bound _ htv) (by positivity))
      hdiff (norm_nonneg _) (mul_nonneg (by positivity) t₁.K0_nonneg)
  rw [sub_zero, abs_of_pos hly] at hint
  unfold SSleadMU
  calc ‖∫ v in (0 : ℝ)..ly,
          ((1 / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) *
            (exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q P₂ ly ε α ν β w v 0
              - U0Pair t₁.q P₂ ly ε α ν β w v v)‖
      ≤ (1 / ly) * t₁.K0 * (3 * (2 * (t₁.M0 + t₁.M1) * M1₂ / ly)) * ly := hint
    _ = 6 * t₁.weight * M1₂ / ly := by
        unfold MarkTerm.weight
        field_simp
        ring
    _ ≤ 6 * t₁.weight * (M0₂ + M1₂) / ly := by
        apply div_le_div_of_nonneg_right _ hly.le
        have := t₁.weight_nonneg
        nlinarith
theorem norm_SSleadUM_le {P₁ : Polynomial ℝ} {M0₁ M1₁ ρ ly : ℝ} (t₂ : MarkTerm)
    (hM0₁ : 0 ≤ M0₁) (hM1₁ : 0 ≤ M1₁)
    (hP₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P₁.eval x| ≤ M0₁)
    (hdP₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P₁.derivative.eval x| ≤ M1₁)
    (hly : 0 < ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) :
    ‖SSleadUM P₁ t₂ ly ε α ν β w‖ ≤ 22 * (M0₁ + M1₁) * t₂.weight / ly := by
  have hint : ‖∫ w' in (0 : ℝ)..ly,
      ((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ) *
        ((1 - BHB.MTP.msh ε α ν β w w') * U0Pair P₁ t₂.q ly ε α ν β w 0 w'
          - U0Pair P₁ t₂.q ly ε α ν β w w' w')‖
      ≤ (1 / ly) * t₂.K0 * (11 * (2 * (M0₁ + M1₁) * t₂.M1 / ly)) * |ly - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun w' hw' => ?_
    rw [Set.uIoc_of_le hly.le] at hw'
    have hw'_mem : w' ∈ Set.Icc 0 ly := ⟨hw'.1.le, hw'.2⟩
    have htw : w' / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hw'_mem.1 hly.le, (div_le_one hly).2 hw'_mem.2⟩
    have h0 : (0 : ℝ) ∈ Set.Icc 0 ly := ⟨le_rfl, hly.le⟩
    have hU1 := norm_U0Pair_le hM0₁ hM1₁ t₂.M1_nonneg hP₁ hdP₁ t₂.dq_bound
      hly hρ hρly hε hα hν hβ hw h0 hw'_mem
    have hU2 := norm_U0Pair_le hM0₁ hM1₁ t₂.M1_nonneg hP₁ hdP₁ t₂.dq_bound
      hly hρ hρly hε hα hν hβ hw hw'_mem hw'_mem
    have hT := norm_one_sub_msh_le_ten hρ hρly hε hα hν hβ hw hw'_mem
    have hdiff : ‖(1 - BHB.MTP.msh ε α ν β w w') * U0Pair P₁ t₂.q ly ε α ν β w 0 w'
        - U0Pair P₁ t₂.q ly ε α ν β w w' w'‖ ≤ 11 * (2 * (M0₁ + M1₁) * t₂.M1 / ly) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have hmul := mul_le_mul hT hU1 (norm_nonneg _) (by norm_num)
      linarith
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly),
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (t₂.kh_bound _ htw) (by positivity))
      hdiff (norm_nonneg _) (mul_nonneg (by positivity) t₂.K0_nonneg)
  rw [sub_zero, abs_of_pos hly] at hint
  unfold SSleadUM
  calc ‖∫ w' in (0 : ℝ)..ly,
          ((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ) *
            ((1 - BHB.MTP.msh ε α ν β w w') * U0Pair P₁ t₂.q ly ε α ν β w 0 w'
              - U0Pair P₁ t₂.q ly ε α ν β w w' w')‖
      ≤ (1 / ly) * t₂.K0 * (11 * (2 * (M0₁ + M1₁) * t₂.M1 / ly)) * ly := hint
    _ = 22 * (M0₁ + M1₁) * (t₂.K0 * t₂.M1) / ly := by
        field_simp
        ring
    _ ≤ 22 * (M0₁ + M1₁) * t₂.weight / ly := by
        unfold MarkTerm.weight
        apply div_le_div_of_nonneg_right _ hly.le
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith [t₂.M0_nonneg]) t₂.K0_nonneg)
          (by linarith)
theorem norm_SSleadMM_le (t₁ t₂ : MarkTerm) {ρ ly : ℝ}
    (hly : 0 < ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) :
    ‖SSleadMM t₁ t₂ ly ε α ν β w‖ ≤ 68 * t₁.weight * t₂.weight / ly := by
  set Ubd : ℝ := 2 * (t₁.M0 + t₁.M1) * t₂.M1 / ly with hUbd_def
  have hUbd0 : 0 ≤ Ubd := by
    rw [hUbd_def]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg t₁.M0_nonneg t₁.M1_nonneg))
      t₂.M1_nonneg) hly.le
  set termA : ℂ := ∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..ly,
      ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
        * exp (-(ε + w) * (v : ℂ)) * (1 - BHB.MTP.msh ε α ν β w w')
        * U0Pair t₁.q t₂.q ly ε α ν β w v w' with htermA
  have hA : ‖termA‖ ≤ 20 * t₁.K0 * t₂.K0 * Ubd := by
    rw [htermA]
    have hout : ‖∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..ly,
        ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
          * exp (-(ε + w) * (v : ℂ)) * (1 - BHB.MTP.msh ε α ν β w w')
          * U0Pair t₁.q t₂.q ly ε α ν β w v w'‖
        ≤ (1 / ly ^ 2) * t₁.K0 * t₂.K0 * 20 * Ubd * ly * |ly - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
      rw [Set.uIoc_of_le hly.le] at hv
      have hv_mem : v ∈ Set.Icc 0 ly := ⟨hv.1.le, hv.2⟩
      have htv : v / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hv_mem.1 hly.le, (div_le_one hly).2 hv_mem.2⟩
      have hin : ‖∫ w' in (0 : ℝ)..ly,
          ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
            * exp (-(ε + w) * (v : ℂ)) * (1 - BHB.MTP.msh ε α ν β w w')
            * U0Pair t₁.q t₂.q ly ε α ν β w v w'‖
          ≤ (1 / ly ^ 2) * t₁.K0 * t₂.K0 * 20 * Ubd * |ly - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun w' hw' => ?_
        rw [Set.uIoc_of_le hly.le] at hw'
        have hw'_mem : w' ∈ Set.Icc 0 ly := ⟨hw'.1.le, hw'.2⟩
        have htw : w' / ly ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hw'_mem.1 hly.le, (div_le_one hly).2 hw'_mem.2⟩
        have hU := norm_U0Pair_le t₁.M0_nonneg t₁.M1_nonneg t₂.M1_nonneg t₁.q_bound t₁.dq_bound
          t₂.dq_bound hly hρ hρly hε hα hν hβ hw hv_mem hw'_mem
        have hE := norm_exp_neg_ew_le_two hρ hρly hε hw hv_mem
        have hT := norm_one_sub_msh_le_ten hρ hρly hε hα hν hβ hw hw'_mem
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
          Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly ^ 2),
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have h12 : (1 / ly ^ 2) * |t₁.kh.eval (v / ly)| * |t₂.kh.eval (w' / ly)|
            ≤ (1 / ly ^ 2) * t₁.K0 * t₂.K0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (t₁.kh_bound _ htv) (by positivity))
            (t₂.kh_bound _ htw) (abs_nonneg _) (mul_nonneg (by positivity) t₁.K0_nonneg)
        have h34 : ‖exp (-(ε + w) * (v : ℂ))‖ * ‖1 - BHB.MTP.msh ε α ν β w w'‖ ≤ 20 := by
          calc _ ≤ 2 * 10 := mul_le_mul hE hT (norm_nonneg _) (by norm_num)
            _ = 20 := by norm_num
        have h1234 : (1 / ly ^ 2) * |t₁.kh.eval (v / ly)| * |t₂.kh.eval (w' / ly)|
              * ‖exp (-(ε + w) * (v : ℂ))‖ * ‖1 - BHB.MTP.msh ε α ν β w w'‖
            ≤ (1 / ly ^ 2) * t₁.K0 * t₂.K0 * 20 := by
          rw [mul_assoc (_ * _ * _)]
          exact mul_le_mul h12 h34 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (mul_nonneg (by positivity) t₁.K0_nonneg) t₂.K0_nonneg)
        exact mul_le_mul h1234 hU (norm_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) t₁.K0_nonneg) t₂.K0_nonneg)
            (by norm_num))
      rwa [sub_zero, abs_of_pos hly] at hin
    rw [sub_zero, abs_of_pos hly] at hout
    refine hout.trans (le_of_eq ?_)
    field_simp
  set termB : ℂ := ∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
      ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
        * (U0Pair t₁.q t₂.q ly ε α ν β w (v + w') (v + w')
            - exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q t₂.q ly ε α ν β w (v + w') w'
            - (1 - BHB.MTP.msh ε α ν β w w') * U0Pair t₁.q t₂.q ly ε α ν β w v (v + w')) with htermB
  have hB : ‖termB‖ ≤ 13 * t₁.K0 * t₂.K0 * Ubd := by
    rw [htermB]
    have hout : ‖∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
        ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
          * (U0Pair t₁.q t₂.q ly ε α ν β w (v + w') (v + w')
              - exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q t₂.q ly ε α ν β w (v + w') w'
              - (1 - BHB.MTP.msh ε α ν β w w') * U0Pair t₁.q t₂.q ly ε α ν β w v (v + w'))‖
        ≤ (1 / ly ^ 2) * t₁.K0 * t₂.K0 * (13 * Ubd) * ly * |ly - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
      rw [Set.uIoc_of_le hly.le] at hv
      have hv_mem : v ∈ Set.Icc 0 ly := ⟨hv.1.le, hv.2⟩
      have htv : v / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hv_mem.1 hly.le, (div_le_one hly).2 hv_mem.2⟩
      have hhi : 0 ≤ ly - v := by linarith [hv_mem.2]
      have hin : ‖∫ w' in (0 : ℝ)..(ly - v),
          ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
            * (U0Pair t₁.q t₂.q ly ε α ν β w (v + w') (v + w')
                - exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q t₂.q ly ε α ν β w (v + w') w'
                - (1 - BHB.MTP.msh ε α ν β w w') * U0Pair t₁.q t₂.q ly ε α ν β w v (v + w'))‖
          ≤ (1 / ly ^ 2) * t₁.K0 * t₂.K0 * (13 * Ubd) * |(ly - v) - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun w' hw' => ?_
        rw [Set.uIoc_of_le hhi] at hw'
        have hw'_mem : w' ∈ Set.Icc 0 ly := ⟨hw'.1.le, by linarith [hw'.2, hv_mem.1]⟩
        have hvw_mem : v + w' ∈ Set.Icc 0 ly := ⟨by linarith [hv_mem.1, hw'.1], by linarith [hw'.2]⟩
        have htw : w' / ly ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hw'_mem.1 hly.le, (div_le_one hly).2 hw'_mem.2⟩
        have hU1 := norm_U0Pair_le t₁.M0_nonneg t₁.M1_nonneg t₂.M1_nonneg t₁.q_bound t₁.dq_bound
          t₂.dq_bound hly hρ hρly hε hα hν hβ hw hvw_mem hvw_mem
        have hU2 := norm_U0Pair_le t₁.M0_nonneg t₁.M1_nonneg t₂.M1_nonneg t₁.q_bound t₁.dq_bound
          t₂.dq_bound hly hρ hρly hε hα hν hβ hw hvw_mem hw'_mem
        have hU3 := norm_U0Pair_le t₁.M0_nonneg t₁.M1_nonneg t₂.M1_nonneg t₁.q_bound t₁.dq_bound
          t₂.dq_bound hly hρ hρly hε hα hν hβ hw hv_mem hvw_mem
        have hE := norm_exp_neg_ew_le_two hρ hρly hε hw hv_mem
        have hT := norm_one_sub_msh_le_ten hρ hρly hε hα hν hβ hw hw'_mem
        have hbr : ‖U0Pair t₁.q t₂.q ly ε α ν β w (v + w') (v + w')
            - exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q t₂.q ly ε α ν β w (v + w') w'
            - (1 - BHB.MTP.msh ε α ν β w w') * U0Pair t₁.q t₂.q ly ε α ν β w v (v + w')‖
            ≤ 13 * Ubd := by
          refine (norm_sub_le _ _).trans ?_
          have h12 : ‖U0Pair t₁.q t₂.q ly ε α ν β w (v + w') (v + w')
              - exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q t₂.q ly ε α ν β w (v + w') w'‖
              ≤ 3 * Ubd := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul]
            have hm := mul_le_mul hE hU2 (norm_nonneg _) (by norm_num)
            linarith
          rw [norm_mul]
          have hm3 := mul_le_mul hT hU3 (norm_nonneg _) (by norm_num)
          linarith
        rw [norm_mul, norm_mul, norm_mul,
          Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly ^ 2),
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have h12 : (1 / ly ^ 2) * |t₁.kh.eval (v / ly)| * |t₂.kh.eval (w' / ly)|
            ≤ (1 / ly ^ 2) * t₁.K0 * t₂.K0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (t₁.kh_bound _ htv) (by positivity))
            (t₂.kh_bound _ htw) (abs_nonneg _) (mul_nonneg (by positivity) t₁.K0_nonneg)
        exact mul_le_mul h12 hbr (norm_nonneg _)
          (mul_nonneg (mul_nonneg (by positivity) t₁.K0_nonneg) t₂.K0_nonneg)
      rw [sub_zero, abs_of_nonneg hhi] at hin
      exact hin.trans (mul_le_mul_of_nonneg_left (by linarith [hv_mem.1])
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) t₁.K0_nonneg) t₂.K0_nonneg)
          (mul_nonneg (by norm_num) hUbd0)))
    rw [sub_zero, abs_of_pos hly] at hout
    refine hout.trans (le_of_eq ?_)
    field_simp
  set termD : ℂ := ∫ v in (0 : ℝ)..ly,
      ((1 / ly : ℝ) : ℂ) * ((v / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ)
        * ((t₂.kh.eval (v / ly) : ℝ) : ℂ)
        * U0Pair t₁.q t₂.q ly ε α ν β w v v with htermD
  have hD : ‖termD‖ ≤ t₁.K0 * t₂.K0 * Ubd := by
    rw [htermD]
    have hout : ‖∫ v in (0 : ℝ)..ly,
        ((1 / ly : ℝ) : ℂ) * ((v / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ)
          * ((t₂.kh.eval (v / ly) : ℝ) : ℂ)
          * U0Pair t₁.q t₂.q ly ε α ν β w v v‖
        ≤ (1 / ly) * t₁.K0 * t₂.K0 * Ubd * |ly - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
      rw [Set.uIoc_of_le hly.le] at hv
      have hv_mem : v ∈ Set.Icc 0 ly := ⟨hv.1.le, hv.2⟩
      have htv : v / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hv_mem.1 hly.le, (div_le_one hly).2 hv_mem.2⟩
      have hU := norm_U0Pair_le t₁.M0_nonneg t₁.M1_nonneg t₂.M1_nonneg t₁.q_bound t₁.dq_bound
        t₂.dq_bound hly hρ hρly hε hα hν hβ hw hv_mem hv_mem
      rw [norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly),
        Complex.norm_of_nonneg htv.1, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have h0 : (1 / ly) * (v / ly) ≤ 1 / ly := by
        calc (1 / ly) * (v / ly) ≤ (1 / ly) * 1 := mul_le_mul_of_nonneg_left htv.2 (by positivity)
          _ = 1 / ly := mul_one _
      have h1 : (1 / ly) * (v / ly) * |t₁.kh.eval (v / ly)| * |t₂.kh.eval (v / ly)|
          ≤ (1 / ly) * t₁.K0 * t₂.K0 :=
        mul_le_mul (mul_le_mul h0 (t₁.kh_bound _ htv) (abs_nonneg _) (by positivity))
          (t₂.kh_bound _ htv) (abs_nonneg _) (mul_nonneg (by positivity) t₁.K0_nonneg)
      exact mul_le_mul h1 hU (norm_nonneg _)
        (mul_nonneg (mul_nonneg (by positivity) t₁.K0_nonneg) t₂.K0_nonneg)
    rw [sub_zero, abs_of_pos hly] at hout
    refine hout.trans (le_of_eq ?_)
    field_simp
  have hsum : ‖termA + termB + termD‖ ≤ 34 * (t₁.K0 * t₂.K0 * Ubd) := by
    have h1 := norm_add_le (termA + termB) termD
    have h2 := norm_add_le termA termB
    linarith
  have hEq : SSleadMM t₁ t₂ ly ε α ν β w = termA + termB + termD := rfl
  rw [hEq]
  calc ‖termA + termB + termD‖ ≤ 34 * (t₁.K0 * t₂.K0 * Ubd) := hsum
    _ = 68 * t₁.weight * (t₂.K0 * t₂.M1) / ly := by
        rw [hUbd_def]
        unfold MarkTerm.weight
        ring
    _ ≤ 68 * t₁.weight * t₂.weight / ly := by
        apply div_le_div_of_nonneg_right _ hly.le
        have hle : t₂.K0 * t₂.M1 ≤ t₂.weight := by
          unfold MarkTerm.weight
          nlinarith [t₂.K0_nonneg, t₂.M0_nonneg]
        exact mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num) t₁.weight_nonneg)
theorem norm_list_sum_le : ∀ l : List ℂ, ‖l.sum‖ ≤ (l.map norm).sum
  | [] => by simp
  | a :: as => by
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le a as.sum).trans (add_le_add le_rfl (norm_list_sum_le as))
theorem list_sum_map_mul_const {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring
theorem list_sum_map_const_mul {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring
theorem norm_SSleadMarked_le (g : MarkedTap) {ρ ly : ℝ} (hly : 1 ≤ ly) (hρ : 0 < ρ)
    (hρly : ρ * ly ≤ 1 / 100) {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ)
    (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    ‖SSleadMarked g ly ε α ν β w‖ ≤ 6 / ly := by
  have hly0 : 0 < ly := by linarith
  set a : ℝ := g.fM0 + g.fM1 with ha_def
  set b : ℝ := (g.marks.map MarkTerm.weight).sum with hb_def
  have ha0 : 0 ≤ a := add_nonneg g.fM0_nonneg g.fM1_nonneg
  have hb0 : 0 ≤ b := list_sum_map_nonneg g.marks _ fun t _ => t.weight_nonneg
  have h0 : (0 : ℝ) ∈ Set.Icc 0 ly := ⟨le_rfl, hly0.le⟩
  have hUU : ‖U0Pair g.f g.f ly ε α ν β w 0 0‖ ≤ 2 * a ^ 2 / ly := by
    have h := norm_U0Pair_le g.fM0_nonneg g.fM1_nonneg g.fM1_nonneg g.f_bound g.df_bound g.df_bound
      hly0 hρ hρly hε hα hν hβ hw h0 h0
    refine h.trans (div_le_div_of_nonneg_right ?_ hly0.le)
    rw [ha_def]
    nlinarith [g.fM0_nonneg, g.fM1_nonneg]
  have hMU : ‖(g.marks.map fun t₁ => SSleadMU t₁ g.f ly ε α ν β w).sum‖ ≤ 6 * b * a / ly := by
    refine (norm_list_sum_le _).trans ?_
    rw [List.map_map]
    refine (list_sum_map_le g.marks _ (fun t₁ => t₁.weight * (6 * a / ly)) fun t₁ _ => ?_).trans ?_
    · dsimp only [Function.comp_apply]
      have h := norm_SSleadMU_le t₁ g.fM0_nonneg g.fM1_nonneg g.df_bound hly0 hρ hρly hε hα hν hβ hw
      linarith [show 6 * t₁.weight * a / ly = t₁.weight * (6 * a / ly) by ring]
    · rw [list_sum_map_mul_const]
      linarith [show b * (6 * a / ly) = 6 * b * a / ly by ring]
  have hUM : ‖(g.marks.map fun t₂ => SSleadUM g.f t₂ ly ε α ν β w).sum‖ ≤ 22 * a * b / ly := by
    refine (norm_list_sum_le _).trans ?_
    rw [List.map_map]
    refine (list_sum_map_le g.marks _ (fun t₂ => (22 * a / ly) * t₂.weight) fun t₂ _ => ?_).trans ?_
    · dsimp only [Function.comp_apply]
      have h := norm_SSleadUM_le t₂ g.fM0_nonneg g.fM1_nonneg g.f_bound g.df_bound hly0 hρ hρly
        hε hα hν hβ hw
      linarith [show 22 * a * t₂.weight / ly = (22 * a / ly) * t₂.weight by ring]
    · rw [list_sum_map_const_mul]
      linarith [show 22 * a / ly * b = 22 * a * b / ly by ring]
  have hMM : ‖(g.marks.map fun t₁ => (g.marks.map fun t₂ => SSleadMM t₁ t₂ ly ε α ν β w).sum).sum‖
      ≤ 68 * b ^ 2 / ly := by
    refine (norm_list_sum_le _).trans ?_
    rw [List.map_map]
    refine (list_sum_map_le g.marks _ (fun t₁ => t₁.weight * (68 * b / ly)) fun t₁ _ => ?_).trans ?_
    · dsimp only [Function.comp_apply]
      refine (norm_list_sum_le _).trans ?_
      rw [List.map_map]
      refine (list_sum_map_le g.marks _ (fun t₂ => (68 * t₁.weight / ly) * t₂.weight) fun t₂ _ => ?_).trans ?_
      · dsimp only [Function.comp_apply]
        have h := norm_SSleadMM_le t₁ t₂ hly0 hρ hρly hε hα hν hβ hw
        linarith [show 68 * t₁.weight * t₂.weight / ly = 68 * t₁.weight / ly * t₂.weight by ring]
      · rw [list_sum_map_const_mul]
        linarith [show 68 * t₁.weight / ly * b = t₁.weight * (68 * b / ly) by ring]
    · rw [list_sum_map_mul_const]
      linarith [show b * (68 * b / ly) = 68 * b ^ 2 / ly by ring]
  have hquad : 2 * a ^ 2 + 28 * a * b + 68 * b ^ 2 ≤ 6 := by
    have hnorm : a + 6 * b ≤ 1 := g.norm_le
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha0 hb0, sq_nonneg (a + 6 * b - 1)]
  unfold SSleadMarked
  have htri : ‖U0Pair g.f g.f ly ε α ν β w 0 0
      + (g.marks.map fun t₁ => SSleadMU t₁ g.f ly ε α ν β w).sum
      + (g.marks.map fun t₂ => SSleadUM g.f t₂ ly ε α ν β w).sum
      + (g.marks.map fun t₁ => (g.marks.map fun t₂ => SSleadMM t₁ t₂ ly ε α ν β w).sum).sum‖
      ≤ (2 * a ^ 2 + 28 * a * b + 68 * b ^ 2) / ly := by
    have t1 := norm_add_le
      (U0Pair g.f g.f ly ε α ν β w 0 0
        + (g.marks.map fun t₁ => SSleadMU t₁ g.f ly ε α ν β w).sum
        + (g.marks.map fun t₂ => SSleadUM g.f t₂ ly ε α ν β w).sum)
      ((g.marks.map fun t₁ => (g.marks.map fun t₂ => SSleadMM t₁ t₂ ly ε α ν β w).sum).sum)
    have t2 := norm_add_le
      (U0Pair g.f g.f ly ε α ν β w 0 0
        + (g.marks.map fun t₁ => SSleadMU t₁ g.f ly ε α ν β w).sum)
      ((g.marks.map fun t₂ => SSleadUM g.f t₂ ly ε α ν β w).sum)
    have t3 := norm_add_le
      (U0Pair g.f g.f ly ε α ν β w 0 0)
      ((g.marks.map fun t₁ => SSleadMU t₁ g.f ly ε α ν β w).sum)
    have e : 2 * a ^ 2 / ly + 6 * b * a / ly + 22 * a * b / ly + 68 * b ^ 2 / ly
        = (2 * a ^ 2 + 28 * a * b + 68 * b ^ 2) / ly := by ring
    linarith
  exact htri.trans (div_le_div_of_nonneg_right hquad hly0.le)
private abbrev Params5 := ℂ × ℂ × ℂ × ℂ × ℂ
theorem continuous_msh_joint :
    Continuous (fun p : Params5 × ℝ =>
      BHB.MTP.msh p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2) := by
  unfold BHB.MTP.msh
  fun_prop
theorem continuous_AAmPoly_joint (P : Polynomial ℝ) (ly : ℝ) :
    Continuous (fun p : Params5 × ℝ =>
      AAmPoly P ly (p.1.1 + p.1.2.2.2.2) p.2) := by
  unfold AAmPoly
  have h1 : Continuous (fun p : Params5 × ℝ => P.derivative.eval (p.2 / ly)) :=
    P.derivative.continuous.comp (continuous_snd.div_const ly)
  have h2 : Continuous (fun p : Params5 × ℝ => P.eval (p.2 / ly)) :=
    P.continuous.comp (continuous_snd.div_const ly)
  exact (Complex.continuous_ofReal.comp (h1.div_const ly)).add
    ((continuous_fst.fst.add continuous_fst.snd.snd.snd.snd).mul (Complex.continuous_ofReal.comp h2))
theorem continuous_QQmPoly_joint (P : Polynomial ℝ) (ly : ℝ) :
    Continuous (fun p : Params5 × ℝ =>
      QQmPoly P ly p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2) := by
  have hf : Continuous (Function.uncurry (fun (p : Params5 × ℝ) (s : ℝ) =>
      ((P.derivative.eval ((p.2 - s) / ly) : ℝ) : ℂ)
        * BHB.MTP.Dker p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 s)) := by
    have h1 : Continuous (fun q : (Params5 × ℝ) × ℝ =>
        ((P.derivative.eval ((q.1.2 - q.2) / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (P.derivative.continuous.comp (by fun_prop))
    have hg : Continuous (fun q : (Params5 × ℝ) × ℝ => ((q.1.1, q.2) : Params5 × ℝ)) := by fun_prop
    have h2 := BHB.MTP.continuous_Dker_joint.comp hg
    exact h1.mul h2
  have hI : Continuous (fun p : Params5 × ℝ =>
      ∫ s in (0 : ℝ)..p.2,
        ((P.derivative.eval ((p.2 - s) / ly) : ℝ) : ℂ)
          * BHB.MTP.Dker p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_snd
  have h0 : Continuous (fun p : Params5 × ℝ => ((P.derivative.eval (p.2 / ly) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (P.derivative.continuous.comp (continuous_snd.div_const ly))
  exact continuous_const.mul (h0.add hI)
theorem continuous_U0Pair_joint (P₁ P₂ : Polynomial ℝ) (ly : ℝ) :
    Continuous (fun q : Params5 × ℝ × ℝ =>
      U0Pair P₁ P₂ ly q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2.1 q.2.2) := by
  have hf : Continuous (Function.uncurry (fun (q : Params5 × ℝ × ℝ) (t : ℝ) =>
      AAmPoly P₁ ly (q.1.1 + q.1.2.2.2.2) (ly - q.2.1 - t)
        * QQmPoly P₂ ly q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 (ly - q.2.2 - t))) := by
    have h1 := (continuous_AAmPoly_joint P₁ ly).comp
      (show Continuous (fun p : (Params5 × ℝ × ℝ) × ℝ => (p.1.1, ly - p.1.2.1 - p.2)) by fun_prop)
    have h2 := (continuous_QQmPoly_joint P₂ ly).comp
      (show Continuous (fun p : (Params5 × ℝ × ℝ) × ℝ => (p.1.1, ly - p.1.2.2 - p.2)) by fun_prop)
    exact h1.mul h2
  have hb : Continuous (fun q : Params5 × ℝ × ℝ => ly - max q.2.1 q.2.2) :=
    continuous_const.sub ((continuous_fst.comp continuous_snd).max (continuous_snd.comp continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf hb
theorem continuous_SSleadMU (t₁ : MarkTerm) (P₂ : Polynomial ℝ) (ly : ℝ) :
    Continuous (fun x : Params5 =>
      SSleadMU t₁ P₂ ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  have hU1 := (continuous_U0Pair_joint t₁.q P₂ ly).comp
    (show Continuous (fun p : Params5 × ℝ => (p.1, p.2, (0 : ℝ))) by fun_prop)
  have hU2 := (continuous_U0Pair_joint t₁.q P₂ ly).comp
    (show Continuous (fun p : Params5 × ℝ => (p.1, p.2, p.2)) by fun_prop)
  have hkh : Continuous (fun p : Params5 × ℝ => ((t₁.kh.eval (p.2 / ly) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (t₁.kh.continuous.comp (continuous_snd.div_const ly))
  have hE : Continuous (fun p : Params5 × ℝ => exp (-(p.1.1 + p.1.2.2.2.2) * (p.2 : ℂ))) := by
    fun_prop
  have hf : Continuous (Function.uncurry (fun (x : Params5) (v : ℝ) =>
      ((1 / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) *
        (exp (-(x.1 + x.2.2.2.2) * (v : ℂ))
            * U0Pair t₁.q P₂ ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 v 0
          - U0Pair t₁.q P₂ ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 v v))) :=
    (continuous_const.mul hkh).mul ((hE.mul hU1).sub hU2)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 ly
theorem continuous_SSleadUM (P₁ : Polynomial ℝ) (t₂ : MarkTerm) (ly : ℝ) :
    Continuous (fun x : Params5 =>
      SSleadUM P₁ t₂ ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  have hU1 := (continuous_U0Pair_joint P₁ t₂.q ly).comp
    (show Continuous (fun p : Params5 × ℝ => (p.1, (0 : ℝ), p.2)) by fun_prop)
  have hU2 := (continuous_U0Pair_joint P₁ t₂.q ly).comp
    (show Continuous (fun p : Params5 × ℝ => (p.1, p.2, p.2)) by fun_prop)
  have hkh : Continuous (fun p : Params5 × ℝ => ((t₂.kh.eval (p.2 / ly) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (t₂.kh.continuous.comp (continuous_snd.div_const ly))
  have hT : Continuous (fun p : Params5 × ℝ =>
      1 - BHB.MTP.msh p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2) :=
    continuous_const.sub continuous_msh_joint
  have hf : Continuous (Function.uncurry (fun (x : Params5) (w' : ℝ) =>
      ((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ) *
        ((1 - BHB.MTP.msh x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 w')
            * U0Pair P₁ t₂.q ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 0 w'
          - U0Pair P₁ t₂.q ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 w' w'))) :=
    (continuous_const.mul hkh).mul ((hT.mul hU1).sub hU2)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 ly
theorem continuous_SSleadMM (t₁ t₂ : MarkTerm) (ly : ℝ) :
    Continuous (fun x : Params5 =>
      SSleadMM t₁ t₂ ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  have hA_in : Continuous (Function.uncurry (fun (p : Params5 × ℝ) (w' : ℝ) =>
      ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (p.2 / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
        * exp (-(p.1.1 + p.1.2.2.2.2) * (p.2 : ℂ))
        * (1 - BHB.MTP.msh p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 w')
        * U0Pair t₁.q t₂.q ly p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2 w')) := by
    have hk1 : Continuous (fun q : (Params5 × ℝ) × ℝ => ((t₁.kh.eval (q.1.2 / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (t₁.kh.continuous.comp (by fun_prop))
    have hk2 : Continuous (fun q : (Params5 × ℝ) × ℝ => ((t₂.kh.eval (q.2 / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (t₂.kh.continuous.comp (by fun_prop))
    have hE : Continuous (fun q : (Params5 × ℝ) × ℝ =>
        exp (-(q.1.1.1 + q.1.1.2.2.2.2) * (q.1.2 : ℂ))) := by fun_prop
    have hT : Continuous (fun q : (Params5 × ℝ) × ℝ =>
        1 - BHB.MTP.msh q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2 q.2) :=
      continuous_const.sub (continuous_msh_joint.comp
        (show Continuous (fun q : (Params5 × ℝ) × ℝ => (q.1.1, q.2)) by fun_prop))
    have hU := (continuous_U0Pair_joint t₁.q t₂.q ly).comp
      (show Continuous (fun q : (Params5 × ℝ) × ℝ => (q.1.1, q.1.2, q.2)) by fun_prop)
    exact ((((continuous_const.mul hk1).mul hk2).mul hE).mul hT).mul hU
  have hA : Continuous (fun x : Params5 =>
      ∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..ly,
        ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
          * exp (-(x.1 + x.2.2.2.2) * (v : ℂ))
          * (1 - BHB.MTP.msh x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 w')
          * U0Pair t₁.q t₂.q ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 v w') :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hA_in 0 ly) 0 ly
  have hB_in : Continuous (Function.uncurry (fun (p : Params5 × ℝ) (w' : ℝ) =>
      ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (p.2 / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
        * (U0Pair t₁.q t₂.q ly p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 (p.2 + w') (p.2 + w')
            - exp (-(p.1.1 + p.1.2.2.2.2) * (p.2 : ℂ))
                * U0Pair t₁.q t₂.q ly p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 (p.2 + w') w'
            - (1 - BHB.MTP.msh p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 w')
                * U0Pair t₁.q t₂.q ly p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2 (p.2 + w')))) := by
    have hk1 : Continuous (fun q : (Params5 × ℝ) × ℝ => ((t₁.kh.eval (q.1.2 / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (t₁.kh.continuous.comp (by fun_prop))
    have hk2 : Continuous (fun q : (Params5 × ℝ) × ℝ => ((t₂.kh.eval (q.2 / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (t₂.kh.continuous.comp (by fun_prop))
    have hE : Continuous (fun q : (Params5 × ℝ) × ℝ =>
        exp (-(q.1.1.1 + q.1.1.2.2.2.2) * (q.1.2 : ℂ))) := by fun_prop
    have hT : Continuous (fun q : (Params5 × ℝ) × ℝ =>
        1 - BHB.MTP.msh q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2 q.2) :=
      continuous_const.sub (continuous_msh_joint.comp
        (show Continuous (fun q : (Params5 × ℝ) × ℝ => (q.1.1, q.2)) by fun_prop))
    have hU1 := (continuous_U0Pair_joint t₁.q t₂.q ly).comp
      (show Continuous (fun q : (Params5 × ℝ) × ℝ => (q.1.1, q.1.2 + q.2, q.1.2 + q.2)) by fun_prop)
    have hU2 := (continuous_U0Pair_joint t₁.q t₂.q ly).comp
      (show Continuous (fun q : (Params5 × ℝ) × ℝ => (q.1.1, q.1.2 + q.2, q.2)) by fun_prop)
    have hU3 := (continuous_U0Pair_joint t₁.q t₂.q ly).comp
      (show Continuous (fun q : (Params5 × ℝ) × ℝ => (q.1.1, q.1.2, q.1.2 + q.2)) by fun_prop)
    exact ((continuous_const.mul hk1).mul hk2).mul ((hU1.sub (hE.mul hU2)).sub (hT.mul hU3))
  have hB : Continuous (fun x : Params5 =>
      ∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
        ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
          * (U0Pair t₁.q t₂.q ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (v + w') (v + w')
              - exp (-(x.1 + x.2.2.2.2) * (v : ℂ))
                  * U0Pair t₁.q t₂.q ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (v + w') w'
              - (1 - BHB.MTP.msh x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 w')
                  * U0Pair t₁.q t₂.q ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 v (v + w'))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hB_in
        (continuous_const.sub continuous_snd)) 0 ly
  have hD_in : Continuous (Function.uncurry (fun (x : Params5) (v : ℝ) =>
      ((1 / ly : ℝ) : ℂ) * ((v / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ)
        * ((t₂.kh.eval (v / ly) : ℝ) : ℂ)
        * U0Pair t₁.q t₂.q ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 v v)) := by
    have hv : Continuous (fun p : Params5 × ℝ => ((p.2 / ly : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_snd.div_const ly)
    have hk1 : Continuous (fun p : Params5 × ℝ => ((t₁.kh.eval (p.2 / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (t₁.kh.continuous.comp (continuous_snd.div_const ly))
    have hk2 : Continuous (fun p : Params5 × ℝ => ((t₂.kh.eval (p.2 / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (t₂.kh.continuous.comp (continuous_snd.div_const ly))
    have hU := (continuous_U0Pair_joint t₁.q t₂.q ly).comp
      (show Continuous (fun p : Params5 × ℝ => (p.1, p.2, p.2)) by fun_prop)
    exact (((continuous_const.mul hv).mul hk1).mul hk2).mul hU
  have hD : Continuous (fun x : Params5 =>
      ∫ v in (0 : ℝ)..ly,
        ((1 / ly : ℝ) : ℂ) * ((v / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ)
          * ((t₂.kh.eval (v / ly) : ℝ) : ℂ)
          * U0Pair t₁.q t₂.q ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 v v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hD_in 0 ly
  exact (hA.add hB).add hD
theorem continuous_list_sum {α β : Type*} [TopologicalSpace α]
    (l : List β) (F : β → α → ℂ) (hF : ∀ b ∈ l, Continuous (F b)) :
    Continuous (fun x => (l.map fun b => F b x).sum) := by
  induction l with
  | nil => simp; exact continuous_const
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hF a (by simp)).add (ih fun b hb => hF b (by simp [hb]))
theorem continuous_SSleadMarked (g : MarkedTap) (ly : ℝ) :
    Continuous (fun x : ℂ × ℂ × ℂ × ℂ × ℂ =>
      SSleadMarked g ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold SSleadMarked
  have hUU_aux := (continuous_U0Pair_joint g.f g.f ly).comp
    (show Continuous (fun x : Params5 => (x, (0 : ℝ), (0 : ℝ))) by fun_prop)
  have hUU_eq : ((fun q : Params5 × ℝ × ℝ =>
        U0Pair g.f g.f ly q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2.1 q.2.2) ∘
        (fun x : Params5 => (x, (0 : ℝ), (0 : ℝ))))
      = fun x : Params5 => U0Pair g.f g.f ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 0 0 :=
    funext fun _ => rfl
  rw [hUU_eq] at hUU_aux
  have hUU := hUU_aux
  have hMU := continuous_list_sum (α := Params5) g.marks
    (fun t₁ (x : Params5) => SSleadMU t₁ g.f ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (fun t₁ _ => continuous_SSleadMU t₁ g.f ly)
  have hUM := continuous_list_sum (α := Params5) g.marks
    (fun t₂ (x : Params5) => SSleadUM g.f t₂ ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (fun t₂ _ => continuous_SSleadUM g.f t₂ ly)
  have hMM := continuous_list_sum (α := Params5) g.marks
    (fun t₁ (x : Params5) =>
      (g.marks.map fun t₂ => SSleadMM t₁ t₂ ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).sum)
    (fun t₁ _ => continuous_list_sum (α := Params5) g.marks
      (fun t₂ (x : Params5) => SSleadMM t₁ t₂ ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (fun t₂ _ => continuous_SSleadMM t₁ t₂ ly))
  exact ((hUU.add hMU).add hUM).add hMM
end Distinct67.MarkedGram
end
end Src_MarkedTap
section Src_MarkedTransport

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
set_option Elab.async false
open Distinct67.MarkedGram
mk_def BHB.bcoef := fun g θ T k => bMarked g (BHB.ymol θ T) k
mk_def BHB.MTP.SS := fun g y ε α ν β w =>
  ∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
    ((bMarked g y k₁ * bMarked g y k₂ : ℝ) : ℂ) *
      ((k₁ : ℂ) ^ (-1 - (ε + w)) * (k₂ : ℂ) ^ (ε + w)
        * BHB.MTP.Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε))
mk_def BHB.MTP.SSlead := fun g ly ε α ν β w => SSleadMarked g ly ε α ν β w
mk_theorem BHB.Red.abs_bcoef_le_one :=
  fun g _ _ _ _ _ hk => abs_bMarked_le_one_of_mem_Krange g hk
mk_theorem BHB.Arith.Asm.abs_bcoef_le_one :=
  fun g _ _ _ hk => abs_bMarked_le_one_of_mem_Krange g hk
mk_theorem BHB.MTP.SK.abs_bcoef_le_one :=
  fun g _ _ _ hk => abs_bMarked_le_one_of_mem_Krange g hk
mk_theorem BHB.MTP.continuous_SSlead :=
  fun g ly => continuous_SSleadMarked g ly
mk_theorem BHB.MTP.norm_SSlead_le :=
  fun g _ _ hly hρ hρly _ _ _ _ _ hε hα hν hβ hw =>
    norm_SSleadMarked_le g hly hρ hρly hε hα hν hβ hw
mk_theorem BHB.MTP.SK.sum_Gk := fun g h θ T hT α ν β ww ε => by
  unfold Distinct67.MarkedGram.MK.BHB.MTP.SS
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
  have h1 := (BHB.MTP.SK.mem_Krange_real hk₁).1
  have h2 := (BHB.MTP.SK.mem_Krange_real hk₂).1
  have hid := BHB.MTP.cpow_identity hT h1 h2 ε ww
  have hc : ((bMarked g (BHB.ymol θ T) k₁ * bMarked g (BHB.ymol θ T) k₂ / k₂ : ℝ) : ℂ)
      = ((bMarked g (BHB.ymol θ T) k₁ * bMarked g (BHB.ymol θ T) k₂ : ℝ) : ℂ) * (1 / (k₂ : ℂ)) := by
    push_cast
    ring
  unfold Distinct67.MarkedGram.MK.BHB.MTP.SK.Gk Distinct67.MarkedGram.MK.BHB.bcoef BHB.MTP.PhiT
  rw [hc]
  linear_combination (((bMarked g (BHB.ymol θ T) k₁ * bMarked g (BHB.ymol θ T) k₂ : ℝ) : ℂ)
    * BHB.MTP.Ht h (1 + ε) * BHB.MTP.Zsh α ν β (1 + ε)
    * BHB.MTP.Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε)) * hid
mk_theorem BHB.MTP.ZN.differentiableAt_SS := fun g y ε α ν β w h3 => by
  unfold Distinct67.MarkedGram.MK.BHB.MTP.SS
  apply DifferentiableAt.fun_sum
  intro k₁ hk₁
  apply DifferentiableAt.fun_sum
  intro k₂ hk₂
  have hk₁0 : (k₁ : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hk₁).1
    exact_mod_cast (show k₁ ≠ 0 by omega)
  have hk₂0 : (k₂ : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hk₂).1
    exact_mod_cast (show k₂ ≠ 0 by omega)
  have d1 : DifferentiableAt ℂ (fun ε : ℂ => (k₁ : ℂ) ^ (-1 - (ε + w))) ε :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hk₁0)
  have d2 : DifferentiableAt ℂ (fun ε : ℂ => (k₂ : ℂ) ^ (ε + w)) ε :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hk₂0)
  have h3' : 0 < ((1 + ε) + ν).re := h3
  have d3 : DifferentiableAt ℂ (fun ε : ℂ => BHB.MTP.Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε)) ε :=
    DifferentiableAt.comp (g := BHB.MTP.Thq α ν β (k₂ / Nat.gcd k₁ k₂)) (f := fun ε : ℂ => 1 + ε) ε
      (BHB.MTP.ZN.differentiableAt_Thq _ h3') (by fun_prop)
  exact (differentiableAt_const _).fun_mul ((d1.fun_mul d2).fun_mul d3)
#mk_transport
  BHB.S2_reduction
  BHB.Red.summable_S2
  BHB.PrimeLin_sub_MainP
  BHB.M2.M2inf_sub_M2pred_le
  BHB.M2.BrSum_eq
  BHB.M2.M2pred_eq_integral
  BHB.M2.integrable_H0_BrSum
  BHB.M2.Dsum_eq_Smono
  BHB.MTP.MainP_eq_DDc
  BHB.MTP.polyCont_MainPsh
  BHB.MTP.sum_sqInt_eq_JJ
  BHB.MTP.polyCont_JJlead
  BHB.MTP.continuousOn_Glead_kernel
  BHB.MTP.continuousOn_JJ_integrand
  BHB.MTP.continuousOn_JJlead_integrand
mk_theorem BHB.MTP.MainPsh_approx := fun g hRH w θ hθ hθ' => by
  have hη0 : 0 < min (1 / 8 : ℝ) ((1 / 2 - θ) / 4) := lt_min (by norm_num) (by linarith)
  have hη8 : min (1 / 8 : ℝ) ((1 / 2 - θ) / 4) ≤ 1 / 8 := min_le_left _ _
  have hηθ : min (1 / 8 : ℝ) ((1 / 2 - θ) / 4) ≤ (1 / 2 - θ) / 4 := min_le_right _ _
  generalize min (1 / 8 : ℝ) ((1 / 2 - θ) / 4) = η at hη0 hη8 hηθ
  obtain ⟨C₁, hC₁, htw⟩ := BHB.MTP.twisted_sum hRH w hη0 hη8
  obtain ⟨C₂, hC₂⟩ := BHB.MTP.sum_error_le 40 hθ (by linarith) hη0
  obtain ⟨T₁, hJJ⟩ := Distinct67.MarkedGram.MK.BHB.MTP.sum_sqInt_eq_JJ g hRH w hθ hθ'
  refine ⟨2 * (3 * C₁ * max C₂ 0), η, max (max T₁ 40) (Real.exp (2 / (25 * η))), hη0, ?_⟩
  intro T hT α ν β ww hα hν hβ hww
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT40 : (40 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTe : Real.exp (2 / (25 * η)) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hTone : 1 < T := by linarith
  have hL : 2 / (25 * η) ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hTe
  have hLpos : 0 < Real.log T := Real.log_pos hTone
  have hρ : 0 < BHB.MTP.rhoT T := BHB.MTP.rhoT_pos hTone
  have hρη : BHB.MTP.rhoT T ≤ η / 4 := by
    unfold BHB.MTP.rhoT
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hL
    nlinarith
  have hD : Distinct67.MarkedGram.MK.BHB.MTP.MainPsh g w.h θ T α ν β ww
        - (-2) * (((T / (2 * π) : ℝ) : ℂ) * Distinct67.MarkedGram.MK.BHB.MTP.JJ g w.h θ T α ν β ww)
      = (-2) * ∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T,
          ((Distinct67.MarkedGram.MK.BHB.bcoef g θ T k₁
            * Distinct67.MarkedGram.MK.BHB.bcoef g θ T k₂ / k₂ : ℝ) : ℂ)
          * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
            ((∑' M : ℕ, BHB.MTP.ash α ν β M *
                ((BHB.rmean k₂ (M * k₁)
                  * BHB.MT.Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ))
              - (2 * π * I)⁻¹ * BHB.MTP.sqInt (4 * BHB.MTP.rhoT T) (fun ε =>
                BHB.MTP.PhiT w.h (k₂ / Nat.gcd k₁ k₂)
                  ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε)))) := by
    rw [← hJJ T hT1 α ν β ww hα hν hβ hww]
    unfold Distinct67.MarkedGram.MK.BHB.MTP.MainPsh
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    ring
  have hterm : ∀ k₁ ∈ BHB.Krange θ T, ∀ k₂ ∈ BHB.Krange θ T,
      ‖((Distinct67.MarkedGram.MK.BHB.bcoef g θ T k₁
          * Distinct67.MarkedGram.MK.BHB.bcoef g θ T k₂ / k₂ : ℝ) : ℂ)
        * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
          ((∑' M : ℕ, BHB.MTP.ash α ν β M *
              ((BHB.rmean k₂ (M * k₁)
                * BHB.MT.Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ))
            - (2 * π * I)⁻¹ * BHB.MTP.sqInt (4 * BHB.MTP.rhoT T) (fun ε =>
              BHB.MTP.PhiT w.h (k₂ / Nat.gcd k₁ k₂)
                ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))‖
        ≤ 3 * C₁ * ((1 / (k₂ : ℝ)) * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
            * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by
    intro k₁ hk₁ k₂ hk₂
    obtain ⟨h1, -⟩ := BHB.MTP.SK.mem_Krange_real hk₁
    obtain ⟨h2, -⟩ := BHB.MTP.SK.mem_Krange_real hk₂
    have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
    have hY1 : 1 ≤ (k₂ : ℝ) * T / (2 * π * k₁) := BHB.MTP.SK.one_le_Y hθ'.le hT40 hk₁ h2
    have hRHS : 0 ≤ 3 * C₁ * ((1 / (k₂ : ℝ)) * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
        * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by positivity
    by_cases hsq : Squarefree k₂
    · rw [BHB.MTP.innerSeries_eq_Vsh w.h hT0 h1 hsq α ν β]
      have hq : Squarefree (k₂ / Nat.gcd k₁ k₂) :=
        hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
      have hV := htw _ hq _ hY1 α ν β (hα.trans hρη) (hν.trans hρη) (hβ.trans hρη)
        (4 * BHB.MTP.rhoT T) (by linarith) (by linarith) (by linarith)
      have hc : ‖((Distinct67.MarkedGram.MK.BHB.bcoef g θ T k₁
          * Distinct67.MarkedGram.MK.BHB.bcoef g θ T k₂ / k₂ : ℝ) : ℂ)‖ ≤ 1 / (k₂ : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hk2]
        apply div_le_div_of_nonneg_right _ hk2.le
        calc |Distinct67.MarkedGram.MK.BHB.bcoef g θ T k₁|
              * |Distinct67.MarkedGram.MK.BHB.bcoef g θ T k₂|
            ≤ 1 * 1 :=
              mul_le_mul (abs_bMarked_le_one_of_mem_Krange g hk₁)
                (abs_bMarked_le_one_of_mem_Krange g hk₂) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hpw := BHB.MTP.SK.norm_ratio_cpow_le (by linarith : θ ≤ 1) hTone hk₁ hk₂ hww
      rw [norm_mul, norm_mul]
      calc ‖((Distinct67.MarkedGram.MK.BHB.bcoef g θ T k₁
              * Distinct67.MarkedGram.MK.BHB.bcoef g θ T k₂ / k₂ : ℝ) : ℂ)‖
            * (‖((k₂ : ℂ) / (k₁ : ℂ)) ^ ww‖
            * ‖BHB.MTP.Vsh w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β
              - (2 * π * I)⁻¹ * BHB.MTP.sqInt (4 * BHB.MTP.rhoT T) (fun ε =>
                BHB.MTP.PhiT w.h (k₂ / Nat.gcd k₁ k₂)
                  ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))‖)
          ≤ (1 / (k₂ : ℝ)) * (3 * (C₁ * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
              * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η))) :=
            mul_le_mul hc (mul_le_mul hpw hV (norm_nonneg _) (by norm_num))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = 3 * C₁ * ((1 / (k₂ : ℝ)) * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
              * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by ring
    · have hb : Distinct67.MarkedGram.MK.BHB.bcoef g θ T k₂ = 0 :=
        bMarked_eq_zero_of_not_squarefree g _ hsq
      rw [hb]
      simpa using hRHS
  have hS := hC₂ T hTone.le
  have hpow : T ^ (1 / 2 + θ + 3 * η) ≤ T ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hTone.le (by linarith)
  have hS' : ∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T, (1 / (k₂ : ℝ))
        * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
        * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η) ≤ max C₂ 0 * T ^ (1 - η) :=
    calc _ ≤ C₂ * T ^ (1 / 2 + θ + 3 * η) := hS
      _ ≤ max C₂ 0 * T ^ (1 / 2 + θ + 3 * η) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C₂ 0 * T ^ (1 - η) := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
  rw [hD, norm_mul]
  have h2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  calc 2 * ‖∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T,
          ((Distinct67.MarkedGram.MK.BHB.bcoef g θ T k₁
            * Distinct67.MarkedGram.MK.BHB.bcoef g θ T k₂ / k₂ : ℝ) : ℂ)
          * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
            ((∑' M : ℕ, BHB.MTP.ash α ν β M *
                ((BHB.rmean k₂ (M * k₁)
                  * BHB.MT.Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ))
              - (2 * π * I)⁻¹ * BHB.MTP.sqInt (4 * BHB.MTP.rhoT T) (fun ε =>
                BHB.MTP.PhiT w.h (k₂ / Nat.gcd k₁ k₂)
                  ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))‖
      ≤ 2 * ∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T,
          3 * C₁ * ((1 / (k₂ : ℝ)) * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
            * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => hterm k₁ hk₁ k₂ hk₂)
    _ = 2 * (3 * C₁ * ∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T, (1 / (k₂ : ℝ))
          * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
          * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by
        simp only [Finset.mul_sum]
    _ ≤ 2 * (3 * C₁ * (max C₂ 0 * T ^ (1 - η))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS' (by positivity)) (by norm_num)
    _ = 2 * (3 * C₁ * max C₂ 0) * T ^ (1 - η) := by ring
namespace Distinct67.MarkedGram
theorem mk_gcd_sum_eq (N : ℕ) (A₁ A₂ G : ℕ → ℝ) :
    ∑ k₁ ∈ Finset.Icc 1 N, ∑ k₂ ∈ Finset.Icc 1 N,
        (μ k₁ : ℝ) * (μ k₂ : ℝ) * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂)) * A₁ k₁ * A₂ k₂
          * G (Nat.gcd k₁ k₂)
      = ∑ n ∈ Finset.Icc 1 N,
          (μ n : ℝ) ^ 2 * BHB.M2.psiG G n / (n : ℝ) ^ 2
            * BHB.M2.Tsum A₁ N n * BHB.M2.Tsum A₂ N n :=
  BHB.M2.gcd_sum_eq N A₁ A₂ G
theorem mk_H0_moment (w : BHB.Weight) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ j : ℕ, j ≤ 3 →
      |(∫ t : ℝ, BHB.M2.H0 w T t * Real.log (|t| / (2 * π)) ^ j)
          - w.kap1 / (2 * π) * T * Real.log T ^ (j + 1)|
        ≤ C * T * Real.log T ^ j :=
  BHB.M2.H0_moment w
theorem mk_H0_abs_moment (w : BHB.Weight) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      Integrable (fun t => |BHB.M2.H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3)
          volume ∧
        ∫ t : ℝ, |BHB.M2.H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3
          ≤ C * T * Real.log T ^ 4 :=
  BHB.M2.H0_abs_moment w
end Distinct67.MarkedGram
end
end Src_MarkedTransport
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
