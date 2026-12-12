/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15
section Src_ThirdMoment
open scoped BigOperators ComplexOrder
open Matrix
noncomputable section
namespace ThirdMoment
def Bc (t : ℝ) : ℝ := 1 / (6 * (5 - 2 * t))
def Ac (t : ℝ) : ℝ := 1 / 2 - Bc t * (2 - t) ^ 2
section Psd
variable {n : Type*} [Fintype n] [DecidableEq n]
end Psd
def zerosFinset (T₁ T₂ : ℝ) : Finset ℂ := (Zeta23.zerosIn_finite T₁ T₂).toFinset
theorem mem_zerosFinset {T₁ T₂ : ℝ} {ρ : ℂ} :
    ρ ∈ zerosFinset T₁ T₂ ↔ ρ ∈ Zeta23.zerosIn T₁ T₂ :=
  Set.Finite.mem_toFinset _
theorem coe_zerosFinset (T₁ T₂ : ℝ) : (zerosFinset T₁ T₂ : Set ℂ) = Zeta23.zerosIn T₁ T₂ :=
  Set.Finite.coe_toFinset _
theorem one_le_mult_of_mem {T₁ T₂ : ℝ} {ρ : ℂ} (hρ : ρ ∈ zerosFinset T₁ T₂) :
    1 ≤ Zeta23.zeroMult ρ :=
  Zeta23.zetaSeam.one_le_mult ρ (mem_zerosFinset.mp hρ).1
theorem Ncount_eq (T₁ T₂ : ℝ) :
    (Zeta23.Ncount T₁ T₂ : ℝ) = ∑ ρ ∈ zerosFinset T₁ T₂, (Zeta23.zeroMult ρ : ℝ) := by
  unfold Zeta23.Ncount
  rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₁ T₂), Nat.cast_sum]
  rfl
theorem Ndist_eq (T₁ T₂ : ℝ) : Zeta23.Ndist T₁ T₂ = (zerosFinset T₁ T₂).card := by
  unfold Zeta23.Ndist
  rw [← coe_zerosFinset, Set.ncard_coe_finset]
theorem Nsimple_eq (T₁ T₂ : ℝ) :
    Zeta23.Nsimple T₁ T₂ = ((zerosFinset T₁ T₂).filter (fun ρ => Zeta23.zeroMult ρ = 1)).card := by
  unfold Zeta23.Nsimple
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ρ
  simp [mem_zerosFinset]
end ThirdMoment
end
end Src_ThirdMoment
section Src_TMA_Basic
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace TMA
def alpha : ℝ := 4 / 3
def gwin (u : ℝ) : ℝ := if |u| ≤ 1 / 2 then 1 + alpha * (1 / 12 - u ^ 2) else 0
def ag (r : ℝ) : ℝ := ∫ u, gwin u * gwin (u + r)
def Gg (r s : ℝ) : ℝ := ∫ u, gwin u * gwin (u + r) * gwin (u + r + s)
def bg (s : ℝ) : ℝ := Gg 0 s
def I2 : ℝ := ag 0
def I3 : ℝ := Gg 0 0
def J2 : ℝ := 2 * ∫ r in (0 : ℝ)..1, r * ag r
def J3 : ℝ := ∫ r in (0 : ℝ)..1, r * (bg r + bg (-r))
def C2 (σ : ℝ) : ℝ := I2 / σ + σ * J2
def C3 (σ : ℝ) : ℝ := I3 / σ ^ 2 + 3 * J3
def omegaT (T x : ℝ) : ℝ := (1 / 2) * Real.log (x ^ 2 + 1 / T ^ 2)
structure HeightWeight where
  k : ℝ → ℂ
  h : ℝ → ℝ
  kappa : ℝ
  kappa_pos : 0 < kappa
  k_contDiff : ContDiff ℝ 2 k
  k_supp : ∀ u, k u ≠ 0 → |u| ≤ kappa
  h_eq : ∀ x : ℝ, Zeta23.paperFT k (x : ℂ) = (h x : ℂ)
  h_nonneg : ∀ x, 0 ≤ h x
  h_ge_one : ∀ x, 1 ≤ x → x ≤ 2 → 1 ≤ h x
  h_cont : Continuous h
  h_int : Integrable h
  k_integral_zero : ∫ u, k u = 0
  h_small : ∃ B : ℝ, ∀ x, |x| ≤ 1 → h x ≤ B * x ^ 2
  inv : ∀ y : ℝ, (1 / (2 * π) : ℂ) * ∫ s, (h s : ℂ) * Complex.exp (Complex.I * s * y) = k (-y)
  inv2 : ∫ y, ‖k y‖ ^ 2 = (1 / (2 * π)) * ∫ x, h x ^ 2
  inv3 : ∫ y₁, ∫ y₂, k y₁ * k y₂ * k (-y₁ - y₂) = ((1 / (2 * π)) * ∫ x, h x ^ 3 : ℝ)
  gammaBound : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ y : ℝ,
    ‖(1 / (2 * π) : ℂ) * ∫ s, (h s : ℂ) * (omegaT T s : ℂ) * Complex.exp (Complex.I * s * y)‖
      ≤ C / (1 + y ^ 2)
namespace HeightWeight
def kap1 (w : HeightWeight) : ℝ := ∫ x, w.h x
def kap2 (w : HeightWeight) : ℝ := ∫ x, w.h x ^ 2
end HeightWeight
def Asc (T σ : ℝ) : ℝ := T * (σ * Real.log T)
def Dsc (T : ℝ) : ℝ := T * Real.log T / (2 * π)
def packet (k : ℝ → ℂ) (T σ lam x : ℝ) : ℂ := (T : ℂ) * k (-(Asc T σ * (x - lam)))
def lamOf (T σ : ℝ) (n : ℕ) : ℝ := Real.log n / (σ * Real.log T)
def Nmax (T σ : ℝ) : ℕ := ⌊2 * T ^ σ⌋₊
def lamCoeff (n : ℕ) : ℝ := Λ n / Real.sqrt n
def K0 (k : ℝ → ℂ) (T σ x : ℝ) : ℂ :=
  (Real.log (T / (2 * π)) : ℂ) * packet k T σ 0 x
    - ∑ n ∈ Finset.Icc 2 (Nmax T σ),
        (lamCoeff n : ℂ) * (packet k T σ (lamOf T σ n) x + packet k T σ (-(lamOf T σ n)) x)
def cw (h : ℝ → ℝ) (T : ℝ) (ρ : ℂ) : ℝ := (Zeta23.zeroMult ρ : ℝ) * h (ρ.im / T)
def phase (T σ : ℝ) (ρ : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((σ * Real.log T * ρ.im * x : ℝ) : ℂ))
def Kfull (h : ℝ → ℝ) (T σ x : ℝ) : ℂ :=
  ∑' ρ : Zeta23.zetaZeroConfig.carrier, (cw h T ρ : ℂ) * phase T σ ρ x
def t2 (K : ℝ → ℂ) : ℝ := ∫ x in (-1 : ℝ)..1, ag x * ‖K x‖ ^ 2
def t3 (K : ℝ → ℂ) : ℂ :=
  ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, (Gg x y : ℂ) * (K x * K y * K (-x - y))
end TMA
end
end Src_TMA_Basic
section Src_BHB_LargeSieveAux1
open scoped Real BigOperators
open Complex MeasureTheory
noncomputable section
namespace BHB
def e (x : ℝ) : ℂ := Complex.exp (2 * π * I * x)
lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma e_zero : e 0 = 1 := by simp [e]
lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : (2 * π * I * x : ℂ) = ((2 * π * x : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]
lemma e_intCast (k : ℤ) : e k = 1 := by
  unfold e
  have h : (2 * π * I * ((k : ℝ) : ℂ) : ℂ) = k * (2 * π * I) := by push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]
lemma e_natCast (k : ℕ) : e k = 1 := by exact_mod_cast e_intCast k
lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  apply Complex.ext <;> simp
lemma continuous_e : Continuous e := by
  unfold e
  fun_prop
lemma e_nat_mul_add_int (n : ℕ) (x : ℝ) (k : ℤ) : e (n * (x + k)) = e (n * x) := by
  have h : (n : ℝ) * (x + k) = n * x + ((n * k : ℤ) : ℝ) := by push_cast; ring
  rw [h, e_add, e_intCast, mul_one]
lemma hasDerivAt_e_mul (c t : ℝ) :
    HasDerivAt (fun t : ℝ => e (c * t)) (2 * π * I * c * e (c * t)) t := by
  unfold e
  have h1 : HasDerivAt (fun t : ℝ => (2 * π * I * ((c * t : ℝ) : ℂ))) (2 * π * I * c) t := by
    have h := ((hasDerivAt_id t).ofReal_comp).const_mul (2 * π * I * (c : ℂ))
    simp only [ofReal_one, mul_one] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [id_eq]
    push_cast
    ring
  refine h1.cexp.congr_deriv ?_
  ring
lemma integral_e_int (k : ℤ) : ∫ t in (0 : ℝ)..1, e (k * t) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp [e_zero]
  · have hc : (2 * π * I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      simp [Real.pi_ne_zero, this]
    have h := integral_exp_mul_complex (a := 0) (b := 1) hc
    have h3 : ∀ t : ℝ, e (k * t) = cexp (2 * π * I * k * t) := by
      intro t
      unfold e
      congr 1
      push_cast
      ring
    simp_rw [h3]
    rw [h]
    have h4 : cexp (2 * π * I * k * ((1 : ℝ) : ℂ)) = 1 := by
      have : (2 * π * I * k * ((1 : ℝ) : ℂ) : ℂ) = k * (2 * π * I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [h4]
    simp
def expSum (F : Finset ℕ) (c : ℕ → ℂ) (x : ℝ) : ℂ := ∑ n ∈ F, c n * e (n * x)
lemma expSum_add_int (F : Finset ℕ) (c : ℕ → ℂ) (x : ℝ) (k : ℤ) :
    expSum F c (x + k) = expSum F c x := by
  unfold expSum
  exact Finset.sum_congr rfl fun n _ => by rw [e_nat_mul_add_int]
lemma expSum_sub_int (F : Finset ℕ) (c : ℕ → ℂ) (x : ℝ) (k : ℤ) :
    expSum F c (x - k) = expSum F c x := by
  have h := expSum_add_int F c x (-k)
  rw [← h]
  congr 1
  push_cast
  ring
lemma periodic_expSum (F : Finset ℕ) (c : ℕ → ℂ) : Function.Periodic (expSum F c) 1 := by
  intro x
  have h := expSum_add_int F c x 1
  simpa using h
lemma continuous_expSum (F : Finset ℕ) (c : ℕ → ℂ) : Continuous (expSum F c) := by
  unfold expSum
  refine continuous_finsetSum _ fun n _ => ?_
  exact continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
lemma hasDerivAt_expSum (F : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (expSum F c) (expSum F (fun n => c n * (2 * π * I * n)) t) t := by
  unfold expSum
  have h := HasDerivAt.fun_sum (u := F) (A := fun n (t : ℝ) => c n * e (n * t))
    (A' := fun n => c n * (2 * π * I * n * e (n * t))) (x := t)
    (fun n _ => (hasDerivAt_e_mul n t).const_mul (c n))
  refine h.congr_deriv ?_
  exact Finset.sum_congr rfl fun n _ => by ring
lemma integral_norm_sq_expSum (F : Finset ℕ) (c : ℕ → ℂ) :
    ∫ t in (0 : ℝ)..1, ‖expSum F c t‖ ^ 2 = ∑ n ∈ F, ‖c n‖ ^ 2 := by
  have h1 : ∀ t : ℝ, ((‖expSum F c t‖ ^ 2 : ℝ) : ℂ)
      = ∑ m ∈ F, ∑ n ∈ F, c m * (starRingEnd ℂ) (c n) * e (((m : ℤ) - (n : ℤ) : ℤ) * t) := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold expSum
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, conj_e]
    have h : e (((m : ℤ) - (n : ℤ) : ℤ) * t) = e (m * t) * e (-(n * t)) := by
      rw [← e_add]
      congr 1
      push_cast
      ring
    rw [h]
    ring
  have key : ∫ t in (0 : ℝ)..1, ((‖expSum F c t‖ ^ 2 : ℝ) : ℂ)
      = ((∑ n ∈ F, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [h1]
    have hcont : ∀ m n : ℕ, Continuous fun t : ℝ =>
        c m * (starRingEnd ℂ) (c n) * e (((m : ℤ) - (n : ℤ) : ℤ) * t) := fun m n =>
      continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_finsetSum
      (fun m _ => (continuous_finsetSum _ fun n _ => hcont m n).intervalIntegrable _ _)]
    have h2 : ∀ m ∈ F, ∫ t in (0 : ℝ)..1,
        ∑ n ∈ F, c m * (starRingEnd ℂ) (c n) * e (((m : ℤ) - (n : ℤ) : ℤ) * t)
        = c m * (starRingEnd ℂ) (c m) := by
      intro m hm
      rw [intervalIntegral.integral_finsetSum (fun n _ => (hcont m n).intervalIntegrable _ _)]
      simp_rw [intervalIntegral.integral_const_mul, integral_e_int, sub_eq_zero, Nat.cast_inj]
      simp [Finset.sum_ite_eq, hm]
    rw [Finset.sum_congr rfl h2]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [intervalIntegral.integral_ofReal] at key
  exact_mod_cast key
lemma gallagher_pointwise {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    g x ≤ ∫ t in (x - δ / 2)..(x + δ / 2), (1 / δ * g t + 1 / 2 * |g' t|) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have habs : Continuous fun t => |g' t| := hg'.abs
  have hL : ∀ t ∈ Set.Icc (x - δ / 2) x, g x - ∫ u in (x - δ / 2)..x, |g' u| ≤ g t := by
    intro t ht
    have h1 : ∫ u in t..x, g' u = g x - g t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hg u) (hg'.intervalIntegrable _ _)
    have h2 : ∫ u in t..x, g' u ≤ ∫ u in t..x, |g' u| :=
      intervalIntegral.integral_mono_on (μ := volume) ht.2 (hg'.intervalIntegrable _ _)
        (habs.intervalIntegrable _ _) (fun u _ => le_abs_self _)
    have h3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (habs.intervalIntegrable (x - δ / 2) t) (habs.intervalIntegrable t x)
    have h0 : 0 ≤ ∫ u in (x - δ / 2)..t, |g' u| :=
      intervalIntegral.integral_nonneg ht.1 (fun u _ => abs_nonneg _)
    linarith
  have hR : ∀ t ∈ Set.Icc x (x + δ / 2), g x - ∫ u in x..(x + δ / 2), |g' u| ≤ g t := by
    intro t ht
    have h1 : ∫ u in x..t, g' u = g t - g x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hg u) (hg'.intervalIntegrable _ _)
    have h2 : ∫ u in x..t, -|g' u| ≤ ∫ u in x..t, g' u :=
      intervalIntegral.integral_mono_on (μ := volume) ht.1 (habs.neg.intervalIntegrable _ _)
        (hg'.intervalIntegrable _ _) (fun u _ => neg_abs_le _)
    rw [intervalIntegral.integral_neg] at h2
    have h3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (habs.intervalIntegrable x t) (habs.intervalIntegrable t (x + δ / 2))
    have h0 : 0 ≤ ∫ u in t..(x + δ / 2), |g' u| :=
      intervalIntegral.integral_nonneg ht.2 (fun u _ => abs_nonneg _)
    linarith
  have iL := intervalIntegral.integral_mono_on (by linarith : x - δ / 2 ≤ x)
    (intervalIntegrable_const (μ := volume)) (hgc.intervalIntegrable _ _) hL
  have iR := intervalIntegral.integral_mono_on (by linarith : x ≤ x + δ / 2)
    (intervalIntegrable_const (μ := volume)) (hgc.intervalIntegrable _ _) hR
  rw [intervalIntegral.integral_const, smul_eq_mul] at iL iR
  have sg := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hgc.intervalIntegrable (x - δ / 2) x) (hgc.intervalIntegrable x (x + δ / 2))
  have sg' := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (habs.intervalIntegrable (x - δ / 2) x) (habs.intervalIntegrable x (x + δ / 2))
  rw [intervalIntegral.integral_add ((hgc.const_mul _).intervalIntegrable _ _)
    ((habs.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← sg, ← sg']
  set A := ∫ u in (x - δ / 2)..x, |g' u|
  set B := ∫ u in x..(x + δ / 2), |g' u|
  set G1 := ∫ u in (x - δ / 2)..x, g u
  set G2 := ∫ u in x..(x + δ / 2), g u
  have e1 : x - (x - δ / 2) = δ / 2 := by ring
  have e2 : x + δ / 2 - x = δ / 2 := by ring
  rw [e1] at iL
  rw [e2] at iR
  have h5 : δ * g x ≤ G1 + G2 + δ / 2 * (A + B) := by linarith
  have h6 : 1 / δ * (G1 + G2) + 1 / 2 * (A + B) = (G1 + G2 + δ / 2 * (A + B)) / δ := by
    field_simp
  rw [h6, le_div_iff₀ hδ]
  linarith
lemma sum_integral_le_of_separated {ι : Type*} (R : Finset ι) (y : ι → ℝ) {δ t₀ : ℝ} (hδ : 0 < δ)
    {h : ℝ → ℝ} (hc : Continuous h) (h0 : ∀ t, 0 ≤ h t)
    (hy : ∀ r ∈ R, t₀ + δ / 2 ≤ y r ∧ y r ≤ t₀ + 1 - δ / 2)
    (hsep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → δ ≤ |y r - y s|) :
    ∑ r ∈ R, ∫ t in (y r - δ / 2)..(y r + δ / 2), h t ≤ ∫ t in t₀..(t₀ + 1), h t := by
  have e1 : ∀ r ∈ R, ∫ t in (y r - δ / 2)..(y r + δ / 2), h t
      = ∫ t in Set.Ioc (y r - δ / 2) (y r + δ / 2), h t :=
    fun r _ => intervalIntegral.integral_of_le (by linarith)
  have hdisj : (R : Set ι).Pairwise
      (Function.onFun Disjoint fun r => Set.Ioc (y r - δ / 2) (y r + δ / 2)) := by
    intro r hr s hs hrs
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro t ⟨a1, a2⟩ ⟨b1, b2⟩
    have h1 := hsep r hr s hs hrs
    have h2 : |y r - y s| < δ := by
      rw [abs_lt]
      constructor <;> linarith
    linarith
  rw [Finset.sum_congr rfl e1, intervalIntegral.integral_of_le (by linarith),
    ← MeasureTheory.integral_biUnion_finset R (fun r _ => measurableSet_Ioc) hdisj
      (fun r _ => (hc.integrableOn_Icc (a := y r - δ / 2) (b := y r + δ / 2)).mono_set
        Set.Ioc_subset_Icc_self)]
  refine MeasureTheory.setIntegral_mono_set
    ((hc.integrableOn_Icc (a := t₀) (b := t₀ + 1)).mono_set Set.Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall h0) (LE.le.eventuallyLE ?_)
  intro t ht
  simp only [Set.mem_iUnion] at ht
  obtain ⟨r, hr, a1, a2⟩ := ht
  have := hy r hr
  exact ⟨by linarith, by linarith⟩
lemma inner_self_ofReal_mul_I_mul (z : ℂ) (r : ℝ) : inner ℝ z ((r : ℂ) * I * z) = 0 := by
  rw [Complex.inner]
  have h : (r : ℂ) * I * z * (starRingEnd ℂ) z = ((r * Complex.normSq z : ℝ) : ℂ) * I := by
    rw [mul_assoc, Complex.mul_conj]
    push_cast
    ring
  rw [h]
  simp
lemma expSum_deriv_shift (F : Finset ℕ) (a : ℕ → ℂ) (c₀ t : ℝ) :
    expSum F (fun n => a n * (2 * π * I * n)) t
      = expSum F (fun n => a n * (2 * π * I * ((n : ℂ) - c₀))) t
        + ((2 * π * c₀ : ℝ) : ℂ) * I * expSum F a t := by
  unfold expSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast
  ring
lemma hasDerivAt_norm_sq_expSum (F : Finset ℕ) (a : ℕ → ℂ) (c₀ t : ℝ) :
    HasDerivAt (fun t => ‖expSum F a t‖ ^ 2)
      (2 * inner ℝ (expSum F a t) (expSum F (fun n => a n * (2 * π * I * ((n : ℂ) - c₀))) t)) t := by
  have h := (hasDerivAt_expSum F a t).norm_sq
  rw [expSum_deriv_shift F a c₀ t, inner_add_right, inner_self_ofReal_mul_I_mul, add_zero] at h
  exact h
lemma norm_sq_expSum_le (M N : ℕ) (a : ℕ → ℂ) (x : ℝ) :
    ‖expSum (Finset.Ioc M (M + N)) a x‖ ^ 2 ≤ N * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  have h1 : ‖expSum (Finset.Ioc M (M + N)) a x‖ ≤ ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ := by
    unfold expSum
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
    rw [norm_mul, norm_e, mul_one]
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.Ioc M (M + N)) (f := fun n => ‖a n‖)
  rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at h2
  calc ‖expSum (Finset.Ioc M (M + N)) a x‖ ^ 2
      ≤ (∑ n ∈ Finset.Ioc M (M + N), ‖a n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ N * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := h2
lemma large_sieve_additive_aux {ι : Type*} (R : Finset ι) (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∀ k : ℤ, δ ≤ |x r - x s - k|) (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ R, ‖expSum (Finset.Ioc M (M + N)) a (x r)‖ ^ 2
      ≤ (π * N + 1 / δ) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  set F := Finset.Ioc M (M + N) with hF
  set T₀ := ∑ n ∈ F, ‖a n‖ ^ 2 with hT₀
  have hT₀nn : 0 ≤ T₀ := Finset.sum_nonneg fun n _ => sq_nonneg _
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    have hFe : F = ∅ := by simp [hF]
    have : ∀ r ∈ R, ‖expSum F a (x r)‖ ^ 2 = 0 := by
      intro r _
      simp [expSum, hFe]
    rw [Finset.sum_eq_zero this]
    have : (0 : ℝ) ≤ 1 / δ := by positivity
    simpa using mul_nonneg this hT₀nn
  rcases R.eq_empty_or_nonempty with hRe | ⟨r₀, hr₀⟩
  · subst hRe
    have : (0 : ℝ) ≤ π * N + 1 / δ := by positivity
    simpa using mul_nonneg this hT₀nn
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hπN : 0 < π * N := mul_pos Real.pi_pos hNR
  set c₀ : ℝ := M + (N + 1) / 2 with hc₀
  set b : ℕ → ℂ := fun n => a n * (2 * π * I * ((n : ℂ) - c₀)) with hb
  set g : ℝ → ℝ := fun t => ‖expSum F a t‖ ^ 2 with hg
  set g' : ℝ → ℝ := fun t => 2 * inner ℝ (expSum F a t) (expSum F b t) with hg'
  have hderiv : ∀ t, HasDerivAt g (g' t) t := fun t => hasDerivAt_norm_sq_expSum F a c₀ t
  have hg'c : Continuous g' :=
    continuous_const.mul ((continuous_expSum F a).inner (continuous_expSum F b))
  have hgc : Continuous g := (continuous_expSum F a).norm.pow 2
  set h : ℝ → ℝ := fun t => 1 / δ * g t + 1 / 2 * |g' t| with hh
  have hhc : Continuous h := (continuous_const.mul hgc).add (continuous_const.mul hg'c.abs)
  have hh0 : ∀ t, 0 ≤ h t := fun t =>
    add_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (mul_nonneg (by norm_num) (abs_nonneg _))
  have hhper : Function.Periodic h 1 := by
    intro t
    simp only [hh, hg, hg']
    rw [periodic_expSum F a t, periodic_expSum F b t]
  set y : ι → ℝ := fun r => x r - ⌊x r - x r₀⌋ with hy
  have hgy : ∀ r, g (y r) = ‖expSum F a (x r)‖ ^ 2 := by
    intro r
    simp only [hg, hy]
    rw [expSum_sub_int]
  have hy1 : ∀ r ∈ R, (x r₀ - δ / 2) + δ / 2 ≤ y r ∧ y r ≤ (x r₀ - δ / 2) + 1 - δ / 2 := by
    intro r hr
    have hfr : y r - x r₀ = Int.fract (x r - x r₀) := by
      simp only [hy, Int.fract]
      ring
    have h0 := Int.fract_nonneg (x r - x r₀)
    refine ⟨by linarith, ?_⟩
    by_cases hrr : r = r₀
    · subst hrr
      have : Int.fract (x r - x r) = 0 := by simp
      linarith
    · have h1 := hsep r hr r₀ hr₀ hrr (⌊x r - x r₀⌋ + 1)
      have h2 : x r - x r₀ - ((⌊x r - x r₀⌋ + 1 : ℤ) : ℝ) = Int.fract (x r - x r₀) - 1 := by
        simp only [Int.fract]
        push_cast
        ring
      rw [h2] at h1
      have h3 := Int.fract_lt_one (x r - x r₀)
      rw [abs_of_neg (by linarith)] at h1
      linarith
  have hy2 : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → δ ≤ |y r - y s| := by
    intro r hr s hs hrs
    have h1 := hsep r hr s hs hrs (⌊x r - x r₀⌋ - ⌊x s - x r₀⌋)
    have h2 : y r - y s = x r - x s - ((⌊x r - x r₀⌋ - ⌊x s - x r₀⌋ : ℤ) : ℝ) := by
      simp only [hy]
      push_cast
      ring
    rw [h2]
    exact h1
  have step1 : ∑ r ∈ R, ‖expSum F a (x r)‖ ^ 2
      ≤ ∑ r ∈ R, ∫ t in (y r - δ / 2)..(y r + δ / 2), h t := by
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← hgy r]
    exact gallagher_pointwise hderiv hg'c hδ (y r)
  have step2 : ∑ r ∈ R, ∫ t in (y r - δ / 2)..(y r + δ / 2), h t
      ≤ ∫ t in (x r₀ - δ / 2)..(x r₀ - δ / 2 + 1), h t :=
    sum_integral_le_of_separated R y hδ hhc hh0 hy1 hy2
  have step3 : ∫ t in (x r₀ - δ / 2)..(x r₀ - δ / 2 + 1), h t = ∫ t in (0 : ℝ)..1, h t := by
    have := hhper.intervalIntegral_add_eq (x r₀ - δ / 2) 0
    simpa using this
  have hpt : ∀ t, h t ≤ (1 / δ + π * N / 2) * ‖expSum F a t‖ ^ 2
      + 1 / (2 * (π * N)) * ‖expSum F b t‖ ^ 2 := by
    intro t
    have h1 : |g' t| ≤ 2 * (‖expSum F a t‖ * ‖expSum F b t‖) := by
      simp only [hg']
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
    set A := ‖expSum F a t‖
    set B := ‖expSum F b t‖
    have h2 : 2 * (A * B) ≤ π * N * A ^ 2 + 1 / (π * N) * B ^ 2 := by
      have h3 : 0 ≤ (π * N * A - B) ^ 2 := sq_nonneg _
      have h4 : π * N * A ^ 2 + 1 / (π * N) * B ^ 2 - 2 * (A * B)
          = (π * N * A - B) ^ 2 / (π * N) := by
        field_simp
        ring
      have h5 : 0 ≤ (π * N * A - B) ^ 2 / (π * N) := div_nonneg h3 hπN.le
      linarith
    have h6 : 1 / (2 * (π * N)) * B ^ 2 = 1 / 2 * (1 / (π * N) * B ^ 2) := by
      field_simp
    simp only [hh, hg]
    rw [h6]
    nlinarith [h1, h2]
  have hSc : Continuous fun t => ‖expSum F a t‖ ^ 2 := (continuous_expSum F a).norm.pow 2
  have hUc : Continuous fun t => ‖expSum F b t‖ ^ 2 := (continuous_expSum F b).norm.pow 2
  have step4 : ∫ t in (0 : ℝ)..1, h t ≤ (1 / δ + π * N / 2) * T₀
      + 1 / (2 * (π * N)) * ∑ n ∈ F, ‖b n‖ ^ 2 := by
    have h1 : ∫ t in (0 : ℝ)..1, h t ≤ ∫ t in (0 : ℝ)..1,
        ((1 / δ + π * N / 2) * ‖expSum F a t‖ ^ 2 + 1 / (2 * (π * N)) * ‖expSum F b t‖ ^ 2) :=
      intervalIntegral.integral_mono_on (μ := volume) (zero_le_one' ℝ)
      (hhc.intervalIntegrable 0 1)
      (((hSc.const_mul (1 / δ + π * N / 2)).add
        (hUc.const_mul (1 / (2 * (π * N))))).intervalIntegrable 0 1) (fun t _ => hpt t)
    rw [intervalIntegral.integral_add ((hSc.const_mul _).intervalIntegrable _ _)
      ((hUc.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_norm_sq_expSum,
      integral_norm_sq_expSum] at h1
    exact h1
  have step5 : ∑ n ∈ F, ‖b n‖ ^ 2 ≤ (π * N) ^ 2 * T₀ := by
    rw [hT₀, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [hF, Finset.mem_Ioc] at hn
    have hn1 : (M : ℝ) + 1 ≤ n := by exact_mod_cast hn.1
    have hn2 : (n : ℝ) ≤ M + N := by exact_mod_cast hn.2
    have h1 : ‖b n‖ = ‖a n‖ * (2 * π * |(n : ℝ) - c₀|) := by
      simp only [hb]
      have h2 : ((n : ℂ) - (c₀ : ℂ)) = (((n : ℝ) - c₀ : ℝ) : ℂ) := by push_cast; ring
      rw [h2, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      simp
    have h3 : |(n : ℝ) - c₀| ≤ N / 2 := by
      rw [abs_le, hc₀]
      constructor <;> linarith
    have h4 : 2 * π * |(n : ℝ) - c₀| ≤ π * N := by nlinarith [Real.pi_pos]
    have h5 : 0 ≤ 2 * π * |(n : ℝ) - c₀| := by positivity
    rw [h1, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h5 h4 2) (sq_nonneg _)
  have step6 : 1 / (2 * (π * N)) * ∑ n ∈ F, ‖b n‖ ^ 2 ≤ π * N / 2 * T₀ := by
    have h1 : 1 / (2 * (π * N)) * ((π * N) ^ 2 * T₀) = π * N / 2 * T₀ := by
      field_simp
    rw [← h1]
    exact mul_le_mul_of_nonneg_left step5 (by positivity)
  calc ∑ r ∈ R, ‖expSum F a (x r)‖ ^ 2
      ≤ ∫ t in (0 : ℝ)..1, h t := by rw [← step3]; exact step1.trans step2
    _ ≤ (1 / δ + π * N / 2) * T₀ + 1 / (2 * (π * N)) * ∑ n ∈ F, ‖b n‖ ^ 2 := step4
    _ ≤ (1 / δ + π * N / 2) * T₀ + π * N / 2 * T₀ := by linarith
    _ = (π * N + 1 / δ) * T₀ := by ring
theorem large_sieve_additive {ι : Type*} (R : Finset ι) (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∀ k : ℤ, δ ≤ |x r - x s - k|) (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ R, ‖∑ n ∈ Finset.Ioc M (M + N), a n * e (n * x r)‖ ^ 2
      ≤ (π * N + 1 / δ) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  rcases le_or_gt δ 1 with hδ1 | hδ1
  · exact large_sieve_additive_aux R x hδ hδ1 hsep M N a
  ·
    have hcard : R.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro r hr s hs
      by_contra hrs
      have h1 := hsep r hr s hs hrs (round (x r - x s))
      have h2 := abs_sub_round (x r - x s)
      linarith
    have hT₀nn : 0 ≤ ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 :=
      Finset.sum_nonneg fun n _ => sq_nonneg _
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rcases R.eq_empty_or_nonempty with hRe | ⟨r, hr⟩
    · subst hRe
      have : (0 : ℝ) ≤ π * N + 1 / δ := by positivity
      simpa using mul_nonneg this hT₀nn
    · have hsub : R ⊆ {r} := fun s hs => by
        rw [Finset.mem_singleton]
        exact Finset.card_le_one.mp hcard s hs r hr
      calc ∑ r ∈ R, ‖∑ n ∈ Finset.Ioc M (M + N), a n * e (n * x r)‖ ^ 2
          ≤ ∑ r ∈ ({r} : Finset ι), ‖expSum (Finset.Ioc M (M + N)) a (x r)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
        _ = ‖expSum (Finset.Ioc M (M + N)) a (x r)‖ ^ 2 := Finset.sum_singleton _ _
        _ ≤ (π * N + 1 / δ) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
            refine (norm_sq_expSum_le M N a (x r)).trans (mul_le_mul_of_nonneg_right ?_ hT₀nn)
            have h1 : (N : ℝ) ≤ π * N := by nlinarith [Real.two_le_pi]
            have h2 : (0 : ℝ) ≤ 1 / δ := by positivity
            linarith
lemma farey_separated {Q q q' b b' : ℕ} (hq : q ∈ Finset.Icc 1 Q) (hq' : q' ∈ Finset.Icc 1 Q)
    (hb : b < q) (hb' : b' < q') (hbq : Nat.Coprime b q) (hbq' : Nat.Coprime b' q')
    (hne : ¬(q = q' ∧ b = b')) (k : ℤ) :
    1 / (Q : ℝ) ^ 2 ≤ |(b : ℝ) / q - (b' : ℝ) / q' - k| := by
  rw [Finset.mem_Icc] at hq hq'
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.1
  have hq'0 : (0 : ℝ) < q' := by exact_mod_cast hq'.1
  set m : ℤ := (b : ℤ) * q' - (b' : ℤ) * q - k * q * q' with hm
  have hm0 : m ≠ 0 := by
    intro h0
    apply hne
    rw [hm] at h0
    have h1 : (q : ℤ) ∣ (b : ℤ) * q' := ⟨(b' : ℤ) + k * q', by linarith⟩
    have h2 : (q' : ℤ) ∣ (b' : ℤ) * q := ⟨(b : ℤ) - k * q, by linarith⟩
    have h1' : q ∣ b * q' := by exact_mod_cast h1
    have h2' : q' ∣ b' * q := by exact_mod_cast h2
    have h3 : q ∣ q' := Nat.Coprime.dvd_of_dvd_mul_left hbq.symm h1'
    have h4 : q' ∣ q := Nat.Coprime.dvd_of_dvd_mul_left hbq'.symm h2'
    have h5 : q = q' := Nat.dvd_antisymm h3 h4
    subst h5
    refine ⟨rfl, ?_⟩
    have hqz : (0 : ℤ) < q := by exact_mod_cast hq.1
    have h6 : (b : ℤ) - b' = k * q := by
      have h7 : ((b : ℤ) - b' - k * q) * q = 0 := by linarith
      rcases mul_eq_zero.mp h7 with h | h
      · linarith
      · omega
    have hbz : (b : ℤ) < q := by exact_mod_cast hb
    have hb'z : (b' : ℤ) < q := by exact_mod_cast hb'
    have hb0 : (0 : ℤ) ≤ b := Int.natCast_nonneg b
    have hb'0 : (0 : ℤ) ≤ b' := Int.natCast_nonneg b'
    have hk : k = 0 := by
      by_contra hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · have hk1 : k ≤ -1 := by omega
        nlinarith
      · have hk1 : 1 ≤ k := by omega
        nlinarith
    rw [hk] at h6
    omega
  have h1 : (b : ℝ) / q - (b' : ℝ) / q' - k = (m : ℝ) / (q * q') := by
    rw [hm]
    push_cast
    field_simp
  rw [h1, abs_div, abs_of_pos (mul_pos hq0 hq'0)]
  have h2 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
    exact_mod_cast this
  have h3 : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
    have h4 : (q : ℝ) ≤ Q := by exact_mod_cast hq.2
    have h5 : (q' : ℝ) ≤ Q := by exact_mod_cast hq'.2
    nlinarith
  calc 1 / (Q : ℝ) ^ 2 ≤ 1 / ((q : ℝ) * q') := one_div_le_one_div_of_le (mul_pos hq0 hq'0) h3
    _ ≤ |(m : ℝ)| / ((q : ℝ) * q') := div_le_div_of_nonneg_right h2 (mul_pos hq0 hq'0).le
theorem large_sieve_farey (Q M N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        ‖∑ n ∈ Finset.Ioc M (M + N), a n * e (n * b / q)‖ ^ 2
      ≤ (π * N + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  have hT₀nn : 0 ≤ ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => sq_nonneg _
  rcases Nat.eq_zero_or_pos Q with hQ | hQ
  · subst hQ
    have : (0 : ℝ) ≤ π * N + ((0 : ℕ) : ℝ) ^ 2 := by positivity
    simpa using mul_nonneg this hT₀nn
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have key := large_sieve_additive
    ((Finset.Icc 1 Q).sigma fun q => (Finset.range q).filter (fun b => Nat.Coprime b q))
    (fun p : (Σ _ : ℕ, ℕ) => (p.2 : ℝ) / p.1) (δ := 1 / (Q : ℝ) ^ 2) (by positivity) ?_ M N a
  · rw [Finset.sum_sigma] at key
    have h1 : 1 / (1 / (Q : ℝ) ^ 2) = (Q : ℝ) ^ 2 := by field_simp
    rw [h1] at key
    refine le_trans (le_of_eq ?_) key
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ => ?_
    congr 2
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_div_assoc]
  · rintro ⟨q, b⟩ hp ⟨q', b'⟩ hp' hne k
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hp hp'
    exact farey_separated hp.1 hp'.1 hp.2.1 hp'.2.1 hp.2.2 hp'.2.2
      (fun h => hne (by rcases h with ⟨rfl, rfl⟩; rfl)) k
end BHB
end
end Src_BHB_LargeSieveAux1
section Src_BHB_Defs
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB
structure Weight extends TMA.HeightWeight where
  k_smooth : ∀ n : ℕ, ContDiff ℝ n k
def Ppoly (x : ℝ) : ℝ := (3 * x - x ^ 2) / 2
def ymol (θ T : ℝ) : ℝ := T ^ θ
def bcoef (θ T : ℝ) (k : ℕ) : ℝ :=
  (ArithmeticFunction.moebius k : ℝ) * Ppoly (Real.log (ymol θ T / k) / Real.log (ymol θ T))
def Krange (θ T : ℝ) : Finset ℕ := Finset.Icc 1 ⌊ymol θ T⌋₊
def Bmol (θ T : ℝ) (s : ℂ) : ℂ := ∑ k ∈ Krange θ T, (bcoef θ T k : ℂ) * (k : ℂ) ^ (-s)
def S1 (h : ℝ → ℝ) (θ T : ℝ) : ℂ :=
  ∑' ρ : Zeta23.zetaZeroConfig.carrier,
    (Zeta23.zeroMult ρ : ℂ) * (deriv riemannZeta ρ * Bmol θ T ρ) * (h ((ρ : ℂ).im / T) : ℂ)
def S2 (h : ℝ → ℝ) (θ T : ℝ) : ℝ :=
  ∑' ρ : Zeta23.zetaZeroConfig.carrier,
    (Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ * Bmol θ T ρ‖ ^ 2 * h ((ρ : ℂ).im / T)
def Ssimple (h : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑' ρ : Zeta23.zetaZeroConfig.carrier,
    if Zeta23.zeroMult ρ = 1 then h ((ρ : ℂ).im / T) else 0
def acoef (k m : ℕ) : ℝ := ∑ n ∈ m.divisors, Λ n * Real.log ((n : ℝ) / k)
def Acoef (k₁ k₂ M : ℕ) : ℝ :=
  ∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
    Real.log ((d : ℝ) / n) * Λ n * Real.log ((d : ℝ) * k₁ / k₂)
def rmean (k m : ℕ) : ℝ :=
  (ArithmeticFunction.moebius (k / Nat.gcd k m) : ℝ) / (Nat.totient (k / Nat.gcd k m) : ℝ)
def wtwo (h : ℝ → ℝ) (T x : ℝ) : ℂ :=
  e (-x) * (h (-(2 * π * x / T)) : ℂ) + e x * (h (2 * π * x / T) : ℂ)
def wmean (h : ℝ → ℝ) (T x r : ℝ) : ℂ :=
  (r : ℂ) * ((h (2 * π * x / T) : ℂ) + (h (-(2 * π * x / T)) : ℂ))
def Lin1 (h : ℝ → ℝ) (θ T : ℝ) : ℂ :=
  ∑ k ∈ Krange θ T, ((bcoef θ T k / k : ℝ) : ℂ) *
    ∑' m : ℕ, (acoef k m : ℂ) * wtwo h T ((m : ℝ) / k)
def Main1 (h : ℝ → ℝ) (θ T : ℝ) : ℂ :=
  ∑ k ∈ Krange θ T, ((bcoef θ T k / k : ℝ) : ℂ) *
    ∑' m : ℕ, (acoef k m : ℂ) * wmean h T ((m : ℝ) / k) (rmean k m)
def PrimeLin (h : ℝ → ℝ) (θ T : ℝ) : ℂ :=
  -2 * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
    ∑' M : ℕ, (Acoef k₁ k₂ M : ℂ) * wtwo h T ((M : ℝ) * k₁ / k₂)
def MainP (h : ℝ → ℝ) (θ T : ℝ) : ℂ :=
  -2 * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
    ∑' M : ℕ, (Acoef k₁ k₂ M : ℂ) * wmean h T ((M : ℝ) * k₁ / k₂) (rmean k₂ (M * k₁))
def M2inf (h : ℝ → ℝ) (θ T : ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ r : ℝ, h (r / T) * Zeta23.EF.gammaBracket r *
    ‖deriv riemannZeta (1 / 2 + (r : ℂ) * I) * Bmol θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
def c1 (θ : ℝ) : ℝ := 1 / 2 + 7 * θ / 12
def c2 (θ : ℝ) : ℝ := 1 / 3 + 7 * θ / 12 + 49 * θ ^ 2 / 144 + 13 / (144 * θ)
end BHB
end
end Src_BHB_Defs
section Src_BHB_Interface
open MeasureTheory Complex
open scoped BigOperators Real
noncomputable section
namespace BHB
structure Inputs : Prop where
  cs : ∀ (w : Weight) {θ T : ℝ}, 0 < θ → 2 ≤ T →
    ‖S1 w.h θ T‖ ^ 2 ≤ Ssimple w.h T * S2 w.h θ T
  s1red : ∀ (w : Weight) {θ : ℝ}, 0 < θ → θ < 1 / 2 →
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ‖S1 w.h θ T - Lin1 w.h θ T‖ ≤ δ * T * Real.log T ^ 2
  s2red : ∀ (w : Weight) {θ : ℝ}, 0 < θ → θ < 1 / 2 →
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |S2 w.h θ T - (M2inf w.h θ T + (PrimeLin w.h θ T).re)| ≤ δ * T * Real.log T ^ 3
  a1 : ∀ (w : Weight) {θ : ℝ}, 0 < θ → θ < 1 / 2 →
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ‖Lin1 w.h θ T - Main1 w.h θ T‖ ≤ δ * T * Real.log T ^ 2
  aP : ∀ (w : Weight) {θ : ℝ}, 0 < θ → θ < 1 / 2 →
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ‖PrimeLin w.h θ T - MainP w.h θ T‖ ≤ δ * T * Real.log T ^ 3
  m1 : ∀ (w : Weight) {θ : ℝ}, 0 < θ → θ < 1 / 2 →
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ‖Main1 w.h θ T - ((c1 θ * w.kap1 * T * Real.log T ^ 2 / (2 * π) : ℝ) : ℂ)‖
        ≤ δ * T * Real.log T ^ 2
  m2 : ∀ (w : Weight) {θ : ℝ}, 0 < θ → θ < 1 / 2 →
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |M2inf w.h θ T + (MainP w.h θ T).re - c2 θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ δ * T * Real.log T ^ 3
  weight : ∀ ε > 0, ∃ w : Weight, w.kap1 ≤ 1 + ε ∧ ∀ x, w.h x ≤ 1 + ε
end BHB
end
end Src_BHB_Interface
section Src_TMA_Window
open MeasureTheory Complex
open scoped BigOperators Real ComplexConjugate ComplexOrder
noncomputable section
namespace TMA
namespace Win
theorem hasDerivAt_poly (c0 c1 c2 c3 c4 c5 c6 c7 c8 u : ℝ) :
    HasDerivAt (fun u : ℝ => c0 * u + c1 / 2 * u ^ 2 + c2 / 3 * u ^ 3 + c3 / 4 * u ^ 4 + c4 / 5 * u ^ 5
        + c5 / 6 * u ^ 6 + c6 / 7 * u ^ 7 + c7 / 8 * u ^ 8 + c8 / 9 * u ^ 9)
      (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 + c5 * u ^ 5 + c6 * u ^ 6 + c7 * u ^ 7
        + c8 * u ^ 8) u := by
  have h := ((((((((((hasDerivAt_id' u).const_mul c0).add
    ((hasDerivAt_pow 2 u).const_mul (c1 / 2))).add
    ((hasDerivAt_pow 3 u).const_mul (c2 / 3))).add
    ((hasDerivAt_pow 4 u).const_mul (c3 / 4))).add
    ((hasDerivAt_pow 5 u).const_mul (c4 / 5))).add
    ((hasDerivAt_pow 6 u).const_mul (c5 / 6))).add
    ((hasDerivAt_pow 7 u).const_mul (c6 / 7))).add
    ((hasDerivAt_pow 8 u).const_mul (c7 / 8))).add
    ((hasDerivAt_pow 9 u).const_mul (c8 / 9)))
  refine h.congr_deriv ?_
  norm_num
  ring
theorem integral_poly (c0 c1 c2 c3 c4 c5 c6 c7 c8 a b : ℝ) :
    ∫ u in a..b, (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 + c5 * u ^ 5 + c6 * u ^ 6
        + c7 * u ^ 7 + c8 * u ^ 8)
      = c0 * (b - a) + c1 / 2 * (b ^ 2 - a ^ 2) + c2 / 3 * (b ^ 3 - a ^ 3) + c3 / 4 * (b ^ 4 - a ^ 4)
        + c4 / 5 * (b ^ 5 - a ^ 5) + c5 / 6 * (b ^ 6 - a ^ 6) + c6 / 7 * (b ^ 7 - a ^ 7)
        + c7 / 8 * (b ^ 8 - a ^ 8) + c8 / 9 * (b ^ 9 - a ^ 9) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_poly c0 c1 c2 c3 c4 c5 c6 c7 c8 x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring
def pw (u : ℝ) : ℝ := 10 / 9 - 4 / 3 * u ^ 2
theorem gwin_of_mem {u : ℝ} (h : |u| ≤ 1 / 2) : gwin u = pw u := by
  unfold gwin alpha pw
  rw [if_pos h]
  ring
end Win
open Win
theorem gwin_eq_zero {u : ℝ} (h : 1 / 2 < |u|) : gwin u = 0 := by
  unfold gwin
  rw [if_neg (not_le.mpr h)]
namespace Win
end Win
namespace Win
end Win
namespace Win
end Win
namespace Win
def gk (t u : ℝ) : ℂ := (gwin u : ℂ) * Complex.exp (Complex.I * t * u)
end Win
namespace Win
theorem gpow_mul_shift (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    gwin u ^ (n + 1) * gwin (u + r)
      = Set.indicator (Set.Icc (-(1 / 2)) (1 / 2 - r)) (fun u => pw u ^ (n + 1) * pw (u + r)) u := by
  by_cases hu : u ∈ Set.Icc (-(1 / 2)) (1 / 2 - r)
  · rw [Set.indicator_of_mem hu]
    have h := Set.mem_Icc.mp hu
    rw [gwin_of_mem (abs_le.mpr ⟨h.1, by linarith [h.2]⟩),
      gwin_of_mem (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)]
  · rw [Set.indicator_of_notMem hu]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with h | h
    · rw [gwin_eq_zero (lt_abs.mpr (Or.inr (by linarith))), zero_pow (Nat.succ_ne_zero n), zero_mul]
    · rw [gwin_eq_zero (u := u + r) (lt_abs.mpr (Or.inl (by linarith))), mul_zero]
theorem integral_gpow_mul_shift (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ u, gwin u ^ (n + 1) * gwin (u + r)
      = ∫ u in (-(1 / 2))..(1 / 2 - r), pw u ^ (n + 1) * pw (u + r) := by
  simp_rw [gpow_mul_shift n hr]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
def agP (r : ℝ) : ℝ := 409 / 405 - 49 / 81 * r - 4 / 3 * r ^ 2 + 80 / 81 * r ^ 3 - 8 / 135 * r ^ 5
theorem ag_eq_agP {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) : ag r = agP r := by
  have h0 : ag r = ∫ u, gwin u ^ (0 + 1) * gwin (u + r) := by
    unfold ag
    simp only [zero_add, pow_one]
  rw [h0, integral_gpow_mul_shift 0 hr hr1]
  have h : ∀ u : ℝ, pw u ^ (0 + 1) * pw (u + r)
      = (100 / 81 - 40 / 27 * r ^ 2) + (-(80 / 27) * r) * u + (-(80 / 27) + 16 / 9 * r ^ 2) * u ^ 2
        + (32 / 9 * r) * u ^ 3 + 16 / 9 * u ^ 4 + 0 * u ^ 5 + 0 * u ^ 6 + 0 * u ^ 7 + 0 * u ^ 8 := by
    intro u
    unfold pw
    ring
  simp_rw [h]
  rw [integral_poly]
  unfold agP
  ring
end Win
theorem I2_eq : I2 = 409 / 405 := by
  unfold I2
  rw [ag_eq_agP le_rfl zero_le_one]
  unfold agP
  norm_num
end TMA
end
end Src_TMA_Window
section Src_TMA_PrimeSum
open MeasureTheory
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace TMA
namespace PrimeSum
theorem sum_Icc_zero_eq_sum_Icc_two (g : ℕ → ℝ) (h0 : g 0 = 0) (h1 : g 1 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 0 N, g n = ∑ n ∈ Finset.Icc 2 N, g n := by
  symm
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intro n hn hn'
    simp only [Finset.mem_Icc] at hn hn'
    have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl | rfl <;> assumption
theorem sum_Ioc_zero_eq_sum_Icc_two (g : ℕ → ℝ) (h1 : g 1 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, g n = ∑ n ∈ Finset.Icc 2 N, g n := by
  symm
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hn ⊢
    omega
  · intro n hn hn'
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hn hn'
    have h : n = 1 := by omega
    subst h
    exact h1
def cf (n : ℕ) : ℝ := Λ n ^ 2 / n
theorem cf_zero : cf 0 = 0 := by simp [cf]
theorem cf_one : cf 1 = 0 := by simp [cf]
theorem cf_sum_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
    |∑ n ∈ Finset.Icc 0 ⌊t⌋₊, cf n - Real.log t ^ 2 / 2| ≤ C * Real.log t := by
  obtain ⟨C, hC⟩ := Zeta23.Cheb.chebyshevMertens.cheb2a
  refine ⟨max C 1, le_max_right _ _, fun t ht => ?_⟩
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht
  rcases lt_or_ge t 2 with h2 | h2
  · have hfl : ⌊t⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      constructor
      · simpa using ht
      · norm_num
        linarith
    have hsum : ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, cf n = 0 := by
      rw [hfl, sum_Icc_zero_eq_sum_Icc_two cf cf_zero cf_one]
      rfl
    have hl2 : Real.log t ≤ 1 := by
      have h := Real.log_le_log (by linarith) h2.le
      linarith [Real.log_two_lt_d9]
    rw [hsum, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have h1 : 1 * Real.log t ≤ max C 1 * Real.log t :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hlog
    have h3 : Real.log t ^ 2 ≤ Real.log t := by
      calc Real.log t ^ 2 = Real.log t * Real.log t := sq _
        _ ≤ Real.log t * 1 := mul_le_mul_of_nonneg_left hl2 hlog
        _ = Real.log t := mul_one _
    linarith
  · have h := hC t h2
    have hsum : ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, cf n = ∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, Λ n ^ 2 / n := by
      rw [sum_Icc_zero_eq_sum_Icc_two cf cf_zero cf_one,
        sum_Ioc_zero_eq_sum_Icc_two (fun n : ℕ => Λ n ^ 2 / (n : ℝ)) (by simp)]
      rfl
    rw [hsum]
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog)
end PrimeSum
open PrimeSum
namespace PrimeSum
theorem primeSum_asymp_aux (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {C D : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ t : ℝ, 1 ≤ t →
      |∑ n ∈ Finset.Icc 0 ⌊t⌋₊, cf n - Real.log t ^ 2 / 2| ≤ C * Real.log t)
    (hD : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖deriv F u‖ ≤ D) (X : ℝ) (hX : 2 ≤ X) :
    |∑ n ∈ Finset.Icc 2 ⌊X⌋₊, Λ n ^ 2 / n * F (Real.log n / Real.log X)
        - Real.log X ^ 2 * ∫ r in (0 : ℝ)..1, r * F r| ≤ (|F 1| + D) * C * Real.log X := by
  have hF'c : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by simp))
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  set L := Real.log X with hLdef
  set f : ℝ → ℝ := fun t => F (Real.log t / L) with hf
  set f' : ℝ → ℝ := fun t => deriv F (Real.log t / L) * (t⁻¹ / L) with hf'
  have hfd : ∀ t : ℝ, 0 < t → HasDerivAt f (f' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => Real.log t / L) (t⁻¹ / L) t :=
      (Real.hasDerivAt_log ht.ne').div_const L
    exact (hFd (Real.log t / L)).hasDerivAt.comp t h1
  have hderiv : ∀ t : ℝ, 0 < t → deriv f t = f' t := fun t ht => (hfd t ht).deriv
  have hlogc : ContinuousOn Real.log (Set.Icc 1 X) :=
    Real.continuousOn_log.mono (fun t ht => by
      have : (0 : ℝ) < t := by linarith [ht.1]
      exact this.ne')
  have hinvc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc 1 X) :=
    continuousOn_inv₀.mono (fun t ht => by
      have : (0 : ℝ) < t := by linarith [ht.1]
      exact this.ne')
  have hf'cont : ContinuousOn f' (Set.Icc 1 X) :=
    (hF'c.comp_continuousOn (hlogc.div_const L)).mul (hinvc.div_const L)
  have hf_diff : ∀ t ∈ Set.Icc 1 X, DifferentiableAt ℝ f t :=
    fun t ht => (hfd t (by linarith [ht.1])).differentiableAt
  have hderiv_Icc : ∀ t ∈ Set.Icc 1 X, deriv f t = f' t :=
    fun t ht => hderiv t (by linarith [ht.1])
  have hf_int : IntegrableOn (deriv f) (Set.Icc 1 X) :=
    hf'cont.integrableOn_Icc.congr_fun (fun t ht => (hderiv_Icc t ht).symm) measurableSet_Icc
  have abel := sum_mul_eq_sub_integral_mul₀ cf cf_zero X hf_diff hf_int
  have hfX : f X = F 1 := by
    simp only [hf]
    rw [div_self hL.ne']
  have hsumeq : ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, Λ n ^ 2 / n * F (Real.log n / L)
      = ∑ k ∈ Finset.Icc 0 ⌊X⌋₊, f k * cf k := by
    rw [sum_Icc_zero_eq_sum_Icc_two (fun k : ℕ => f k * cf k) (by simp [cf_zero])
      (by simp [cf_one])]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [hf, cf]
    ring
  set S : ℝ → ℝ := fun t => ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, cf k with hS
  have h_int_S : IntegrableOn (fun t => deriv f t * S t) (Set.Ioc 1 X) :=
    (integrableOn_mul_sum_Icc cf zero_le_one hf_int).mono_set Set.Ioc_subset_Icc_self
  have h_int_main : IntegrableOn (fun t => deriv f t * (Real.log t ^ 2 / 2)) (Set.Ioc 1 X) := by
    have hc : ContinuousOn (fun t => f' t * (Real.log t ^ 2 / 2)) (Set.Icc 1 X) :=
      hf'cont.mul ((hlogc.pow 2).div_const 2)
    refine (hc.integrableOn_Icc.congr_fun (fun t ht => ?_) measurableSet_Icc).mono_set
      Set.Ioc_subset_Icc_self
    show f' t * (Real.log t ^ 2 / 2) = deriv f t * (Real.log t ^ 2 / 2)
    rw [hderiv_Icc t ht]
  have hsplit : ∫ t in Set.Ioc 1 X, deriv f t * S t
      = (∫ t in Set.Ioc 1 X, deriv f t * (Real.log t ^ 2 / 2))
        + ∫ t in Set.Ioc 1 X, deriv f t * (S t - Real.log t ^ 2 / 2) := by
    have h := integral_sub h_int_S h_int_main
    have h2 : ∫ t in Set.Ioc 1 X, deriv f t * (S t - Real.log t ^ 2 / 2)
        = ∫ t in Set.Ioc 1 X, (deriv f t * S t - deriv f t * (Real.log t ^ 2 / 2)) := by
      congr 1
      ext t
      ring
    rw [h2, h]
    ring
  have hcv : ∫ t in (1 : ℝ)..X, ((fun u => u ^ 2 * deriv F u) ∘ (fun t => Real.log t / L)) t
        * (t⁻¹ / L) = ∫ u in (0 : ℝ)..1, u ^ 2 * deriv F u := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := 1) (b := X)
      (f := fun t => Real.log t / L) (f' := fun t => t⁻¹ / L) (g := fun u => u ^ 2 * deriv F u)
      (fun t ht => by
        rw [Set.uIcc_of_le hX1] at ht
        exact (Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)).div_const L)
      (by
        rw [Set.uIcc_of_le hX1]
        exact hinvc.div_const L)
      ((continuous_id.pow 2).mul hF'c)
    rw [h]
    simp only [Real.log_one, zero_div]
    rw [div_self hL.ne']
  have hmain : ∫ t in Set.Ioc 1 X, deriv f t * (Real.log t ^ 2 / 2)
      = L ^ 2 / 2 * ∫ u in (0 : ℝ)..1, u ^ 2 * deriv F u := by
    rw [← hcv, ← intervalIntegral.integral_of_le hX1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hX1] at ht
    simp only [Function.comp]
    rw [hderiv_Icc t ht]
    simp only [hf']
    field_simp
  have hparts : ∫ u in (0 : ℝ)..1, u ^ 2 * deriv F u
      = F 1 - 2 * ∫ u in (0 : ℝ)..1, u * F u := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
      (u := fun u : ℝ => u ^ 2) (v := F) (u' := fun u : ℝ => 2 * u) (v' := deriv F)
      (fun x _ => by simpa using hasDerivAt_pow 2 x)
      (fun x _ => (hFd x).hasDerivAt)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      (hF'c.intervalIntegrable _ _)
    rw [h, ← intervalIntegral.integral_const_mul]
    have h2 : ∫ x in (0 : ℝ)..1, 2 * x * F x = ∫ x in (0 : ℝ)..1, 2 * (x * F x) := by
      congr 1
      ext x
      ring
    rw [h2]
    ring
  have herr : ‖∫ t in Set.Ioc 1 X, deriv f t * (S t - Real.log t ^ 2 / 2)‖ ≤ D * C * L := by
    have hbound_int : IntegrableOn (fun t : ℝ => D * C * t⁻¹) (Set.Ioc 1 X) :=
      ((continuousOn_const.mul hinvc).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 1 X)),
        ‖deriv f t * (S t - Real.log t ^ 2 / 2)‖ ≤ D * C * t⁻¹ := by
      refine (ae_restrict_mem measurableSet_Ioc).mono (fun t ht => ?_)
      have ht1 : 1 ≤ t := ht.1.le
      have htpos : 0 < t := by linarith
      have hlt0 : 0 ≤ Real.log t := Real.log_nonneg ht1
      have hltL : Real.log t ≤ L := Real.log_le_log htpos ht.2
      have hu : Real.log t / L ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hlt0 hL.le, (div_le_one hL).mpr hltL⟩
      have hE := hC t ht1
      rw [hderiv t htpos, norm_mul, Real.norm_eq_abs (S t - Real.log t ^ 2 / 2)]
      simp only [hf', norm_mul, norm_div, norm_inv, Real.norm_eq_abs, abs_of_pos htpos,
        abs_of_pos hL]
      have h1 : |deriv F (Real.log t / L)| ≤ D := hD _ hu
      have htinv : 0 < t⁻¹ := inv_pos.mpr htpos
      calc |deriv F (Real.log t / L)| * (t⁻¹ / L) * |S t - Real.log t ^ 2 / 2|
          ≤ D * (t⁻¹ / L) * (C * Real.log t) := by
            apply mul_le_mul _ hE (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = D * C * t⁻¹ * (Real.log t / L) := by ring
        _ ≤ D * C * t⁻¹ * 1 := by
            apply mul_le_mul_of_nonneg_left hu.2
            positivity
        _ = D * C * t⁻¹ := by ring
    calc ‖∫ t in Set.Ioc 1 X, deriv f t * (S t - Real.log t ^ 2 / 2)‖
        ≤ ∫ t in Set.Ioc 1 X, D * C * t⁻¹ := norm_integral_le_of_norm_le hbound_int hae
      _ = D * C * L := by
          rw [← intervalIntegral.integral_of_le hX1, intervalIntegral.integral_const_mul,
            integral_inv_of_pos one_pos hXpos, div_one]
  have hEX := hC X hX1
  rw [hsumeq, abel, hfX, hsplit, hmain, hparts]
  have hid : F 1 * ∑ k ∈ Finset.Icc 0 ⌊X⌋₊, cf k
        - (L ^ 2 / 2 * (F 1 - 2 * ∫ u in (0 : ℝ)..1, u * F u)
          + ∫ t in Set.Ioc 1 X, deriv f t * (S t - Real.log t ^ 2 / 2))
        - L ^ 2 * ∫ r in (0 : ℝ)..1, r * F r
      = F 1 * (∑ k ∈ Finset.Icc 0 ⌊X⌋₊, cf k - L ^ 2 / 2)
        - ∫ t in Set.Ioc 1 X, deriv f t * (S t - Real.log t ^ 2 / 2) := by ring
  rw [hid]
  calc |F 1 * (∑ k ∈ Finset.Icc 0 ⌊X⌋₊, cf k - L ^ 2 / 2)
          - ∫ t in Set.Ioc 1 X, deriv f t * (S t - Real.log t ^ 2 / 2)|
      ≤ |F 1 * (∑ k ∈ Finset.Icc 0 ⌊X⌋₊, cf k - L ^ 2 / 2)|
          + |∫ t in Set.Ioc 1 X, deriv f t * (S t - Real.log t ^ 2 / 2)| := abs_sub _ _
    _ ≤ |F 1| * (C * L) + D * C * L := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hEX (abs_nonneg _)) herr
    _ = (|F 1| + D) * C * L := by ring
end PrimeSum
theorem primeSum_asymp (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) :
    ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
      |∑ n ∈ Finset.Icc 2 ⌊X⌋₊, Λ n ^ 2 / n * F (Real.log n / Real.log X)
          - Real.log X ^ 2 * ∫ r in (0 : ℝ)..1, r * F r| ≤ C * Real.log X := by
  obtain ⟨C, hC1, hC⟩ := cf_sum_bound
  have hF'c : Continuous (deriv F) := hF.continuous_deriv le_rfl
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF'c.continuousOn (s := Set.Icc (0 : ℝ) 1))
  exact ⟨(|F 1| + D) * C, fun X hX => primeSum_asymp_aux F hF (by linarith) hC hD X hX⟩
namespace PrimeSum
theorem sum_le_sum_of_param {s J : Finset ℕ} (φ : ℕ → ℕ) (f g : ℕ → ℝ) (hg : ∀ j ∈ J, 0 ≤ g j)
    (hf : ∀ b ∈ s, f b ≤ 0 ∨ ∃ j ∈ J, b = φ j ∧ f b ≤ g j) :
    ∑ b ∈ s, f b ≤ ∑ j ∈ J, g j := by
  calc ∑ b ∈ s, f b ≤ ∑ b ∈ s, ∑ j ∈ J, (if φ j = b then g j else 0) := by
        apply Finset.sum_le_sum
        intro b hb
        have hnn : ∀ j ∈ J, 0 ≤ (if φ j = b then g j else 0) := by
          intro j hj
          split_ifs
          · exact hg j hj
          · exact le_rfl
        rcases hf b hb with h | ⟨j, hj, rfl, hfg⟩
        · exact h.trans (Finset.sum_nonneg hnn)
        · calc f (φ j) ≤ g j := hfg
            _ = (if φ j = φ j then g j else 0) := by simp
            _ ≤ _ := Finset.single_le_sum hnn hj
    _ = ∑ j ∈ J, ∑ b ∈ s, (if φ j = b then g j else 0) := Finset.sum_comm
    _ ≤ ∑ j ∈ J, g j := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.sum_ite_eq s (φ j) (fun _ => g j)]
        split_ifs
        · exact le_rfl
        · exact hg j hj
end PrimeSum
end TMA
end
end Src_TMA_PrimeSum
section Src_TMA_Kernel
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace TMA
theorem cw_nonneg (w : HeightWeight) (T : ℝ) (ρ : ℂ) : 0 ≤ cw w.h T ρ :=
  mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
namespace Kernel
def Fx (w : HeightWeight) (T σ x : ℝ) (u : ℝ) : ℂ :=
  (T : ℂ) * w.k (T * (u - σ * Real.log T * x))
theorem Fx_contDiff (w : HeightWeight) (T σ x : ℝ) : ContDiff ℝ 2 (Fx w T σ x) := by
  unfold Fx
  exact contDiff_const.mul (w.k_contDiff.comp (by fun_prop))
theorem k_hasCompactSupport (w : HeightWeight) : HasCompactSupport w.k :=
  Zeta23.hasCompactSupport_of_support_subset_abs w.k_supp
theorem k_integrable (w : HeightWeight) : Integrable w.k :=
  w.k_contDiff.continuous.integrable_of_hasCompactSupport (k_hasCompactSupport w)
theorem Fx_hasCompactSupport (w : HeightWeight) {T : ℝ} (hT : 0 < T) (σ x : ℝ) :
    HasCompactSupport (Fx w T σ x) := by
  have key : ∀ u, Fx w T σ x u ≠ 0 → |u| ≤ w.kappa / T + |σ * Real.log T * x| := by
    intro u hu
    have hk : w.k (T * (u - σ * Real.log T * x)) ≠ 0 := by
      intro h0; apply hu; unfold Fx; rw [h0, mul_zero]
    have h1 := w.k_supp _ hk
    rw [abs_mul, abs_of_pos hT] at h1
    have h2 : |u - σ * Real.log T * x| ≤ w.kappa / T := by
      rw [le_div_iff₀ hT]; linarith [mul_comm T |u - σ * Real.log T * x|]
    calc |u| = |(u - σ * Real.log T * x) + σ * Real.log T * x| := by ring_nf
      _ ≤ |u - σ * Real.log T * x| + |σ * Real.log T * x| := abs_add_le _ _
      _ ≤ _ := by linarith
  exact Zeta23.hasCompactSupport_of_support_subset_abs key
theorem paperFT_Fx (w : HeightWeight) {T : ℝ} (hT : 0 < T) (σ x : ℝ) (z : ℂ) :
    Zeta23.paperFT (Fx w T σ x) z
      = Complex.exp (Complex.I * z * ((σ * Real.log T * x : ℝ) : ℂ)) * Zeta23.paperFT w.k (z / T) := by
  set c : ℝ := σ * Real.log T * x with hc
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  set G : ℝ → ℂ :=
    fun v => (T : ℂ) * (w.k v * Complex.exp (Complex.I * z * ((v / T + c : ℝ) : ℂ))) with hG
  have h1 : Zeta23.paperFT (Fx w T σ x) z = ∫ u : ℝ, G (T * (u - c)) := by
    unfold Zeta23.paperFT Fx
    congr 1; ext u
    simp only [hG]
    have : T * (u - c) / T + c = u := by field_simp; ring
    rw [this]; ring
  rw [h1, integral_sub_right_eq_self (fun u : ℝ => G (T * u)) c,
    Measure.integral_comp_mul_left G T, abs_of_pos (inv_pos.mpr hT)]
  simp only [hG]
  rw [Zeta23.integral_const_mul_C, Complex.real_smul, ← mul_assoc]
  have : ((T⁻¹ : ℝ) : ℂ) * (T : ℂ) = 1 := by
    rw [Complex.ofReal_inv]; exact inv_mul_cancel₀ hT0
  rw [this, one_mul]
  unfold Zeta23.paperFT
  rw [← Zeta23.integral_const_mul_C]
  congr 1; ext v
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring
theorem gammaOf_eq_im (hRH : RiemannHypothesis) {ρ : ℂ} (hρ : Zeta23.IsNontrivialZero ρ) :
    Zeta23.gammaOf ρ = (ρ.im : ℂ) := by
  have hre := Zeta23.RH_implies_on_line hRH hρ
  unfold Zeta23.gammaOf
  rw [div_eq_iff Complex.I_ne_zero]
  apply Complex.ext <;> simp [hre]
theorem zero_term (hRH : RiemannHypothesis) (w : HeightWeight) {T : ℝ} (hT : 0 < T) (σ x : ℝ)
    (ρ : Zeta23.zetaZeroConfig.carrier) :
    (Zeta23.zetaZeroConfig.mult ρ : ℂ) * Zeta23.paperFT (Fx w T σ x) (Zeta23.gammaOf ρ)
      = (cw w.h T ρ : ℂ) * phase T σ ρ x := by
  have hρ : Zeta23.IsNontrivialZero (ρ : ℂ) := ρ.2
  rw [gammaOf_eq_im hRH hρ, paperFT_Fx w hT]
  have h1 : (((ρ : ℂ).im : ℝ) : ℂ) / (T : ℂ) = (((ρ : ℂ).im / T : ℝ) : ℂ) := by push_cast; rfl
  have h2 : Complex.I * (((ρ : ℂ).im : ℝ) : ℂ) * ((σ * Real.log T * x : ℝ) : ℂ)
      = Complex.I * ((σ * Real.log T * (ρ : ℂ).im * x : ℝ) : ℂ) := by push_cast; ring
  rw [h1, w.h_eq, h2]
  unfold cw phase
  rw [Zeta23.zetaZeroConfig_mult]
  push_cast
  ring
theorem summable_cw_phase (hRH : RiemannHypothesis) (w : HeightWeight) {T : ℝ} (hT : 0 < T)
    (σ x : ℝ) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (cw w.h T ρ : ℂ) * phase T σ ρ x) := by
  have h := (Zeta23.WeilEF.EF_lit_zetaZeroConfig (Fx w T σ x) (Fx_contDiff w T σ x)
    (Fx_hasCompactSupport w hT σ x)).1
  exact h.congr (fun ρ => zero_term hRH w hT σ x ρ)
theorem Kfull_eq_literatureRHS (hRH : RiemannHypothesis) (w : HeightWeight) {T : ℝ} (hT : 0 < T)
    (σ x : ℝ) : Kfull w.h T σ x = Zeta23.EF.literatureRHS (Fx w T σ x) := by
  rw [← (Zeta23.WeilEF.EF_lit_zetaZeroConfig (Fx w T σ x) (Fx_contDiff w T σ x)
    (Fx_hasCompactSupport w hT σ x)).2]
  unfold Kfull
  exact tsum_congr (fun ρ => (zero_term hRH w hT σ x ρ).symm)
theorem phase_zero (T σ : ℝ) (ρ : ℂ) : phase T σ ρ 0 = 1 := by simp [phase]
end Kernel
theorem summable_cw (hRH : RiemannHypothesis) (w : HeightWeight) {T : ℝ} (hT : 0 < T) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => cw w.h T ρ) := by
  have h := Kernel.summable_cw_phase hRH w hT 0 0
  simp only [Kernel.phase_zero, mul_one] at h
  exact Complex.summable_ofReal.mp h
namespace Kernel
end Kernel
namespace Kernel
theorem Fx_log (w : HeightWeight) {T σ : ℝ} (hσL : σ * Real.log T ≠ 0) (x : ℝ) (n : ℕ) :
    Fx w T σ x (Real.log n) = packet w.k T σ (lamOf T σ n) x := by
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul hσL
  have hL0 : Real.log T ≠ 0 := right_ne_zero_of_mul hσL
  unfold Fx packet lamOf Asc
  congr 2
  field_simp
  ring
theorem Fx_neg_log (w : HeightWeight) {T σ : ℝ} (hσL : σ * Real.log T ≠ 0) (x : ℝ) (n : ℕ) :
    Fx w T σ x (-Real.log n) = packet w.k T σ (-(lamOf T σ n)) x := by
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul hσL
  have hL0 : Real.log T ≠ 0 := right_ne_zero_of_mul hσL
  unfold Fx packet lamOf Asc
  congr 2
  field_simp
  ring
theorem k_eq_zero_of_lt (w : HeightWeight) {u : ℝ} (hu : w.kappa < |u|) : w.k u = 0 := by
  by_contra h
  exact absurd (w.k_supp u h) (not_le.mpr hu)
theorem prime_tsum (w : HeightWeight) {T σ : ℝ} (hT : 1 < T) (hTκ : w.kappa ≤ T * Real.log 2)
    (hσ : 0 < σ) {x : ℝ} (hx : |x| ≤ 1) :
    ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ)
        * (Fx w T σ x (Real.log n) + Fx w T σ x (-Real.log n))
      = ∑ n ∈ Finset.Icc 2 (Nmax T σ), (lamCoeff n : ℂ)
        * (packet w.k T σ (lamOf T σ n) x + packet w.k T σ (-(lamOf T σ n)) x) := by
  have hT0 : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos hT
  have hσL : σ * Real.log T ≠ 0 := (mul_pos hσ hL).ne'
  rw [tsum_eq_sum (s := Finset.Icc 2 (Nmax T σ))]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Fx_log w hσL, Fx_neg_log w hσL]
    rfl
  · intro n hn
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with hn | hn
    · have h0 : (Λ n : ℝ) = 0 := by
        interval_cases n
        · simp
        · exact ArithmeticFunction.vonMangoldt_apply_one
      rw [h0]; simp
    · have hpow : 0 < T ^ σ := Real.rpow_pos_of_pos hT0 σ
      have hn' : 2 * T ^ σ < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hn
      have hlog : Real.log 2 + σ * Real.log T < Real.log n := by
        have := Real.log_lt_log (by positivity) hn'
        rwa [Real.log_mul (by norm_num) hpow.ne', Real.log_rpow hT0] at this
      obtain ⟨hx1, hx2⟩ := abs_le.mp hx
      have hc1 : σ * Real.log T * x ≤ σ * Real.log T := by
        nlinarith [mul_pos hσ hL]
      have hc2 : -(σ * Real.log T) ≤ σ * Real.log T * x := by
        nlinarith [mul_pos hσ hL]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : Fx w T σ x (Real.log n) = 0 := by
        unfold Fx
        rw [k_eq_zero_of_lt w, mul_zero]
        have : T * Real.log 2 < T * (Real.log n - σ * Real.log T * x) :=
          mul_lt_mul_of_pos_left (by linarith) hT0
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      have h2 : Fx w T σ x (-Real.log n) = 0 := by
        unfold Fx
        rw [k_eq_zero_of_lt w, mul_zero]
        have : T * (-Real.log n - σ * Real.log T * x) < T * (-Real.log 2) :=
          mul_lt_mul_of_pos_left (by linarith) hT0
        exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
      rw [h1, h2, add_zero, mul_zero]
def rho (r : ℝ) : ℝ :=
  Zeta23.EF.gammaBracket r - (1 / 2) * Real.log (r ^ 2 + 1) + Real.log (2 * π)
theorem gammaBracket_eq_mu (r : ℝ) : Zeta23.EF.gammaBracket r = 2 * π * Zeta23.mu r := by
  unfold Zeta23.EF.gammaBracket Zeta23.mu
  field_simp
theorem continuous_gammaBracket : Continuous Zeta23.EF.gammaBracket := by
  have : Zeta23.EF.gammaBracket = fun r => 2 * π * Zeta23.mu r := funext gammaBracket_eq_mu
  rw [this]
  exact continuous_const.mul Zeta23.gammaFacts.smooth.continuous
theorem continuous_rho : Continuous rho := by
  unfold rho
  refine (continuous_gammaBracket.sub (continuous_const.mul ?_)).add continuous_const
  exact Continuous.log (by fun_prop) (fun r => by positivity)
theorem rho_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |rho r| ≤ C / (1 + r ^ 2) := by
  obtain ⟨C, hC⟩ := Zeta23.gammaFacts.stirling
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_rho.continuousOn (s := Set.Icc (-1 : ℝ) 1))
  have hπ := Real.pi_pos
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  refine ⟨2 * (max M 0 + (2 * π * |C| + 1 / 2)), by positivity, fun r => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt |r| 1 with hr | hr
  · have h1 := hM r (abs_le.mp hr)
    rw [Real.norm_eq_abs] at h1
    have hr2 : r ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
    have h2 : |rho r| ≤ max M 0 := h1.trans (le_max_left _ _)
    have h3 : 0 ≤ 2 * π * |C| + 1 / 2 := by positivity
    calc |rho r| * (1 + r ^ 2) ≤ max M 0 * 2 :=
          mul_le_mul h2 (by linarith) (by positivity) hM0
      _ ≤ _ := by linarith
  · have hst := hC r hr.le
    have hr2 : 1 < r ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
    have hr2pos : 0 < r ^ 2 := by linarith
    have habs : 0 < |r| := by linarith
    have hlogsq : Real.log (r ^ 2) = 2 * Real.log |r| := by
      rw [← sq_abs, Real.log_pow]; norm_num
    have hsplit : Real.log (r ^ 2 + 1) = Real.log (r ^ 2) + Real.log (1 + 1 / r ^ 2) := by
      rw [← Real.log_mul hr2pos.ne' (by positivity)]
      congr 1
      rw [mul_add, mul_one, mul_one_div_cancel hr2pos.ne']
    have key : rho r = 2 * π * (Zeta23.mu r - 1 / (2 * π) * Real.log (|r| / (2 * π)))
        - (1 / 2) * Real.log (1 + 1 / r ^ 2) := by
      unfold rho
      rw [gammaBracket_eq_mu, hsplit, hlogsq, Real.log_div habs.ne' (by positivity)]
      field_simp
      ring
    have hl0 : 0 ≤ Real.log (1 + 1 / r ^ 2) := Real.log_nonneg (by
      have : 0 ≤ 1 / r ^ 2 := by positivity
      linarith)
    have hl1 : Real.log (1 + 1 / r ^ 2) ≤ 1 / r ^ 2 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / r ^ 2 by positivity)
      linarith
    have hCle : C / r ^ 2 ≤ |C| / r ^ 2 := by gcongr; exact le_abs_self C
    have h5 : |rho r| ≤ (2 * π * |C| + 1 / 2) / r ^ 2 := by
      rw [key]
      calc |2 * π * (Zeta23.mu r - 1 / (2 * π) * Real.log (|r| / (2 * π)))
              - (1 / 2) * Real.log (1 + 1 / r ^ 2)|
          ≤ |2 * π * (Zeta23.mu r - 1 / (2 * π) * Real.log (|r| / (2 * π)))|
              + |(1 / 2) * Real.log (1 + 1 / r ^ 2)| := abs_sub _ _
        _ = 2 * π * |Zeta23.mu r - 1 / (2 * π) * Real.log (|r| / (2 * π))|
              + (1 / 2) * Real.log (1 + 1 / r ^ 2) := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 * Real.log (1 + 1 / r ^ 2))]
        _ ≤ 2 * π * (|C| / r ^ 2) + (1 / 2) * (1 / r ^ 2) := by
            gcongr
            exact hst.trans hCle
        _ = (2 * π * |C| + 1 / 2) / r ^ 2 := by ring
    have h3 : 0 ≤ 2 * π * |C| + 1 / 2 := by positivity
    calc |rho r| * (1 + r ^ 2) ≤ (2 * π * |C| + 1 / 2) / r ^ 2 * (1 + r ^ 2) := by gcongr
      _ = (2 * π * |C| + 1 / 2) * ((1 + r ^ 2) / r ^ 2) := by ring
      _ ≤ (2 * π * |C| + 1 / 2) * 2 := by
          gcongr
          rw [div_le_iff₀ hr2pos]; linarith
      _ ≤ _ := by linarith
def komega (w : HeightWeight) (T y : ℝ) : ℂ :=
  (1 / (2 * π) : ℂ) * ∫ s, (w.h s : ℂ) * (omegaT T s : ℂ) * Complex.exp (Complex.I * s * y)
def Rterm (w : HeightWeight) (T y : ℝ) : ℂ :=
  ((T : ℂ) / (2 * π)) * ∫ s, (w.h s : ℂ) * (rho (T * s) : ℂ) * Complex.exp (Complex.I * s * y)
theorem omega_split {T : ℝ} (hT : 0 < T) (s : ℝ) :
    Zeta23.EF.gammaBracket (T * s) = Real.log (T / (2 * π)) + omegaT T s + rho (T * s) := by
  unfold rho omegaT
  have h1 : s ^ 2 + 1 / T ^ 2 = ((T * s) ^ 2 + 1) / T ^ 2 := by field_simp
  rw [h1, Real.log_div hT.ne' (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_pow]
  push_cast; ring
theorem norm_cexp_I_real (s y : ℝ) : ‖Complex.exp (Complex.I * s * y)‖ = 1 := by
  rw [Complex.norm_exp]; simp
theorem integrable_h_exp (w : HeightWeight) (y : ℝ) :
    Integrable (fun s : ℝ => (w.h s : ℂ) * Complex.exp (Complex.I * s * y)) := by
  refine (w.h_int.ofReal).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun s => ?_)
  rw [norm_cexp_I_real]
theorem integrable_h_rho_exp (w : HeightWeight) (T y : ℝ) :
    Integrable (fun s : ℝ =>
      (w.h s : ℂ) * (rho (T * s) : ℂ) * Complex.exp (Complex.I * s * y)) := by
  obtain ⟨C, hC0, hC⟩ := rho_bound
  have h1 : Integrable (fun s : ℝ => (w.h s : ℂ) * (rho (T * s) : ℂ)) := by
    refine (w.h_int.ofReal).mul_bdd (c := C) ?_ (Filter.Eventually.of_forall fun s => ?_)
    · exact (Complex.continuous_ofReal.comp
        (continuous_rho.comp (by fun_prop))).aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hC _).trans (div_le_self hC0 (by nlinarith [sq_nonneg (T * s)]))
  refine h1.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun s => ?_)
  rw [norm_cexp_I_real]
theorem integrable_total (w : HeightWeight) {T : ℝ} (hT : 0 < T) (σ x : ℝ) :
    Integrable (fun s : ℝ => Zeta23.paperFT (Fx w T σ x) ((T * s : ℝ) : ℂ)
      * (Zeta23.EF.gammaBracket (T * s) : ℂ)) := by
  have h := Zeta23.EF.integrable_paperFT_mul_mu (Fx_contDiff w T σ x)
    (Fx_hasCompactSupport w hT σ x) Zeta23.gammaFacts
  have h2 : Integrable (fun τ : ℝ =>
      Zeta23.paperFT (Fx w T σ x) (τ : ℂ) * (Zeta23.EF.gammaBracket τ : ℂ)) := by
    refine (h.const_mul (2 * π : ℂ)).congr (Filter.Eventually.of_forall fun τ => ?_)
    simp only [gammaBracket_eq_mu]; push_cast; ring
  exact h2.comp_mul_left' hT.ne'
theorem paperFT_Fx_scaled (w : HeightWeight) {T : ℝ} (hT : 0 < T) (σ x s : ℝ) :
    Zeta23.paperFT (Fx w T σ x) ((T * s : ℝ) : ℂ)
      = (w.h s : ℂ) * Complex.exp (Complex.I * s * ((Asc T σ * x : ℝ) : ℂ)) := by
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  rw [paperFT_Fx w hT]
  have h1 : ((T * s : ℝ) : ℂ) / (T : ℂ) = (s : ℂ) := by push_cast; field_simp
  rw [h1, w.h_eq, mul_comm]
  congr 2
  unfold Asc; push_cast; ring
theorem gamma_split (w : HeightWeight) {T : ℝ} (hT : 0 < T) (σ x : ℝ) :
    (1 / (2 * π) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (Fx w T σ x) r * (Zeta23.EF.gammaBracket r : ℂ)
      = (Real.log (T / (2 * π)) : ℂ) * packet w.k T σ 0 x
        + (T : ℂ) * komega w T (Asc T σ * x) + Rterm w T (Asc T σ * x) := by
  have hsub : ∫ r : ℝ, Zeta23.paperFT (Fx w T σ x) r * (Zeta23.EF.gammaBracket r : ℂ)
      = (T : ℂ) * ∫ s : ℝ, Zeta23.paperFT (Fx w T σ x) ((T * s : ℝ) : ℂ)
          * (Zeta23.EF.gammaBracket (T * s) : ℂ) := by
    rw [Measure.integral_comp_mul_left
      (fun r : ℝ => Zeta23.paperFT (Fx w T σ x) r * (Zeta23.EF.gammaBracket r : ℂ)) T,
      abs_of_pos (inv_pos.mpr hT), Complex.real_smul, ← mul_assoc, Complex.ofReal_inv,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hT.ne'), one_mul]
  have hI1 := integrable_h_exp w (Asc T σ * x)
  have hI3 := integrable_h_rho_exp w T (Asc T σ * x)
  have hItot := integrable_total w hT σ x
  have hpt : ∀ s : ℝ, Zeta23.paperFT (Fx w T σ x) ((T * s : ℝ) : ℂ)
        * (Zeta23.EF.gammaBracket (T * s) : ℂ)
      = ((Real.log (T / (2 * π)) : ℂ)
            * ((w.h s : ℂ) * Complex.exp (Complex.I * s * ((Asc T σ * x : ℝ) : ℂ)))
          + (w.h s : ℂ) * (omegaT T s : ℂ) * Complex.exp (Complex.I * s * ((Asc T σ * x : ℝ) : ℂ)))
        + (w.h s : ℂ) * (rho (T * s) : ℂ) * Complex.exp (Complex.I * s * ((Asc T σ * x : ℝ) : ℂ)) := by
    intro s
    rw [paperFT_Fx_scaled w hT, omega_split hT s]
    push_cast; ring
  have hb : Integrable (fun s : ℝ =>
      (w.h s : ℂ) * (omegaT T s : ℂ) * Complex.exp (Complex.I * s * ((Asc T σ * x : ℝ) : ℂ))) := by
    refine ((hItot.sub (hI1.const_mul (Real.log (T / (2 * π)) : ℂ))).sub hI3).congr
      (Filter.Eventually.of_forall fun s => ?_)
    simp only [Pi.sub_apply]
    rw [hpt s]; ring
  have hint : ∫ s : ℝ, Zeta23.paperFT (Fx w T σ x) ((T * s : ℝ) : ℂ)
        * (Zeta23.EF.gammaBracket (T * s) : ℂ)
      = (Real.log (T / (2 * π)) : ℂ)
            * (∫ s : ℝ, (w.h s : ℂ) * Complex.exp (Complex.I * s * ((Asc T σ * x : ℝ) : ℂ)))
          + (∫ s : ℝ, (w.h s : ℂ) * (omegaT T s : ℂ)
              * Complex.exp (Complex.I * s * ((Asc T σ * x : ℝ) : ℂ)))
          + ∫ s : ℝ, (w.h s : ℂ) * (rho (T * s) : ℂ)
              * Complex.exp (Complex.I * s * ((Asc T σ * x : ℝ) : ℂ)) := by
    have hA : Integrable (fun s : ℝ => (Real.log (T / (2 * π)) : ℂ)
        * ((w.h s : ℂ) * Complex.exp (Complex.I * s * ((Asc T σ * x : ℝ) : ℂ)))) :=
      hI1.const_mul _
    have hAB : Integrable (fun s : ℝ => (Real.log (T / (2 * π)) : ℂ)
          * ((w.h s : ℂ) * Complex.exp (Complex.I * s * ((Asc T σ * x : ℝ) : ℂ)))
        + (w.h s : ℂ) * (omegaT T s : ℂ)
          * Complex.exp (Complex.I * s * ((Asc T σ * x : ℝ) : ℂ))) := hA.add hb
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add hAB hI3,
      integral_add hA hb, Zeta23.integral_const_mul_C]
  have hinv := w.inv (Asc T σ * x)
  rw [hsub, hint]
  unfold komega Rterm packet
  rw [sub_zero, ← hinv]
  ring
theorem norm_Rterm_le (w : HeightWeight) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ y : ℝ, ‖Rterm w T y‖ ≤ C / T := by
  obtain ⟨Cρ, hC0, hCρ⟩ := rho_bound
  obtain ⟨B, hB⟩ := w.h_small
  have hB' : 0 ≤ max B 0 := le_max_right _ _
  have hind_int : Integrable (Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ : ℝ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have hind0 : ∀ s : ℝ, 0 ≤ Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ : ℝ => (1 : ℝ)) s :=
    fun s => Set.indicator_nonneg (fun _ _ => zero_le_one) s
  have hg_int : Integrable (fun s : ℝ =>
      max B 0 * Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ : ℝ => (1 : ℝ)) s + w.h s) :=
    (hind_int.const_mul _).add w.h_int
  have hJ0 : 0 ≤ ∫ s : ℝ,
      (max B 0 * Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ : ℝ => (1 : ℝ)) s + w.h s) :=
    integral_nonneg fun s => add_nonneg (mul_nonneg hB' (hind0 s)) (w.h_nonneg s)
  refine ⟨Cρ * (∫ s : ℝ, (max B 0 * Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ : ℝ => (1 : ℝ)) s
      + w.h s)) / (2 * π), by positivity, fun T hT y => ?_⟩
  have hT0 : 0 < T := by linarith
  have key : ∀ s : ℝ, ‖(w.h s : ℂ) * (rho (T * s) : ℂ) * Complex.exp (Complex.I * s * y)‖
      ≤ Cρ / T ^ 2 * (max B 0 * Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ : ℝ => (1 : ℝ)) s
          + w.h s) := by
    intro s
    rw [norm_mul, norm_mul, norm_cexp_I_real, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (w.h_nonneg s)]
    have hh := w.h_nonneg s
    have h2 : w.h s / (1 + (T * s) ^ 2)
        ≤ (max B 0 * Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ : ℝ => (1 : ℝ)) s + w.h s)
          / T ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      by_cases hs : |s| ≤ 1
      · rw [Set.indicator_of_mem (show s ∈ Set.Icc (-1 : ℝ) 1 from abs_le.mp hs)]
        have h3 : w.h s ≤ max B 0 * s ^ 2 :=
          (hB s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg s))
        have h4 : w.h s * T ^ 2 ≤ max B 0 * s ^ 2 * T ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
        nlinarith [mul_nonneg hh (sq_nonneg (T * s))]
      · rw [Set.indicator_of_notMem (show s ∉ Set.Icc (-1 : ℝ) 1 from fun h => hs (abs_le.mpr h))]
        have hs2 : 1 ≤ s ^ 2 := by
          rw [← sq_abs]; nlinarith [not_le.mp hs]
        have h5 : T ^ 2 ≤ (T * s) ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg T]
        nlinarith
    calc w.h s * |rho (T * s)| ≤ w.h s * (Cρ / (1 + (T * s) ^ 2)) := by
          gcongr; exact hCρ _
      _ = Cρ * (w.h s / (1 + (T * s) ^ 2)) := by ring
      _ ≤ Cρ * ((max B 0 * Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ : ℝ => (1 : ℝ)) s + w.h s)
            / T ^ 2) := by gcongr
      _ = _ := by ring
  have hbd := norm_integral_le_of_norm_le (hg_int.const_mul (Cρ / T ^ 2))
    (Filter.Eventually.of_forall key)
  rw [integral_const_mul] at hbd
  unfold Rterm
  rw [norm_mul]
  have hn : ‖(T : ℂ) / (2 * π)‖ = T / (2 * π) := by
    have : (T : ℂ) / (2 * π) = ((T / (2 * π) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hn]
  calc T / (2 * π) * ‖∫ s : ℝ, (w.h s : ℂ) * (rho (T * s) : ℂ) * Complex.exp (Complex.I * s * y)‖
      ≤ T / (2 * π) * (Cρ / T ^ 2 * ∫ s : ℝ,
          (max B 0 * Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ : ℝ => (1 : ℝ)) s + w.h s)) := by
        gcongr
    _ = _ := by field_simp
theorem norm_paperFT_k_le (w : HeightWeight) {z : ℂ} (hz : ‖z‖ * w.kappa ≤ 1) :
    ‖Zeta23.paperFT w.k z‖ ≤ 2 * ‖z‖ * w.kappa * ∫ u, ‖w.k u‖ := by
  have hk := k_integrable w
  have hke : Integrable (fun u : ℝ => w.k u * Complex.exp (Complex.I * z * u)) :=
    (w.k_contDiff.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
      (k_hasCompactSupport w).mul_right
  have h1 : Zeta23.paperFT w.k z
      = ∫ u : ℝ, w.k u * (Complex.exp (Complex.I * z * u) - 1) := by
    unfold Zeta23.paperFT
    have : ∫ u : ℝ, w.k u * (Complex.exp (Complex.I * z * u) - 1)
        = (∫ u : ℝ, w.k u * Complex.exp (Complex.I * z * u)) - ∫ u, w.k u := by
      rw [← integral_sub hke hk]; congr 1; ext u; ring
    rw [this, w.k_integral_zero, sub_zero]
  rw [h1]
  have hbd := norm_integral_le_of_norm_le (hk.norm.const_mul (2 * ‖z‖ * w.kappa))
    (f := fun u : ℝ => w.k u * (Complex.exp (Complex.I * z * u) - 1))
    (Filter.Eventually.of_forall fun u => ?_)
  · rwa [integral_const_mul] at hbd
  · rw [norm_mul]
    by_cases hu : w.k u = 0
    · simp [hu]
    · have hκ := w.k_supp u hu
      have hn : ‖Complex.I * z * (u : ℂ)‖ = ‖z‖ * |u| := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hle : ‖Complex.I * z * (u : ℂ)‖ ≤ 1 := by
        rw [hn]; exact (mul_le_mul_of_nonneg_left hκ (norm_nonneg z)).trans hz
      have h3 := Complex.norm_exp_sub_one_le hle
      rw [mul_comm]
      gcongr
      calc ‖Complex.exp (Complex.I * z * u) - 1‖ ≤ 2 * ‖Complex.I * z * u‖ := h3
        _ = 2 * (‖z‖ * |u|) := by rw [hn]
        _ ≤ 2 * (‖z‖ * w.kappa) := by gcongr
        _ = _ := by ring
theorem norm_pole_le (w : HeightWeight) {T σ : ℝ} (hT : 1 < T) (hTκ : w.kappa ≤ T)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {x : ℝ} (hx : |x| ≤ 1) {ε : ℂ} (hε : ‖ε‖ = 1 / 2) :
    ‖Zeta23.paperFT (Fx w T σ x) ε‖ ≤ 2 * (w.kappa * ∫ u, ‖w.k u‖) / Real.log T := by
  have hT0 : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos hT
  rw [paperFT_Fx w hT0, norm_mul]
  have hc : |σ * Real.log T * x| ≤ Real.log T := by
    rw [abs_mul, abs_mul, abs_of_nonneg hσ0, abs_of_pos hL]
    calc σ * Real.log T * |x| ≤ 1 * Real.log T * 1 := by gcongr
      _ = Real.log T := by ring
  have hexp : ‖Complex.exp (Complex.I * ε * ((σ * Real.log T * x : ℝ) : ℂ))‖
      ≤ Real.exp (Real.log T / 2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc (Complex.I * ε * ((σ * Real.log T * x : ℝ) : ℂ)).re
        ≤ ‖Complex.I * ε * ((σ * Real.log T * x : ℝ) : ℂ)‖ := Complex.re_le_norm _
      _ = 1 / 2 * |σ * Real.log T * x| := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hε, Complex.norm_real,
            Real.norm_eq_abs]
      _ ≤ Real.log T / 2 := by linarith
  have hzn : ‖ε / (T : ℂ)‖ = 1 / (2 * T) := by
    rw [norm_div, hε, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]; ring
  have hsmall : ‖ε / (T : ℂ)‖ * w.kappa ≤ 1 := by
    rw [hzn, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [w.kappa_pos]
  have hk := norm_paperFT_k_le w hsmall
  rw [hzn] at hk
  have hI0 : 0 ≤ ∫ u, ‖w.k u‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hCp0 : 0 ≤ w.kappa * ∫ u, ‖w.k u‖ := mul_nonneg w.kappa_pos.le hI0
  have hk' : ‖Zeta23.paperFT w.k (ε / T)‖ ≤ (w.kappa * ∫ u, ‖w.k u‖) / T := by
    refine hk.trans (le_of_eq ?_)
    field_simp
  have he : 0 < Real.exp (Real.log T / 2) := Real.exp_pos _
  have hE : Real.exp (Real.log T / 2) * Real.exp (Real.log T / 2) = T := by
    rw [← Real.exp_add, add_halves, Real.exp_log hT0]
  have hE2 : Real.log T / 2 ≤ Real.exp (Real.log T / 2) := by
    linarith [Real.add_one_le_exp (Real.log T / 2)]
  have h1 : Real.exp (Real.log T / 2) / T = 1 / Real.exp (Real.log T / 2) := by
    rw [div_eq_div_iff hT0.ne' he.ne']; linarith
  have h2 : 1 / Real.exp (Real.log T / 2) ≤ 2 / Real.log T := by
    rw [div_le_div_iff₀ he hL]; linarith
  calc ‖Complex.exp (Complex.I * ε * ((σ * Real.log T * x : ℝ) : ℂ))‖
        * ‖Zeta23.paperFT w.k (ε / T)‖
      ≤ Real.exp (Real.log T / 2) * ((w.kappa * ∫ u, ‖w.k u‖) / T) := by gcongr
    _ = (w.kappa * ∫ u, ‖w.k u‖) * (Real.exp (Real.log T / 2) / T) := by ring
    _ = (w.kappa * ∫ u, ‖w.k u‖) * (1 / Real.exp (Real.log T / 2)) := by rw [h1]
    _ ≤ (w.kappa * ∫ u, ‖w.k u‖) * (2 / Real.log T) := by gcongr
    _ = _ := by ring
theorem E_eq (hRH : RiemannHypothesis) (w : HeightWeight) {T σ : ℝ} (hT : 1 < T)
    (hTκ : w.kappa ≤ T * Real.log 2) (hσ : 0 < σ) {x : ℝ} (hx : |x| ≤ 1) :
    Kfull w.h T σ x - K0 w.k T σ x
      = Zeta23.paperFT (Fx w T σ x) (Complex.I / 2)
        + Zeta23.paperFT (Fx w T σ x) (-Complex.I / 2)
        + (T : ℂ) * komega w T (Asc T σ * x) + Rterm w T (Asc T σ * x) := by
  have hT0 : 0 < T := by linarith
  rw [Kfull_eq_literatureRHS hRH w hT0]
  unfold Zeta23.EF.literatureRHS
  rw [prime_tsum w hT hTκ hσ hx, gamma_split w hT0]
  unfold K0
  ring
end Kernel
end TMA
end
end Src_TMA_Kernel
section Src_TMA_Packets
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace TMA
theorem Packets.one_div_le_log_sub_log {n n' : ℕ} (hn : 1 ≤ n) (hnn' : n < n') :
    1 / (n' : ℝ) ≤ Real.log n' - Real.log n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn'pos : (0 : ℝ) < n' := by exact_mod_cast (show 0 < n' by omega)
  have h1 : 1 - ((n' : ℝ) / n)⁻¹ ≤ Real.log ((n' : ℝ) / n) :=
    Real.one_sub_inv_le_log_of_pos (div_pos hn'pos hnpos)
  rw [Real.log_div hn'pos.ne' hnpos.ne'] at h1
  have h2 : (1 : ℝ) / n' ≤ 1 - ((n' : ℝ) / n)⁻¹ := by
    rw [inv_div]
    have h3 : (n : ℝ) + 1 ≤ n' := by exact_mod_cast hnn'
    have h4 : 1 - (n : ℝ) / n' = ((n' : ℝ) - n) / n' := by
      field_simp
    rw [h4]
    exact div_le_div_of_nonneg_right (by linarith) hn'pos.le
  linarith
end TMA
end
end Src_TMA_Packets
section Src_TMA_Traces
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace TMA
namespace T12
theorem kap2_nonneg (w : HeightWeight) : 0 ≤ w.kap2 := by
  unfold HeightWeight.kap2
  exact integral_nonneg fun x => sq_nonneg (w.h x)
structure Sep (w : HeightWeight) (T σ : ℝ) : Prop where
  hT : 2 ≤ T
  hA : 0 < Asc T σ
  hκ : 3 * w.kappa / T < Real.log 2
  hlog : ∀ n n' : ℕ, 1 ≤ n → 1 ≤ n' → (n : ℝ) ≤ 4 * T ^ σ → (n' : ℝ) ≤ 4 * T ^ σ → n ≠ n' →
    3 * w.kappa / T < |Real.log n - Real.log n'|
theorem k_zero (w : HeightWeight) : w.k 0 = ((w.kap1 / (2 * π) : ℝ) : ℂ) := by
  have h := w.inv 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, neg_zero] at h
  rw [← h, integral_complex_ofReal]
  unfold HeightWeight.kap1
  push_cast
  ring
theorem kap1_nonneg (w : HeightWeight) : 0 ≤ w.kap1 := by
  unfold HeightWeight.kap1
  exact integral_nonneg fun x => w.h_nonneg x
end T12
end TMA
end
end Src_TMA_Traces
section Src_TMA_WeightAux1
open MeasureTheory Complex
open scoped Real FourierTransform SchwartzMap Convolution
noncomputable section
namespace TMA
namespace WeightAux
open Zeta23
def scaleCLE (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)
@[simp] lemma scaleCLE_apply (c : ℝ) (hc : c ≠ 0) (x : ℝ) : scaleCLE c hc x = x * c := rfl
def sScale (c : ℝ) (hc : c ≠ 0) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE c hc) f
@[simp] lemma sScale_apply (c : ℝ) (hc : c ≠ 0) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    sScale c hc f x = f (x * c) := rfl
lemma two_pi_inv_ne : (-(2 * π)⁻¹ : ℝ) ≠ 0 := by
  have : (0 : ℝ) < (2 * π)⁻¹ := by positivity
  linarith
def PF (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := sScale (-(2 * π)⁻¹) two_pi_inv_ne (𝓕 f)
lemma PF_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : PF f x = paperFT f x := by
  have hx : x * (-(2 * π)⁻¹) = -x / (2 * π) := by
    rw [div_eq_mul_inv]; ring
  rw [paperFT_ofReal_eq_fourier, ← hx]
  change (𝓕 f) (x * (-(2 * π)⁻¹)) = _
  rw [SchwartzMap.fourier_coe]
lemma PF_apply' (f : 𝓢(ℝ, ℂ)) (x : ℝ) : PF f x = 𝓕 (f : ℝ → ℂ) (x * (-(2 * π)⁻¹)) := by
  change (𝓕 f) (x * (-(2 * π)⁻¹)) = _
  rw [SchwartzMap.fourier_coe]
lemma paperFT_eq_fourier_mul (f : ℝ → ℂ) (x : ℝ) :
    paperFT f x = 𝓕 f (x * (-(2 * π)⁻¹)) := by
  have hx : x * (-(2 * π)⁻¹) = -x / (2 * π) := by
    rw [div_eq_mul_inv]; ring
  rw [paperFT_ofReal_eq_fourier, ← hx]
lemma paperFT_zero (f : ℝ → ℂ) : paperFT f ((0 : ℝ) : ℂ) = ∫ u, f u := by
  rw [paperFT_def]
  congr 1
  funext u
  simp
lemma integral_scale (G : ℝ → ℂ) :
    ∫ v, G v = (1 / (2 * π) : ℂ) * ∫ s : ℝ, G (s * (-(2 * π)⁻¹)) := by
  have h := MeasureTheory.Measure.integral_comp_mul_right G (-(2 * π)⁻¹)
  rw [h]
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have h2 : |(-(2 * π)⁻¹ : ℝ)⁻¹| = 2 * π := by
    rw [inv_neg, inv_inv, abs_neg, abs_of_pos hpi]
  rw [h2, Complex.real_smul]
  push_cast
  have : (2 * (π : ℂ)) ≠ 0 := by
    exact_mod_cast hpi.ne'
  field_simp
lemma integral_scale_real (G : ℝ → ℝ) :
    ∫ v, G v = (1 / (2 * π)) * ∫ s : ℝ, G (s * (-(2 * π)⁻¹)) := by
  have h := MeasureTheory.Measure.integral_comp_mul_right G (-(2 * π)⁻¹)
  rw [h]
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have h2 : |(-(2 * π)⁻¹ : ℝ)⁻¹| = 2 * π := by
    rw [inv_neg, inv_inv, abs_neg, abs_of_pos hpi]
  rw [h2, smul_eq_mul]
  field_simp
def conv (f g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g
lemma conv_apply (f g : 𝓢(ℝ, ℂ)) (x : ℝ) : conv f g x = ∫ t, f t * g (x - t) := by
  unfold conv
  rw [SchwartzMap.convolution_apply, convolution_def]
  rfl
lemma fourier_conv (f g : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (conv f g : ℝ → ℂ) ξ = 𝓕 (f : ℝ → ℂ) ξ * 𝓕 (g : ℝ → ℂ) ξ := by
  have h := SchwartzMap.fourier_convolution (ContinuousLinearMap.mul ℂ ℂ) f g
  have h2 := congrArg (fun F : 𝓢(ℝ, ℂ) => F ξ) h
  simp only [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply'] at h2
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
  exact h2
lemma paperFT_conv (f g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    paperFT (conv f g) x = paperFT f x * paperFT g x := by
  rw [paperFT_eq_fourier_mul, paperFT_eq_fourier_mul, paperFT_eq_fourier_mul, fourier_conv]
lemma conv_supp {f g : 𝓢(ℝ, ℂ)} {a b : ℝ} (hf : ∀ u, f u ≠ 0 → |u| ≤ a)
    (hg : ∀ u, g u ≠ 0 → |u| ≤ b) : ∀ u, conv f g u ≠ 0 → |u| ≤ a + b := by
  intro u hu
  by_contra hcon
  apply hu
  rw [conv_apply]
  have : ∀ t : ℝ, f t * g (u - t) = 0 := by
    intro t
    by_contra h
    have h1 : f t ≠ 0 := fun h0 => h (by rw [h0, zero_mul])
    have h2 : g (u - t) ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
    have h3 := hf t h1
    have h4 := hg (u - t) h2
    apply hcon
    calc |u| = |t + (u - t)| := by ring_nf
      _ ≤ |t| + |u - t| := abs_add_le _ _
      _ ≤ a + b := add_le_add h3 h4
  simp only [this, integral_zero]
lemma paperFT_inv (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    (1 / (2 * π) : ℂ) * ∫ s : ℝ, paperFT f s * Complex.exp (Complex.I * s * y) = f (-y) := by
  have h1 : 𝓕⁻ (𝓕 f) = f := FourierTransform.fourierInv_fourier_eq f
  have h2 : f (-y) = 𝓕⁻ ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (-y) := by
    rw [← SchwartzMap.fourierInv_coe, h1]
  rw [h2, Real.fourierInv_eq']
  symm
  refine (integral_scale _).trans ?_
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [smul_eq_mul, paperFT_eq_fourier_mul, SchwartzMap.fourier_coe, mul_comm, Real.inner_apply]
  congr 2
  push_cast
  field_simp
lemma paperFT_plancherel (f : 𝓢(ℝ, ℂ)) :
    ∫ y, ‖f y‖ ^ 2 = (1 / (2 * π)) * ∫ x : ℝ, ‖paperFT f x‖ ^ 2 := by
  rw [← SchwartzMap.integral_norm_sq_fourier f, integral_scale_real]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  rw [← PF_apply, PF_apply', SchwartzMap.fourier_coe]
lemma eval_zero_eq_integral_fourier (g : 𝓢(ℝ, ℂ)) : g 0 = ∫ v, 𝓕 (g : ℝ → ℂ) v := by
  have h1 : 𝓕⁻ (𝓕 g) = g := FourierTransform.fourierInv_fourier_eq g
  have h2 : g 0 = 𝓕⁻ ((𝓕 g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 := by
    rw [← SchwartzMap.fourierInv_coe, h1]
  rw [h2, Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with v
  simp [SchwartzMap.fourier_coe]
lemma paperFT_triple (f : 𝓢(ℝ, ℂ)) :
    ∫ y₁, ∫ y₂, f y₁ * f y₂ * f (-y₁ - y₂) = (1 / (2 * π) : ℂ) * ∫ x : ℝ, paperFT f x ^ 3 := by
  have hin : ∀ y₁ : ℝ, ∫ y₂, f y₁ * f y₂ * f (-y₁ - y₂) = f y₁ * conv f f (0 - y₁) := by
    intro y₁
    rw [conv_apply, ← integral_const_mul_C]
    congr 1
    funext y₂
    rw [zero_sub, mul_assoc]
  simp only [hin]
  rw [← conv_apply f (conv f f) 0, eval_zero_eq_integral_fourier, integral_scale]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  rw [fourier_conv, fourier_conv, paperFT_eq_fourier_mul]
  ring
end WeightAux
end TMA
end
end Src_TMA_WeightAux1
section Src_TMA_WeightAuxGamma
open MeasureTheory Complex
open scoped Real FourierTransform SchwartzMap
noncomputable section
namespace TMA
namespace WeightAux
lemma schwartz_decay3 (G : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖G x‖ * (1 + |x|) ^ 3 ≤ C := by
  refine ⟨2 ^ 3 * (Finset.Iic ((3, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) G, by positivity, fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((3, 0) : ℕ × ℕ))
    (k := 3) (n := 0) le_rfl le_rfl G x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  rw [mul_comm]
  exact h
theorem quadratic_bound (H : 𝓢(ℝ, ℂ)) (hH0 : H 0 = 0) (hH1 : deriv (⇑H) 0 = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖H x‖ ≤ B * x ^ 2 ∧ ‖deriv (⇑H) x‖ ≤ B * |x| := by
  set H1 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ H with hH1def
  set H2 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ H1 with hH2def
  have e1 : ∀ x, H1 x = deriv (⇑H) x := fun x => rfl
  have e2 : ∀ x, H2 x = deriv (⇑H1) x := fun x => rfl
  obtain ⟨C2, hC2, hC2b⟩ := schwartz_decay3 H2
  have hH2le : ∀ x, ‖deriv (⇑H1) x‖ ≤ C2 := by
    intro x
    rw [← e2]
    have h1 : (1 : ℝ) ≤ (1 + |x|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg x])
    calc ‖H2 x‖ = ‖H2 x‖ * 1 := (mul_one _).symm
      _ ≤ ‖H2 x‖ * (1 + |x|) ^ 3 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ C2 := hC2b x
  have hd1 : ∀ x : ℝ, ‖deriv (⇑H) x‖ ≤ C2 * |x| := by
    intro x
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := ⇑H1) (s := Set.univ) (C := C2)
      (fun t _ => H1.differentiableAt) (fun t _ => hH2le t) convex_univ
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ x)
    rw [e1 0, hH1, sub_zero, sub_zero, Real.norm_eq_abs] at h
    exact h
  refine ⟨C2, hC2, fun x => ⟨?_, hd1 x⟩⟩
  have hconv : Convex ℝ (Set.Icc (-|x|) |x|) := convex_Icc _ _
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := ⇑H) (s := Set.Icc (-|x|) |x|)
    (C := C2 * |x|) (fun t _ => H.differentiableAt)
    (fun t ht => (hd1 t).trans
      (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨ht.1, ht.2⟩) hC2)) hconv
    (x := 0) (y := x) ⟨by linarith [abs_nonneg x], abs_nonneg x⟩
    ⟨neg_abs_le x, le_abs_self x⟩
  rw [hH0, sub_zero, sub_zero, Real.norm_eq_abs] at h
  calc ‖H x‖ ≤ C2 * |x| * |x| := h
    _ = C2 * x ^ 2 := by rw [mul_assoc, ← pow_two, sq_abs]
def gamOm (c s : ℝ) : ℝ := (1 / 2) * Real.log (s ^ 2 + c)
def gamOm1 (c s : ℝ) : ℝ := s / (s ^ 2 + c)
def gamOm2 (c s : ℝ) : ℝ := (c - s ^ 2) / (s ^ 2 + c) ^ 2
lemma hasDerivAt_sq_add (c s : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 + c) (2 * s) s := by
  have h := ((hasDerivAt_id s).pow 2).add_const c
  simpa using h
lemma hasDerivAt_gamOm {c : ℝ} (hc : 0 < c) (s : ℝ) :
    HasDerivAt (gamOm c) (gamOm1 c s) s := by
  have hpos : 0 < s ^ 2 + c := by positivity
  have h2 := ((hasDerivAt_sq_add c s).log hpos.ne').const_mul (1 / 2 : ℝ)
  have e : gamOm1 c s = 1 / 2 * (2 * s / (s ^ 2 + c)) := by
    unfold gamOm1; field_simp
  rw [e]
  exact h2
lemma hasDerivAt_gamOm1 {c : ℝ} (hc : 0 < c) (s : ℝ) :
    HasDerivAt (gamOm1 c) (gamOm2 c s) s := by
  have hpos : 0 < s ^ 2 + c := by positivity
  have h2 := (hasDerivAt_id s).div (hasDerivAt_sq_add c s) hpos.ne'
  have e : gamOm2 c s = (1 * (s ^ 2 + c) - id s * (2 * s)) / (s ^ 2 + c) ^ 2 := by
    unfold gamOm2; simp only [id]; congr 1; ring
  rw [e]
  exact h2
lemma abs_gamOm1_mul_le {c : ℝ} (hc : 0 < c) (s : ℝ) : |gamOm1 c s| * |s| ≤ 1 := by
  have hpos : 0 < s ^ 2 + c := by positivity
  unfold gamOm1
  rw [abs_div, abs_of_pos hpos, div_mul_eq_mul_div, div_le_one hpos, abs_mul_abs_self]
  nlinarith [sq_nonneg s]
lemma abs_gamOm2_mul_le {c : ℝ} (hc : 0 < c) (s : ℝ) : |gamOm2 c s| * s ^ 2 ≤ 1 := by
  have hpos : 0 < s ^ 2 + c := by positivity
  have habs : |c - s ^ 2| ≤ s ^ 2 + c := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
  unfold gamOm2
  rw [abs_div, abs_of_pos (pow_pos hpos 2), div_mul_eq_mul_div, div_le_one (pow_pos hpos 2)]
  calc |c - s ^ 2| * s ^ 2 ≤ (s ^ 2 + c) * (s ^ 2 + c) :=
        mul_le_mul habs (by linarith) (sq_nonneg s) hpos.le
    _ = (s ^ 2 + c) ^ 2 := by ring
lemma abs_gamOm_le {c : ℝ} (hc : 0 < c) (hc4 : c ≤ 1 / 4) {s : ℝ} (hs : s ≠ 0) :
    |gamOm c s| ≤ 1 + |Real.log s| := by
  have hs2 : 0 < s ^ 2 := by positivity
  have hpos : 0 < s ^ 2 + c := by positivity
  have ht : 0 ≤ |Real.log s| := abs_nonneg _
  have hlog2 : Real.log (s ^ 2) = 2 * Real.log s := by
    rw [Real.log_pow]; norm_num
  have hlow : 2 * Real.log s ≤ Real.log (s ^ 2 + c) := by
    rw [← hlog2]; exact Real.log_le_log hs2 (by linarith)
  have hs2le : s ^ 2 ≤ Real.exp (2 * |Real.log s|) := by
    calc s ^ 2 = Real.exp (Real.log (s ^ 2)) := (Real.exp_log hs2).symm
      _ ≤ Real.exp (2 * |Real.log s|) := by
        rw [hlog2]; exact Real.exp_le_exp.mpr (by linarith [le_abs_self (Real.log s)])
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hexp2 : (1 : ℝ) ≤ Real.exp (2 * |Real.log s|) := Real.one_le_exp (by linarith)
  have hup : Real.log (s ^ 2 + c) ≤ 2 * |Real.log s| + 1 := by
    have h1 : s ^ 2 + c ≤ Real.exp (2 * |Real.log s| + 1) := by
      rw [Real.exp_add]
      nlinarith [Real.exp_pos (2 * |Real.log s|)]
    calc Real.log (s ^ 2 + c) ≤ Real.log (Real.exp (2 * |Real.log s| + 1)) :=
          Real.log_le_log hpos h1
      _ = 2 * |Real.log s| + 1 := Real.log_exp _
  unfold gamOm
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log s)]
  · linarith
def gamDom (s : ℝ) : ℝ :=
  Set.indicator (Set.Icc (-1) 1) (fun s => 1 + |Real.log s|) s + 1 / (1 + s ^ 2)
lemma integrable_gamDom : Integrable gamDom := by
  have h1 : IntegrableOn (fun s : ℝ => 1 + |Real.log s|) (Set.Icc (-1) 1) := by
    have hlog : IntervalIntegrable Real.log volume (-1) 1 :=
      intervalIntegral.intervalIntegrable_log'
    have h2 : IntervalIntegrable (fun s : ℝ => 1 + |Real.log s|) volume (-1) 1 :=
      intervalIntegrable_const.add hlog.abs
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp h2
  have h3 : Integrable (Set.indicator (Set.Icc (-1) 1) (fun s : ℝ => 1 + |Real.log s|)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr h1
  have h4 : Integrable (fun s : ℝ => 1 / (1 + s ^ 2)) := by
    simpa only [one_div] using integrable_inv_one_add_sq
  exact h3.add h4
lemma contDiff_gamOm {c : ℝ} (hc : 0 < c) : ContDiff ℝ 2 (gamOm c) := by
  unfold gamOm
  exact contDiff_const.mul (((contDiff_id.pow 2).add contDiff_const).log
    (fun s => (by positivity : (0 : ℝ) < s ^ 2 + c).ne'))
lemma key_near {B CH a L w w1 w2 h0 h1 h2 : ℝ} (hB : 0 ≤ B) (hCH : 0 ≤ CH)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 ≤ L) (haL : a * L ≤ 1)
    (nw : 0 ≤ w) (nw1 : 0 ≤ w1) (nw2 : 0 ≤ w2)
    (hw : w ≤ 1 + L) (hw1 : w1 * a ≤ 1) (hw2 : w2 * a ^ 2 ≤ 1)
    (q0 : h0 ≤ B * a ^ 2) (q1 : h1 ≤ B * a) (h2le : h2 ≤ CH) :
    h0 * w ≤ 2 * B ∧ h1 * w ≤ 2 * B ∧ h0 * w1 ≤ B ∧ h1 * w1 ≤ B ∧ h0 * w2 ≤ B ∧
      h2 * w ≤ CH * (1 + L) := by
  have haa : a * a ≤ 1 := mul_le_one₀ ha1 ha ha1
  have haaL : a * (a * L) ≤ 1 := mul_le_one₀ ha1 (mul_nonneg ha hL) haL
  have e0 : a ^ 2 * (1 + L) ≤ 2 := by
    have : a ^ 2 * (1 + L) = a * a + a * (a * L) := by ring
    linarith
  have e1 : a * (1 + L) ≤ 2 := by
    have : a * (1 + L) = a + a * L := by ring
    linarith
  have e2 : a * (w1 * a) ≤ 1 := mul_le_one₀ ha1 (mul_nonneg nw1 ha) hw1
  have hBa2 : 0 ≤ B * a ^ 2 := by positivity
  have hBa : 0 ≤ B * a := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc h0 * w ≤ B * a ^ 2 * (1 + L) := mul_le_mul q0 hw nw hBa2
      _ = B * (a ^ 2 * (1 + L)) := by ring
      _ ≤ B * 2 := mul_le_mul_of_nonneg_left e0 hB
      _ = 2 * B := by ring
  · calc h1 * w ≤ B * a * (1 + L) := mul_le_mul q1 hw nw hBa
      _ = B * (a * (1 + L)) := by ring
      _ ≤ B * 2 := mul_le_mul_of_nonneg_left e1 hB
      _ = 2 * B := by ring
  · calc h0 * w1 ≤ B * a ^ 2 * w1 := mul_le_mul_of_nonneg_right q0 nw1
      _ = B * (a * (w1 * a)) := by ring
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left e2 hB
      _ = B := mul_one B
  · calc h1 * w1 ≤ B * a * w1 := mul_le_mul_of_nonneg_right q1 nw1
      _ = B * (w1 * a) := by ring
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hw1 hB
      _ = B := mul_one B
  · calc h0 * w2 ≤ B * a ^ 2 * w2 := mul_le_mul_of_nonneg_right q0 nw2
      _ = B * (w2 * a ^ 2) := by ring
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hw2 hB
      _ = B := mul_one B
  · exact mul_le_mul h2le hw nw hCH
lemma key_far_one {CH a g v : ℝ} (ha1 : 1 ≤ a) (ng : 0 ≤ g) (hv : v ≤ 1 + a)
    (d : g * (1 + a) ^ 3 ≤ CH) : g * v ≤ CH * (1 / (1 + a ^ 2)) := by
  have hpos : 0 < 1 + a ^ 2 := by positivity
  rw [mul_one_div, le_div_iff₀ hpos]
  have h1 : (1 + a) * (1 + a ^ 2) ≤ (1 + a) ^ 3 := by
    have : (1 + a) ^ 3 = (1 + a) * (1 + a ^ 2) + (1 + a) * (2 * a) := by ring
    have : 0 ≤ (1 + a) * (2 * a) := by positivity
    linarith
  calc g * v * (1 + a ^ 2) ≤ g * (1 + a) * (1 + a ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv ng) hpos.le
    _ = g * ((1 + a) * (1 + a ^ 2)) := by ring
    _ ≤ g * (1 + a) ^ 3 := mul_le_mul_of_nonneg_left h1 ng
    _ ≤ CH := d
lemma key_bound {B CH c s h0 h1 h2 : ℝ} (hB : 0 ≤ B) (hCH : 0 ≤ CH) (hc : 0 < c)
    (hc4 : c ≤ 1 / 4) (hs : s ≠ 0) (n0 : 0 ≤ h0) (n1 : 0 ≤ h1) (n2 : 0 ≤ h2)
    (q0 : h0 ≤ B * s ^ 2) (q1 : h1 ≤ B * |s|)
    (d0 : h0 * (1 + |s|) ^ 3 ≤ CH) (d1 : h1 * (1 + |s|) ^ 3 ≤ CH)
    (d2 : h2 * (1 + |s|) ^ 3 ≤ CH) :
    h0 * |gamOm c s| ≤ (4 * CH + 3 * B) * gamDom s ∧
    h1 * |gamOm c s| + h0 * |gamOm1 c s| ≤ (4 * CH + 3 * B) * gamDom s ∧
    h2 * |gamOm c s| + h1 * |gamOm1 c s| + (h1 * |gamOm1 c s| + h0 * |gamOm2 c s|)
      ≤ (4 * CH + 3 * B) * gamDom s := by
  have ha : 0 < |s| := abs_pos.mpr hs
  have hw := abs_gamOm_le hc hc4 hs
  have hw1 := abs_gamOm1_mul_le hc s
  have hw2 := abs_gamOm2_mul_le hc s
  rw [← sq_abs s] at hw2 q0
  have hL : 0 ≤ |Real.log s| := abs_nonneg _
  have nw : 0 ≤ |gamOm c s| := abs_nonneg _
  have nw1 : 0 ≤ |gamOm1 c s| := abs_nonneg _
  have nw2 : 0 ≤ |gamOm2 c s| := abs_nonneg _
  have hK : 0 ≤ 4 * CH + 3 * B := by positivity
  by_cases ha1 : |s| ≤ 1
  ·
    have hG : 1 + |Real.log s| ≤ gamDom s := by
      unfold gamDom
      rw [Set.indicator_of_mem (by rw [Set.mem_Icc, ← abs_le]; exact ha1)]
      have : 0 < 1 / (1 + s ^ 2) := by positivity
      linarith
    have haL : |s| * |Real.log s| ≤ 1 := by
      have h := Real.abs_log_mul_self_lt |s| ha ha1
      rw [Real.log_abs, abs_mul, abs_abs, mul_comm] at h
      exact h.le
    have h2le : h2 ≤ CH := by
      have h1' : (1 : ℝ) ≤ (1 + |s|) ^ 3 := one_le_pow₀ (by linarith)
      calc h2 = h2 * 1 := (mul_one _).symm
        _ ≤ h2 * (1 + |s|) ^ 3 := mul_le_mul_of_nonneg_left h1' n2
        _ ≤ CH := d2
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ :=
      key_near hB hCH ha.le ha1 hL haL nw nw1 nw2 hw hw1 hw2 q0 q1 h2le
    have hbig : (4 * CH + 3 * B) * (1 + |Real.log s|) ≤ (4 * CH + 3 * B) * gamDom s :=
      mul_le_mul_of_nonneg_left hG hK
    have hexp : (4 * CH + 3 * B) * (1 + |Real.log s|)
        = CH * (1 + |Real.log s|) + 3 * B + (3 * CH * (1 + |Real.log s|)
          + 3 * B * |Real.log s|) := by ring
    have hrest : 0 ≤ 3 * CH * (1 + |Real.log s|) + 3 * B * |Real.log s| := by positivity
    have hCL : 0 ≤ CH * (1 + |Real.log s|) := by positivity
    refine ⟨by linarith, by linarith, by linarith⟩
  ·
    have ha1' : 1 ≤ |s| := (not_le.mp ha1).le
    have hG : gamDom s = 1 / (1 + |s| ^ 2) := by
      unfold gamDom
      rw [Set.indicator_of_notMem (by rw [Set.mem_Icc, ← abs_le]; exact ha1), zero_add, sq_abs]
    have hwa : |gamOm c s| ≤ 1 + |s| := by
      have h1 : Real.log |s| ≤ |s| - 1 := Real.log_le_sub_one_of_pos ha
      have h2 : |Real.log s| = Real.log |s| := by
        rw [← Real.log_abs s]; exact abs_of_nonneg (Real.log_nonneg ha1')
      linarith
    have hw1' : |gamOm1 c s| ≤ 1 + |s| := by
      have : |gamOm1 c s| * 1 ≤ |gamOm1 c s| * |s| := mul_le_mul_of_nonneg_left ha1' nw1
      linarith
    have hw2' : |gamOm2 c s| ≤ 1 + |s| := by
      have h1 : (1 : ℝ) ≤ |s| ^ 2 := one_le_pow₀ ha1'
      have : |gamOm2 c s| * 1 ≤ |gamOm2 c s| * |s| ^ 2 := mul_le_mul_of_nonneg_left h1 nw2
      linarith
    have p0 := key_far_one ha1' n0 hwa d0
    have p1 := key_far_one ha1' n1 hwa d1
    have p2 := key_far_one ha1' n2 hwa d2
    have p3 := key_far_one ha1' n0 hw1' d0
    have p4 := key_far_one ha1' n1 hw1' d1
    have p5 := key_far_one ha1' n0 hw2' d0
    rw [hG]
    have hR : 0 < 1 / (1 + |s| ^ 2) := by positivity
    have hexp : (4 * CH + 3 * B) * (1 / (1 + |s| ^ 2))
        = 4 * (CH * (1 / (1 + |s| ^ 2))) + 3 * B * (1 / (1 + |s| ^ 2)) := by ring
    have hrest : 0 ≤ 3 * B * (1 / (1 + |s| ^ 2)) := by positivity
    have hCR : 0 ≤ CH * (1 / (1 + |s| ^ 2)) := by positivity
    refine ⟨by linarith, by linarith, by linarith⟩
lemma fourier_bound_of_dominated {F : ℝ → ℂ} (hF : ContDiff ℝ 2 F) {G : ℝ → ℝ}
    (hG : Integrable G) (h0 : ∀ᵐ s, ‖F s‖ ≤ G s) (h1 : ∀ᵐ s, ‖deriv F s‖ ≤ G s)
    (h2 : ∀ᵐ s, ‖deriv (deriv F) s‖ ≤ G s) (u : ℝ) :
    (1 + u ^ 2) * ‖𝓕 F u‖ ≤ 2 * ∫ s, G s := by
  have e1 : iteratedDeriv 1 F = deriv F := iteratedDeriv_one
  have e2 : iteratedDeriv 2 F = deriv (deriv F) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have c1 : Continuous (deriv F) := e1 ▸ hF.continuous_iteratedDeriv 1 (by norm_num)
  have c2 : Continuous (deriv (deriv F)) := e2 ▸ hF.continuous_iteratedDeriv 2 le_rfl
  let f : W21 := ⟨F, hF, fun k hk => by
    interval_cases k
    · rw [iteratedDeriv_zero]; exact hG.mono' hF.continuous.aestronglyMeasurable h0
    · rw [e1]; exact hG.mono' c1.aestronglyMeasurable h1
    · rw [e2]; exact hG.mono' c2.aestronglyMeasurable h2⟩
  have key := fourierIntegral_self_add_deriv_deriv f u
  have hpi : 1 / (4 * π ^ 2) ≤ (1 : ℝ) := by
    have h3 : (3 : ℝ) < π := Real.pi_gt_three
    rw [div_le_one (by positivity)]
    nlinarith
  set g : ℝ → ℂ := fun v : ℝ => F v - (1 / (4 * π ^ 2)) * deriv (deriv F) v with hg
  have hnorm : ‖𝓕 g u‖ ≤ ∫ v, ‖g v‖ :=
    VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ ℝ) g u
  have hmono : ∫ v, ‖g v‖ ≤ ∫ v, 2 * G v := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hG.const_mul 2) ?_
    filter_upwards [h0, h2] with v hv0 hv2
    have hcn : ‖(1 / (4 * (π : ℂ) ^ 2))‖ ≤ 1 := by
      have : (1 / (4 * (π : ℂ) ^ 2)) = ((1 / (4 * π ^ 2) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact hpi
    calc ‖g v‖ ≤ ‖F v‖ + ‖(1 / (4 * (π : ℂ) ^ 2)) * deriv (deriv F) v‖ :=
          norm_sub_le _ _
      _ ≤ ‖F v‖ + 1 * ‖deriv (deriv F) v‖ := by
        rw [norm_mul]
        gcongr
      _ ≤ 2 * G v := by linarith
  rw [integral_const_mul] at hmono
  have hL : ‖((1 : ℂ) + (u : ℂ) ^ 2) * 𝓕 F u‖ = (1 + u ^ 2) * ‖𝓕 F u‖ := by
    have : ((1 : ℂ) + (u : ℂ) ^ 2) = ((1 + u ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [← hL]
  have key' : ((1 : ℂ) + (u : ℂ) ^ 2) * 𝓕 F u = 𝓕 g u := key
  rw [key']
  exact hnorm.trans hmono
theorem gamma_bound (H : 𝓢(ℝ, ℂ)) (hH0 : H 0 = 0) (hH1 : deriv (⇑H) 0 = 0) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ y : ℝ,
      ‖(1 / (2 * π) : ℂ) * ∫ s, H s * (omegaT T s : ℂ) * Complex.exp (Complex.I * s * y)‖
        ≤ C / (1 + y ^ 2) := by
  obtain ⟨B, hB, hBq⟩ := quadratic_bound H hH0 hH1
  set H1 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ H with hH1def
  set H2 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ H1 with hH2def
  have e1 : ∀ x, deriv (⇑H) x = H1 x := fun x => rfl
  obtain ⟨K0, hK0, hK0b⟩ := schwartz_decay3 H
  obtain ⟨K1, hK1, hK1b⟩ := schwartz_decay3 H1
  obtain ⟨K2, hK2, hK2b⟩ := schwartz_decay3 H2
  set CH : ℝ := K0 + K1 + K2 with hCH
  have hCH0 : 0 ≤ CH := by positivity
  set Cs : ℝ := 4 * CH + 3 * B with hCs
  set M : ℝ := Cs * ∫ s, gamDom s with hM
  refine ⟨4 * π * M, fun T hT y => ?_⟩
  set c : ℝ := 1 / T ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have hc4 : c ≤ 1 / 4 := by
    rw [hc]
    have : (4 : ℝ) ≤ T ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (by norm_num) this
  set F : ℝ → ℂ := fun s => H s * (gamOm c s : ℂ) with hFdef
  set F1 : ℝ → ℂ := fun s => H1 s * (gamOm c s : ℂ) + H s * (gamOm1 c s : ℂ) with hF1def
  set F2 : ℝ → ℂ := fun s => H2 s * (gamOm c s : ℂ) + H1 s * (gamOm1 c s : ℂ)
    + (H1 s * (gamOm1 c s : ℂ) + H s * (gamOm2 c s : ℂ)) with hF2def
  have hF : ContDiff ℝ 2 F :=
    (H.smooth 2).mul (Complex.ofRealCLM.contDiff.comp (contDiff_gamOm hc0))
  have hd1 : ∀ s, HasDerivAt F (F1 s) s := fun s =>
    (H.hasDerivAt s).mul (hasDerivAt_gamOm hc0 s).ofReal_comp
  have hd2 : ∀ s, HasDerivAt F1 (F2 s) s := fun s =>
    ((H1.hasDerivAt s).mul (hasDerivAt_gamOm hc0 s).ofReal_comp).add
      ((H.hasDerivAt s).mul (hasDerivAt_gamOm1 hc0 s).ofReal_comp)
  have ed1 : deriv F = F1 := funext fun s => (hd1 s).deriv
  have ed2 : deriv (deriv F) = F2 := by rw [ed1]; exact funext fun s => (hd2 s).deriv
  have hae : ∀ᵐ s : ℝ, s ≠ 0 := by
    have : ({0}ᶜ : Set ℝ) ∈ ae (volume : Measure ℝ) :=
      compl_mem_ae_iff.mpr (measure_singleton 0)
    exact this
  have hkey : ∀ s : ℝ, s ≠ 0 →
      ‖F s‖ ≤ Cs * gamDom s ∧ ‖F1 s‖ ≤ Cs * gamDom s ∧
        ‖F2 s‖ ≤ Cs * gamDom s := by
    intro s hs
    have hpow : 0 ≤ (1 + |s|) ^ 3 := by positivity
    have d0 : ‖H s‖ * (1 + |s|) ^ 3 ≤ CH := by
      have := hK0b s; rw [hCH]; linarith
    have d1 : ‖H1 s‖ * (1 + |s|) ^ 3 ≤ CH := by
      have := hK1b s; rw [hCH]; linarith
    have d2 : ‖H2 s‖ * (1 + |s|) ^ 3 ≤ CH := by
      have := hK2b s; rw [hCH]; linarith
    have q1 : ‖H1 s‖ ≤ B * |s| := by rw [← e1]; exact (hBq s).2
    obtain ⟨b0, b1, b2⟩ := key_bound hB hCH0 hc0 hc4 hs (norm_nonneg (H s))
      (norm_nonneg (H1 s)) (norm_nonneg (H2 s)) (hBq s).1 q1 d0 d1 d2
    have nr : ∀ r : ℝ, ‖(r : ℂ)‖ = |r| := fun r => by
      rw [Complex.norm_real, Real.norm_eq_abs]
    refine ⟨?_, ?_, ?_⟩
    · calc ‖F s‖ = ‖H s‖ * |gamOm c s| := by rw [hFdef]; simp only [norm_mul, nr]
        _ ≤ Cs * gamDom s := b0
    · calc ‖F1 s‖ ≤ ‖H1 s * (gamOm c s : ℂ)‖ + ‖H s * (gamOm1 c s : ℂ)‖ :=
            norm_add_le _ _
        _ = ‖H1 s‖ * |gamOm c s| + ‖H s‖ * |gamOm1 c s| := by simp only [norm_mul, nr]
        _ ≤ Cs * gamDom s := b1
    · calc ‖F2 s‖ ≤ ‖H2 s * (gamOm c s : ℂ) + H1 s * (gamOm1 c s : ℂ)‖
            + ‖H1 s * (gamOm1 c s : ℂ) + H s * (gamOm2 c s : ℂ)‖ := norm_add_le _ _
        _ ≤ (‖H2 s * (gamOm c s : ℂ)‖ + ‖H1 s * (gamOm1 c s : ℂ)‖)
            + (‖H1 s * (gamOm1 c s : ℂ)‖ + ‖H s * (gamOm2 c s : ℂ)‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
        _ = ‖H2 s‖ * |gamOm c s| + ‖H1 s‖ * |gamOm1 c s|
            + (‖H1 s‖ * |gamOm1 c s| + ‖H s‖ * |gamOm2 c s|) := by simp only [norm_mul, nr]
        _ ≤ Cs * gamDom s := b2
  have hG : Integrable (fun s => Cs * gamDom s) := integrable_gamDom.const_mul Cs
  have a0 : ∀ᵐ s, ‖F s‖ ≤ Cs * gamDom s := hae.mono fun s hs => (hkey s hs).1
  have a1 : ∀ᵐ s, ‖deriv F s‖ ≤ Cs * gamDom s := by
    rw [ed1]; exact hae.mono fun s hs => (hkey s hs).2.1
  have a2 : ∀ᵐ s, ‖deriv (deriv F) s‖ ≤ Cs * gamDom s := by
    rw [ed2]; exact hae.mono fun s hs => (hkey s hs).2.2
  have key := fourier_bound_of_dominated hF hG a0 a1 a2 (-y / (2 * π))
  rw [integral_const_mul, ← hM] at key
  have hint : ∫ s, H s * (omegaT T s : ℂ) * Complex.exp (Complex.I * s * y)
      = 𝓕 F (-y / (2 * π)) := by
    rw [← Zeta23.paperFT_ofReal_eq_fourier, Zeta23.paperFT_def]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    show H s * (omegaT T s : ℂ) * Complex.exp (Complex.I * s * y)
      = H s * (gamOm c s : ℂ) * Complex.exp (Complex.I * y * s)
    rw [mul_right_comm Complex.I (s : ℂ) (y : ℂ)]
    rfl
  rw [hint]
  set N : ℝ := ‖𝓕 F (-y / (2 * π))‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hpi : 0 < π := Real.pi_pos
  have hnc : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
    have : (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, hnc, ← hN, le_div_iff₀ (by positivity)]
  have hu : 1 + y ^ 2 ≤ 4 * π ^ 2 * (1 + (-y / (2 * π)) ^ 2) := by
    have e : 4 * π ^ 2 * (1 + (-y / (2 * π)) ^ 2) = 4 * π ^ 2 + y ^ 2 := by
      field_simp
      ring
    rw [e]
    nlinarith [Real.pi_gt_three]
  calc 1 / (2 * π) * N * (1 + y ^ 2)
      ≤ 1 / (2 * π) * N * (4 * π ^ 2 * (1 + (-y / (2 * π)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 2 * π * ((1 + (-y / (2 * π)) ^ 2) * N) := by
        field_simp
        ring
    _ ≤ 2 * π * (2 * M) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = 4 * π * M := by ring
end WeightAux
end TMA
end
end Src_TMA_WeightAuxGamma
section Src_TMA_WeightAux2
open MeasureTheory Complex
open scoped Real FourierTransform SchwartzMap
noncomputable section
namespace TMA
namespace WeightAux
open Zeta23
theorem exists_heightWeight_of_sqrt (k0 : 𝓢(ℝ, ℂ)) (q : ℝ → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hsupp : ∀ u, k0 u ≠ 0 → |u| ≤ Λ)
    (hq : ∀ x : ℝ, paperFT k0 (x : ℂ) = (q x : ℂ))
    (hq0 : q 0 = 0)
    (hq1 : ∀ x, 1 ≤ x → x ≤ 2 → 1 ≤ q x) :
    ∃ w : HeightWeight, w.h = fun x => q x ^ 2 := by
  have hk : ∀ x : ℝ, paperFT (conv k0 k0) (x : ℂ) = ((q x ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [paperFT_conv, hq]
    push_cast
    ring
  have hPF : ∀ x : ℝ, PF (conv k0 k0) x = ((q x ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [PF_apply, hk]
  have hqre : q = fun x => (PF k0 x).re := by
    funext x
    rw [PF_apply, hq, ofReal_re]
  have hqcont : Continuous q := by
    rw [hqre]
    exact Complex.continuous_re.comp (PF k0).continuous
  have hH0 : PF (conv k0 k0) 0 = 0 := by
    rw [hPF, hq0]
    simp
  have hH1 : deriv (⇑(PF (conv k0 k0))) 0 = 0 := by
    have hfun : (⇑(PF (conv k0 k0)) : ℝ → ℂ) = fun x => PF k0 x * PF k0 x := by
      funext x
      rw [PF_apply, PF_apply, paperFT_conv]
    have hd : HasDerivAt (⇑(PF k0)) (deriv (⇑(PF k0)) 0) 0 :=
      (PF k0).differentiableAt.hasDerivAt
    have h0 : PF k0 0 = 0 := by
      rw [PF_apply, hq, hq0]
      simp
    have := (hd.mul hd).deriv
    rw [hfun]
    rw [h0, mul_zero, zero_mul, add_zero] at this
    exact this
  obtain ⟨B, hB0, hB⟩ := quadratic_bound (PF (conv k0 k0)) hH0 hH1
  obtain ⟨C, hC⟩ := gamma_bound (PF (conv k0 k0)) hH0 hH1
  refine ⟨{
    k := conv k0 k0
    h := fun x => q x ^ 2
    kappa := Λ + Λ
    kappa_pos := by linarith
    k_contDiff := (conv k0 k0).smooth 2
    k_supp := conv_supp hsupp hsupp
    h_eq := hk
    h_nonneg := fun x => sq_nonneg _
    h_ge_one := fun x hx1 hx2 => by
      have := hq1 x hx1 hx2
      nlinarith
    h_cont := hqcont.pow 2
    h_int := by
      have h1 : Integrable (fun x => (PF (conv k0 k0) x).re) := (PF (conv k0 k0)).integrable.re
      have h2 : (fun x => (PF (conv k0 k0) x).re) = fun x => q x ^ 2 := by
        funext x
        rw [hPF, ofReal_re]
      rw [h2] at h1
      exact h1
    k_integral_zero := by
      rw [← paperFT_zero, hk, hq0]
      simp
    h_small := by
      refine ⟨B, fun x _ => ?_⟩
      have h1 := (hB x).1
      rw [hPF, Complex.norm_real, Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans h1
    inv := by
      intro y
      rw [← paperFT_inv (conv k0 k0) y]
      congr 2
      funext s
      rw [hk]
    inv2 := by
      rw [paperFT_plancherel (conv k0 k0)]
      congr 2
      funext x
      rw [hk, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    inv3 := by
      rw [paperFT_triple (conv k0 k0)]
      have h1 : (fun x : ℝ => paperFT (conv k0 k0) (x : ℂ) ^ 3)
          = fun x : ℝ => (((q x ^ 2) ^ 3 : ℝ) : ℂ) := by
        funext x
        rw [hk]
        push_cast
        ring
      rw [h1, integral_complex_ofReal]
      push_cast
      ring
    gammaBound := by
      refine ⟨C, fun T hT y => ?_⟩
      have h1 := hC T hT y
      have h2 : (fun s : ℝ => PF (conv k0 k0) s * (omegaT T s : ℂ) * Complex.exp (Complex.I * s * y))
          = fun s : ℝ => ((q s ^ 2 : ℝ) : ℂ) * (omegaT T s : ℂ) * Complex.exp (Complex.I * s * y) := by
        funext s
        rw [hPF]
      rw [h2] at h1
      exact h1 }, rfl⟩
end WeightAux
end TMA
end
end Src_TMA_WeightAux2
section Src_TMA_WeightAux3
open MeasureTheory Complex Filter Topology
open scoped Real FourierTransform SchwartzMap
noncomputable section
namespace TMA
namespace WeightAux
open Zeta23
def bumpS {c : ℝ} (f : ContDiffBump c) : 𝓢(ℝ, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun u => ((f u : ℝ) : ℂ))
    (f.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp f.contDiff)
lemma bumpS_apply {c : ℝ} (f : ContDiffBump c) (u : ℝ) : bumpS f u = ((f u : ℝ) : ℂ) := rfl
lemma ssmul_apply (a : ℂ) (f : 𝓢(ℝ, ℂ)) (u : ℝ) : (a • f) u = a * f u := rfl
lemma ssub_apply (f g : 𝓢(ℝ, ℂ)) (u : ℝ) : (f - g) u = f u - g u := rfl
lemma paperFT_smul (a : ℂ) (f : 𝓢(ℝ, ℂ)) (z : ℂ) :
    paperFT ((a • f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) z = a * paperFT f z := by
  rw [paperFT_def, paperFT_def, ← integral_const_mul_C]
  congr 1
  funext u
  rw [ssmul_apply, mul_assoc]
lemma paperFT_scale (f : 𝓢(ℝ, ℂ)) {K : ℝ} (hK : 0 < K) (x : ℝ) :
    paperFT (sScale K⁻¹ (inv_ne_zero hK.ne') f) (x : ℂ) = K * paperFT f ((K * x : ℝ) : ℂ) := by
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [paperFT_def, paperFT_def]
  have h := MeasureTheory.Measure.integral_comp_mul_right
    (fun v : ℝ => f v * cexp (I * ((K * x : ℝ) : ℂ) * v)) K⁻¹
  rw [inv_inv, abs_of_pos hK, Complex.real_smul] at h
  rw [← h]
  congr 1
  funext u
  simp only [sScale_apply]
  congr 2
  push_cast
  field_simp
def bump0 : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
def beta (x : ℝ) : ℝ := (paperFT (bumpS bump0) (x : ℂ)).re
lemma paperFT_bump (x : ℝ) : paperFT (bumpS bump0) (x : ℂ) = (beta x : ℂ) := by
  have hconj : (starRingEnd ℂ) (paperFT (bumpS bump0) (x : ℂ)) = paperFT (bumpS bump0) (x : ℂ) := by
    rw [paperFT_def, ← integral_conj]
    refine Eq.trans ?_
      (integral_neg_eq_self (fun u : ℝ => bumpS bump0 u * cexp (I * x * u)) volume)
    congr 1
    funext u
    change (starRingEnd ℂ) (bumpS bump0 u * cexp (I * x * u))
      = bumpS bump0 (-u) * cexp (I * x * ((-u : ℝ) : ℂ))
    rw [map_mul, bumpS_apply, bumpS_apply, Complex.conj_ofReal, ← Complex.exp_conj, bump0.neg]
    congr 2
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have him : (paperFT (bumpS bump0) (x : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp hconj
  apply Complex.ext
  · simp [beta]
  · simp [him]
lemma bump0_supp : ∀ u, bumpS bump0 u ≠ 0 → |u| ≤ 2 := by
  intro u hu
  have h1 : u ∈ Function.support (bump0 : ℝ → ℝ) := by
    rw [Function.mem_support]
    intro h
    apply hu
    rw [bumpS_apply, h, Complex.ofReal_zero]
  rw [bump0.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at h1
  exact h1.le
lemma beta_zero : beta 0 = ∫ u, bump0 u := by
  have h := paperFT_zero (bumpS bump0)
  unfold beta
  rw [h]
  have h2 : (fun u => bumpS bump0 u) = fun u => ((bump0 u : ℝ) : ℂ) := rfl
  rw [h2, integral_complex_ofReal, ofReal_re]
lemma beta_zero_pos : 0 < beta 0 := by
  rw [beta_zero]
  exact bump0.integral_pos
lemma abs_beta_le (x : ℝ) : |beta x| ≤ beta 0 := by
  have h1 : ‖paperFT (bumpS bump0) (x : ℂ)‖ ≤ ∫ u, ‖bumpS bump0 u‖ := by
    have := norm_paperFT_le (bumpS bump0).integrable bump0_supp (x : ℂ)
    simpa using this
  rw [paperFT_bump, Complex.norm_real, Real.norm_eq_abs] at h1
  refine h1.trans (le_of_eq ?_)
  rw [beta_zero]
  congr 1
  funext u
  rw [bumpS_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg bump0.nonneg]
lemma beta_continuous : Continuous beta := by
  have : beta = fun x => (PF (bumpS bump0) x).re := by
    funext x
    rw [PF_apply]
    rfl
  rw [this]
  exact Complex.continuous_re.comp (PF _).continuous
def BS : 𝓢(ℝ, ℂ) := conv (bumpS bump0) (bumpS bump0)
lemma BS_supp : ∀ u, BS u ≠ 0 → |u| ≤ 4 := by
  intro u hu
  have := conv_supp bump0_supp bump0_supp u hu
  linarith
lemma paperFT_BS (x : ℝ) : paperFT BS (x : ℂ) = ((beta x ^ 2 : ℝ) : ℂ) := by
  unfold BS
  rw [paperFT_conv, paperFT_bump]
  push_cast
  ring
lemma beta_sq_integrable : Integrable (fun x => beta x ^ 2) := by
  have h1 : Integrable (fun x => (PF BS x).re) := (PF BS).integrable.re
  have h2 : (fun x => (PF BS x).re) = fun x => beta x ^ 2 := by
    funext x
    rw [PF_apply, paperFT_BS, ofReal_re]
  rwa [h2] at h1
def cpsi : ℝ := ∫ x, beta x ^ 2
lemma cpsi_pos : 0 < cpsi :=
  integral_pos_of_integrable_nonneg_nonzero (x := 0) (beta_continuous.pow 2) beta_sq_integrable
    (fun x => sq_nonneg (beta x)) (pow_ne_zero 2 beta_zero_pos.ne')
def p1 (x : ℝ) : ℝ := beta x ^ 2 / cpsi
lemma p1_nonneg (x : ℝ) : 0 ≤ p1 x := div_nonneg (sq_nonneg _) cpsi_pos.le
lemma p1_le (x : ℝ) : p1 x ≤ p1 0 := by
  unfold p1
  have h := abs_le.mp (abs_beta_le x)
  exact div_le_div_of_nonneg_right (sq_le_sq' h.1 h.2) cpsi_pos.le
lemma p1_zero_pos : 0 < p1 0 := div_pos (pow_pos beta_zero_pos 2) cpsi_pos
lemma p1_integrable : Integrable p1 := beta_sq_integrable.div_const _
lemma p1_continuous : Continuous p1 := (beta_continuous.pow 2).div_const _
lemma p1_integral : ∫ x, p1 x = 1 := by
  unfold p1
  rw [integral_div]
  exact div_self cpsi_pos.ne'
lemma tendsto_p1_tail : Tendsto (fun R : ℝ => ∫ z in (-R)..R, p1 z) atTop (𝓝 1) := by
  have := intervalIntegral_tendsto_integral p1_integrable tendsto_neg_atTop_atBot tendsto_id
  rw [p1_integral] at this
  exact this
def PK (K : ℝ) (hK : 0 < K) : 𝓢(ℝ, ℂ) :=
  sScale K⁻¹ (inv_ne_zero hK.ne') (((1 / cpsi : ℝ) : ℂ) • BS)
def pK (K : ℝ) (x : ℝ) : ℝ := K * p1 (K * x)
lemma paperFT_PK {K : ℝ} (hK : 0 < K) (x : ℝ) : paperFT (PK K hK) (x : ℂ) = (pK K x : ℂ) := by
  unfold PK pK p1
  rw [paperFT_scale _ hK, paperFT_smul, paperFT_BS]
  push_cast
  ring
lemma PK_supp {K : ℝ} (hK : 0 < K) : ∀ u, PK K hK u ≠ 0 → |u| ≤ 4 * K := by
  intro u hu
  have h1 : BS (u * K⁻¹) ≠ 0 := by
    intro h
    apply hu
    change (((1 / cpsi : ℝ) : ℂ) • BS) (u * K⁻¹) = 0
    rw [ssmul_apply, h, mul_zero]
  have h2 := BS_supp _ h1
  rw [abs_mul, abs_inv, abs_of_pos hK, ← div_eq_mul_inv, div_le_iff₀ hK] at h2
  exact h2
lemma pK_integral {K : ℝ} (hK : 0 < K) : ∫ x, pK K x = 1 := by
  unfold pK
  rw [integral_const_mul, MeasureTheory.Measure.integral_comp_mul_left p1 K, abs_of_pos (inv_pos.mpr hK),
    smul_eq_mul, p1_integral, mul_one]
  exact mul_inv_cancel₀ hK.ne'
lemma pK_interval {K : ℝ} (δ : ℝ) :
    ∫ z in (-δ)..δ, pK K z = ∫ z in (-(K * δ))..(K * δ), p1 z := by
  unfold pK
  rw [intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left, mul_neg]
theorem exists_mollifier {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (P : 𝓢(ℝ, ℂ)) (p : ℝ → ℝ) (Λ : ℝ), 0 < Λ ∧ (∀ u, P u ≠ 0 → |u| ≤ Λ) ∧
      (∀ x : ℝ, paperFT P (x : ℂ) = (p x : ℂ)) ∧ (∀ x, 0 ≤ p x) ∧ (∀ x, p x ≤ p 0) ∧ 0 < p 0 ∧
      Integrable p ∧ Continuous p ∧ ∫ x, p x = 1 ∧
      1 - η ≤ ∫ z in (-δ)..δ, p z ∧ 1 - η * p 0 ≤ ∫ z in (-δ)..δ, p z := by
  have hη'pos : 0 < min η (η * p1 0) := lt_min hη (mul_pos hη p1_zero_pos)
  have ht : Tendsto (fun K : ℝ => ∫ z in (-(K * δ))..(K * δ), p1 z) atTop (𝓝 1) :=
    tendsto_p1_tail.comp (tendsto_id.atTop_mul_const hδ)
  have hev : ∀ᶠ K : ℝ in atTop, 1 - min η (η * p1 0) < ∫ z in (-(K * δ))..(K * δ), p1 z :=
    ht.eventually (lt_mem_nhds (by linarith))
  obtain ⟨K, hK, hK1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hKpos : 0 < K := by linarith
  have hp0 : pK K 0 = K * p1 0 := by
    unfold pK
    rw [mul_zero]
  refine ⟨PK K hKpos, pK K, 4 * K, by positivity, PK_supp hKpos, paperFT_PK hKpos, ?_, ?_, ?_, ?_, ?_,
    pK_integral hKpos, ?_, ?_⟩
  · intro x
    exact mul_nonneg hKpos.le (p1_nonneg _)
  · intro x
    rw [hp0]
    exact mul_le_mul_of_nonneg_left (p1_le _) hKpos.le
  · rw [hp0]
    exact mul_pos hKpos p1_zero_pos
  · exact (p1_integrable.comp_mul_left' hKpos.ne').const_mul K
  · exact continuous_const.mul (p1_continuous.comp (continuous_const.mul continuous_id))
  · rw [pK_interval]
    have := min_le_left η (η * p1 0)
    linarith
  · rw [pK_interval, hp0]
    have h1 := min_le_right η (η * p1 0)
    have h2 : η * p1 0 ≤ η * (K * p1 0) := by
      have : p1 0 ≤ K * p1 0 := le_mul_of_one_le_left p1_zero_pos.le hK1
      exact mul_le_mul_of_nonneg_left this hη.le
    linarith
end WeightAux
end TMA
end
end Src_TMA_WeightAux3
section Src_TMA_WeightAux4
open MeasureTheory Complex Filter Topology
open scoped Real FourierTransform SchwartzMap Convolution
noncomputable section
namespace TMA
namespace WeightAux
open Zeta23
lemma integrable_mul_cexp (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Integrable (fun u : ℝ => f u * cexp (I * (x : ℂ) * u)) := by
  refine f.integrable.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with u
  rw [norm_cexp_I_mul]
  simp
lemma paperFT_sub (f g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    paperFT ((f - g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (x : ℂ) = paperFT f (x : ℂ) - paperFT g (x : ℂ) := by
  rw [paperFT_def, paperFT_def, paperFT_def,
    ← integral_sub (integrable_mul_cexp f x) (integrable_mul_cexp g x)]
  congr 1
  funext u
  rw [ssub_apply, sub_mul]
lemma paperFT_mul_check (f g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    paperFT (fun u : ℝ => f u * paperFT g ((u * (-1) : ℝ) : ℂ)) (x : ℂ)
      = ∫ y : ℝ, g y * paperFT f ((x - y : ℝ) : ℂ) := by
  simp only [paperFT_def]
  have h1 : ∀ u : ℝ,
      f u * (∫ y : ℝ, g y * cexp (I * ((u * (-1) : ℝ) : ℂ) * y)) * cexp (I * x * u)
        = ∫ y : ℝ, f u * g y * cexp (I * ((x - y : ℝ) : ℂ) * u) := by
    intro u
    rw [← integral_const_mul_C, ← integral_mul_const_C]
    congr 1
    funext y
    have he : cexp (I * ((u * (-1) : ℝ) : ℂ) * y) * cexp (I * x * u)
        = cexp (I * ((x - y : ℝ) : ℂ) * u) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← he]
    ring
  have h2 : ∀ y : ℝ, g y * (∫ u : ℝ, f u * cexp (I * ((x - y : ℝ) : ℂ) * u))
      = ∫ u : ℝ, f u * g y * cexp (I * ((x - y : ℝ) : ℂ) * u) := by
    intro y
    rw [← integral_const_mul_C]
    congr 1
    funext u
    ring
  simp only [h1, h2]
  refine integral_integral_swap ?_
  have hfg : Integrable (fun z : ℝ × ℝ => f z.1 * g z.2) (volume.prod volume) :=
    f.integrable.mul_prod g.integrable
  refine hfg.norm.mono' ?_ ?_
  · have hc : Continuous
        (Function.uncurry fun (u y : ℝ) => f u * g y * cexp (I * ((x - y : ℝ) : ℂ) * u)) := by
      change Continuous fun z : ℝ × ℝ => f z.1 * g z.2 * cexp (I * ((x - z.2 : ℝ) : ℂ) * z.1)
      fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards with z
    change ‖f z.1 * g z.2 * cexp (I * ((x - z.2 : ℝ) : ℂ) * z.1)‖ ≤ ‖f z.1 * g z.2‖
    rw [norm_mul, norm_cexp_I_mul]
    simp
def chiB (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 2 + δ, 1 / 2 + 2 * δ, by linarith, by linarith⟩
lemma chiB_one {δ : ℝ} (hδ : 0 < δ) {y : ℝ} (h1 : 1 - δ ≤ y) (h2 : y ≤ 2 + δ) :
    chiB δ hδ y = 1 := by
  apply (chiB δ hδ).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |y - 3 / 2| ≤ 1 / 2 + δ
  rw [abs_le]
  constructor <;> linarith
lemma chiB_zero {δ : ℝ} (hδ : 0 < δ) {y : ℝ} (h : y ≤ 1 - 2 * δ) : chiB δ hδ y = 0 := by
  apply (chiB δ hδ).zero_of_le_dist
  rw [Real.dist_eq]
  change 1 / 2 + 2 * δ ≤ |y - 3 / 2|
  rw [le_abs]
  right
  linarith
lemma chiB_integral_le {δ : ℝ} (hδ : 0 < δ) : ∫ y, chiB δ hδ y ≤ 1 + 4 * δ := by
  have h := (chiB δ hδ).integral_le_measure_closedBall (μ := volume)
  have h2 : (volume : Measure ℝ).real (Metric.closedBall (3 / 2 : ℝ) (chiB δ hδ).rOut) = 1 + 4 * δ := by
    rw [Measure.real, Real.volume_closedBall]
    change (ENNReal.ofReal (2 * (1 / 2 + 2 * δ))).toReal = 1 + 4 * δ
    rw [ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [h2] at h
  exact h
def mfun (χ p : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, χ y * p (x - y)
lemma mfun_eq (χ p : ℝ → ℝ) (x : ℝ) : mfun χ p x = ∫ z, χ (x - z) * p z := by
  unfold mfun
  have h := integral_sub_left_eq_self (fun y => χ y * p (x - y)) volume x
  rw [← h]
  congr 1
  funext z
  rw [sub_sub_cancel]
section mollified
variable {χ p : ℝ → ℝ} {δ : ℝ}
lemma integrable_chi_mul (hχc : Continuous χ) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    (hpi : Integrable p) (x : ℝ) : Integrable (fun z => χ (x - z) * p z) := by
  refine hpi.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (hχ0 _)]
  exact hχ1 _
lemma mfun_nonneg (hχ0 : ∀ y, 0 ≤ χ y) (hp0 : ∀ x, 0 ≤ p x) (x : ℝ) : 0 ≤ mfun χ p x :=
  integral_nonneg fun y => mul_nonneg (hχ0 y) (hp0 _)
lemma mfun_le_one (hχc : Continuous χ) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    (hp0 : ∀ x, 0 ≤ p x) (hpi : Integrable p) (hp1 : ∫ x, p x = 1) (x : ℝ) : mfun χ p x ≤ 1 := by
  rw [mfun_eq, ← hp1]
  exact integral_mono (integrable_chi_mul hχc hχ0 hχ1 hpi x) hpi
    (fun z => mul_le_of_le_one_left (hp0 z) (hχ1 _))
lemma mfun_lower (hχc : Continuous χ) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    (hχone : ∀ y, 1 - δ ≤ y → y ≤ 2 + δ → χ y = 1)
    (hp0 : ∀ x, 0 ≤ p x) (hpi : Integrable p) (hδ : 0 < δ) {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    ∫ z in (-δ)..δ, p z ≤ mfun χ p x := by
  rw [mfun_eq, intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
  refine integral_mono (hpi.indicator measurableSet_Ioc) (integrable_chi_mul hχc hχ0 hχ1 hpi x) ?_
  intro z
  by_cases hz : z ∈ Set.Ioc (-δ) δ
  · rw [Set.indicator_of_mem hz]
    change p z ≤ χ (x - z) * p z
    rw [hχone (x - z) (by linarith [hz.2]) (by linarith [hz.1]), one_mul]
  · rw [Set.indicator_of_notMem hz]
    exact mul_nonneg (hχ0 _) (hp0 _)
lemma mfun_zero_le (hχc : Continuous χ) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    (hχzero : ∀ y, y ≤ 1 - 2 * δ → χ y = 0)
    (hp0 : ∀ x, 0 ≤ p x) (hpi : Integrable p) (hp1 : ∫ x, p x = 1) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    mfun χ p 0 ≤ 1 - ∫ z in (-δ)..δ, p z := by
  rw [mfun_eq, intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc,
    ← hp1, ← integral_sub hpi (hpi.indicator measurableSet_Ioc)]
  refine integral_mono (integrable_chi_mul hχc hχ0 hχ1 hpi 0)
    (hpi.sub (hpi.indicator measurableSet_Ioc)) ?_
  intro z
  change χ (0 - z) * p z ≤ p z - (Set.Ioc (-δ) δ).indicator p z
  by_cases hz : z ∈ Set.Ioc (-δ) δ
  · rw [Set.indicator_of_mem hz, hχzero (0 - z) (by linarith [hz.1]), zero_mul, sub_self]
  · rw [Set.indicator_of_notMem hz, sub_zero]
    exact mul_le_of_le_one_left (hp0 z) (hχ1 _)
lemma mfun_eq_convolution (χ p : ℝ → ℝ) :
    mfun χ p = (χ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] p) := by
  funext x
  rfl
lemma mfun_integrable (hχi : Integrable χ) (hpi : Integrable p) : Integrable (mfun χ p) := by
  rw [mfun_eq_convolution]
  exact hχi.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hpi
lemma mfun_integral (hχi : Integrable χ) (hpi : Integrable p) (hp1 : ∫ x, p x = 1) :
    ∫ x, mfun χ p x = ∫ y, χ y := by
  rw [mfun_eq_convolution, integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hχi hpi, hp1]
  simp
end mollified
theorem exists_sqrt_weight {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (k0 : 𝓢(ℝ, ℂ)) (q g : ℝ → ℝ) (Λ : ℝ), 0 < Λ ∧ (∀ u, k0 u ≠ 0 → |u| ≤ Λ) ∧
      (∀ x : ℝ, paperFT k0 (x : ℂ) = (q x : ℂ)) ∧ q 0 = 0 ∧
      (∀ x, 1 ≤ x → x ≤ 2 → 1 - 2 * η ≤ q x) ∧
      Integrable g ∧ (∀ x, |q x| ≤ g x) ∧ (∀ x, g x ≤ 1 + η) ∧ ∫ x, g x ≤ 1 + 2 * η := by
  have hδ : (0 : ℝ) < η / 4 := by positivity
  have hδ' : η / 4 ≤ 1 / 4 := by linarith
  obtain ⟨P, p, Λ, hΛ, hPs, hPp, hp0, hple, hp0pos, hpi, hpc, hp1, ht1, ht2⟩ :=
    exists_mollifier hδ hη
  set χ : ℝ → ℝ := fun y => chiB (η / 4) hδ y with hχdef
  have hχc : Continuous χ := (chiB (η / 4) hδ).continuous
  have hχ0 : ∀ y, 0 ≤ χ y := fun y => (chiB (η / 4) hδ).nonneg
  have hχ1 : ∀ y, χ y ≤ 1 := fun y => (chiB (η / 4) hδ).le_one
  have hχone : ∀ y, 1 - η / 4 ≤ y → y ≤ 2 + η / 4 → χ y = 1 := fun y h1 h2 => chiB_one hδ h1 h2
  have hχzero : ∀ y, y ≤ 1 - 2 * (η / 4) → χ y = 0 := fun y h => chiB_zero hδ h
  have hχi : Integrable χ := (chiB (η / 4) hδ).integrable
  have hχint : ∫ y, χ y ≤ 1 + 4 * (η / 4) := chiB_integral_le hδ
  set m : ℝ → ℝ := mfun χ p with hmdef
  set km : 𝓢(ℝ, ℂ) := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) P
    (sScale (-1) (by norm_num) (PF (bumpS (chiB (η / 4) hδ)))) with hkmdef
  have hkm_apply : ∀ u : ℝ, km u = P u * paperFT (bumpS (chiB (η / 4) hδ)) ((u * (-1) : ℝ) : ℂ) := by
    intro u
    rw [hkmdef, SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply', sScale_apply,
      PF_apply]
  have hkm : ∀ x : ℝ, paperFT km (x : ℂ) = (m x : ℂ) := by
    intro x
    have hfun : (km : ℝ → ℂ)
        = fun u : ℝ => P u * paperFT (bumpS (chiB (η / 4) hδ)) ((u * (-1) : ℝ) : ℂ) :=
      funext hkm_apply
    rw [hfun, paperFT_mul_check, hmdef]
    unfold mfun
    rw [← integral_complex_ofReal]
    congr 1
    funext y
    rw [hPp, bumpS_apply]
    push_cast
    rfl
  have hm0 : ∀ x, 0 ≤ m x := mfun_nonneg hχ0 hp0
  have hm1 : ∀ x, m x ≤ 1 := mfun_le_one hχc hχ0 hχ1 hp0 hpi hp1
  have hmlow : ∀ x, 1 ≤ x → x ≤ 2 → ∫ z in (-(η / 4))..(η / 4), p z ≤ m x :=
    fun x hx1 hx2 => mfun_lower hχc hχ0 hχ1 hχone hp0 hpi hδ hx1 hx2
  have hmzero : m 0 ≤ 1 - ∫ z in (-(η / 4))..(η / 4), p z :=
    mfun_zero_le hχc hχ0 hχ1 hχzero hp0 hpi hp1 hδ hδ'
  have hmi : Integrable m := mfun_integrable hχi hpi
  have hmint : ∫ x, m x = ∫ y, χ y := mfun_integral hχi hpi hp1
  set c1 : ℝ := m 0 / p 0 with hc1def
  have hc1nn : 0 ≤ c1 := div_nonneg (hm0 0) hp0pos.le
  have hc1p : c1 * p 0 = m 0 := div_mul_cancel₀ _ hp0pos.ne'
  have hc1η : c1 ≤ η := by
    rw [hc1def, div_le_iff₀ hp0pos]
    linarith
  have hm0η : m 0 ≤ η := by linarith
  have hcp : ∀ x, c1 * p x ≤ m 0 := by
    intro x
    rw [← hc1p]
    exact mul_le_mul_of_nonneg_left (hple x) hc1nn
  have hcp0 : ∀ x, 0 ≤ c1 * p x := fun x => mul_nonneg hc1nn (hp0 x)
  refine ⟨km - (c1 : ℂ) • P, fun x => m x - c1 * p x, fun x => m x + c1 * p x, Λ, hΛ, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro u hu
    apply hPs
    intro h
    apply hu
    rw [ssub_apply, ssmul_apply, hkm_apply, h, zero_mul, mul_zero, sub_zero]
  · intro x
    rw [paperFT_sub, paperFT_smul, hkm, hPp]
    push_cast
    ring
  · change m 0 - c1 * p 0 = 0
    rw [hc1p, sub_self]
  · intro x hx1 hx2
    have h1 := hmlow x hx1 hx2
    have h2 := hcp x
    change 1 - 2 * η ≤ m x - c1 * p x
    linarith
  · exact hmi.add (hpi.const_mul c1)
  · intro x
    change |m x - c1 * p x| ≤ m x + c1 * p x
    rw [abs_le]
    constructor <;> linarith [hm0 x, hcp0 x]
  · intro x
    change m x + c1 * p x ≤ 1 + η
    linarith [hm1 x, hcp x]
  · have h1 : ∫ x, (m x + c1 * p x) = (∫ x, m x) + c1 * ∫ x, p x := by
      rw [integral_add hmi (hpi.const_mul c1), integral_const_mul]
    rw [h1, hmint, hp1]
    linarith
end WeightAux
end TMA
end
end Src_TMA_WeightAux4
section Src_TMA_Weight
open MeasureTheory Complex Filter Topology
open scoped BigOperators Real
noncomputable section
namespace TMA
lemma HeightWeight.k_integrable (w : HeightWeight) : Integrable w.k :=
  w.k_contDiff.continuous.integrable_of_hasCompactSupport
    (Zeta23.hasCompactSupport_of_support_subset_abs w.k_supp)
lemma HeightWeight.h_le (w : HeightWeight) (x : ℝ) : w.h x ≤ ∫ u, ‖w.k u‖ := by
  have h1 := Zeta23.norm_paperFT_le w.k_integrable w.k_supp (x : ℂ)
  rw [w.h_eq, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 : Real.exp (|(x : ℂ).im| * w.kappa) = 1 := by simp
  rw [h2, one_mul] at h1
  exact (le_abs_self _).trans h1
theorem HeightWeight.kap1_nonneg (w : HeightWeight) : 0 ≤ w.kap1 :=
  integral_nonneg w.h_nonneg
end TMA
end
end Src_TMA_Weight
section Src_BHB_Final
open MeasureTheory Complex Filter Topology
open scoped BigOperators Real
noncomputable section
namespace BHB
namespace Final
theorem one_le_kap1 (w : TMA.HeightWeight) : 1 ≤ w.kap1 := by
  unfold TMA.HeightWeight.kap1
  have h1 : ∫ x in Set.Icc (1 : ℝ) 2, w.h x ≤ ∫ x, w.h x :=
    setIntegral_le_integral w.h_int (Eventually.of_forall w.h_nonneg)
  have h2 : ∫ _x in Set.Icc (1 : ℝ) 2, (1 : ℝ) ≤ ∫ x in Set.Icc (1 : ℝ) 2, w.h x :=
    setIntegral_mono_on continuous_const.integrableOn_Icc w.h_int.integrableOn measurableSet_Icc
      (fun x hx => w.h_ge_one x hx.1 hx.2)
  have h3 : ∫ _x in Set.Icc (1 : ℝ) 2, (1 : ℝ) = 1 := by
    rw [setIntegral_const]
    simp [Measure.real, Real.volume_Icc]
    norm_num
  linarith
theorem Ssimple_nonneg (w : Weight) (T : ℝ) : 0 ≤ Ssimple w.h T := by
  unfold Ssimple
  refine tsum_nonneg fun ρ => ?_
  split_ifs
  · exact w.h_nonneg _
  · exact le_rfl
theorem hasSum_window (F : ℂ → ℝ) (T₁ T₂ : ℝ) :
    HasSum (fun ρ : Zeta23.zetaZeroConfig.carrier =>
        if T₁ < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T₂ then F ρ else 0)
      (∑ ρ ∈ ThirdMoment.zerosFinset T₁ T₂, F ρ) := by
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℝ, G = fun ρ => if T₁ < ρ.im ∧ ρ.im ≤ T₂ then F ρ else 0 := ⟨_, rfl⟩
  have h0 : ∀ ρ ∉ ThirdMoment.zerosFinset T₁ T₂,
      (Zeta23.zetaZeroConfig.carrier).indicator G ρ = 0 := by
    intro ρ hρ
    rw [ThirdMoment.mem_zerosFinset] at hρ
    by_cases hc : ρ ∈ Zeta23.zetaZeroConfig.carrier
    · rw [Set.indicator_of_mem hc]
      have hw : ¬ (T₁ < ρ.im ∧ ρ.im ≤ T₂) := fun hw => hρ ⟨hc, hw⟩
      rw [hG]
      exact if_neg hw
    · exact Set.indicator_of_notMem hc _
  have h1 : HasSum ((Zeta23.zetaZeroConfig.carrier).indicator G)
      (∑ ρ ∈ ThirdMoment.zerosFinset T₁ T₂, (Zeta23.zetaZeroConfig.carrier).indicator G ρ) :=
    hasSum_sum_of_ne_finset_zero h0
  have h2 : ∑ ρ ∈ ThirdMoment.zerosFinset T₁ T₂, (Zeta23.zetaZeroConfig.carrier).indicator G ρ
      = ∑ ρ ∈ ThirdMoment.zerosFinset T₁ T₂, F ρ := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hm := ThirdMoment.mem_zerosFinset.mp hρ
    rw [Set.indicator_of_mem (show ρ ∈ Zeta23.zetaZeroConfig.carrier from hm.1), hG]
    exact if_pos hm.2
  rw [h2] at h1
  have h3 := hasSum_subtype_iff_indicator.mpr h1
  rw [hG] at h3
  exact h3
theorem Dsc_le_Ncount {η : ℝ} (hη : 0 < η) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, TMA.Dsc T ≤ (1 + η) * (Zeta23.Ncount T (2 * T) : ℝ) := by
  obtain ⟨C, T₀, hC⟩ := Zeta23.riemannVonMangoldt_zeta.main
  obtain ⟨T₃, hT₃⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (2 * π * (1 + η) * (2 + |C|) / η))
  refine ⟨max (max T₀ T₃) 3, fun T hT => ?_⟩
  have hT0' : T₀ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3' : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hπ : 0 < 2 * π := by positivity
  have hN := (abs_le.mp (hC T hT0')).1
  rw [Zeta23.zetaZeroConfig_N] at hN
  have hell : Zeta23.ell1 T = Real.log T - Real.log (2 * π) + 2 * Real.log 2 - 1 := by
    unfold Zeta23.ell1 Zeta23.l
    rw [Real.log_div hT.ne' hπ.ne']
  have hlog2π : Real.log (2 * π) ≤ 7 := by
    have h := Real.log_le_sub_one_of_pos hπ
    linarith [Real.pi_lt_four]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hell' : Real.log T - 8 ≤ Zeta23.ell1 T := by
    rw [hell]
    linarith
  have h1 : T / (2 * π) * (Real.log T - 8) ≤ T / (2 * π) * Zeta23.ell1 T :=
    mul_le_mul_of_nonneg_left hell' (by positivity)
  have hCL : C * Real.log T ≤ |C| * Real.log T := mul_le_mul_of_nonneg_right (le_abs_self C) hL.le
  have hLT : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT).trans (by linarith)
  have hCL' : |C| * Real.log T ≤ |C| * T := mul_le_mul_of_nonneg_left hLT (abs_nonneg C)
  have hN2 : TMA.Dsc T - (2 + |C|) * T ≤ (Zeta23.Ncount T (2 * T) : ℝ) := by
    unfold TMA.Dsc
    have g1 : T / (2 * π) * (Real.log T - 8) = T * Real.log T / (2 * π) - 8 / (2 * π) * T := by ring
    have g2 : 8 / (2 * π) ≤ 2 := by
      rw [div_le_iff₀ hπ]
      linarith [Real.pi_gt_three]
    have g3 : 8 / (2 * π) * T ≤ 2 * T := mul_le_mul_of_nonneg_right g2 hT.le
    linarith
  have hL0 := hT₃ T hT3
  have hηD : (1 + η) * (2 + |C|) * T ≤ η * TMA.Dsc T := by
    unfold TMA.Dsc
    rw [div_le_iff₀ hη] at hL0
    have h := mul_le_mul_of_nonneg_right hL0 (show 0 ≤ T / (2 * π) by positivity)
    calc (1 + η) * (2 + |C|) * T = 2 * π * (1 + η) * (2 + |C|) * (T / (2 * π)) := by
          field_simp
      _ ≤ Real.log T * η * (T / (2 * π)) := h
      _ = η * (T * Real.log T / (2 * π)) := by ring
  have h2 := mul_le_mul_of_nonneg_left hN2 (show 0 ≤ 1 + η by linarith)
  linarith
theorem final_arith {ε t r κ D N Ns S : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : t = ε / 100)
    (hr1 : 19 / 27 - ε / 2 ≤ r) (hr2 : r ≤ 1) (hκ1 : 1 ≤ κ) (hκ2 : κ ≤ 1 + t) (hD : 0 ≤ D)
    (hN : 0 ≤ N) (hDN : D ≤ (1 + t) * N) (hlow : r * κ * D ≤ S)
    (hup : S ≤ (1 + t) * Ns + (κ + t) * D - N) : (19 / 27 - ε) * N ≤ Ns := by
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 / 100 := by rw [ht]; linarith
  have ht4 : 4 * t ≤ ε / 2 := by rw [ht]; linarith
  have hc0 : 0 ≤ (1 - r) * κ + t :=
    add_nonneg (mul_nonneg (by linarith) (by linarith)) ht0.le
  have hc1 : (1 - r) * κ + t ≤ 8 / 27 + ε / 2 + 2 * t := by
    have h1 : (1 - r) * κ ≤ (1 - r) * (1 + t) := mul_le_mul_of_nonneg_left hκ2 (by linarith)
    have h2 : (1 - r) * (1 + t) ≤ (8 / 27 + ε / 2) * (1 + t) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : (8 / 27 + ε / 2) * t ≤ 1 * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
    linarith
  have h4 : N - ((1 - r) * κ + t) * D ≤ (1 + t) * Ns := by linarith
  have h5 : ((1 - r) * κ + t) * D ≤ (8 / 27 + ε / 2 + 2 * t) * ((1 + t) * N) :=
    mul_le_mul hc1 hDN hD (by linarith)
  have h6 : (8 / 27 + ε / 2 + 2 * t) * (1 + t) ≤ 8 / 27 + ε / 2 + 3 * t := by
    have h : (8 / 27 + ε / 2 + 2 * t) * t ≤ 1 * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
    linarith
  have h7 : (8 / 27 + ε / 2 + 2 * t) * ((1 + t) * N) ≤ (8 / 27 + ε / 2 + 3 * t) * N := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h6 hN
  have h8 : (19 / 27 - ε / 2 - 3 * t) * N ≤ (1 + t) * Ns := by linarith
  have h9 : (1 + t) * (19 / 27 - ε) ≤ 19 / 27 - ε / 2 - 3 * t := by
    have h : t * (19 / 27 - ε) ≤ t * 1 := mul_le_mul_of_nonneg_left (by linarith) ht0.le
    linarith
  have h10 : (1 + t) * ((19 / 27 - ε) * N) ≤ (1 + t) * Ns := by
    calc (1 + t) * ((19 / 27 - ε) * N) = ((1 + t) * (19 / 27 - ε)) * N := by ring
      _ ≤ (19 / 27 - ε / 2 - 3 * t) * N := mul_le_mul_of_nonneg_right h9 hN
      _ ≤ (1 + t) * Ns := h8
  exact le_of_mul_le_mul_left h10 (by linarith)
end Final
open Final
end BHB
end
end Src_BHB_Final
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
