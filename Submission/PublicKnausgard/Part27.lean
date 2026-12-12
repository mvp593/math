/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part26
section Src_BHB_MainT1_CommonTwist
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.MT
theorem gcd_mul_eq_iff {k l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    Nat.gcd (k * l) (l * m) = l ↔ Nat.Coprime k m := by
  rw [mul_comm k l, Nat.gcd_mul_left]
  constructor
  · intro h
    have h1 : l * Nat.gcd k m = l * 1 := by rw [h, mul_one]
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  · intro h
    rw [Nat.Coprime] at h
    rw [h, mul_one]
namespace TW
def idDivTotient : ArithmeticFunction ℝ := ⟨fun e => (e : ℝ) / φ e, by simp⟩
theorem idDivTotient_apply (e : ℕ) : idDivTotient e = (e : ℝ) / φ e := rfl
theorem isMultiplicative_idDivTotient : idDivTotient.IsMultiplicative := by
  refine ⟨by simp [idDivTotient_apply], ?_⟩
  intro m n h
  simp only [idDivTotient_apply, Nat.totient_mul h, Nat.cast_mul]
  rw [mul_div_mul_comm]
def moebiusDivTotient : ArithmeticFunction ℝ := ⟨fun e => (μ e : ℝ) / φ e, by simp⟩
theorem moebiusDivTotient_apply (e : ℕ) : moebiusDivTotient e = (μ e : ℝ) / φ e := rfl
theorem isMultiplicative_moebiusDivTotient : moebiusDivTotient.IsMultiplicative := by
  refine ⟨by simp [moebiusDivTotient_apply], ?_⟩
  intro m n h
  simp only [moebiusDivTotient_apply, Nat.totient_mul h, Nat.cast_mul,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h, Int.cast_mul]
  rw [mul_div_mul_comm]
theorem gcd_mul_aux (g : ℕ) {a q : ℕ} (h : Nat.Coprime a q) (M : ℕ) :
    Nat.gcd (g * q) (M * (g * a)) = g * Nat.gcd q M := by
  rw [show M * (g * a) = g * (M * a) by ring, Nat.gcd_mul_left, h.gcd_mul_right_cancel_right]
theorem filter_coprime_divisors {K : ℕ} (hK : Squarefree K) (m : ℕ) :
    K.divisors.filter (fun e => Nat.Coprime m e) = (K / Nat.gcd K m).divisors := by
  have hK0 : K ≠ 0 := hK.ne_zero
  have hgK : Nat.gcd K m ∣ K := Nat.gcd_dvd_left K m
  have hgm : Nat.gcd K m ∣ m := Nat.gcd_dvd_right K m
  have hkK : K / Nat.gcd K m ∣ K := Nat.div_dvd_of_dvd hgK
  have hmul : K / Nat.gcd K m * Nat.gcd K m = K := Nat.div_mul_cancel hgK
  ext e
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨heK, -⟩, hme⟩
    refine ⟨?_, ?_⟩
    · have hc : Nat.Coprime e (Nat.gcd K m) := (Nat.Coprime.coprime_dvd_left hgm hme).symm
      have h1 : e ∣ Nat.gcd K m * (K / Nat.gcd K m) := by rw [mul_comm, hmul]; exact heK
      exact hc.dvd_of_dvd_mul_left h1
    · intro h0
      rw [h0, zero_mul] at hmul
      exact hK0 hmul.symm
  · rintro ⟨hek, -⟩
    refine ⟨⟨hek.trans hkK, hK0⟩, ?_⟩
    have hdm : Nat.gcd m e ∣ m := Nat.gcd_dvd_left m e
    have hde : Nat.gcd m e ∣ e := Nat.gcd_dvd_right m e
    have hdk : Nat.gcd m e ∣ K / Nat.gcd K m := hde.trans hek
    have hdg : Nat.gcd m e ∣ Nat.gcd K m := Nat.dvd_gcd (hdk.trans hkK) hdm
    have hdd : Nat.gcd m e * Nat.gcd m e ∣ K := by
      rw [← hmul]; exact Nat.mul_dvd_mul hdk hdg
    exact Nat.isUnit_iff.mp (hK _ hdd)
theorem summable_ite {f : ℕ → ℝ} (hf : Summable f) (p : ℕ → Prop) [DecidablePred p] :
    Summable (fun m : ℕ => if p m then f m else 0) := by
  refine (hf.indicator {m : ℕ | p m}).congr fun m => ?_
  by_cases h : p m
  · rw [Set.indicator_of_mem (by exact h), if_pos h]
  · rw [Set.indicator_of_notMem (by exact h), if_neg h]
end TW
theorem sum_divisors_moebius_mul_div_totient {k : ℕ} (hk : Squarefree k) :
    ∑ e ∈ k.divisors, (μ e : ℝ) * ((e : ℝ) / φ e) = (μ k : ℝ) / φ k := by
  have h1 := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree
    TW.idDivTotient TW.isMultiplicative_idDivTotient hk
  simp only [TW.idDivTotient_apply] at h1
  have h2 : (μ k : ℝ) / φ k = ∏ p ∈ k.primeFactors, TW.moebiusDivTotient p := by
    rw [← TW.isMultiplicative_moebiusDivTotient.map_prod_of_prime _
      (fun p hp => Nat.prime_of_mem_primeFactors hp), Nat.prod_primeFactors_of_squarefree hk]
    rfl
  rw [h2, ← h1]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp'.one_le, Nat.cast_one]
  have hne : (p : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    intro h0; linarith
  rw [TW.moebiusDivTotient_apply, Nat.totient_prime hp', ArithmeticFunction.moebius_apply_prime hp',
    hcast]
  field_simp
  push_cast
  ring
theorem rmean_eq_sum_divisors {K : ℕ} (hK : Squarefree K) (m : ℕ) :
    rmean K m = ∑ e ∈ K.divisors, if Nat.Coprime m e then (μ e : ℝ) * ((e : ℝ) / φ e) else 0 := by
  have hsq : Squarefree (K / Nat.gcd K m) :=
    hK.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left K m))
  rw [← Finset.sum_filter, TW.filter_coprime_divisors hK m,
    sum_divisors_moebius_mul_div_totient hsq]
  rfl
theorem rmean_mul_right {k₁ k₂ : ℕ} (h₂ : Squarefree k₂) (M : ℕ) :
    rmean k₂ (M * k₁) = rmean (k₂ / Nat.gcd k₁ k₂) M := by
  have hk0 : k₂ ≠ 0 := h₂.ne_zero
  have hg0 : 0 < Nat.gcd k₁ k₂ := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hk0)
  have hg1 : Nat.gcd k₁ k₂ ∣ k₁ := Nat.gcd_dvd_left _ _
  have hg2 : Nat.gcd k₁ k₂ ∣ k₂ := Nat.gcd_dvd_right _ _
  have hcop : Nat.Coprime (k₁ / Nat.gcd k₁ k₂) (k₂ / Nat.gcd k₁ k₂) :=
    Nat.coprime_div_gcd_div_gcd hg0
  have hgcd : Nat.gcd k₂ (M * k₁) = Nat.gcd k₁ k₂ * Nat.gcd (k₂ / Nat.gcd k₁ k₂) M := by
    have h := TW.gcd_mul_aux (Nat.gcd k₁ k₂) hcop M
    rwa [Nat.mul_div_cancel' hg2, Nat.mul_div_cancel' hg1] at h
  unfold rmean
  rw [hgcd, ← Nat.div_div_eq_div_mul]
theorem tsum_gcd_split {K : ℕ} (hK : 1 ≤ K) {f : ℕ → ℝ} (g : ℕ → ℝ) (hf : Summable f) :
    ∑' m : ℕ, f m * g (K / Nat.gcd K m)
      = ∑ l ∈ K.divisors, g (K / l) * ∑' m : ℕ, if Nat.Coprime m (K / l) then f (l * m) else 0 := by
  have hK0 : K ≠ 0 := by omega
  have hpiece : ∀ l ∈ K.divisors,
      (∑' m : ℕ, if Nat.Coprime m (K / l) then f (l * m) else 0)
        = ∑' m : ℕ, if Nat.gcd K m = l then f m else 0 := by
    intro l hl
    have hlK : l ∣ K := Nat.dvd_of_mem_divisors hl
    have hl1 : 1 ≤ l := Nat.pos_of_dvd_of_pos hlK (by omega)
    have hinj : Function.Injective (fun m : ℕ => l * m) :=
      fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h
    have hsupp : Function.support (fun m : ℕ => if Nat.gcd K m = l then f m else 0)
        ⊆ Set.range (fun m : ℕ => l * m) := by
      intro m hm
      rw [Function.mem_support] at hm
      by_cases h : Nat.gcd K m = l
      · obtain ⟨c, hc⟩ : l ∣ m := h ▸ Nat.gcd_dvd_right K m
        exact ⟨c, hc.symm⟩
      · exact absurd (if_neg h) hm
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr fun m => ?_
    have hiff : Nat.gcd K (l * m) = l ↔ Nat.Coprime (K / l) m := by
      have h := gcd_mul_eq_iff (k := K / l) hl1 m
      rwa [Nat.div_mul_cancel hlK] at h
    show (if Nat.Coprime m (K / l) then f (l * m) else 0)
      = if Nat.gcd K (l * m) = l then f (l * m) else 0
    by_cases h : Nat.Coprime m (K / l)
    · rw [if_pos h, if_pos (hiff.mpr h.symm)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mp h').symm)]
  have hsum : ∀ l ∈ K.divisors,
      Summable (fun m : ℕ => if Nat.gcd K m = l then f m * g (K / l) else 0) := by
    intro l _
    exact TW.summable_ite (hf.mul_right (g (K / l))) (fun m => Nat.gcd K m = l)
  calc ∑' m : ℕ, f m * g (K / Nat.gcd K m)
      = ∑' m : ℕ, ∑ l ∈ K.divisors, if Nat.gcd K m = l then f m * g (K / l) else 0 := by
        refine tsum_congr fun m => ?_
        rw [Finset.sum_ite_eq, if_pos (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left K m, hK0⟩)]
    _ = ∑ l ∈ K.divisors, ∑' m : ℕ, if Nat.gcd K m = l then f m * g (K / l) else 0 :=
        Summable.tsum_finsetSum hsum
    _ = ∑ l ∈ K.divisors,
          g (K / l) * ∑' m : ℕ, if Nat.Coprime m (K / l) then f (l * m) else 0 := by
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [hpiece l hl, ← tsum_mul_left]
        refine tsum_congr fun m => ?_
        by_cases h : Nat.gcd K m = l
        · rw [if_pos h, if_pos h, mul_comm]
        · rw [if_neg h, if_neg h, mul_zero]
end BHB.MT
end
end Src_BHB_MainT1_CommonTwist
section Src_BHB_MainT1_CommonSmooth
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.MT
theorem TameBy.nonneg {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) : 0 ≤ C := by
  have h := hF.bound 0 le_rfl
  have h0 : (0 : ℝ) ≤ |F 0| + |deriv F 0| + |deriv (deriv F) 0| := by positivity
  have h1 : C / (1 + 0) ^ 4 = C := by norm_num
  linarith
theorem TameBy.abs_le {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {x : ℝ} (hx : 0 ≤ x) :
    |F x| ≤ C / (1 + x) ^ 4 := by
  have h := hF.bound x hx
  have h1 : 0 ≤ |deriv F x| := abs_nonneg _
  have h2 : 0 ≤ |deriv (deriv F) x| := abs_nonneg _
  linarith
theorem TameBy.abs_deriv_le {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {x : ℝ} (hx : 0 ≤ x) :
    |deriv F x| ≤ C / (1 + x) ^ 4 := by
  have h := hF.bound x hx
  have h1 : 0 ≤ |F x| := abs_nonneg _
  have h2 : 0 ≤ |deriv (deriv F) x| := abs_nonneg _
  linarith
theorem TameBy.abs_deriv2_le {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {x : ℝ} (hx : 0 ≤ x) :
    |deriv (deriv F) x| ≤ C / (1 + x) ^ 4 := by
  have h := hF.bound x hx
  have h1 : 0 ≤ |F x| := abs_nonneg _
  have h2 : 0 ≤ |deriv F x| := abs_nonneg _
  linarith
namespace SM1
theorem div_one_add_pow_le {C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) (n : ℕ) : C / (1 + x) ^ n ≤ C :=
  div_le_self hC (one_le_pow₀ (by linarith))
theorem hasDerivAt_inv_pow (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun x : ℝ => -(1 / ((n : ℝ) + 1)) / (1 + x) ^ (n + 1)) (1 / (1 + x) ^ (n + 2)) x := by
  have h1 : (1 + x) ≠ 0 := by positivity
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hd : HasDerivAt (fun x : ℝ => (1 + x) ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * (1 + x) ^ n * 1) x := by
    simpa using ((hasDerivAt_id x).const_add 1).fun_pow (n + 1)
  have h2 := (hd.inv (pow_ne_zero _ h1)).const_mul (-(1 / ((n : ℝ) + 1)))
  have h3 : (fun x : ℝ => -(1 / ((n : ℝ) + 1)) / (1 + x) ^ (n + 1))
      = fun x : ℝ => -(1 / ((n : ℝ) + 1)) * ((1 + x) ^ (n + 1))⁻¹ := by
    funext t; rw [div_eq_mul_inv]
  rw [h3]
  refine h2.congr_deriv ?_
  push_cast
  field_simp
  ring
theorem tendsto_inv_pow (n : ℕ) :
    Filter.Tendsto (fun x : ℝ => -(1 / ((n : ℝ) + 1)) / (1 + x) ^ (n + 1)) Filter.atTop (nhds 0) := by
  apply Filter.Tendsto.div_atTop tendsto_const_nhds
  exact (Filter.tendsto_pow_atTop (Nat.succ_ne_zero n)).comp
    (Filter.tendsto_atTop_add_const_left Filter.atTop 1 Filter.tendsto_id)
theorem integrableOn_inv_pow (n : ℕ) :
    IntegrableOn (fun x : ℝ => 1 / (1 + x) ^ (n + 2)) (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x hx => hasDerivAt_inv_pow n hx)
    (fun x hx => by have : (0:ℝ) < x := hx; positivity) (tendsto_inv_pow n)
theorem integral_inv_pow (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), 1 / (1 + x) ^ (n + 2) = 1 / ((n : ℝ) + 1) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x hx => hasDerivAt_inv_pow n hx)
    (fun x hx => by have : (0:ℝ) < x := hx; positivity) (tendsto_inv_pow n)]
  simp
theorem integrableOn_of_abs_le {G : ℝ → ℝ} {C : ℝ} (hG : Continuous G)
    (hb : ∀ x : ℝ, 0 ≤ x → |G x| ≤ C / (1 + x) ^ 4) : IntegrableOn G (Set.Ioi 0) := by
  have hi : IntegrableOn (fun x : ℝ => C * (1 / (1 + x) ^ 4)) (Set.Ioi 0) :=
    (integrableOn_inv_pow 2).const_mul C
  refine Integrable.mono' hi hG.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  have h := hb x (le_of_lt hx)
  rw [Real.norm_eq_abs]
  calc |G x| ≤ C / (1 + x) ^ 4 := h
    _ = C * (1 / (1 + x) ^ 4) := by ring
theorem integral_abs_le_of_abs_le {G : ℝ → ℝ} {C : ℝ}
    (hb : ∀ x : ℝ, 0 ≤ x → |G x| ≤ C / (1 + x) ^ 4) :
    ∫ x in Set.Ioi (0 : ℝ), |G x| ≤ C / 3 := by
  have hi : IntegrableOn (fun x : ℝ => C * (1 / (1 + x) ^ 4)) (Set.Ioi 0) :=
    (integrableOn_inv_pow 2).const_mul C
  have h3 : ∫ x in Set.Ioi (0 : ℝ), C * (1 / (1 + x) ^ 4) = C / 3 := by
    rw [integral_const_mul, integral_inv_pow 2]; norm_num; ring
  rw [← h3]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _) hi ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  have h := hb x (le_of_lt hx)
  calc |G x| ≤ C / (1 + x) ^ 4 := h
    _ = C * (1 / (1 + x) ^ 4) := by ring
end SM1
theorem TameBy.abs_le_mul {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {x : ℝ} (hx : 0 ≤ x) :
    |F x| ≤ C * x := by
  have hd : Differentiable ℝ F := hF.contDiff.differentiable (by norm_num)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := F) (s := Set.Ici (0 : ℝ)) (C := C)
    (x := 0) (y := x) (fun t _ => hd t)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact (hF.abs_deriv_le ht).trans (SM1.div_one_add_pow_le hF.nonneg ht 4))
    (convex_Ici 0) Set.self_mem_Ici hx
  rw [hF.zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx] at h
  exact h
theorem TameBy.integrableOn {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) :
    IntegrableOn F (Set.Ioi 0) :=
  SM1.integrableOn_of_abs_le hF.contDiff.continuous (fun _ hx => hF.abs_le hx)
theorem TameBy.abs_kapF_le {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) : |kapF F| ≤ C := by
  have h1 : |kapF F| ≤ ∫ x in Set.Ioi (0 : ℝ), |F x| := by
    have h : ‖∫ x in Set.Ioi (0 : ℝ), F x‖ ≤ ∫ x in Set.Ioi (0 : ℝ), ‖F x‖ :=
      norm_integral_le_integral_norm _
    simpa [kapF, Real.norm_eq_abs] using h
  have h2 := SM1.integral_abs_le_of_abs_le (fun _ hx => hF.abs_le hx)
  have hC := hF.nonneg
  linarith
namespace SM1
def logDom (x : ℝ) : ℝ := (Set.Ioc (0 : ℝ) 1).indicator (fun x => -Real.log x) x + 1 / (1 + x) ^ 3
theorem integrableOn_logDom : IntegrableOn logDom (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun x : ℝ => -Real.log x) (Set.Ioc 0 1) := by
    have h := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).neg
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h
  have h2 : Integrable ((Set.Ioc (0 : ℝ) 1).indicator (fun x => -Real.log x)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr h1
  exact h2.integrableOn.add (integrableOn_inv_pow 1)
theorem abs_mul_log_le {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {x : ℝ} (hx : 0 < x) :
    |F x * Real.log x| ≤ C * logDom x := by
  have hC := hF.nonneg
  have hFx := hF.abs_le hx.le
  have h3 : (0 : ℝ) < (1 + x) ^ 3 := by positivity
  rw [abs_mul]
  unfold logDom
  rcases le_or_gt x 1 with h1 | h1
  · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx, h1⟩)]
    have hl : |Real.log x| = -Real.log x := abs_of_nonpos (Real.log_nonpos hx.le h1)
    rw [hl]
    have hl0 : 0 ≤ -Real.log x := by linarith [Real.log_nonpos hx.le h1]
    calc |F x| * -Real.log x ≤ C * -Real.log x :=
          mul_le_mul_of_nonneg_right (hFx.trans (div_one_add_pow_le hC hx.le 4)) hl0
      _ ≤ C * (-Real.log x + 1 / (1 + x) ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ hC
          have : 0 ≤ 1 / (1 + x) ^ 3 := by positivity
          linarith
  · rw [Set.indicator_of_notMem (fun h => by linarith [(Set.mem_Ioc.mp h).2]), zero_add]
    have hl0 : 0 ≤ Real.log x := Real.log_nonneg h1.le
    have hl : |Real.log x| = Real.log x := abs_of_nonneg hl0
    rw [hl]
    have hlx : Real.log x ≤ 1 + x := by linarith [Real.log_le_sub_one_of_pos hx]
    calc |F x| * Real.log x ≤ C / (1 + x) ^ 4 * (1 + x) :=
          mul_le_mul hFx hlx hl0 (by positivity)
      _ = C * (1 / (1 + x) ^ 3) := by field_simp
end SM1
theorem TameBy.integrableOn_log {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) :
    IntegrableOn (fun x => F x * Real.log x) (Set.Ioi 0) := by
  refine Integrable.mono' (SM1.integrableOn_logDom.const_mul C)
    (hF.contDiff.continuous.measurable.mul Real.measurable_log).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs]
  exact SM1.abs_mul_log_le hF hx
theorem TameBy.summable_mul {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {u : ℝ} (hu : 0 < u)
    {a : ℕ → ℝ} {B : ℝ} (ha : ∀ m : ℕ, |a m| ≤ B * (1 + (m : ℝ)) ^ 2) :
    Summable (fun m : ℕ => F (m * u) * a m) := by
  have hC := hF.nonneg
  have hB : 0 ≤ B := by
    have := ha 0
    simp only [Nat.cast_zero, add_zero, one_pow, mul_one] at this
    exact (abs_nonneg _).trans this
  have hs : Summable (fun m : ℕ => 4 * C * B / u ^ 4 * (1 / (m : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
  refine Summable.of_norm_bounded hs fun m => ?_
  rw [Real.norm_eq_abs, abs_mul]
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    simp [hF.zero]
  · have hm : (1 : ℝ) ≤ m := by exact_mod_cast h0
    have hmu : 0 < (m : ℝ) * u := by positivity
    have h1 : |F (m * u)| ≤ C / ((m : ℝ) * u) ^ 4 :=
      (hF.abs_le hmu.le).trans
        (div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ hmu.le (by linarith) 4))
    have h2 : |a m| ≤ 4 * B * (m : ℝ) ^ 2 := by
      refine (ha m).trans ?_
      have : (1 + (m : ℝ)) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc |F (m * u)| * |a m| ≤ C / ((m : ℝ) * u) ^ 4 * (4 * B * (m : ℝ) ^ 2) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 4 * C * B / u ^ 4 * (1 / (m : ℝ) ^ 2) := by
          field_simp
theorem TameBy.tsum_abs_le {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {u : ℝ} (hu : 1 ≤ u) :
    ∑' j : ℕ, |F (j * u)| ≤ 2 * C / u ^ 2 := by
  have hC := hF.nonneg
  have hu0 : 0 < u := by linarith
  have hz := hasSum_zeta_two
  have hs : Summable (fun j : ℕ => C / u ^ 2 * (1 / (j : ℝ) ^ 2)) := hz.summable.mul_left _
  have hle : ∀ j : ℕ, |F (j * u)| ≤ C / u ^ 2 * (1 / (j : ℝ) ^ 2) := by
    intro j
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      simp [hF.zero]
    · have hj : (1 : ℝ) ≤ j := by exact_mod_cast h0
      have hju : 0 < (j : ℝ) * u := by positivity
      have h1 : ((j : ℝ) * u) ^ 2 ≤ (1 + (j : ℝ) * u) ^ 4 := by
        have h2 : ((j : ℝ) * u) ^ 2 ≤ (1 + (j : ℝ) * u) ^ 2 :=
          pow_le_pow_left₀ hju.le (by linarith) 2
        have h3 : (1 + (j : ℝ) * u) ^ 2 ≤ (1 + (j : ℝ) * u) ^ 4 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      calc |F (j * u)| ≤ C / (1 + (j : ℝ) * u) ^ 4 := hF.abs_le hju.le
        _ ≤ C / ((j : ℝ) * u) ^ 2 := div_le_div_of_nonneg_left hC (by positivity) h1
        _ = C / u ^ 2 * (1 / (j : ℝ) ^ 2) := by field_simp
  have hsum : Summable (fun j : ℕ => |F (j * u)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hs
  calc ∑' j : ℕ, |F (j * u)| ≤ ∑' j : ℕ, C / u ^ 2 * (1 / (j : ℝ) ^ 2) :=
        hsum.tsum_le_tsum hle hs
    _ = C / u ^ 2 * (π ^ 2 / 6) := by rw [tsum_mul_left, hz.tsum_eq]
    _ ≤ C / u ^ 2 * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hp := Real.pi_lt_d2
        have hp0 := Real.pi_pos
        nlinarith
    _ = 2 * C / u ^ 2 := by ring
theorem trapezoid_unit {f f' f'' : ℝ → ℝ} {a : ℝ}
    (h1 : ∀ x ∈ Set.Icc a (a + 1), HasDerivAt f (f' x) x)
    (h2 : ∀ x ∈ Set.Icc a (a + 1), HasDerivAt f' (f'' x) x)
    (hc : ContinuousOn f'' (Set.Icc a (a + 1))) :
    |(f a + f (a + 1)) / 2 - ∫ x in a..(a + 1), f x| ≤ (1 / 8) * ∫ x in a..(a + 1), |f'' x| := by
  have hab : a ≤ a + 1 := by linarith
  have huIcc : Set.uIcc a (a + 1) = Set.Icc a (a + 1) := Set.uIcc_of_le hab
  have hK : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x - a) * (a + 1 - x) / 2) (a + 1 / 2 - x) x := by
    intro x
    have h := (((hasDerivAt_id x).sub_const a).fun_mul
      ((hasDerivAt_id x).const_sub (a + 1))).div_const 2
    refine h.congr_deriv ?_
    simp only [id]
    ring
  have hK' : ∀ x : ℝ, HasDerivAt (fun x : ℝ => a + 1 / 2 - x) (-1) x :=
    fun x => (hasDerivAt_id x).const_sub _
  have hKc : Continuous (fun x : ℝ => (x - a) * (a + 1 - x) / 2) := by fun_prop
  have hK'c : Continuous (fun x : ℝ => a + 1 / 2 - x) := by fun_prop
  have hf'c : ContinuousOn f' (Set.Icc a (a + 1)) :=
    fun x hx => (h2 x hx).continuousAt.continuousWithinAt
  have hf'i : IntervalIntegrable f' volume a (a + 1) := hf'c.intervalIntegrable_of_Icc hab
  have hf''i : IntervalIntegrable f'' volume a (a + 1) := hc.intervalIntegrable_of_Icc hab
  have e1 : ∫ x in a..(a + 1), ((x - a) * (a + 1 - x) / 2) * f'' x
      = - ∫ x in a..(a + 1), (a + 1 / 2 - x) * f' x := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x : ℝ => (x - a) * (a + 1 - x) / 2) (v := f') (u' := fun x : ℝ => a + 1 / 2 - x)
      (v' := f'') (a := a) (b := a + 1) (fun x _ => hK x) (fun x hx => h2 x (huIcc ▸ hx))
      (hK'c.intervalIntegrable _ _) hf''i
    rw [h]
    simp
  have e2 : ∫ x in a..(a + 1), (a + 1 / 2 - x) * f' x
      = -((f a + f (a + 1)) / 2) + ∫ x in a..(a + 1), f x := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x : ℝ => a + 1 / 2 - x) (v := f) (u' := fun _ : ℝ => (-1 : ℝ))
      (v' := f') (a := a) (b := a + 1) (fun x _ => hK' x) (fun x hx => h1 x (huIcc ▸ hx))
      (continuous_const.intervalIntegrable _ _) hf'i
    rw [h]
    simp only [neg_mul, one_mul, intervalIntegral.integral_neg]
    ring
  have e3 : (f a + f (a + 1)) / 2 - ∫ x in a..(a + 1), f x
      = ∫ x in a..(a + 1), ((x - a) * (a + 1 - x) / 2) * f'' x := by
    rw [e1, e2]; ring
  rw [e3]
  have hn : ‖∫ x in a..(a + 1), ((x - a) * (a + 1 - x) / 2) * f'' x‖
      ≤ ∫ x in a..(a + 1), ‖((x - a) * (a + 1 - x) / 2) * f'' x‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  simp only [Real.norm_eq_abs] at hn
  calc |∫ x in a..(a + 1), ((x - a) * (a + 1 - x) / 2) * f'' x|
      ≤ ∫ x in a..(a + 1), |((x - a) * (a + 1 - x) / 2) * f'' x| := hn
    _ ≤ ∫ x in a..(a + 1), (1 / 8) * |f'' x| := by
        apply intervalIntegral.integral_mono_on hab
        · exact ((hKc.continuousOn.mul hc).abs).intervalIntegrable_of_Icc hab
        · exact (continuousOn_const.mul hc.abs).intervalIntegrable_of_Icc hab
        · intro x hx
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          rw [abs_le]
          constructor <;> nlinarith [hx.1, hx.2, sq_nonneg (2 * (x - a) - 1)]
    _ = (1 / 8) * ∫ x in a..(a + 1), |f'' x| := by
        rw [intervalIntegral.integral_const_mul]
theorem trapezoid_sum {f f' f'' : ℝ → ℝ} (M : ℕ)
    (h1 : ∀ x : ℝ, (M : ℝ) ≤ x → HasDerivAt f (f' x) x)
    (h2 : ∀ x : ℝ, (M : ℝ) ≤ x → HasDerivAt f' (f'' x) x)
    (hc : ContinuousOn f'' (Set.Ici (M : ℝ)))
    (hf : IntegrableOn f (Set.Ioi (M : ℝ))) (hf'' : IntegrableOn f'' (Set.Ioi (M : ℝ)))
    (hs : Summable (fun j : ℕ => f ((M : ℝ) + 1 + j)))
    (hlim : Filter.Tendsto f Filter.atTop (nhds 0)) :
    |∑' j : ℕ, f ((M : ℝ) + 1 + j) + f M / 2 - ∫ x in Set.Ioi (M : ℝ), f x|
      ≤ (1 / 8) * ∫ x in Set.Ioi (M : ℝ), |f'' x| := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ i, a i = (M : ℝ) + i := ⟨_, fun _ => rfl⟩
  have ha0 : a 0 = M := by rw [ha]; simp
  have ha1 : ∀ i, a (i + 1) = a i + 1 := by intro i; rw [ha, ha]; push_cast; ring
  have ha1' : ∀ j, a (j + 1) = (M : ℝ) + 1 + j := by intro i; rw [ha]; push_cast; ring
  have haM : ∀ i, (M : ℝ) ≤ a i := by intro i; rw [ha]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hamono : ∀ i, a 0 ≤ a i := by intro i; rw [ha0]; exact haM i
  have hatop : Filter.Tendsto a Filter.atTop Filter.atTop := by
    have : a = fun i : ℕ => (M : ℝ) + i := funext ha
    rw [this]
    exact Filter.tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hfc : ContinuousOn f (Set.Ici (M : ℝ)) :=
    fun x hx => (h1 x hx).continuousAt.continuousWithinAt
  have hfint : ∀ i, IntervalIntegrable f volume (a i) (a (i + 1)) := by
    intro i
    have hle : a i ≤ a (i + 1) := by rw [ha1]; linarith
    exact (hfc.mono (fun x hx => le_trans (haM i) hx.1)).intervalIntegrable_of_Icc hle
  have hf2int : ∀ i, IntervalIntegrable (fun x => |f'' x|) volume (a i) (a (i + 1)) := by
    intro i
    have hle : a i ≤ a (i + 1) := by rw [ha1]; linarith
    exact (hc.abs.mono (fun x hx => le_trans (haM i) hx.1)).intervalIntegrable_of_Icc hle
  have hunit : ∀ i, |(f (a i) + f (a (i + 1))) / 2 - ∫ x in a i..a (i + 1), f x|
      ≤ (1 / 8) * ∫ x in a i..a (i + 1), |f'' x| := by
    intro i
    rw [ha1 i]
    exact trapezoid_unit (fun x hx => h1 x (le_trans (haM i) hx.1))
      (fun x hx => h2 x (le_trans (haM i) hx.1))
      (hc.mono (fun x hx => le_trans (haM i) hx.1))
  have htel : ∀ N : ℕ, ∑ i ∈ Finset.range N, (f (a i) + f (a (i + 1))) / 2
      = ∑ j ∈ Finset.range N, f (a (j + 1)) + f (a 0) / 2 - f (a N) / 2 := by
    intro N
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
  have hfin : ∀ N : ℕ, |∑ j ∈ Finset.range N, f (a (j + 1)) + f (a 0) / 2 - f (a N) / 2
      - ∫ x in a 0..a N, f x| ≤ (1 / 8) * ∫ x in Set.Ioi (M : ℝ), |f'' x| := by
    intro N
    have hid : ∑ j ∈ Finset.range N, f (a (j + 1)) + f (a 0) / 2 - f (a N) / 2
        - ∫ x in a 0..a N, f x
        = ∑ i ∈ Finset.range N, ((f (a i) + f (a (i + 1))) / 2 - ∫ x in a i..a (i + 1), f x) := by
      rw [Finset.sum_sub_distrib, htel N,
        intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hfint k)]
    rw [hid]
    calc |∑ i ∈ Finset.range N, ((f (a i) + f (a (i + 1))) / 2 - ∫ x in a i..a (i + 1), f x)|
        ≤ ∑ i ∈ Finset.range N, |(f (a i) + f (a (i + 1))) / 2 - ∫ x in a i..a (i + 1), f x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range N, (1 / 8) * ∫ x in a i..a (i + 1), |f'' x| :=
          Finset.sum_le_sum fun i _ => hunit i
      _ = (1 / 8) * ∫ x in a 0..a N, |f'' x| := by
          rw [← Finset.mul_sum,
            intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hf2int k)]
      _ ≤ (1 / 8) * ∫ x in Set.Ioi (M : ℝ), |f'' x| := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [intervalIntegral.integral_of_le (hamono N), ha0]
          exact setIntegral_mono_set hf''.abs
            (Filter.Eventually.of_forall fun x => abs_nonneg _)
            (Set.Ioc_subset_Ioi_self).eventuallyLE
  have hs' : Summable (fun j : ℕ => f (a (j + 1))) := by
    simpa only [ha1'] using hs
  have hlimit : Filter.Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, f (a (j + 1)) + f (a 0) / 2
      - f (a N) / 2 - ∫ x in a 0..a N, f x) Filter.atTop
      (nhds (∑' j : ℕ, f (a (j + 1)) + f (a 0) / 2 - 0 / 2 - ∫ x in Set.Ioi (a 0), f x)) := by
    refine ((hs'.hasSum.tendsto_sum_nat.add tendsto_const_nhds).sub
      ((hlim.comp hatop).div_const 2)).sub ?_
    exact intervalIntegral_tendsto_integral_Ioi _ (by rw [ha0]; exact hf) hatop
  have hfinal := le_of_tendsto' hlimit.abs hfin
  simpa only [ha1', ha0, zero_div, sub_zero] using hfinal
namespace SM1
theorem tendsto_zero {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) :
    Filter.Tendsto F Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' (a := fun x : ℝ => C / (1 + x) ^ 4) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs]
    exact hF.abs_le hx
  · apply Filter.Tendsto.div_atTop tendsto_const_nhds
    exact (Filter.tendsto_pow_atTop four_ne_zero).comp
      (Filter.tendsto_atTop_add_const_left Filter.atTop 1 Filter.tendsto_id)
theorem continuous_deriv2 {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) : Continuous (deriv (deriv F)) := by
  have h : ContDiff ℝ (1 + 1) F := by
    have := hF.contDiff
    rwa [← one_add_one_eq_two] at this
  exact (contDiff_succ_iff_deriv.mp h).2.2.continuous_deriv_one
theorem integrableOn_deriv2 {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) :
    IntegrableOn (deriv (deriv F)) (Set.Ioi 0) :=
  integrableOn_of_abs_le (continuous_deriv2 hF) (fun _ hx => hF.abs_deriv2_le hx)
theorem integral_abs_deriv2_le {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) :
    ∫ x in Set.Ioi (0 : ℝ), |deriv (deriv F) x| ≤ C / 3 :=
  integral_abs_le_of_abs_le (fun _ hx => hF.abs_deriv2_le hx)
theorem summable_scale {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {u : ℝ} (hu : 0 < u) :
    Summable (fun j : ℕ => F (j * u)) := by
  have h := hF.summable_mul hu (a := fun _ => (1 : ℝ)) (B := 1) (fun m => by
    rw [abs_one, one_mul]
    exact one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
  simpa only [mul_one] using h
theorem smooth_sum_small {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {u : ℝ} (hu : 0 < u) :
    |∑' j : ℕ, F (j * u) - kapF F / u| ≤ C * u / 24 := by
  have hd1 : Differentiable ℝ F := hF.contDiff.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv F) := hF.contDiff.differentiable_deriv_two
  have hc2 : Continuous (deriv (deriv F)) := continuous_deriv2 hF
  have hsum := summable_scale hF hu
  have hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => u * x) u x := by
    intro x
    simpa using (hasDerivAt_id x).const_mul u
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => F (u * x)) (u * deriv F (u * x)) x := by
    intro x
    have h := (hd1 (u * x)).hasDerivAt.comp x (hg x)
    exact h.congr_deriv (mul_comm _ _)
  have h2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => u * deriv F (u * x))
      (u * (u * deriv (deriv F) (u * x))) x := by
    intro x
    have h := ((hd2 (u * x)).hasDerivAt.comp x (hg x)).const_mul u
    exact h.congr_deriv (by ring)
  have hfI : IntegrableOn (fun x : ℝ => F (u * x)) (Set.Ioi ((0 : ℕ) : ℝ)) := by
    rw [Nat.cast_zero]
    exact (integrableOn_Ioi_comp_mul_left_iff F 0 hu).mpr (by rw [mul_zero]; exact hF.integrableOn)
  have hf2I : IntegrableOn (fun x : ℝ => u * (u * deriv (deriv F) (u * x)))
      (Set.Ioi ((0 : ℕ) : ℝ)) := by
    rw [Nat.cast_zero]
    have h : IntegrableOn (fun x : ℝ => deriv (deriv F) (u * x)) (Set.Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff (deriv (deriv F)) 0 hu).mpr
        (by rw [mul_zero]; exact integrableOn_deriv2 hF)
    exact (h.const_mul u).const_mul u
  have hs : Summable (fun j : ℕ => F (u * (((0 : ℕ) : ℝ) + 1 + j))) := by
    have h := (summable_nat_add_iff 1).mpr hsum
    refine h.congr fun j => ?_
    congr 1
    push_cast
    ring
  have hlim : Filter.Tendsto (fun x : ℝ => F (u * x)) Filter.atTop (nhds 0) :=
    (tendsto_zero hF).comp (Filter.Tendsto.const_mul_atTop hu Filter.tendsto_id)
  have key := trapezoid_sum 0 (f := fun x : ℝ => F (u * x)) (f' := fun x : ℝ => u * deriv F (u * x))
    (f'' := fun x : ℝ => u * (u * deriv (deriv F) (u * x))) (fun x _ => h1 x) (fun x _ => h2 x)
    (by fun_prop) hfI hf2I hs hlim
  simp only [Nat.cast_zero, zero_add, mul_zero, hF.zero, zero_div, add_zero] at key
  have e1 : ∑' j : ℕ, F (u * (1 + (j : ℝ))) = ∑' j : ℕ, F (j * u) := by
    rw [hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, hF.zero, zero_add]
    refine tsum_congr fun j => ?_
    congr 1
    push_cast
    ring
  have e2 : ∫ x in Set.Ioi (0 : ℝ), F (u * x) = kapF F / u := by
    rw [integral_comp_mul_left_Ioi F 0 hu, mul_zero, smul_eq_mul, inv_mul_eq_div]
    rfl
  have e3 : ∫ x in Set.Ioi (0 : ℝ), |u * (u * deriv (deriv F) (u * x))|
      = u * ∫ x in Set.Ioi (0 : ℝ), |deriv (deriv F) x| := by
    have h : ∀ x : ℝ, |u * (u * deriv (deriv F) (u * x))| = u * u * |deriv (deriv F) (u * x)| := by
      intro x
      rw [← mul_assoc, abs_mul, abs_of_pos (mul_pos hu hu)]
    simp only [h]
    rw [integral_const_mul, integral_comp_mul_left_Ioi (fun x => |deriv (deriv F) x|) 0 hu,
      mul_zero, smul_eq_mul]
    field_simp
  rw [e1, e2, e3] at key
  have h3 := integral_abs_deriv2_le hF
  calc |∑' j : ℕ, F (j * u) - kapF F / u|
      ≤ 1 / 8 * (u * ∫ x in Set.Ioi (0 : ℝ), |deriv (deriv F) x|) := key
    _ ≤ 1 / 8 * (u * (C / 3)) := by gcongr
    _ = C * u / 24 := by ring
theorem smooth_sum_large {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {u : ℝ} (hu : 1 ≤ u) :
    |∑' j : ℕ, F (j * u) - kapF F / u| ≤ 3 * C / u := by
  have hC := hF.nonneg
  have hu0 : 0 < u := by linarith
  have hsum := summable_scale hF hu0
  have h1 : |∑' j : ℕ, F (j * u)| ≤ ∑' j : ℕ, |F (j * u)| := by
    have h := norm_tsum_le_tsum_norm hsum.norm
    simpa only [Real.norm_eq_abs] using h
  have h2 := hF.tsum_abs_le hu
  have h3 : 2 * C / u ^ 2 ≤ 2 * C / u := by
    apply div_le_div_of_nonneg_left (by positivity) hu0
    nlinarith
  have h4 : |kapF F / u| ≤ C / u := by
    rw [abs_div, abs_of_pos hu0]
    exact div_le_div_of_nonneg_right hF.abs_kapF_le hu0.le
  calc |∑' j : ℕ, F (j * u) - kapF F / u| ≤ |∑' j : ℕ, F (j * u)| + |kapF F / u| := abs_sub _ _
    _ ≤ 2 * C / u + C / u := by linarith
    _ = 3 * C / u := by ring
theorem smooth_sum_three {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {u : ℝ} (hu : 0 < u) :
    |∑' j : ℕ, F (j * u) - kapF F / u| ≤ 3 * C * min u (1 / u) := by
  have hC := hF.nonneg
  rcases le_total u 1 with h | h
  · have hmin : min u (1 / u) = u := min_eq_left (by rw [le_div_iff₀ hu]; nlinarith)
    rw [hmin]
    refine (smooth_sum_small hF hu).trans ?_
    nlinarith [mul_nonneg hC hu.le]
  · have hmin : min u (1 / u) = 1 / u :=
      min_eq_right (by rw [div_le_iff₀ hu]; nlinarith)
    rw [hmin]
    refine (smooth_sum_large hF h).trans (le_of_eq ?_)
    ring
end SM1
theorem smooth_sum : ∃ A : ℝ, ∀ (F : ℝ → ℝ) (C : ℝ), TameBy F C → ∀ u : ℝ, 0 < u →
    |∑' j : ℕ, F (j * u) - kapF F / u| ≤ A * C * min u (1 / u) :=
  ⟨3, fun _ _ hF _ hu => SM1.smooth_sum_three hF hu⟩
namespace SM1
theorem sum_divisors_moebius (n : ℕ) :
    ∑ e ∈ n.divisors, (μ e : ℝ) = if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.coe_mul_zeta_apply (R := ℝ)
    (f := ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)) (x := n)
  rw [ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply] at h
  rw [h]
  simp
theorem coprime_indicator {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    (if Nat.Coprime j d then (1 : ℝ) else 0)
      = ∑ e ∈ d.divisors, if e ∣ j then (μ e : ℝ) else 0 := by
  have hd0 : d ≠ 0 := by omega
  rw [← Finset.sum_filter]
  have hfilter : d.divisors.filter (fun e => e ∣ j) = (Nat.gcd j d).divisors := by
    rw [← Nat.divisors_filter_dvd_of_dvd hd0 (Nat.gcd_dvd_right j d)]
    refine Finset.filter_congr fun e he => ?_
    have hed : e ∣ d := Nat.dvd_of_mem_divisors he
    rw [Nat.dvd_gcd_iff]
    tauto
  rw [hfilter, sum_divisors_moebius]
theorem sum_divisors_moebius_div {d : ℕ} (hd : 1 ≤ d) :
    ∑ e ∈ d.divisors, (μ e : ℝ) / e = (φ d : ℝ) / d := by
  have hd0 : (d : ℝ) ≠ 0 := by
    have : 0 < d := hd
    positivity
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun n => (φ n : ℝ)) (g := fun n => (n : ℝ))).mp (fun n _ => by
      have := Nat.sum_totient n
      exact_mod_cast this) d hd
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b => (μ a : ℝ) * (b : ℝ))] at h
  rw [← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun e he => ?_
  have hed : e ∣ d := Nat.dvd_of_mem_divisors he
  have he0 : (e : ℝ) ≠ 0 := by
    have : 0 < e := Nat.pos_of_mem_divisors he
    positivity
  rw [Nat.cast_div hed he0]
  field_simp
theorem tsum_dvd {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {u : ℝ} (hu : 0 < u) {e : ℕ} (he : 1 ≤ e)
    (c : ℝ) :
    Summable (fun j : ℕ => if e ∣ j then c * F (j * u) else 0) ∧
      ∑' j : ℕ, (if e ∣ j then c * F (j * u) else 0) = c * ∑' j : ℕ, F (j * ((e : ℝ) * u)) := by
  have he0 : e ≠ 0 := by omega
  have hsum := summable_scale hF hu
  constructor
  · refine Summable.of_norm_bounded (hsum.norm.mul_left |c|) fun j => ?_
    split_ifs
    · rw [norm_mul, Real.norm_eq_abs]
    · rw [norm_zero]
      positivity
  · have hinj : Function.Injective (fun j : ℕ => e * j) := fun a b hab =>
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero he0) hab
    have hsupp : Function.support (fun j : ℕ => if e ∣ j then c * F (j * u) else 0)
        ⊆ Set.range (fun j : ℕ => e * j) := by
      intro j hj
      have hdvd : e ∣ j := by
        by_contra hne
        exact hj (if_neg hne)
      obtain ⟨k, hk⟩ := hdvd
      exact ⟨k, hk.symm⟩
    rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [if_pos (Dvd.intro j rfl)]
    congr 2
    push_cast
    ring
theorem smooth_sum_coprime_three {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {d : ℕ} (hd : 1 ≤ d)
    {u : ℝ} (hu : 0 < u) :
    |(∑' j : ℕ, if Nat.Coprime j d then F (j * u) else 0) - (φ d : ℝ) / d * kapF F / u|
      ≤ 3 * C * ∑ e ∈ d.divisors, min ((e : ℝ) * u) (1 / ((e : ℝ) * u)) := by
  have hC := hF.nonneg
  have hpos : ∀ e ∈ d.divisors, 1 ≤ e := fun e he => Nat.pos_of_mem_divisors he
  have hterm : ∀ j : ℕ, (if Nat.Coprime j d then F (j * u) else 0)
      = ∑ e ∈ d.divisors, if e ∣ j then (μ e : ℝ) * F (j * u) else 0 := by
    intro j
    have h := congrArg (fun t : ℝ => t * F (j * u)) (coprime_indicator hd j)
    simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul] at h
    exact h
  have h1 : (∑' j : ℕ, if Nat.Coprime j d then F (j * u) else 0)
      = ∑ e ∈ d.divisors, (μ e : ℝ) * ∑' j : ℕ, F (j * ((e : ℝ) * u)) := by
    rw [tsum_congr hterm, Summable.tsum_finsetSum (fun e he => (tsum_dvd hF hu (hpos e he) _).1)]
    exact Finset.sum_congr rfl fun e he => (tsum_dvd hF hu (hpos e he) _).2
  have h2 : (φ d : ℝ) / d * kapF F / u
      = ∑ e ∈ d.divisors, (μ e : ℝ) * (kapF F / ((e : ℝ) * u)) := by
    rw [← sum_divisors_moebius_div hd, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun e he => ?_
    have he0 : (e : ℝ) ≠ 0 := by
      have : 0 < e := hpos e he
      positivity
    field_simp
  rw [h1, h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
  have he0 : (0 : ℝ) < e := by
    have : 0 < e := hpos e he
    positivity
  have hmu : |(μ e : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
  have hs := smooth_sum_three hF (mul_pos he0 hu)
  rw [← mul_sub, abs_mul]
  calc |(μ e : ℝ)| * |∑' j : ℕ, F (j * ((e : ℝ) * u)) - kapF F / ((e : ℝ) * u)|
      ≤ 1 * (3 * C * min ((e : ℝ) * u) (1 / ((e : ℝ) * u))) :=
        mul_le_mul hmu hs (abs_nonneg _) zero_le_one
    _ = 3 * C * min ((e : ℝ) * u) (1 / ((e : ℝ) * u)) := one_mul _
end SM1
theorem smooth_sum_coprime : ∃ A : ℝ, ∀ (F : ℝ → ℝ) (C : ℝ), TameBy F C →
    ∀ d : ℕ, 1 ≤ d → ∀ u : ℝ, 0 < u →
      |(∑' j : ℕ, if Nat.Coprime j d then F (j * u) else 0) - (φ d : ℝ) / d * kapF F / u|
        ≤ A * C * ∑ e ∈ d.divisors, min ((e : ℝ) * u) (1 / ((e : ℝ) * u)) :=
  ⟨3, fun _ _ hF _ hd _ hu => SM1.smooth_sum_coprime_three hF hd hu⟩
theorem smooth_sum_coprime' : ∃ A : ℝ, ∀ (F : ℝ → ℝ) (C : ℝ), TameBy F C →
    ∀ d : ℕ, 1 ≤ d → ∀ u : ℝ, 0 < u →
      |(∑' j : ℕ, if Nat.Coprime j d then F (j * u) else 0) - (φ d : ℝ) / d * kapF F / u|
        ≤ A * C * d.divisors.card := by
  obtain ⟨A, hA⟩ := smooth_sum_coprime
  refine ⟨|A|, fun F C hF d hd u hu => ?_⟩
  have hC := hF.nonneg
  have h := hA F C hF d hd u hu
  have hsum : ∑ e ∈ d.divisors, min ((e : ℝ) * u) (1 / ((e : ℝ) * u)) ≤ d.divisors.card := by
    calc ∑ e ∈ d.divisors, min ((e : ℝ) * u) (1 / ((e : ℝ) * u))
        ≤ ∑ _e ∈ d.divisors, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro e he
          have he0 : (0 : ℝ) < e := by
            exact_mod_cast Nat.pos_of_mem_divisors he
          have hpos : 0 < (e : ℝ) * u := mul_pos he0 hu
          rcases le_total ((e : ℝ) * u) 1 with h1 | h1
          · exact le_trans (min_le_left _ _) h1
          · refine le_trans (min_le_right _ _) ?_
            rw [div_le_one hpos]
            exact h1
      _ = d.divisors.card := by simp
  have hnn : 0 ≤ ∑ e ∈ d.divisors, min ((e : ℝ) * u) (1 / ((e : ℝ) * u)) := by
    apply Finset.sum_nonneg
    intro e he
    have he0 : (0 : ℝ) < e := by
      exact_mod_cast Nat.pos_of_mem_divisors he
    have hpos : 0 < (e : ℝ) * u := mul_pos he0 hu
    exact le_min hpos.le (by positivity)
  calc |(∑' j : ℕ, if Nat.Coprime j d then F (j * u) else 0) - (φ d : ℝ) / d * kapF F / u|
      ≤ A * C * ∑ e ∈ d.divisors, min ((e : ℝ) * u) (1 / ((e : ℝ) * u)) := h
    _ ≤ |A| * C * ∑ e ∈ d.divisors, min ((e : ℝ) * u) (1 / ((e : ℝ) * u)) := by
        apply mul_le_mul_of_nonneg_right _ hnn
        exact mul_le_mul_of_nonneg_right (le_abs_self A) hC
    _ ≤ |A| * C * d.divisors.card :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (abs_nonneg A) hC)
end BHB.MT
end
end Src_BHB_MainT1_CommonSmooth
section Src_BHB_MainT1_Weight
open MeasureTheory
open scoped BigOperators Real SchwartzMap
noncomputable section
namespace BHB.MT
namespace WT
theorem schwartz_decay (F : 𝓢(ℝ, ℂ)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖F x‖ ≤ C / (1 + |x|) ^ K := by
  refine ⟨2 ^ K * (Finset.Iic ((K, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) F, by positivity, fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((K, 0) : ℕ × ℕ))
    (k := K) (n := 0) le_rfl le_rfl F x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h
theorem schwartz_re_hasDerivAt (F : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (F x).re) ((SchwartzMap.derivCLM ℝ ℂ F) x).re x := by
  have h1 : HasDerivAt (⇑F) (deriv (⇑F) x) x := F.differentiableAt.hasDerivAt
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
theorem weight_eq_re (w : Weight) : ∃ H : 𝓢(ℝ, ℂ), w.h = fun x : ℝ => (H x).re := by
  obtain ⟨H, hH⟩ := w.exists_schwartz
  refine ⟨H, funext fun x => ?_⟩
  rw [hH, Complex.ofReal_re]
theorem weight_hasDerivAt_two (w : Weight) :
    ∃ h' h'' : ℝ → ℝ, (∀ x, HasDerivAt w.h (h' x) x) ∧ (∀ x, HasDerivAt h' (h'' x) x) ∧
      Continuous h'' ∧ ∀ K : ℕ, ∃ C : ℝ, ∀ x : ℝ, |h' x| + |h'' x| ≤ C / (1 + |x|) ^ K := by
  obtain ⟨H, hH⟩ := weight_eq_re w
  set H1 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ H with hH1
  set H2 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ H1 with hH2
  refine ⟨fun x => (H1 x).re, fun x => (H2 x).re, fun x => ?_, fun x => ?_, ?_, fun K => ?_⟩
  · rw [hH]
    exact schwartz_re_hasDerivAt H x
  · exact schwartz_re_hasDerivAt H1 x
  · exact Complex.continuous_re.comp H2.continuous
  · obtain ⟨C1, -, hC1⟩ := schwartz_decay H1 K
    obtain ⟨C2, -, hC2⟩ := schwartz_decay H2 K
    refine ⟨C1 + C2, fun x => ?_⟩
    rw [add_div]
    exact add_le_add ((Complex.abs_re_le_norm _).trans (hC1 x))
      ((Complex.abs_re_le_norm _).trans (hC2 x))
theorem hasDerivAt_Hsym {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x) (x : ℝ) :
    HasDerivAt (Hsym h) (h' x - h' (-x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => h (-x)) (h' (-x) * (-1)) x :=
    (hd (-x)).comp x (hasDerivAt_neg x)
  have h2 : HasDerivAt (fun x : ℝ => h x + h (-x)) (h' x + h' (-x) * (-1)) x := (hd x).add h1
  have e : h' x - h' (-x) = h' x + h' (-x) * (-1) := by ring
  rw [e]
  exact h2
theorem hasDerivAt_Hsym_two {h' h'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h' (h'' x) x) (x : ℝ) :
    HasDerivAt (fun x : ℝ => h' x - h' (-x)) (h'' x + h'' (-x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => h' (-x)) (h'' (-x) * (-1)) x :=
    (hd (-x)).comp x (hasDerivAt_neg x)
  have h2 : HasDerivAt (fun x : ℝ => h' x - h' (-x)) (h'' x - h'' (-x) * (-1)) x := (hd x).sub h1
  have e : h'' x + h'' (-x) = h'' x - h'' (-x) * (-1) := by ring
  rw [e]
  exact h2
end WT
theorem weight_contDiff (w : Weight) (n : ℕ) : ContDiff ℝ n w.h := by
  obtain ⟨H, hH⟩ := WT.weight_eq_re w
  rw [hH]
  exact Complex.reCLM.contDiff.comp (H.smooth n)
theorem Hsym_zero (w : Weight) : Hsym w.h 0 = 0 := by
  unfold Hsym
  rw [neg_zero, w.h_zero, add_zero]
theorem tameBy_Hsym (w : Weight) : ∃ C : ℝ, TameBy (Hsym w.h) C := by
  obtain ⟨h', h'', hd1, hd2, -, hdec⟩ := WT.weight_hasDerivAt_two w
  obtain ⟨C0, hC0⟩ := w.h_decay 4
  obtain ⟨C1, hC1⟩ := hdec 4
  have e1 : deriv (Hsym w.h) = fun x : ℝ => h' x - h' (-x) :=
    funext fun x => (WT.hasDerivAt_Hsym hd1 x).deriv
  have e2 : deriv (deriv (Hsym w.h)) = fun x : ℝ => h'' x + h'' (-x) := by
    rw [e1]
    exact funext fun x => (WT.hasDerivAt_Hsym_two hd2 x).deriv
  refine ⟨2 * (C0 + C1), ?_, Hsym_zero w, fun x hx => ?_⟩
  · have hc : ContDiff ℝ 2 w.h := weight_contDiff w 2
    have hc' : ContDiff ℝ 2 (fun x : ℝ => w.h x + w.h (-x)) := hc.add (hc.comp contDiff_neg)
    exact hc'
  · rw [e2, e1]
    have a0 := hC0 x
    have a1 := hC1 x
    have b0 := hC0 (-x)
    have b1 := hC1 (-x)
    rw [abs_neg] at b0 b1
    rw [abs_of_nonneg hx] at a0 a1 b0 b1
    have t0 : |Hsym w.h x| ≤ |w.h x| + |w.h (-x)| := abs_add_le _ _
    have t1 : |h' x - h' (-x)| ≤ |h' x| + |h' (-x)| := abs_sub _ _
    have t2 : |h'' x + h'' (-x)| ≤ |h'' x| + |h'' (-x)| := abs_add_le _ _
    have e : 2 * (C0 + C1) / (1 + x) ^ 4
        = (C0 / (1 + x) ^ 4 + C1 / (1 + x) ^ 4) + (C0 / (1 + x) ^ 4 + C1 / (1 + x) ^ 4) := by
      ring
    rw [e]
    linarith
theorem kapF_Hsym (w : Weight) : kapF (Hsym w.h) = w.kap1 := by
  have hi : Integrable w.h := w.h_int
  have hin : Integrable (fun x : ℝ => w.h (-x)) := hi.comp_neg
  have h1 : kapF (Hsym w.h)
      = (∫ x in Set.Ioi (0 : ℝ), w.h x) + ∫ x in Set.Ioi (0 : ℝ), w.h (-x) :=
    integral_add hi.integrableOn hin.integrableOn
  have h2 : (∫ x in Set.Ioi (0 : ℝ), w.h (-x)) = ∫ x in Set.Iic (0 : ℝ), w.h x := by
    have h := integral_comp_neg_Ioi (0 : ℝ) w.h
    rw [neg_zero] at h
    exact h
  have h3 : (∫ x in Set.Iic (0 : ℝ), w.h x) + (∫ x in Set.Ioi (0 : ℝ), w.h x) = ∫ x, w.h x :=
    intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn
  rw [h1, h2, add_comm, h3]
  rfl
end BHB.MT
end
end Src_BHB_MainT1_Weight
section Src_BHB_MainT1_Rearrange
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.MT
theorem wmean_eq (h : ℝ → ℝ) (T x r : ℝ) :
    wmean h T x r = ((r * Hsym h (2 * π * x / T) : ℝ) : ℂ) := by
  unfold wmean Hsym
  push_cast
  ring
theorem Hk_eq (w : Weight) (T : ℝ) (k m : ℕ) :
    Hk w T k m = Hsym w.h ((m : ℝ) * (2 * π / (k * T))) := by
  unfold Hk
  congr 1
  ring
theorem Hk_zero (w : Weight) (T : ℝ) (k : ℕ) : Hk w T k 0 = 0 := by
  rw [Hk_eq, Nat.cast_zero, zero_mul, Hsym_zero]
theorem Hk_mul (w : Weight) (T : ℝ) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (m : ℕ) :
    Hk w T (k * l) (l * m) = Hk w T k m := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact this.ne'
  have hl0 : (l : ℝ) ≠ 0 := by
    have : (0 : ℝ) < l := by exact_mod_cast hl
    exact this.ne'
  unfold Hk
  congr 2
  push_cast
  field_simp
theorem acoef_eq {K : ℕ} (hK : 1 ≤ K) (M : ℕ) :
    acoef K M = kap2 M - Real.log K * Real.log M := by
  have hK0 : (K : ℝ) ≠ 0 := by
    have : 0 < K := hK
    exact_mod_cast this.ne'
  unfold acoef kap2
  rw [← ArithmeticFunction.vonMangoldt_sum (n := M), Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hn).ne'
  rw [Real.log_div hn0 hK0]
  ring
namespace RE
theorem kap2_nonneg (m : ℕ) : 0 ≤ kap2 m := by
  unfold kap2
  exact Finset.sum_nonneg fun n _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n)
theorem kap2_le (m : ℕ) : kap2 m ≤ Real.log m ^ 2 := by
  unfold kap2
  calc ∑ n ∈ m.divisors, Λ n * Real.log n ≤ ∑ n ∈ m.divisors, Λ n * Real.log m := by
        refine Finset.sum_le_sum fun n hn => ?_
        apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
        have hn0 : 0 < n := Nat.pos_of_mem_divisors hn
        have hnm : n ≤ m := Nat.divisor_le hn
        exact Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hnm)
    _ = Real.log m ^ 2 := by
        rw [← Finset.sum_mul, ArithmeticFunction.vonMangoldt_sum]
        ring
theorem log_nat_le (m : ℕ) : Real.log m ≤ (1 + (m : ℝ)) ^ 2 := by
  have h1 : Real.log m ≤ m := Real.log_le_self (Nat.cast_nonneg m)
  have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith
theorem log_nat_sq_le (m : ℕ) : Real.log m ^ 2 ≤ (1 + (m : ℝ)) ^ 2 := by
  have h0 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have h1 : Real.log m ≤ m := Real.log_le_self (Nat.cast_nonneg m)
  have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith
end RE
theorem abs_kap2_le (m : ℕ) : |kap2 m| ≤ (1 + (m : ℝ)) ^ 2 := by
  rw [abs_of_nonneg (RE.kap2_nonneg m)]
  exact le_trans (RE.kap2_le m) (RE.log_nat_sq_le m)
theorem abs_acoef_le {K : ℕ} (hK : 1 ≤ K) (m : ℕ) :
    |acoef K m| ≤ (1 + Real.log K) * (1 + (m : ℝ)) ^ 2 := by
  rw [acoef_eq hK]
  have h1 : 0 ≤ kap2 m := RE.kap2_nonneg m
  have h2 : kap2 m ≤ (1 + (m : ℝ)) ^ 2 := le_trans (RE.kap2_le m) (RE.log_nat_sq_le m)
  have h3 : 0 ≤ Real.log K := Real.log_natCast_nonneg K
  have h4 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have h5 : Real.log m ≤ (1 + (m : ℝ)) ^ 2 := RE.log_nat_le m
  have h6 : 0 ≤ Real.log K * Real.log m := mul_nonneg h3 h4
  have h7 : Real.log K * Real.log m ≤ Real.log K * (1 + (m : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_left h5 h3
  have h8 : (0 : ℝ) ≤ (1 + (m : ℝ)) ^ 2 := sq_nonneg _
  have h9 : 0 ≤ Real.log K * (1 + (m : ℝ)) ^ 2 := mul_nonneg h3 h8
  rw [abs_le]
  constructor <;> linarith
theorem abs_log_le (m : ℕ) : |Real.log m| ≤ (1 + (m : ℝ)) ^ 2 := by
  rw [abs_of_nonneg (Real.log_natCast_nonneg m)]
  exact RE.log_nat_le m
theorem abs_padicValNat_le (p m : ℕ) : |(padicValNat p m : ℝ)| ≤ (1 + (m : ℝ)) ^ 2 := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have h1 : (padicValNat p m : ℝ) ≤ m := by exact_mod_cast Nat.padicValNat_le_self (p := p) m
  have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith
theorem summable_Hk_mul (w : Weight) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) {a : ℕ → ℝ} {B : ℝ}
    (ha : ∀ m : ℕ, |a m| ≤ B * (1 + (m : ℝ)) ^ 2) :
    Summable (fun m : ℕ => Hk w T k m * a m) := by
  obtain ⟨C, hC⟩ := tameBy_Hsym w
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hu : 0 < 2 * π / (k * T) := by positivity
  refine (hC.summable_mul hu ha).congr fun m => ?_
  rw [Hk_eq]
theorem summable_Hk_mul_coprime (w : Weight) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    {a : ℕ → ℝ} {B : ℝ} (ha : ∀ m : ℕ, |a m| ≤ B * (1 + (m : ℝ)) ^ 2) (q : ℕ) :
    Summable (fun m : ℕ => if Nat.Coprime m q then Hk w T k m * a m else 0) := by
  have ha' : ∀ m : ℕ, |(if Nat.Coprime m q then a m else 0)| ≤ B * (1 + (m : ℝ)) ^ 2 := by
    intro m
    split_ifs
    · exact ha m
    · rw [abs_zero]
      exact le_trans (abs_nonneg _) (ha m)
  refine (summable_Hk_mul w hT hk ha').congr fun m => ?_
  split_ifs
  · rfl
  · rw [mul_zero]
theorem Main1_eq_ofReal (w : Weight) (θ T : ℝ) :
    Main1 w.h θ T
      = ((∑ K ∈ Krange θ T, bcoef θ T K / K
          * ∑' m : ℕ, acoef K m * Hk w T K m * rmean K m : ℝ) : ℂ) := by
  unfold Main1
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_tsum]
  congr 1
  refine tsum_congr fun m => ?_
  rw [wmean_eq]
  unfold Hk
  push_cast
  ring
theorem inner_eq_sum_divisors (w : Weight) {T : ℝ} (hT : 0 < T) {K : ℕ} (hK : 1 ≤ K) :
    ∑' m : ℕ, acoef K m * Hk w T K m * rmean K m
      = ∑ l ∈ K.divisors, (μ (K / l) : ℝ) / φ (K / l) * Uk w T (K / l) l := by
  have hf : Summable (fun m : ℕ => acoef K m * Hk w T K m) := by
    refine (summable_Hk_mul w hT hK (abs_acoef_le hK)).congr fun m => ?_
    ring
  have h := tsum_gcd_split hK (fun q : ℕ => (μ q : ℝ) / φ q) hf
  have e1 : ∀ m : ℕ, acoef K m * Hk w T K m * rmean K m
      = acoef K m * Hk w T K m * (fun q : ℕ => (μ q : ℝ) / φ q) (K / Nat.gcd K m) := by
    intro m
    rfl
  rw [tsum_congr e1, h]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlK : l ∣ K := (Nat.mem_divisors.mp hl).1
  have hl1 : 1 ≤ l := Nat.pos_of_mem_divisors hl
  have e : K / l * l = K := Nat.div_mul_cancel hlK
  have hq1 : 1 ≤ K / l := Nat.div_pos (Nat.le_of_dvd hK hlK) hl1
  have hH : ∀ m : ℕ, Hk w T K (l * m) = Hk w T (K / l) m := by
    intro m
    have h' := Hk_mul w T hq1 hl1 m
    rwa [e] at h'
  congr 1
  unfold Uk
  refine tsum_congr fun m => ?_
  rw [e, hH m, mul_comm]
theorem sum_divisors_reindex (N : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ K ∈ Finset.Icc 1 N, ∑ l ∈ K.divisors, f (K / l) l
      = ∑ k ∈ Finset.Icc 1 N, ∑ l ∈ Finset.Icc 1 (N / k), f k l := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.1 / x.2, x.2⟩) (fun x _ => ⟨x.1 * x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨K, l⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx ⊢
    obtain ⟨⟨hK1, hKN⟩, ⟨m, rfl⟩, hK0⟩ := hx
    have hl0 : 0 < l := Nat.pos_of_ne_zero (fun h => hK0 (by rw [h, zero_mul]))
    have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => hK0 (by rw [h, mul_zero]))
    rw [Nat.mul_div_cancel_left m hl0]
    refine ⟨⟨hm0, le_trans (Nat.le_mul_of_pos_left m hl0) hKN⟩, hl0, ?_⟩
    rw [Nat.le_div_iff_mul_le hm0]
    exact hKN
  · rintro ⟨k, l⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx ⊢
    obtain ⟨⟨hk1, hkN⟩, hl1, hlN⟩ := hx
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm] at hlN
    exact ⟨⟨Nat.mul_pos (by omega) (by omega), hlN⟩, Dvd.intro_left k rfl,
      (Nat.mul_pos (by omega) (by omega)).ne'⟩
  · rintro ⟨K, l⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
    obtain ⟨-, hlK, -⟩ := hx
    simp only [Nat.div_mul_cancel hlK]
  · rintro ⟨k, l⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
    obtain ⟨-, hl1, -⟩ := hx
    simp only [Nat.mul_div_cancel k (by omega : 0 < l)]
  · rintro ⟨K, l⟩ _
    rfl
theorem Main1_eq (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    Main1 w.h θ T = ((∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / (k * φ k) * Ik w θ T k : ℝ) : ℂ) := by
  rw [Main1_eq_ofReal]
  congr 1
  set F : ℕ → ℕ → ℝ := fun k l =>
    bcoef θ T (k * l) / ((k * l : ℕ) : ℝ) * ((μ k : ℝ) / φ k * Uk w T k l) with hF
  have h1 : ∀ K ∈ Krange θ T,
      bcoef θ T K / K * ∑' m : ℕ, acoef K m * Hk w T K m * rmean K m
        = ∑ l ∈ K.divisors, F (K / l) l := by
    intro K hK
    have hK1 : 1 ≤ K := (mem_Krange.mp hK).1
    rw [inner_eq_sum_divisors w hT hK1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlK : l ∣ K := (Nat.mem_divisors.mp hl).1
    have e : K / l * l = K := Nat.div_mul_cancel hlK
    simp only [hF]
    rw [e]
  rw [Finset.sum_congr rfl h1]
  unfold Krange
  rw [sum_divisors_reindex]
  refine Finset.sum_congr rfl fun k hk => ?_
  unfold Ik
  rw [Nat.floor_div_natCast, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l hl => ?_
  by_cases hc : Nat.Coprime l k
  · rw [if_pos hc]
    simp only [hF]
    unfold bcoef
    have hμ : ((μ (k * l) : ℤ) : ℝ) = (μ k : ℝ) * (μ l : ℝ) := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc.symm]
      push_cast
      ring
    rw [hμ]
    push_cast
    ring
  · rw [if_neg hc]
    simp only [hF]
    have h0 : μ (k * l) = 0 := by
      apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
      intro hsq
      exact hc (Nat.squarefree_mul_iff.mp hsq).1.symm
    unfold bcoef
    rw [h0]
    simp
namespace RE
theorem kap2_mul_coprime {a b : ℕ} (hab : Nat.Coprime a b) : kap2 (a * b) = kap2 a + kap2 b := by
  have key : ∀ n : ℕ, kap2 n = ∑ d ∈ n.divisors.filter IsPrimePow, Λ d * Real.log d := by
    intro n
    unfold kap2
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with h
    · rfl
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h, zero_mul]
  rw [key, key, key, Nat.mul_divisors_filter_prime_pow hab, Finset.filter_union,
    Finset.sum_union (Nat.disjoint_divisors_filter_isPrimePow hab)]
theorem kap2_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    kap2 (p ^ (e + 1)) = kap2 (p ^ e) + (1 + (e : ℝ)) * Real.log p ^ 2 := by
  unfold kap2
  rw [Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp,
    Finset.sum_range_succ _ (e + 1)]
  congr 1
  rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero e),
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  push_cast
  rw [Real.log_pow]
  push_cast
  ring
theorem kap2_prime_mul {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : m ≠ 0) :
    kap2 (p * m) = kap2 m + (1 + (padicValNat p m : ℝ)) * Real.log p ^ 2 := by
  have : Fact p.Prime := Fact.mk hp
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = padicValNat p m := ⟨_, rfl⟩
  rw [← he]
  obtain ⟨m', hm'⟩ : p ^ e ∣ m := by
    rw [he]
    exact pow_padicValNat_dvd
  have hcop : Nat.Coprime p m' := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have h1 : p ^ (e + 1) ∣ m := by
      rw [hm', pow_succ]
      exact Nat.mul_dvd_mul_left _ hd
    have h2 := (padicValNat_dvd_iff_le hm).mp h1
    omega
  have h1 : Nat.Coprime (p ^ e) m' := Nat.Coprime.pow_left e hcop
  have h2 : Nat.Coprime (p ^ (e + 1)) m' := Nat.Coprime.pow_left (e + 1) hcop
  have e1 : p * m = p ^ (e + 1) * m' := by
    rw [hm', pow_succ]
    ring
  have e2 : kap2 m = kap2 (p ^ e) + kap2 m' := by
    rw [hm', kap2_mul_coprime h1]
  rw [e1, kap2_mul_coprime h2, kap2_prime_pow hp, e2]
  ring
theorem kap2_prod_mul (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {m : ℕ} (hm : m ≠ 0) :
    kap2 ((∏ p ∈ S, p) * m)
      = kap2 m + ∑ p ∈ S, (1 + (padicValNat p m : ℝ)) * Real.log p ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    have hqp : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hprod0 : (∏ p ∈ S, p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (hS' p hp).ne_zero
    have hndvd : ¬ q ∣ ∏ p ∈ S, p := by
      intro hd
      obtain ⟨p, hp, hqp'⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hd
      have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hqp (hS' p hp)).mp hqp'
      exact hq (hqe ▸ hp)
    have : Fact q.Prime := Fact.mk hqp
    rw [Finset.prod_insert hq, Finset.sum_insert hq, mul_assoc,
      kap2_prime_mul hqp (mul_ne_zero hprod0 hm), ih hS', padicValNat.mul hprod0 hm,
      padicValNat.eq_zero_of_not_dvd hndvd]
    push_cast
    ring
end RE
theorem kap2_mul_sqfree {l m : ℕ} (hl : Squarefree l) (hm : 1 ≤ m) :
    kap2 (l * m)
      = kap2 m + ∑ p ∈ l.primeFactors, (1 + (padicValNat p m : ℝ)) * Real.log p ^ 2 := by
  have h := RE.kap2_prod_mul l.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (m := m) (by omega)
  rwa [Nat.prod_primeFactors_of_squarefree hl] at h
theorem acoef_mul_sqfree {k l m : ℕ} (hk : 1 ≤ k) (hl : Squarefree l) (hm : 1 ≤ m) :
    acoef (k * l) (l * m)
      = kap2 m - Real.log ((k : ℝ) * l) * Real.log m - Real.log ((k : ℝ) * l) * Real.log l
        + ∑ p ∈ l.primeFactors, (1 + (padicValNat p m : ℝ)) * Real.log p ^ 2 := by
  have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl.ne_zero
  have hkl : 1 ≤ k * l := Nat.mul_pos hk hl1
  have hlR : (l : ℝ) ≠ 0 := by
    have : 0 < l := hl1
    exact_mod_cast this.ne'
  have hmR : (m : ℝ) ≠ 0 := by
    have : 0 < m := hm
    exact_mod_cast this.ne'
  rw [acoef_eq hkl, kap2_mul_sqfree hl hm]
  push_cast
  rw [Real.log_mul hlR hmR]
  ring
theorem Uk_eq (w : Weight) {T : ℝ} (hT : 0 < T) {k l : ℕ} (hk : 1 ≤ k) (hl : Squarefree l) :
    Uk w T k l
      = S2 w T k - Real.log ((k : ℝ) * l) * S1 w T k
        - Real.log ((k : ℝ) * l) * Real.log l * S0 w T k
        + ∑ p ∈ l.primeFactors, Real.log p ^ 2 * (S0 w T k + Sp w T k p) := by
  have h0 : HasSum (fun m : ℕ => if Nat.Coprime m k then Hk w T k m else 0) (S0 w T k) := by
    have hs := summable_Hk_mul_coprime w hT hk (a := fun _ => (1 : ℝ)) (B := 1)
      (fun m => by
        have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        rw [abs_one]
        nlinarith) k
    have e : (fun m : ℕ => if Nat.Coprime m k then Hk w T k m * (fun _ : ℕ => (1 : ℝ)) m else 0)
        = fun m : ℕ => if Nat.Coprime m k then Hk w T k m else 0 := by
      funext m
      simp only [mul_one]
    rw [e] at hs
    exact hs.hasSum
  have h1 : HasSum (fun m : ℕ => if Nat.Coprime m k then Hk w T k m * Real.log m else 0)
      (S1 w T k) :=
    (summable_Hk_mul_coprime w hT hk (B := 1)
      (fun m => by simpa using abs_log_le m) k).hasSum
  have h2 : HasSum (fun m : ℕ => if Nat.Coprime m k then Hk w T k m * kap2 m else 0)
      (S2 w T k) :=
    (summable_Hk_mul_coprime w hT hk (B := 1)
      (fun m => by simpa using abs_kap2_le m) k).hasSum
  have hp : ∀ p : ℕ, HasSum
      (fun m : ℕ => if Nat.Coprime m k then Hk w T k m * (padicValNat p m : ℝ) else 0)
      (Sp w T k p) := fun p =>
    (summable_Hk_mul_coprime w hT hk (B := 1)
      (fun m => by simpa using abs_padicValNat_le p m) k).hasSum
  have hsum := ((h2.sub (h1.mul_left (Real.log ((k : ℝ) * l)))).sub
    (h0.mul_left (Real.log ((k : ℝ) * l) * Real.log l))).add
    (hasSum_sum (s := l.primeFactors)
      (fun p _ => ((h0.add (hp p)).mul_left (Real.log p ^ 2))))
  have hterm : ∀ m : ℕ,
      (if Nat.Coprime m k then Hk w T k m * acoef (k * l) (l * m) else 0)
        = ((if Nat.Coprime m k then Hk w T k m * kap2 m else 0)
            - Real.log ((k : ℝ) * l) * (if Nat.Coprime m k then Hk w T k m * Real.log m else 0))
          - Real.log ((k : ℝ) * l) * Real.log l * (if Nat.Coprime m k then Hk w T k m else 0)
          + ∑ p ∈ l.primeFactors, Real.log p ^ 2 *
              ((if Nat.Coprime m k then Hk w T k m else 0)
                + (if Nat.Coprime m k then Hk w T k m * (padicValNat p m : ℝ) else 0)) := by
    intro m
    by_cases hc : Nat.Coprime m k
    · simp only [if_pos hc]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp only [Hk_zero, zero_mul, mul_zero, sub_zero, add_zero, Finset.sum_const_zero]
      · rw [acoef_mul_sqfree hk hl hm, mul_add (Hk w T k m), Finset.mul_sum]
        have e : ∀ p ∈ l.primeFactors,
            Hk w T k m * ((1 + (padicValNat p m : ℝ)) * Real.log p ^ 2)
              = Real.log p ^ 2 * (Hk w T k m + Hk w T k m * (padicValNat p m : ℝ)) := by
          intro p _
          ring
        rw [Finset.sum_congr rfl e]
        ring
    · simp only [if_neg hc, mul_zero, sub_zero, add_zero, Finset.sum_const_zero]
  unfold Uk
  rw [tsum_congr hterm]
  exact hsum.tsum_eq
theorem sum_l_dvd_prime (θ T : ℝ) {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hpk : ¬ p ∣ k) :
    ∑ l ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun l => Nat.Coprime l k ∧ p ∣ l),
        (μ l : ℝ) / l * Ppoly (Real.log (ymol θ T / ((k : ℝ) * l)) / Real.log (ymol θ T))
      = -(1 / (p : ℝ)) * LLsum Ppoly (ymol θ T) ((k : ℝ) * p) (k * p) 0 := by
  have _ := hk
  have hp0 : 0 < p := hp.pos
  have hpk' : Nat.Coprime p k := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpk
  have hfloor : ⌊ymol θ T / ((k : ℝ) * p)⌋₊ = ⌊ymol θ T / k⌋₊ / p := by
    rw [← div_div, Nat.floor_div_natCast]
  unfold LLsum
  rw [hfloor, Finset.mul_sum]
  have hfg : ∀ l' : ℕ, 1 ≤ l' → ¬ p ∣ l' →
      -(1 / (p : ℝ)) * ((μ l' : ℝ) / l'
          * Ppoly (Real.log (ymol θ T / ((k : ℝ) * p * l')) / Real.log (ymol θ T))
          * Real.log l' ^ 0)
        = (μ (p * l') : ℝ) / ((p * l' : ℕ) : ℝ)
          * Ppoly (Real.log (ymol θ T / ((k : ℝ) * ((p * l' : ℕ) : ℝ))) / Real.log (ymol θ T)) := by
    intro l' h1 hnd
    have hl'R : (l' : ℝ) ≠ 0 := by
      have : 0 < l' := h1
      exact_mod_cast this.ne'
    rw [moebius_prime_mul hp l', if_neg hnd]
    push_cast
    rw [pow_zero, mul_one, ← mul_assoc (k : ℝ) (p : ℝ) (l' : ℝ)]
    field_simp
  symm
  refine Finset.sum_bij_ne_zero (fun l' _ _ => p * l') ?_ ?_ ?_ ?_
  · intro l' hl' _
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl' ⊢
    obtain ⟨⟨h1, h2⟩, hc⟩ := hl'
    rw [Nat.le_div_iff_mul_le hp0] at h2
    refine ⟨⟨Nat.mul_pos hp0 h1, by rw [mul_comm]; exact h2⟩, ?_, Dvd.intro l' rfl⟩
    exact Nat.Coprime.mul_left hpk' (Nat.Coprime.coprime_mul_right_right hc)
  · intro a _ _ b _ _ hab
    exact Nat.eq_of_mul_eq_mul_left hp0 hab
  · intro l hl hne
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl
    obtain ⟨⟨h1, h2⟩, hc, l', rfl⟩ := hl
    have hμ : μ (p * l') ≠ 0 := by
      intro h0
      apply hne
      rw [h0]
      simp
    have hnd : ¬ p ∣ l' := by
      intro hd
      apply hμ
      rw [moebius_prime_mul hp l', if_pos hd]
    have hl'0 : 0 < l' := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at h1; omega)
    have hmem : l' ∈ (Finset.Icc 1 (⌊ymol θ T / k⌋₊ / p)).filter
        (fun l => Nat.Coprime l (k * p)) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hl'0, ?_⟩, ?_⟩
      · rw [Nat.le_div_iff_mul_le hp0, mul_comm]
        exact h2
      · exact Nat.Coprime.mul_right (Nat.Coprime.coprime_mul_left hc)
          ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm
    refine ⟨l', hmem, ?_, rfl⟩
    rw [hfg l' hl'0 hnd]
    exact hne
  · intro l' hl' _
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl'
    obtain ⟨⟨h1, h2⟩, hc⟩ := hl'
    have hnd : ¬ p ∣ l' := by
      intro hd
      have h3 : Nat.Coprime l' p := Nat.Coprime.coprime_mul_left_right hc
      have h4 := Nat.eq_one_of_dvd_coprimes h3 hd (dvd_refl p)
      exact hp.one_lt.ne' h4
    exact hfg l' h1 hnd
theorem Ik_eq (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    Ik w θ T k
      = S2 w T k * LLsum Ppoly (ymol θ T) k k 0
        - S1 w T k * (Real.log k * LLsum Ppoly (ymol θ T) k k 0 + LLsum Ppoly (ymol θ T) k k 1)
        - S0 w T k * (Real.log k * LLsum Ppoly (ymol θ T) k k 1 + LLsum Ppoly (ymol θ T) k k 2)
        + T4 w θ T k := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have : 0 < k := hk
    exact_mod_cast this.ne'
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun l : ℕ =>
      (μ l : ℝ) / l * Ppoly (Real.log (ymol θ T / ((k : ℝ) * l)) / Real.log (ymol θ T)) :=
    ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun p : ℕ =>
      Real.log p ^ 2 * (S0 w T k + Sp w T k p) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ,
      A = (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun l => Nat.Coprime l k) := ⟨_, rfl⟩
  have hLL : ∀ j : ℕ, LLsum Ppoly (ymol θ T) k k j = ∑ l ∈ A, c l * Real.log l ^ j := by
    intro j
    unfold LLsum
    rw [hA, hc]
  have hLL0 : LLsum Ppoly (ymol θ T) k k 0 = ∑ l ∈ A, c l := by
    rw [hLL 0]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pow_zero, mul_one]
  have hLL1 : LLsum Ppoly (ymol θ T) k k 1 = ∑ l ∈ A, c l * Real.log l := by
    rw [hLL 1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pow_one]
  have hterm : ∀ l ∈ A, c l * Uk w T k l
      = S2 w T k * c l
        - S1 w T k * (Real.log k * c l + c l * Real.log l)
        - S0 w T k * (Real.log k * (c l * Real.log l) + c l * Real.log l ^ 2)
        + ∑ p ∈ l.primeFactors, g p * c l := by
    intro l hl
    rw [hA] at hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).1
    have hl0 : (l : ℝ) ≠ 0 := by
      have : 0 < l := hl1
      exact_mod_cast this.ne'
    by_cases hμ : μ l = 0
    · have hc0 : c l = 0 := by
        rw [hc]
        simp only [hμ, Int.cast_zero, zero_div, zero_mul]
      simp only [hc0, zero_mul, mul_zero, add_zero, sub_zero, Finset.sum_const_zero]
    · have hsq : Squarefree l := by
        by_contra h
        exact hμ (ArithmeticFunction.moebius_eq_zero_of_not_squarefree h)
      have e : ∑ p ∈ l.primeFactors, g p * c l
          = (∑ p ∈ l.primeFactors, Real.log p ^ 2 * (S0 w T k + Sp w T k p)) * c l := by
        rw [Finset.sum_mul, hg]
      rw [Uk_eq w hT hk hsq, Real.log_mul hk0 hl0, e]
      ring
  have hswap : ∑ l ∈ A, ∑ p ∈ l.primeFactors, g p * c l = T4 w θ T k := by
    have h1 : ∑ l ∈ A, ∑ p ∈ l.primeFactors, g p * c l
        = ∑ p ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
            ∑ l ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun l => Nat.Coprime l k ∧ p ∣ l),
              g p * c l := by
      refine Finset.sum_comm' ?_
      intro l p
      rw [hA]
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨⟨hl1, hlN⟩, hcop⟩, hpp, hpl, -⟩
        refine ⟨⟨⟨hl1, hlN⟩, hcop, hpl⟩, ⟨hpp.pos, le_trans (Nat.le_of_dvd hl1 hpl) hlN⟩, hpp, ?_⟩
        intro hpk
        exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hpl hpk)
      · rintro ⟨⟨⟨hl1, hlN⟩, hcop, hpl⟩, -, hpp, -⟩
        exact ⟨⟨⟨hl1, hlN⟩, hcop⟩, hpp, hpl, by omega⟩
    rw [h1]
    unfold T4
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpp, hpk⟩ := (Finset.mem_filter.mp hp).2
    rw [← Finset.mul_sum, hc, sum_l_dvd_prime θ T hk hpp hpk, hg]
  unfold Ik
  rw [← hA]
  have e0 : ∀ l ∈ A, (μ l : ℝ) / l
      * Ppoly (Real.log (ymol θ T / ((k : ℝ) * l)) / Real.log (ymol θ T)) * Uk w T k l
      = c l * Uk w T k l := by
    intro l _
    rw [hc]
  rw [Finset.sum_congr rfl e0, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, hswap, hLL0, hLL1, hLL 2]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
end BHB.MT
end
end Src_BHB_MainT1_Rearrange
section Src_BHB_MainT1_CommonSmoothLog
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.MT
namespace SM2
theorem abs_mul_log_le {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {u t : ℝ} (ht : 0 < t) (htu : t ≤ u) :
    |F t * Real.log t - F t * Real.log u| ≤ C * u := by
  have hC := hF.nonneg
  have hu : 0 < u := lt_of_lt_of_le ht htu
  have h1 : |F t| ≤ C * t := hF.abs_le_mul ht.le
  have h2 : Real.log u - Real.log t ≤ u / t - 1 := by
    rw [← Real.log_div hu.ne' ht.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hu ht)
  have h3 : 0 ≤ Real.log u - Real.log t := sub_nonneg.mpr (Real.log_le_log ht htu)
  have h4 : F t * Real.log t - F t * Real.log u = -(F t * (Real.log u - Real.log t)) := by ring
  rw [h4, abs_neg, abs_mul, abs_of_nonneg h3]
  calc |F t| * (Real.log u - Real.log t) ≤ (C * t) * (u / t - 1) :=
        mul_le_mul h1 h2 h3 (mul_nonneg hC ht.le)
    _ = C * (u - t) := by field_simp
    _ ≤ C * u := mul_le_mul_of_nonneg_left (by linarith) hC
theorem integral_abs_le_of_deriv_bound {g D G : ℝ → ℝ} {a l : ℝ}
    (hg : ContinuousOn g (Set.Ioi a))
    (hD : ∀ x ∈ Set.Ioi a, |g x| ≤ D x)
    (hG : ∀ x ∈ Set.Ici a, HasDerivAt G (D x) x)
    (hl : Filter.Tendsto G Filter.atTop (nhds l)) :
    IntegrableOn g (Set.Ioi a) ∧ ∫ x in Set.Ioi a, |g x| ≤ l - G a := by
  have hDpos : ∀ x ∈ Set.Ioi a, 0 ≤ D x := fun x hx => le_trans (abs_nonneg _) (hD x hx)
  have hDint : IntegrableOn D (Set.Ioi a) := integrableOn_Ioi_deriv_of_nonneg' hG hDpos hl
  have hDval : ∫ x in Set.Ioi a, D x = l - G a :=
    integral_Ioi_of_hasDerivAt_of_nonneg' hG hDpos hl
  have hgint : IntegrableOn g (Set.Ioi a) := by
    refine Integrable.mono' hDint (hg.aestronglyMeasurable measurableSet_Ioi) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs]
      exact hD x hx
  refine ⟨hgint, ?_⟩
  rw [← hDval]
  exact setIntegral_mono_on hgint.abs hDint measurableSet_Ioi hD
theorem abs_le_two_mul_div {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {t : ℝ} (ht : 0 ≤ t) :
    |F t| ≤ 2 * C * t / (1 + t) := by
  have hC := hF.nonneg
  have h1t : 0 < 1 + t := by linarith
  rcases le_total t 1 with h | h
  · refine le_trans (hF.abs_le_mul ht) ?_
    rw [le_div_iff₀ h1t]
    nlinarith [mul_nonneg hC ht]
  · refine le_trans (hF.abs_le ht) ?_
    have h4 : 1 + t ≤ (1 + t) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    calc C / (1 + t) ^ 4 ≤ C / (1 + t) := div_le_div_of_nonneg_left hC h1t h4
      _ ≤ 2 * C * t / (1 + t) := by
          apply div_le_div_of_nonneg_right _ h1t.le
          nlinarith
theorem continuousOn_d2 {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) (u : ℝ) :
    ContinuousOn (fun x : ℝ => u ^ 2 * deriv (deriv F) (u * x) * Real.log x
        + 2 * u * deriv F (u * x) / x - F (u * x) / x ^ 2) (Set.Ioi 0) := by
  have hF0 : Continuous F := hF.contDiff.continuous
  have hF1 : Continuous (deriv F) := hF.contDiff.continuous_deriv (by norm_num)
  have hF1' : ContDiff ℝ 1 (deriv F) := by
    have h : ContDiff ℝ (1 + 1) F := by
      rw [one_add_one_eq_two]
      exact hF.contDiff
    exact h.deriv'
  have hF2 : Continuous (deriv (deriv F)) := hF1'.continuous_deriv_one
  have hux : Continuous (fun x : ℝ => u * x) := continuous_const.mul continuous_id
  have hlog : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
    Real.continuousOn_log.mono (fun x hx => ne_of_gt hx)
  have hne : ∀ x ∈ Set.Ioi (0 : ℝ), x ≠ 0 := fun x hx => ne_of_gt hx
  have hne2 : ∀ x ∈ Set.Ioi (0 : ℝ), x ^ 2 ≠ 0 := fun x hx => pow_ne_zero 2 (ne_of_gt hx)
  exact (((continuous_const.mul (hF2.comp hux)).continuousOn.mul hlog).add
    ((continuous_const.mul (hF1.comp hux)).continuousOn.div continuousOn_id hne)).sub
    ((hF0.comp hux).continuousOn.div (continuousOn_id.pow 2) hne2)
theorem abs_d2_le {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    {x : ℝ} (hx : 1 ≤ x) :
    |u ^ 2 * deriv (deriv F) (u * x) * Real.log x + 2 * u * deriv F (u * x) / x
        - F (u * x) / x ^ 2|
      ≤ C * (u * (1 - Real.log u) * (u * ((1 + u * x) ^ 2)⁻¹) + 4 * u * (x⁻¹ - u * (1 + u * x)⁻¹)) := by
  have hC := hF.nonneg
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hs : 0 < u * x := mul_pos hu hx0
  have h1s : 0 < 1 + u * x := by linarith
  have hlu : Real.log u ≤ 0 := Real.log_nonpos hu.le hu1
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlx' : Real.log x ≤ u * x - Real.log u := by
    have h := Real.log_le_sub_one_of_pos hs
    rw [Real.log_mul hu.ne' hx0.ne'] at h
    linarith
  have hpow : 1 + u * x ≤ (1 + u * x) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have t1 : |u ^ 2 * deriv (deriv F) (u * x) * Real.log x|
      ≤ C * (u * (1 - Real.log u) * (u * ((1 + u * x) ^ 2)⁻¹)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_nonneg hlx]
    have h2 := hF.abs_deriv2_le hs.le
    calc u ^ 2 * |deriv (deriv F) (u * x)| * Real.log x
        ≤ u ^ 2 * (C / (1 + u * x) ^ 4) * (u * x - Real.log u) := by
          apply mul_le_mul _ hlx' hlx
          · exact mul_nonneg (sq_nonneg u) (div_nonneg hC (by positivity))
          · exact mul_le_mul_of_nonneg_left h2 (sq_nonneg u)
      _ ≤ C * (u * (1 - Real.log u) * (u * ((1 + u * x) ^ 2)⁻¹)) := by
          have key : u * x - Real.log u ≤ (1 - Real.log u) * (1 + u * x) ^ 2 := by
            nlinarith [mul_nonneg hs.le (neg_nonneg.mpr hlu), mul_nonneg (sq_nonneg (u * x)) (neg_nonneg.mpr hlu), sq_nonneg (u * x)]
          have e1 : u ^ 2 * (C / (1 + u * x) ^ 4) * (u * x - Real.log u)
              = C * u ^ 2 * ((u * x - Real.log u) / (1 + u * x) ^ 4) := by ring
          have e2 : C * (u * (1 - Real.log u) * (u * ((1 + u * x) ^ 2)⁻¹))
              = C * u ^ 2 * ((1 - Real.log u) * (1 + u * x) ^ 2 / (1 + u * x) ^ 4) := by
            field_simp
          rw [e1, e2]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (sq_nonneg u))
          exact div_le_div_of_nonneg_right key (by positivity)
  have t23 : x⁻¹ - u * (1 + u * x)⁻¹ = 1 / (x * (1 + u * x)) := by
    field_simp
    ring
  have t2 : |2 * u * deriv F (u * x) / x| ≤ C * (2 * u * (x⁻¹ - u * (1 + u * x)⁻¹)) := by
    rw [t23, abs_div, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * u), abs_of_pos hx0]
    have h1 := hF.abs_deriv_le hs.le
    have h1' : |deriv F (u * x)| ≤ C / (1 + u * x) :=
      le_trans h1 (div_le_div_of_nonneg_left hC h1s hpow)
    calc 2 * u * |deriv F (u * x)| / x ≤ 2 * u * (C / (1 + u * x)) / x := by
          apply div_le_div_of_nonneg_right _ hx0.le
          exact mul_le_mul_of_nonneg_left h1' (by positivity)
      _ = C * (2 * u * (1 / (x * (1 + u * x)))) := by
          field_simp
  have t3 : |F (u * x) / x ^ 2| ≤ C * (2 * u * (x⁻¹ - u * (1 + u * x)⁻¹)) := by
    rw [t23, abs_div, abs_of_pos (by positivity : (0:ℝ) < x ^ 2)]
    have h0 := abs_le_two_mul_div hF hs.le
    calc |F (u * x)| / x ^ 2 ≤ (2 * C * (u * x) / (1 + u * x)) / x ^ 2 :=
          div_le_div_of_nonneg_right h0 (by positivity)
      _ = C * (2 * u * (1 / (x * (1 + u * x)))) := by
          field_simp
  calc |u ^ 2 * deriv (deriv F) (u * x) * Real.log x + 2 * u * deriv F (u * x) / x
        - F (u * x) / x ^ 2|
      ≤ |u ^ 2 * deriv (deriv F) (u * x) * Real.log x| + |2 * u * deriv F (u * x) / x|
        + |F (u * x) / x ^ 2| := by
        refine le_trans (abs_sub _ _) ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ C * (u * (1 - Real.log u) * (u * ((1 + u * x) ^ 2)⁻¹))
        + C * (2 * u * (x⁻¹ - u * (1 + u * x)⁻¹)) + C * (2 * u * (x⁻¹ - u * (1 + u * x)⁻¹)) :=
        add_le_add (add_le_add t1 t2) t3
    _ = C * (u * (1 - Real.log u) * (u * ((1 + u * x) ^ 2)⁻¹) + 4 * u * (x⁻¹ - u * (1 + u * x)⁻¹)) := by
        ring
theorem abs_log_nat_le (m : ℕ) : |Real.log (m : ℝ)| ≤ 1 * (1 + (m : ℝ)) ^ 2 := by
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [abs_of_nonneg (Real.log_natCast_nonneg m)]
  have := Real.log_le_self h0
  nlinarith
theorem hasDerivAt_flog {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) (u : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => F (u * x) * Real.log x)
      (u * deriv F (u * x) * Real.log x + F (u * x) / x) x := by
  have hF0 : HasDerivAt F (deriv F (u * x)) (u * x) :=
    (hF.contDiff.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hux : HasDerivAt (fun y : ℝ => u * y) u x := by
    simpa using (hasDerivAt_id x).const_mul u
  have h1 : HasDerivAt (fun y : ℝ => F (u * y)) (deriv F (u * x) * u) x := hF0.comp x hux
  have h2 := h1.mul (Real.hasDerivAt_log hx.ne')
  refine h2.congr_deriv ?_
  simp only [div_eq_mul_inv]
  ring
theorem hasDerivAt_flog' {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) (u : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => u * deriv F (u * x) * Real.log x + F (u * x) / x)
      (u ^ 2 * deriv (deriv F) (u * x) * Real.log x + 2 * u * deriv F (u * x) / x
        - F (u * x) / x ^ 2) x := by
  have hF0 : HasDerivAt F (deriv F (u * x)) (u * x) :=
    (hF.contDiff.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hF1 : HasDerivAt (deriv F) (deriv (deriv F) (u * x)) (u * x) :=
    hF.contDiff.differentiable_deriv_two.differentiableAt.hasDerivAt
  have hux : HasDerivAt (fun y : ℝ => u * y) u x := by
    simpa using (hasDerivAt_id x).const_mul u
  have h0 : HasDerivAt (fun y : ℝ => F (u * y)) (deriv F (u * x) * u) x := hF0.comp x hux
  have h1 : HasDerivAt (fun y : ℝ => deriv F (u * y)) (deriv (deriv F) (u * x) * u) x :=
    hF1.comp x hux
  have hlog := Real.hasDerivAt_log hx.ne'
  have h2 := ((h1.const_mul u).mul hlog).add (h0.div (hasDerivAt_id x) hx.ne')
  refine h2.congr_deriv ?_
  simp only [id]
  field_simp
  ring
theorem sum_divisors_moebius (n : ℕ) :
    ∑ e ∈ n.divisors, (μ e : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.coe_zeta_mul_moebius
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b =>
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) a * μ b)] at h
  have h2 : ∑ e ∈ n.divisors, (μ e : ℤ) = if n = 1 then 1 else 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun e he => ?_
    have he' := Nat.mem_divisors.mp he
    have hne : n / e ≠ 0 := by
      have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero he'.2) he'.1)
        (Nat.pos_of_dvd_of_pos he'.1 (Nat.pos_of_ne_zero he'.2))
      omega
    simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hne]
  have h3 := congrArg (fun z : ℤ => (z : ℝ)) h2
  simp only [Int.cast_sum] at h3
  rw [h3]
  split_ifs <;> simp
theorem coprime_indicator {d : ℕ} (hd : d ≠ 0) (j : ℕ) :
    (if Nat.Coprime j d then (1 : ℝ) else 0)
      = ∑ e ∈ d.divisors, if e ∣ j then (μ e : ℝ) else 0 := by
  have hg : Nat.gcd j d ≠ 0 := Nat.gcd_ne_zero_right hd
  have hset : (Nat.gcd j d).divisors = d.divisors.filter (fun e => e ∣ j) := by
    ext e
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    tauto
  rw [← Finset.sum_filter, ← hset, sum_divisors_moebius]
theorem sum_divisors_moebius_div {d : ℕ} (hd : d ≠ 0) :
    ∑ e ∈ d.divisors, (μ e : ℝ) / e = (φ d : ℝ) / d := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun n => (φ n : ℝ)) (g := fun n => (n : ℝ))).mp (fun n _ => by
      rw [← Nat.cast_sum]
      exact_mod_cast Nat.sum_totient n) d (Nat.pos_of_ne_zero hd)
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b => ((μ a : ℤ) : ℝ) * (b : ℝ))] at h
  rw [← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun e he => ?_
  have hed := Nat.dvd_of_mem_divisors he
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [Nat.cast_div hed he0]
  field_simp
theorem tsum_coprime_eq {g : ℕ → ℝ} (hg : Summable g) {d : ℕ} (hd : d ≠ 0) :
    (∑' j : ℕ, if Nat.Coprime j d then g j else 0)
      = ∑ e ∈ d.divisors, (μ e : ℝ) * ∑' j : ℕ, g (e * j) := by
  have hterm : ∀ j : ℕ, (if Nat.Coprime j d then g j else 0)
      = ∑ e ∈ d.divisors, (if e ∣ j then (μ e : ℝ) * g j else 0) := by
    intro j
    calc (if Nat.Coprime j d then g j else 0)
        = (if Nat.Coprime j d then (1 : ℝ) else 0) * g j := by
          split_ifs <;> simp
      _ = ∑ e ∈ d.divisors, (if e ∣ j then (μ e : ℝ) else 0) * g j := by
          rw [coprime_indicator hd j, Finset.sum_mul]
      _ = ∑ e ∈ d.divisors, (if e ∣ j then (μ e : ℝ) * g j else 0) :=
          Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  have hsumm : ∀ e ∈ d.divisors,
      Summable (fun j : ℕ => if e ∣ j then (μ e : ℝ) * g j else 0) := by
    intro e _
    have h1 : Summable (fun j => (μ e : ℝ) * g j) := hg.mul_left _
    have h2 := h1.indicator {j : ℕ | e ∣ j}
    refine h2.congr fun j => ?_
    simp [Set.indicator_apply]
  rw [tsum_congr hterm, Summable.tsum_finsetSum hsumm]
  refine Finset.sum_congr rfl fun e he => ?_
  have he0 : 0 < e := Nat.pos_of_mem_divisors he
  have hinj : Function.Injective (fun j : ℕ => e * j) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left he0 h
  have hsupp : Function.support (fun j : ℕ => if e ∣ j then (μ e : ℝ) * g j else 0)
      ⊆ Set.range (fun j : ℕ => e * j) := by
    intro j hj
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hj
    obtain ⟨⟨k, rfl⟩, _⟩ := hj
    exact ⟨k, rfl⟩
  rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp
end SM2
theorem integral_log_scale : ∃ A : ℝ, ∀ (F : ℝ → ℝ) (C : ℝ), TameBy F C → ∀ u : ℝ, 0 < u → u ≤ 1 →
    IntegrableOn (fun x => F (u * x) * Real.log x) (Set.Ioi 1) ∧
    |(∫ x in Set.Ioi (1 : ℝ), F (u * x) * Real.log x) - (mom1 F - kapF F * Real.log u) / u|
      ≤ A * C * u := by
  refine ⟨1, fun F C hF u hu _ => ?_⟩
  have hC := hF.nonneg
  set g : ℝ → ℝ := fun t => F t * Real.log t - F t * Real.log u with hg
  have hgint : IntegrableOn g (Set.Ioi 0) :=
    hF.integrableOn_log.sub (hF.integrableOn.mul_const (Real.log u))
  have hgI : ∫ t in Set.Ioi (0 : ℝ), g t = mom1 F - kapF F * Real.log u := by
    simp only [hg]
    rw [integral_sub hF.integrableOn_log (hF.integrableOn.mul_const (Real.log u)),
      integral_mul_const]
    rfl
  have hgu : IntegrableOn g (Set.Ioi u) := hgint.mono_set (Set.Ioi_subset_Ioi hu.le)
  have hg0u : IntegrableOn g (Set.Ioc 0 u) := hgint.mono_set Set.Ioc_subset_Ioi_self
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), g t
      = (∫ t in Set.Ioc 0 u, g t) + ∫ t in Set.Ioi u, g t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hu.le]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hg0u hgu
  have hcomp : Set.EqOn (fun x => g (u * x)) (fun x => F (u * x) * Real.log x) (Set.Ioi 1) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    simp only [hg]
    rw [Real.log_mul hu.ne' hx0.ne']
    ring
  have hint1 : IntegrableOn (fun x => g (u * x)) (Set.Ioi 1) := by
    rw [integrableOn_Ioi_comp_mul_left_iff g 1 hu, mul_one]
    exact hgu
  have hI1 : ∫ x in Set.Ioi (1 : ℝ), F (u * x) * Real.log x = u⁻¹ * ∫ t in Set.Ioi u, g t := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hcomp, integral_comp_mul_left_Ioi g 1 hu,
      mul_one, smul_eq_mul]
  have hsmall : |∫ t in Set.Ioc 0 u, g t| ≤ C * u * u := by
    have h := norm_setIntegral_le_of_norm_le_const (s := Set.Ioc 0 u) (f := g)
      (C := C * u) (measure_Ioc_lt_top : volume (Set.Ioc (0 : ℝ) u) < ⊤) (fun t ht => by
        rw [Real.norm_eq_abs]
        exact SM2.abs_mul_log_le hF ht.1 ht.2)
    rwa [Real.volume_real_Ioc_of_le hu.le, sub_zero, Real.norm_eq_abs] at h
  refine ⟨hint1.congr_fun hcomp measurableSet_Ioi, ?_⟩
  have key : (∫ x in Set.Ioi (1 : ℝ), F (u * x) * Real.log x)
      - (mom1 F - kapF F * Real.log u) / u = -(u⁻¹ * ∫ t in Set.Ioc 0 u, g t) := by
    rw [hI1, ← hgI, hsplit]
    field_simp
    ring
  rw [key, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hu)]
  calc u⁻¹ * |∫ t in Set.Ioc 0 u, g t| ≤ u⁻¹ * (C * u * u) :=
        mul_le_mul_of_nonneg_left hsmall (inv_pos.mpr hu).le
    _ = 1 * C * u := by field_simp
theorem integral_abs_deriv2_log_scale : ∃ A : ℝ, ∀ (F : ℝ → ℝ) (C : ℝ), TameBy F C →
    ∀ u : ℝ, 0 < u → u ≤ 1 →
      IntegrableOn (fun x => u ^ 2 * deriv (deriv F) (u * x) * Real.log x
        + 2 * u * deriv F (u * x) / x - F (u * x) / x ^ 2) (Set.Ioi 1) ∧
      ∫ x in Set.Ioi (1 : ℝ), |u ^ 2 * deriv (deriv F) (u * x) * Real.log x
        + 2 * u * deriv F (u * x) / x - F (u * x) / x ^ 2| ≤ A * C * u * Real.log (2 / u) := by
  refine ⟨7, fun F C hF u hu hu1 => ?_⟩
  have hC := hF.nonneg
  have hlu : Real.log u ≤ 0 := Real.log_nonpos hu.le hu1
  set G : ℝ → ℝ := fun x => C * (-(u * (1 - Real.log u)) * (1 + u * x)⁻¹
      + 4 * u * (Real.log x - Real.log (1 + u * x))) with hGdef
  have hG : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt G (C * (u * (1 - Real.log u)
      * (u * ((1 + u * x) ^ 2)⁻¹) + 4 * u * (x⁻¹ - u * (1 + u * x)⁻¹))) x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
    have h1s : 0 < 1 + u * x := by
      have := mul_pos hu hx0
      linarith
    have h1 : HasDerivAt (fun y : ℝ => 1 + u * y) u x := by
      simpa using ((hasDerivAt_id x).const_mul u).const_add 1
    have h2 := h1.inv h1s.ne'
    have h3 := h1.log h1s.ne'
    have h4 := Real.hasDerivAt_log hx0.ne'
    have h5 := ((h2.const_mul (-(u * (1 - Real.log u)))).add
      ((h4.sub h3).const_mul (4 * u))).const_mul C
    refine h5.congr_deriv ?_
    simp only [div_eq_mul_inv]
    ring
  have hl : Filter.Tendsto G Filter.atTop
      (nhds (C * (-(u * (1 - Real.log u)) * 0 + 4 * u * (-Real.log (u + 0))))) := by
    have hinv : Filter.Tendsto (fun x : ℝ => (1 + u * x)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_left _ 1 (Filter.tendsto_id.const_mul_atTop hu))
    have h5 : Filter.Tendsto (fun x : ℝ => u + x⁻¹) Filter.atTop (nhds (u + 0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_zero
    have h6 : Filter.Tendsto (fun x : ℝ => -Real.log (u + x⁻¹)) Filter.atTop
        (nhds (-Real.log (u + 0))) :=
      ((Real.continuousAt_log (by simpa using hu.ne')).tendsto.comp h5).neg
    have h7 : Filter.Tendsto (fun x : ℝ => Real.log x - Real.log (1 + u * x)) Filter.atTop
        (nhds (-Real.log (u + 0))) := by
      refine h6.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have h1s : 0 < 1 + u * x := by
        have := mul_pos hu hx
        linarith
      have h8 : u + x⁻¹ = (1 + u * x) / x := by
        field_simp
        ring
      rw [h8, Real.log_div h1s.ne' hx.ne']
      ring
    exact ((hinv.const_mul _).add (h7.const_mul _)).const_mul C
  obtain ⟨hint, hle⟩ := SM2.integral_abs_le_of_deriv_bound
    ((SM2.continuousOn_d2 hF u).mono (Set.Ioi_subset_Ioi zero_le_one))
    (fun x hx => SM2.abs_d2_le hF hu hu1 (le_of_lt hx)) hG hl
  refine ⟨hint, le_trans hle ?_⟩
  have hval : C * (-(u * (1 - Real.log u)) * 0 + 4 * u * (-Real.log (u + 0))) - G 1
      = C * u * (-4 * Real.log u + (1 - Real.log u) * (1 + u)⁻¹ + 4 * Real.log (1 + u)) := by
    simp only [hGdef, add_zero, mul_zero, mul_one, Real.log_one]
    ring
  have hrhs : 7 * C * u * Real.log (2 / u) = C * u * (7 * (Real.log 2 - Real.log u)) := by
    rw [Real.log_div two_ne_zero hu.ne']
    ring
  rw [hval, hrhs]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hu.le)
  have hl2 : Real.log (1 + u) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
  have hinv1 : (1 + u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hmul : (1 - Real.log u) * (1 + u)⁻¹ ≤ 1 - Real.log u :=
    mul_le_of_le_one_right (by linarith) hinv1
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  linarith
theorem smooth_sum_log : ∃ A : ℝ, ∀ (F : ℝ → ℝ) (C : ℝ), TameBy F C → ∀ u : ℝ, 0 < u → u ≤ 1 →
    |∑' j : ℕ, F (j * u) * Real.log j - (mom1 F - kapF F * Real.log u) / u|
      ≤ A * C * u * Real.log (2 / u) := by
  obtain ⟨A1, hA1⟩ := integral_log_scale
  obtain ⟨A2, hA2⟩ := integral_abs_deriv2_log_scale
  refine ⟨|A2| / 8 + 2 * |A1|, fun F C hF u hu hu1 => ?_⟩
  have hC := hF.nonneg
  obtain ⟨hfint, hfI⟩ := hA1 F C hF u hu hu1
  obtain ⟨hf2int, hf2I⟩ := hA2 F C hF u hu hu1
  set f : ℝ → ℝ := fun x => F (u * x) * Real.log x with hf
  have hsum0 : Summable (fun m : ℕ => F (m * u) * Real.log m) :=
    hF.summable_mul hu (a := fun m : ℕ => Real.log m) (B := 1) SM2.abs_log_nat_le
  have hshift : ∀ j : ℕ, f (((1 : ℕ) : ℝ) + 1 + j)
      = F (((j + 2 : ℕ) : ℝ) * u) * Real.log ((j + 2 : ℕ) : ℝ) := by
    intro j
    have e : ((1 : ℕ) : ℝ) + 1 + j = ((j + 2 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e]
    simp only [hf]
    rw [mul_comm u]
  have hs : Summable (fun j : ℕ => f (((1 : ℕ) : ℝ) + 1 + j)) := by
    simp only [hshift]
    exact (summable_nat_add_iff 2).mpr hsum0
  have hlim : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have hb : Filter.Tendsto (fun x : ℝ => C / u ^ 2 * x⁻¹) Filter.atTop (nhds 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (C / u ^ 2)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
    have hs : 0 < u * x := mul_pos hu hx0
    rw [Real.norm_eq_abs]
    simp only [hf]
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg hx)]
    have h1 : |F (u * x)| ≤ C / (u * x) ^ 2 := by
      refine le_trans (hF.abs_le hs.le) (div_le_div_of_nonneg_left hC (by positivity) ?_)
      have a : (u * x) ^ 2 ≤ (1 + u * x) ^ 2 := by nlinarith
      have b : (1 + u * x) ^ 2 ≤ (1 + u * x) ^ 4 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    calc |F (u * x)| * Real.log x ≤ C / (u * x) ^ 2 * x :=
          mul_le_mul h1 (Real.log_le_self hx0.le) (Real.log_nonneg hx) (by positivity)
      _ = C / u ^ 2 * x⁻¹ := by
          field_simp
  have htrap := trapezoid_sum (f := f)
    (f' := fun x => u * deriv F (u * x) * Real.log x + F (u * x) / x)
    (f'' := fun x => u ^ 2 * deriv (deriv F) (u * x) * Real.log x + 2 * u * deriv F (u * x) / x
      - F (u * x) / x ^ 2) 1
    (fun x hx => SM2.hasDerivAt_flog hF u (lt_of_lt_of_le (by norm_num) hx))
    (fun x hx => SM2.hasDerivAt_flog' hF u (lt_of_lt_of_le (by norm_num) hx))
    ((SM2.continuousOn_d2 hF u).mono (fun x hx => Set.mem_Ioi.mpr
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < ((1 : ℕ) : ℝ)) (Set.mem_Ici.mp hx))))
    (by rw [Nat.cast_one]; exact hfint) (by rw [Nat.cast_one]; exact hf2int) hs hlim
  have hf1 : f ((1 : ℕ) : ℝ) = 0 := by simp [hf]
  have htsum : ∑' j : ℕ, F (j * u) * Real.log j = ∑' j : ℕ, f (((1 : ℕ) : ℝ) + 1 + j) := by
    rw [← hsum0.sum_add_tsum_nat_add 2, tsum_congr hshift]
    simp [Finset.sum_range_succ]
  have hstep : |∑' j : ℕ, F (j * u) * Real.log j - ∫ x in Set.Ioi (1 : ℝ), f x|
      ≤ (1 / 8) * (A2 * C * u * Real.log (2 / u)) := by
    rw [hf1, zero_div, add_zero, ← htsum, Nat.cast_one] at htrap
    exact le_trans htrap (mul_le_mul_of_nonneg_left hf2I (by norm_num))
  have hL : (1 : ℝ) ≤ 2 * Real.log (2 / u) := by
    have h2u : (2 : ℝ) ≤ 2 / u := by
      rw [le_div_iff₀ hu]
      nlinarith
    have h1 := Real.log_le_log (by norm_num) h2u
    have h2 := Real.log_two_gt_d9
    linarith
  have hCu : 0 ≤ C * u := mul_nonneg hC hu.le
  have hLnn : 0 ≤ Real.log (2 / u) := by linarith
  calc |∑' j : ℕ, F (j * u) * Real.log j - (mom1 F - kapF F * Real.log u) / u|
      = |(∑' j : ℕ, F (j * u) * Real.log j - ∫ x in Set.Ioi (1 : ℝ), f x)
          + ((∫ x in Set.Ioi (1 : ℝ), f x) - (mom1 F - kapF F * Real.log u) / u)| := by
        congr 1
        ring
    _ ≤ |∑' j : ℕ, F (j * u) * Real.log j - ∫ x in Set.Ioi (1 : ℝ), f x|
          + |(∫ x in Set.Ioi (1 : ℝ), f x) - (mom1 F - kapF F * Real.log u) / u| :=
        abs_add_le _ _
    _ ≤ (1 / 8) * (A2 * C * u * Real.log (2 / u)) + A1 * C * u := add_le_add hstep hfI
    _ ≤ (|A2| / 8 + 2 * |A1|) * C * u * Real.log (2 / u) := by
        have e1 : A2 * (C * u * Real.log (2 / u)) ≤ |A2| * (C * u * Real.log (2 / u)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hCu hLnn)
        have e2 : A1 * (C * u) ≤ |A1| * (C * u) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hCu
        have e3 : |A1| * (C * u) ≤ |A1| * (C * u) * (2 * Real.log (2 / u)) :=
          le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) hCu) hL
        linarith
theorem smooth_sum_log_coprime : ∃ A : ℝ, ∀ (F : ℝ → ℝ) (C : ℝ), TameBy F C →
    ∀ d : ℕ, 1 ≤ d → ∀ u : ℝ, 0 < u → (d : ℝ) * u ≤ 1 →
      |(∑' j : ℕ, if Nat.Coprime j d then F (j * u) * Real.log j else 0)
          - (φ d : ℝ) / d * ((mom1 F - kapF F * Real.log u) / u)|
        ≤ A * C * u * (∑ e ∈ d.divisors, (e : ℝ)) * Real.log (2 / u) := by
  obtain ⟨Aa, hAa⟩ := smooth_sum
  obtain ⟨Ac, hAc⟩ := smooth_sum_log
  refine ⟨|Aa| + |Ac|, fun F C hF d hd u hu hdu => ?_⟩
  have hC := hF.nonneg
  have hd0 : d ≠ 0 := by omega
  have hsum0 : Summable (fun m : ℕ => F (m * u) * Real.log m) :=
    hF.summable_mul hu (a := fun m : ℕ => Real.log m) (B := 1) SM2.abs_log_nat_le
  have hsplit := SM2.tsum_coprime_eq hsum0 hd0
  have hper : ∀ e ∈ d.divisors,
      |(∑' j : ℕ, F (((e * j : ℕ) : ℝ) * u) * Real.log ((e * j : ℕ) : ℝ))
          - (mom1 F - kapF F * Real.log u) / ((e : ℝ) * u)|
        ≤ (|Aa| + |Ac|) * C * u * e * Real.log (2 / u) := by
    intro e he
    have he1 : (1 : ℝ) ≤ e := by exact_mod_cast Nat.pos_of_mem_divisors he
    have he0 : (0 : ℝ) < e := lt_of_lt_of_le one_pos he1
    have hed : (e : ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors he)
    have hv : 0 < (e : ℝ) * u := mul_pos he0 hu
    have hv1 : (e : ℝ) * u ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hed hu.le) hdu
    have hterm : ∀ j : ℕ, F (((e * j : ℕ) : ℝ) * u) * Real.log ((e * j : ℕ) : ℝ)
        = Real.log e * F (j * ((e : ℝ) * u)) + F (j * ((e : ℝ) * u)) * Real.log j := by
      intro j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [hF.zero]
      · have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
        have e1 : ((e * j : ℕ) : ℝ) * u = j * ((e : ℝ) * u) := by
          push_cast
          ring
        rw [e1, Nat.cast_mul, Real.log_mul he0.ne' hj0]
        ring
    have hs0 : Summable (fun j : ℕ => F (j * ((e : ℝ) * u))) := by
      have h := hF.summable_mul hv (a := fun _ : ℕ => (1 : ℝ)) (B := 1) (fun m => by
        have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        rw [abs_one]
        nlinarith)
      simpa using h
    have hs1 : Summable (fun j : ℕ => F (j * ((e : ℝ) * u)) * Real.log j) :=
      hF.summable_mul hv (a := fun m : ℕ => Real.log m) (B := 1) SM2.abs_log_nat_le
    have htsum : (∑' j : ℕ, F (((e * j : ℕ) : ℝ) * u) * Real.log ((e * j : ℕ) : ℝ))
        = Real.log e * ∑' j : ℕ, F (j * ((e : ℝ) * u))
          + ∑' j : ℕ, F (j * ((e : ℝ) * u)) * Real.log j := by
      rw [tsum_congr hterm, Summable.tsum_add (hs0.mul_left _) hs1, tsum_mul_left]
    have ha := hAa F C hF ((e : ℝ) * u) hv
    have hc := hAc F C hF ((e : ℝ) * u) hv hv1
    have hle0 : 0 ≤ Real.log e := Real.log_nonneg he1
    have hleL : Real.log e ≤ Real.log (2 / u) := by
      apply Real.log_le_log he0
      rw [le_div_iff₀ hu]
      linarith
    have hLv0 : 0 ≤ Real.log (2 / ((e : ℝ) * u)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hv]
      linarith
    have hLvL : Real.log (2 / ((e : ℝ) * u)) ≤ Real.log (2 / u) := by
      apply Real.log_le_log (by positivity)
      apply div_le_div_of_nonneg_left (by norm_num) hu
      nlinarith
    have hCv : 0 ≤ C * ((e : ℝ) * u) := mul_nonneg hC hv.le
    have ha' : |∑' j : ℕ, F (j * ((e : ℝ) * u)) - kapF F / ((e : ℝ) * u)|
        ≤ |Aa| * (C * ((e : ℝ) * u)) := by
      have hmin0 : 0 ≤ min ((e : ℝ) * u) (1 / ((e : ℝ) * u)) := le_min hv.le (by positivity)
      calc |∑' j : ℕ, F (j * ((e : ℝ) * u)) - kapF F / ((e : ℝ) * u)|
          ≤ Aa * C * min ((e : ℝ) * u) (1 / ((e : ℝ) * u)) := ha
        _ ≤ |Aa| * C * min ((e : ℝ) * u) (1 / ((e : ℝ) * u)) := by
            apply mul_le_mul_of_nonneg_right _ hmin0
            exact mul_le_mul_of_nonneg_right (le_abs_self _) hC
        _ ≤ |Aa| * C * ((e : ℝ) * u) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (abs_nonneg _) hC)
        _ = |Aa| * (C * ((e : ℝ) * u)) := by ring
    have hc' : |∑' j : ℕ, F (j * ((e : ℝ) * u)) * Real.log j
          - (mom1 F - kapF F * Real.log ((e : ℝ) * u)) / ((e : ℝ) * u)|
        ≤ |Ac| * (C * ((e : ℝ) * u)) * Real.log (2 / u) := by
      calc |∑' j : ℕ, F (j * ((e : ℝ) * u)) * Real.log j
            - (mom1 F - kapF F * Real.log ((e : ℝ) * u)) / ((e : ℝ) * u)|
          ≤ Ac * C * ((e : ℝ) * u) * Real.log (2 / ((e : ℝ) * u)) := hc
        _ = Ac * ((C * ((e : ℝ) * u)) * Real.log (2 / ((e : ℝ) * u))) := by ring
        _ ≤ |Ac| * ((C * ((e : ℝ) * u)) * Real.log (2 / ((e : ℝ) * u))) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hCv hLv0)
        _ ≤ |Ac| * ((C * ((e : ℝ) * u)) * Real.log (2 / u)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLvL hCv) (abs_nonneg _)
        _ = |Ac| * (C * ((e : ℝ) * u)) * Real.log (2 / u) := by ring
    have hid : (∑' j : ℕ, F (((e * j : ℕ) : ℝ) * u) * Real.log ((e * j : ℕ) : ℝ))
          - (mom1 F - kapF F * Real.log u) / ((e : ℝ) * u)
        = Real.log e * (∑' j : ℕ, F (j * ((e : ℝ) * u)) - kapF F / ((e : ℝ) * u))
          + (∑' j : ℕ, F (j * ((e : ℝ) * u)) * Real.log j
            - (mom1 F - kapF F * Real.log ((e : ℝ) * u)) / ((e : ℝ) * u)) := by
      rw [htsum, Real.log_mul he0.ne' hu.ne']
      generalize (∑' j : ℕ, F (j * ((e : ℝ) * u))) = S0
      generalize (∑' j : ℕ, F (j * ((e : ℝ) * u)) * Real.log j) = S1
      field_simp
      ring
    rw [hid]
    calc |Real.log e * (∑' j : ℕ, F (j * ((e : ℝ) * u)) - kapF F / ((e : ℝ) * u))
          + (∑' j : ℕ, F (j * ((e : ℝ) * u)) * Real.log j
            - (mom1 F - kapF F * Real.log ((e : ℝ) * u)) / ((e : ℝ) * u))|
        ≤ |Real.log e * (∑' j : ℕ, F (j * ((e : ℝ) * u)) - kapF F / ((e : ℝ) * u))|
          + |∑' j : ℕ, F (j * ((e : ℝ) * u)) * Real.log j
            - (mom1 F - kapF F * Real.log ((e : ℝ) * u)) / ((e : ℝ) * u)| := abs_add_le _ _
      _ ≤ Real.log (2 / u) * (|Aa| * (C * ((e : ℝ) * u)))
          + |Ac| * (C * ((e : ℝ) * u)) * Real.log (2 / u) := by
          apply add_le_add _ hc'
          rw [abs_mul, abs_of_nonneg hle0]
          exact mul_le_mul hleL ha' (abs_nonneg _) (le_trans hle0 hleL)
      _ = (|Aa| + |Ac|) * C * u * e * Real.log (2 / u) := by ring
  have hmain : (φ d : ℝ) / d * ((mom1 F - kapF F * Real.log u) / u)
      = ∑ e ∈ d.divisors, (μ e : ℝ) * ((mom1 F - kapF F * Real.log u) / ((e : ℝ) * u)) := by
    rw [← SM2.sum_divisors_moebius_div hd0, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
    field_simp
  rw [hsplit, hmain, ← Finset.sum_sub_distrib]
  calc |∑ e ∈ d.divisors, ((μ e : ℝ) * ∑' j : ℕ, F (((e * j : ℕ) : ℝ) * u)
          * Real.log ((e * j : ℕ) : ℝ)
        - (μ e : ℝ) * ((mom1 F - kapF F * Real.log u) / ((e : ℝ) * u)))|
      ≤ ∑ e ∈ d.divisors, |(μ e : ℝ) * ∑' j : ℕ, F (((e * j : ℕ) : ℝ) * u)
          * Real.log ((e * j : ℕ) : ℝ)
        - (μ e : ℝ) * ((mom1 F - kapF F * Real.log u) / ((e : ℝ) * u))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ d.divisors, (|Aa| + |Ac|) * C * u * e * Real.log (2 / u) := by
        apply Finset.sum_le_sum
        intro e he
        rw [← mul_sub, abs_mul]
        have hmu : |(μ e : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        calc |(μ e : ℝ)| * |(∑' j : ℕ, F (((e * j : ℕ) : ℝ) * u) * Real.log ((e * j : ℕ) : ℝ))
              - (mom1 F - kapF F * Real.log u) / ((e : ℝ) * u)|
            ≤ 1 * ((|Aa| + |Ac|) * C * u * e * Real.log (2 / u)) :=
              mul_le_mul hmu (hper e he) (abs_nonneg _) zero_le_one
          _ = (|Aa| + |Ac|) * C * u * e * Real.log (2 / u) := one_mul _
    _ = (|Aa| + |Ac|) * C * u * (∑ e ∈ d.divisors, (e : ℝ)) * Real.log (2 / u) := by
        rw [Finset.mul_sum, Finset.sum_mul]
end BHB.MT
end
end Src_BHB_MainT1_CommonSmoothLog
section Src_BHB_MainT1_SumsMAux1
open scoped BigOperators ArithmeticFunction Nat Real
noncomputable section
namespace BHB.MT.SU
def divFiberEquiv (m : ℕ) (hm : m ≠ 0) :
    ((fun p : ℕ × ℕ => (p.2 + 1) * p.1) ⁻¹' {m}) ≃ {n // n ∈ m.divisors} where
  toFun b := ⟨b.1.1, by
    have h : (b.1.2 + 1) * b.1.1 = m := b.2
    rw [Nat.mem_divisors]
    exact ⟨⟨b.1.2 + 1, h.symm.trans (mul_comm _ _)⟩, hm⟩⟩
  invFun n := ⟨(n.1, m / n.1 - 1), by
    have hn := Nat.mem_divisors.mp n.2
    have hpos : 0 < m / n.1 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hn.1)
        (Nat.pos_of_dvd_of_pos hn.1 (Nat.pos_of_ne_zero hm))
    change (m / n.1 - 1 + 1) * n.1 = m
    rw [Nat.sub_add_cancel hpos, Nat.div_mul_cancel hn.1]⟩
  left_inv b := by
    obtain ⟨⟨n, i⟩, h⟩ := b
    have h : (i + 1) * n = m := h
    have hb1 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, mul_zero] at h; exact absurd h.symm hm
      · exact h0
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change m / n - 1 = i
      subst h
      rw [Nat.mul_div_cancel _ hb1, Nat.add_sub_cancel]
  right_inv n := rfl
theorem tsum_divisors_mul {c W : ℕ → ℝ} (hc0 : c 0 = 0)
    (hs : Summable (fun p : ℕ × ℕ => |c p.1| * |W ((p.2 + 1) * p.1)|)) :
    Summable (fun n : ℕ => c n * ∑' i : ℕ, W ((i + 1) * n)) ∧
    ∑' m : ℕ, (∑ n ∈ m.divisors, c n) * W m = ∑' n : ℕ, c n * ∑' i : ℕ, W ((i + 1) * n) := by
  set f : ℕ × ℕ → ℝ := fun p => c p.1 * W ((p.2 + 1) * p.1) with hf
  have hfs : Summable f := by
    apply Summable.of_norm
    refine hs.congr fun p => ?_
    rw [hf, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsum : Summable (fun n : ℕ => c n * ∑' i : ℕ, W ((i + 1) * n)) := by
    refine hfs.prod.congr fun n => ?_
    rw [← tsum_mul_left]
  refine ⟨hsum, ?_⟩
  have h1 : ∑' n : ℕ, c n * ∑' i : ℕ, W ((i + 1) * n) = ∑' p : ℕ × ℕ, f p := by
    rw [hfs.tsum_prod]
    refine tsum_congr fun n => ?_
    rw [← tsum_mul_left]
  rw [h1]
  have h2 := hfs.hasSum.tsum_fiberwise (fun p : ℕ × ℕ => (p.2 + 1) * p.1)
  rw [← h2.tsum_eq]
  refine tsum_congr fun m => ?_
  by_cases hm : m = 0
  · subst hm
    rw [Nat.divisors_zero, Finset.sum_empty, zero_mul]
    symm
    convert tsum_zero with b
    have h : (b.1.2 + 1) * b.1.1 = 0 := b.2
    have h0 : b.1.1 = 0 := by
      rcases Nat.mul_eq_zero.mp h with h | h
      · omega
      · exact h
    rw [hf]
    simp only
    rw [h0, hc0, zero_mul]
  · have h3 : ∀ b : ((fun p : ℕ × ℕ => (p.2 + 1) * p.1) ⁻¹' {m}), f b.1 = c b.1.1 * W m := by
      intro b
      have h : (b.1.2 + 1) * b.1.1 = m := b.2
      rw [hf]
      simp only
      rw [h]
    rw [tsum_congr h3, tsum_mul_right]
    congr 1
    rw [← Finset.tsum_subtype m.divisors c]
    exact ((divFiberEquiv m hm).tsum_eq (fun n : {n // n ∈ m.divisors} => c n.1)).symm
theorem summable_pair {c W : ℕ → ℝ} {C u : ℝ} (hu : 0 < u) (hc : ∀ n : ℕ, |c n| ≤ (n : ℝ) ^ 2)
    (hW : ∀ m : ℕ, |W m| ≤ C / (1 + (m : ℝ) * u) ^ 4) :
    Summable (fun p : ℕ × ℕ => |c p.1| * |W ((p.2 + 1) * p.1)|) := by
  have hC : 0 ≤ C := by
    have h := hW 0
    have h1 : C / (1 + ((0 : ℕ) : ℝ) * u) ^ 4 = C := by norm_num
    rw [h1] at h
    exact le_trans (abs_nonneg _) h
  have hf : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hg : Summable (fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).mpr hf
    refine h.congr fun i => ?_
    push_cast
    rfl
  have hfg := (hf.mul_of_nonneg hg (fun n => by positivity) (fun i => by positivity)).mul_left
    (C / u ^ 4)
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) hfg
  obtain ⟨n, i⟩ := p
  simp only
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have hc0 : |c n| = 0 := by
      have h := hc n
      rw [h0] at h ⊢
      have h' : |c 0| ≤ 0 := by simpa using h
      exact le_antisymm h' (abs_nonneg _)
    rw [hc0, zero_mul]
    positivity
  · have hn : (0 : ℝ) < n := by exact_mod_cast h0
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hx : 0 < ((i : ℝ) + 1) * n * u := by positivity
    have h1 : |W ((i + 1) * n)| ≤ C / (((i : ℝ) + 1) * n * u) ^ 4 := by
      refine le_trans (hW _) ?_
      apply div_le_div_of_nonneg_left hC (by positivity)
      push_cast
      apply pow_le_pow_left₀ hx.le
      linarith
    have h2 : |c n| * |W ((i + 1) * n)| ≤ (n : ℝ) ^ 2 * (C / (((i : ℝ) + 1) * n * u) ^ 4) :=
      mul_le_mul (hc n) h1 (abs_nonneg _) (by positivity)
    refine le_trans h2 ?_
    have h3 : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith
      nlinarith
    have e : (n : ℝ) ^ 2 * (C / (((i : ℝ) + 1) * n * u) ^ 4)
        = C / u ^ 4 * (1 / (n : ℝ) ^ 2 * (1 / ((i : ℝ) + 1) ^ 2)) * (1 / ((i : ℝ) + 1) ^ 2) := by
      field_simp
    rw [e]
    have h4 : 1 / ((i : ℝ) + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact h3
    have h5 : 0 ≤ C / u ^ 4 * (1 / (n : ℝ) ^ 2 * (1 / ((i : ℝ) + 1) ^ 2)) := by positivity
    calc C / u ^ 4 * (1 / (n : ℝ) ^ 2 * (1 / ((i : ℝ) + 1) ^ 2)) * (1 / ((i : ℝ) + 1) ^ 2)
        ≤ C / u ^ 4 * (1 / (n : ℝ) ^ 2 * (1 / ((i : ℝ) + 1) ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left h4 h5
      _ = C / u ^ 4 * (1 / (n : ℝ) ^ 2 * (1 / ((i : ℝ) + 1) ^ 2)) := mul_one _
open scoped Classical in
def powInd (p n : ℕ) : ℝ := if ∃ a : ℕ, n = p ^ (a + 1) then 1 else 0
theorem powInd_pow (p a : ℕ) : powInd p (p ^ (a + 1)) = 1 := by
  unfold powInd
  exact if_pos ⟨a, rfl⟩
theorem powInd_of_not {p n : ℕ} (h : ¬ ∃ a : ℕ, n = p ^ (a + 1)) : powInd p n = 0 := by
  unfold powInd
  exact if_neg h
theorem abs_powInd_le {p : ℕ} (hp : 0 < p) (n : ℕ) : |powInd p n| ≤ (n : ℝ) ^ 2 := by
  by_cases h : ∃ a : ℕ, n = p ^ (a + 1)
  · obtain ⟨a, rfl⟩ := h
    rw [powInd_pow, abs_one]
    have h1 : (1 : ℝ) ≤ ((p ^ (a + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hp
    nlinarith
  · rw [powInd_of_not h, abs_zero]
    positivity
theorem pow_succ_injective {p : ℕ} (hp : 2 ≤ p) : Function.Injective (fun a : ℕ => p ^ (a + 1)) := by
  intro a b hab
  have := Nat.pow_right_injective hp hab
  omega
open scoped Classical in
theorem sum_divisors_powInd {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∑ n ∈ m.divisors, powInd p n = (padicValNat p m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    simp
  have hm : m ≠ 0 := h0.ne'
  have : Fact p.Prime := ⟨hp⟩
  unfold powInd
  rw [Finset.sum_boole, Nat.cast_inj]
  have e : m.divisors.filter (fun n => ∃ a : ℕ, n = p ^ (a + 1))
      = (Finset.range (padicValNat p m)).image (fun a : ℕ => p ^ (a + 1)) := by
    ext n
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hdvd, -⟩, a, rfl⟩
      exact ⟨a, (padicValNat_dvd_iff_le hm).mp hdvd, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨(padicValNat_dvd_iff_le hm).mpr ha, hm⟩, a, rfl⟩
  rw [e, Finset.card_image_of_injective _ (pow_succ_injective hp.two_le), Finset.card_range]
theorem min_le_telescope {x x' x'' : ℝ} (hx' : 0 < x') (h1 : 2 * x' ≤ x) (h2 : 2 * x ≤ x'') :
    min x (1 / x) ≤ 2 * (min x 1 - min x' 1) + 2 * (min (1 / x) 1 - min (1 / x'') 1) := by
  have hx : 0 < x := by linarith
  have hx'' : 0 < x'' := by linarith
  rcases le_total x 1 with h | h
  · have a1 : min x 1 = x := min_eq_left h
    have a2 : min x' 1 ≤ x / 2 := le_trans (min_le_left _ _) (by linarith)
    have a3 : min (1 / x'') 1 ≤ min (1 / x) 1 := by
      apply min_le_min _ le_rfl
      exact one_div_le_one_div_of_le hx (by linarith)
    have a4 : min x (1 / x) ≤ x := min_le_left _ _
    rw [a1]
    linarith
  · have a1 : min (1 / x) 1 = 1 / x := by
      apply min_eq_left
      rw [div_le_one hx]
      exact h
    have a2 : min (1 / x'') 1 ≤ 1 / x / 2 := by
      refine le_trans (min_le_left _ _) ?_
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have a3 : min x' 1 ≤ min x 1 := min_le_min (by linarith) le_rfl
    have a4 : min x (1 / x) ≤ 1 / x := min_le_right _ _
    rw [a1]
    linarith
theorem sum_range_min_le {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (h2 : ∀ n, 2 * b n ≤ b (n + 1)) (N : ℕ) :
    ∑ i ∈ Finset.range N, min (b (i + 1)) (1 / b (i + 1)) ≤ 4 := by
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range N, min (b (i + 1)) (1 / b (i + 1))
      ≤ 2 * (min (b N) 1 - min (b 0) 1) + 2 * (min (1 / b 1) 1 - min (1 / b (N + 1)) 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h := min_le_telescope (hb N) (h2 N) (h2 (N + 1))
      linarith
  have h := key N
  have a1 : min (b N) 1 ≤ 1 := min_le_right _ _
  have a2 : 0 ≤ min (b 0) 1 := le_min (hb 0).le zero_le_one
  have a3 : min (1 / b 1) 1 ≤ 1 := min_le_right _ _
  have a4 : 0 ≤ min (1 / b (N + 1)) 1 := le_min (by have := hb (N + 1); positivity) zero_le_one
  linarith
end BHB.MT.SU
end
end Src_BHB_MainT1_SumsMAux1
section Src_BHB_MainT1_SumsM
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.MT
def Gk (w : Weight) (k : ℕ) (u : ℝ) : ℝ :=
  ∑' j : ℕ, if Nat.Coprime j k then Hsym w.h ((j : ℝ) * u) else 0
theorem inv_Xk {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) : 2 * π / ((k : ℝ) * T) = 1 / Xk T k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold Xk
  field_simp
theorem S0_eq_Gk (w : Weight) (T : ℝ) (k : ℕ) : S0 w T k = Gk w k (2 * π / ((k : ℝ) * T)) := by
  unfold S0 Gk
  refine tsum_congr fun m => ?_
  rw [Hk_eq]
theorem S0_asymp (w : Weight) : ∃ C : ℝ, ∀ T : ℝ, 0 < T → ∀ k : ℕ, 1 ≤ k →
    |S0 w T k - (φ k : ℝ) / k * w.kap1 * Xk T k| ≤ C * k := by
  obtain ⟨A, hA⟩ := smooth_sum_coprime'
  obtain ⟨CH, hH⟩ := tameBy_Hsym w
  refine ⟨|A * CH|, fun T hT k hk => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hu : 0 < 2 * π / ((k : ℝ) * T) := by positivity
  have h := hA (Hsym w.h) CH hH k hk _ hu
  rw [kapF_Hsym] at h
  rw [S0_eq_Gk]
  unfold Gk
  have e : (φ k : ℝ) / k * w.kap1 / (2 * π / ((k : ℝ) * T)) = (φ k : ℝ) / k * w.kap1 * Xk T k := by
    unfold Xk
    field_simp
  rw [e] at h
  refine le_trans h ?_
  have hcard : ((k.divisors.card : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.card_divisors_le_self k
  calc A * CH * k.divisors.card ≤ |A * CH| * k.divisors.card :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |A * CH| * k := mul_le_mul_of_nonneg_left hcard (abs_nonneg _)
namespace SU
def Wk (w : Weight) (k : ℕ) (u : ℝ) (m : ℕ) : ℝ :=
  if Nat.Coprime m k then Hsym w.h ((m : ℝ) * u) else 0
theorem abs_Wk_le (w : Weight) {CH : ℝ} (hH : TameBy (Hsym w.h) CH) (k : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (m : ℕ) : |Wk w k u m| ≤ CH / (1 + (m : ℝ) * u) ^ 4 := by
  unfold Wk
  split_ifs
  · exact hH.abs_le (by positivity)
  · rw [abs_zero]
    have := hH.nonneg
    positivity
theorem summable_pair_Wk (w : Weight) {CH : ℝ} (hH : TameBy (Hsym w.h) CH) (k : ℕ) {u : ℝ}
    (hu : 0 < u) {c : ℕ → ℝ} (hc : ∀ n : ℕ, |c n| ≤ (n : ℝ) ^ 2) :
    Summable (fun p : ℕ × ℕ => |c p.1| * |Wk w k u ((p.2 + 1) * p.1)|) :=
  summable_pair hu hc (abs_Wk_le w hH k hu.le)
theorem one_le_one_add_sq (m : ℕ) : (1 : ℝ) ≤ 1 * (1 + (m : ℝ)) ^ 2 := by
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith
theorem summable_abs_H (w : Weight) {CH : ℝ} (hH : TameBy (Hsym w.h) CH) {v : ℝ} (hv : 0 < v) :
    Summable (fun j : ℕ => |Hsym w.h ((j : ℝ) * v)|) := by
  have h := hH.summable_mul hv (a := fun _ : ℕ => (1 : ℝ)) (B := 1) (fun m => by
    rw [abs_one]
    exact one_le_one_add_sq m)
  refine h.abs.congr fun j => ?_
  rw [mul_one]
theorem summable_Gk (w : Weight) {CH : ℝ} (hH : TameBy (Hsym w.h) CH) (k : ℕ) {v : ℝ}
    (hv : 0 < v) :
    Summable (fun j : ℕ => if Nat.Coprime j k then Hsym w.h ((j : ℝ) * v) else 0) := by
  refine Summable.of_norm_bounded (summable_abs_H w hH hv) (fun j => ?_)
  split_ifs
  · rw [Real.norm_eq_abs]
  · rw [norm_zero]
    exact abs_nonneg _
theorem Gk_eq_succ (w : Weight) {CH : ℝ} (hH : TameBy (Hsym w.h) CH) (k : ℕ) {v : ℝ}
    (hv : 0 < v) :
    Gk w k v = ∑' i : ℕ, if Nat.Coprime (i + 1) k then Hsym w.h (((i : ℝ) + 1) * v) else 0 := by
  unfold Gk
  rw [(summable_Gk w hH k hv).tsum_eq_zero_add]
  have h0 : (if Nat.Coprime 0 k then Hsym w.h (((0 : ℕ) : ℝ) * v) else 0) = 0 := by
    rw [Nat.cast_zero, zero_mul, Hsym_zero]
    simp
  rw [h0, zero_add]
  refine tsum_congr fun i => ?_
  push_cast
  rfl
theorem abs_Gk_le (w : Weight) {CH : ℝ} (hH : TameBy (Hsym w.h) CH) (k : ℕ) {v : ℝ}
    (hv : 1 ≤ v) : |Gk w k v| ≤ 2 * CH / v ^ 2 := by
  have hv0 : 0 < v := by linarith
  unfold Gk
  rw [← Real.norm_eq_abs]
  refine le_trans (tsum_of_norm_bounded (summable_abs_H w hH hv0).hasSum (fun j => ?_))
    (hH.tsum_abs_le hv)
  split_ifs
  · rw [Real.norm_eq_abs]
  · rw [norm_zero]
    exact abs_nonneg _
theorem tsum_Wk_mul (w : Weight) {CH : ℝ} (hH : TameBy (Hsym w.h) CH) {k n : ℕ} (hn : 1 ≤ n)
    (hc : Nat.Coprime n k) {u : ℝ} (hu : 0 < u) :
    ∑' i : ℕ, Wk w k u ((i + 1) * n) = Gk w k ((n : ℝ) * u) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Gk_eq_succ w hH k (mul_pos hn0 hu)]
  refine tsum_congr fun i => ?_
  unfold Wk
  have e : Nat.Coprime ((i + 1) * n) k ↔ Nat.Coprime (i + 1) k := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩
  have e2 : (((i + 1) * n : ℕ) : ℝ) * u = ((i : ℝ) + 1) * ((n : ℝ) * u) := by
    push_cast
    ring
  rw [e2]
  exact if_congr e rfl rfl
theorem tsum_Wk_mul_of_not_coprime (w : Weight) {k n : ℕ} (hc : ¬ Nat.Coprime n k) (u : ℝ) :
    ∑' i : ℕ, Wk w k u ((i + 1) * n) = 0 := by
  have h : ∀ i : ℕ, Wk w k u ((i + 1) * n) = 0 := by
    intro i
    unfold Wk
    rw [if_neg]
    intro h
    exact hc (Nat.coprime_mul_iff_left.mp h).2
  rw [tsum_congr h, tsum_zero]
theorem scale_facts {T : ℝ} (hT : 2 * π ≤ T) {k : ℕ} (hk : 1 ≤ k) (hkT : (k : ℝ) ≤ T) :
    1 ≤ Xk T k ∧ 0 ≤ Real.log (2 * Xk T k) ∧ Real.log (2 * Xk T k) ≤ 2 * Real.log T ∧
      0 ≤ Real.log (Xk T k) ∧ Real.log (Xk T k) ≤ 2 * Real.log T := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hT0 : 0 < T := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hX1 : 1 ≤ Xk T k := by
    unfold Xk
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h2X : 2 * Xk T k ≤ T ^ 2 := by
    unfold Xk
    have e : 2 * ((k : ℝ) * T / (2 * π)) = (k : ℝ) * T / π := by
      field_simp
    rw [e, div_le_iff₀ hπ]
    nlinarith
  have hlog : Real.log (2 * Xk T k) ≤ 2 * Real.log T := by
    have h := Real.log_le_log (by linarith) h2X
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hlogX : Real.log (Xk T k) ≤ Real.log (2 * Xk T k) :=
    Real.log_le_log (by linarith) (by linarith)
  exact ⟨hX1, Real.log_nonneg (by linarith), hlog, Real.log_nonneg hX1, by linarith⟩
end SU
theorem S1_asymp (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ T →
    |S1 w T k - (φ k : ℝ) / k * Xk T k * (w.kap1 * Real.log (Xk T k) + mom1 (Hsym w.h))|
      ≤ C * k := by
  obtain ⟨A, hA⟩ := smooth_sum_log_coprime
  obtain ⟨CH, hH⟩ := tameBy_Hsym w
  refine ⟨4 * π * |A * CH|, 2 * π, fun T hT k hk hkT => ?_⟩
  have hπ := Real.pi_pos
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hX1, hl0, hl2, -, -⟩ := SU.scale_facts hT hk hkT
  have hX : 0 < Xk T k := Xk_pos hT0 hk
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = 2 * π / ((k : ℝ) * T) := ⟨_, rfl⟩
  have hu : 0 < u := by
    rw [hu_def]
    positivity
  have huX : u = 1 / Xk T k := by
    rw [hu_def]
    exact inv_Xk hT0 hk
  have hdu : (k : ℝ) * u ≤ 1 := by
    have e : (k : ℝ) * u = 2 * π / T := by
      rw [hu_def]
      field_simp
    rw [e, div_le_one hT0]
    exact hT
  have h := hA (Hsym w.h) CH hH k hk u hu hdu
  have hS : S1 w T k
      = ∑' j : ℕ, if Nat.Coprime j k then Hsym w.h ((j : ℝ) * u) * Real.log j else 0 := by
    unfold S1
    refine tsum_congr fun m => ?_
    rw [Hk_eq, hu_def]
  have hmain : (φ k : ℝ) / k * ((mom1 (Hsym w.h) - kapF (Hsym w.h) * Real.log u) / u)
      = (φ k : ℝ) / k * Xk T k * (w.kap1 * Real.log (Xk T k) + mom1 (Hsym w.h)) := by
    rw [kapF_Hsym, huX, Real.log_div one_ne_zero hX.ne', Real.log_one]
    field_simp
    ring
  rw [hS]
  rw [hmain] at h
  refine le_trans h ?_
  have hσ : ∑ e ∈ k.divisors, (e : ℝ) ≤ (k : ℝ) * k := by
    calc ∑ e ∈ k.divisors, (e : ℝ) ≤ ∑ _e ∈ k.divisors, (k : ℝ) :=
          Finset.sum_le_sum fun e he => by exact_mod_cast Nat.divisor_le he
      _ = (k.divisors.card : ℝ) * (k : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * k :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self k) hk0.le
  have hσ0 : 0 ≤ ∑ e ∈ k.divisors, (e : ℝ) := Finset.sum_nonneg fun e _ => Nat.cast_nonneg e
  have h2u : 2 / u = 2 * Xk T k := by
    rw [huX]
    field_simp
  rw [h2u]
  have hlogT : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT0).trans (by linarith)
  have hlog : Real.log (2 * Xk T k) ≤ 2 * T := by linarith
  have huk : u * ((k : ℝ) * k) * (2 * T) = 4 * π * k := by
    rw [hu_def]
    field_simp
    ring
  calc A * CH * u * (∑ e ∈ k.divisors, (e : ℝ)) * Real.log (2 * Xk T k)
      = (A * CH) * (u * (∑ e ∈ k.divisors, (e : ℝ)) * Real.log (2 * Xk T k)) := by ring
    _ ≤ |A * CH| * (u * (∑ e ∈ k.divisors, (e : ℝ)) * Real.log (2 * Xk T k)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (mul_nonneg hu.le hσ0) hl0)
    _ ≤ |A * CH| * (u * ((k : ℝ) * k) * (2 * T)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hσ hu.le) hlog hl0
          (mul_nonneg hu.le (by positivity))
    _ = 4 * π * |A * CH| * k := by
        rw [huk]
        ring
theorem Sp_eq_tsum (w : Weight) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) {p : ℕ} (hp : p.Prime)
    (hpk : ¬ p ∣ k) :
    Summable (fun i : ℕ => Gk w k ((p : ℝ) ^ (i + 1) * (2 * π / ((k : ℝ) * T)))) ∧
    Sp w T k p = ∑' i : ℕ, Gk w k ((p : ℝ) ^ (i + 1) * (2 * π / ((k : ℝ) * T))) := by
  obtain ⟨CH, hH⟩ := tameBy_Hsym w
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = 2 * π / ((k : ℝ) * T) := ⟨_, rfl⟩
  have hu : 0 < u := by
    rw [hu_def]
    positivity
  rw [← hu_def]
  have hc0 : SU.powInd p 0 = 0 := by
    apply SU.powInd_of_not
    rintro ⟨a, ha⟩
    exact (pow_pos hp.pos (a + 1)).ne ha
  obtain ⟨hsum, heq⟩ := SU.tsum_divisors_mul hc0
    (SU.summable_pair_Wk w hH k hu (SU.abs_powInd_le hp.pos))
  have hinj := SU.pow_succ_injective hp.two_le
  have hpc : ∀ a : ℕ, Nat.Coprime (p ^ (a + 1)) k := fun a =>
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpk)
  have hterm : ∀ a : ℕ,
      SU.powInd p (p ^ (a + 1)) * ∑' i : ℕ, SU.Wk w k u ((i + 1) * p ^ (a + 1))
        = Gk w k ((p : ℝ) ^ (a + 1) * u) := by
    intro a
    rw [SU.powInd_pow, one_mul, SU.tsum_Wk_mul w hH (Nat.one_le_pow _ _ hp.pos) (hpc a) hu]
    push_cast
    rfl
  constructor
  · exact (hsum.comp_injective hinj).congr hterm
  · have h1 : Sp w T k p = ∑' m : ℕ, (∑ n ∈ m.divisors, SU.powInd p n) * SU.Wk w k u m := by
      unfold Sp
      refine tsum_congr fun m => ?_
      rw [SU.sum_divisors_powInd hp m]
      unfold SU.Wk
      rw [Hk_eq, hu_def]
      split_ifs
      · ring
      · ring
    rw [h1, heq, ← tsum_congr hterm]
    refine (hinj.tsum_eq (f := fun n : ℕ =>
      SU.powInd p n * ∑' i : ℕ, SU.Wk w k u ((i + 1) * n)) ?_).symm
    intro n hn
    rw [Function.mem_support] at hn
    by_contra hr
    apply hn
    have h0 : SU.powInd p n = 0 := by
      apply SU.powInd_of_not
      rintro ⟨a, rfl⟩
      exact hr ⟨a, rfl⟩
    rw [h0, zero_mul]
theorem tsum_min_geometric_le {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun i : ℕ => min (a * (p : ℝ) ^ (i + 1)) (1 / (a * (p : ℝ) ^ (i + 1)))) ∧
    ∑' i : ℕ, min (a * (p : ℝ) ^ (i + 1)) (1 / (a * (p : ℝ) ^ (i + 1))) ≤ 4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hbpos : ∀ n : ℕ, 0 < a * (p : ℝ) ^ n := fun n => by positivity
  have hb2 : ∀ n : ℕ, 2 * (a * (p : ℝ) ^ n) ≤ a * (p : ℝ) ^ (n + 1) := by
    intro n
    rw [pow_succ]
    have := hbpos n
    nlinarith
  have hpart := SU.sum_range_min_le (b := fun n : ℕ => a * (p : ℝ) ^ n) hbpos hb2
  have hnn : ∀ i : ℕ, 0 ≤ min (a * (p : ℝ) ^ (i + 1)) (1 / (a * (p : ℝ) ^ (i + 1))) := fun i =>
    le_min (by positivity) (by positivity)
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩
theorem Sp_asymp (w : Weight) : ∃ C : ℝ, ∀ T : ℝ, 0 < T → ∀ k : ℕ, 1 ≤ k → ∀ p : ℕ, p.Prime →
    ¬ p ∣ k → |Sp w T k p - (φ k : ℝ) / k * w.kap1 * Xk T k / ((p : ℝ) - 1)| ≤ C * k := by
  obtain ⟨A, hA⟩ := smooth_sum_coprime
  obtain ⟨CH, hH⟩ := tameBy_Hsym w
  refine ⟨4 * |A * CH|, fun T hT k hk p hp hpk => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  obtain ⟨hsum, heq⟩ := Sp_eq_tsum w hT hk hp hpk
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = 2 * π / ((k : ℝ) * T) := ⟨_, rfl⟩
  have hu : 0 < u := by
    rw [hu_def]
    positivity
  rw [← hu_def] at hsum heq
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (φ k : ℝ) / k * w.kap1 * Xk T k := ⟨_, rfl⟩
  rw [← hM]
  have hgeo : HasSum (fun i : ℕ => M / p * (1 / (p : ℝ)) ^ i) (M / ((p : ℝ) - 1)) := by
    have hr0 : (0 : ℝ) ≤ 1 / p := by positivity
    have hr1 : (1 : ℝ) / p < 1 := by
      rw [div_lt_one hp0]
      linarith
    have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (M / p)
    have e : M / p * (1 - 1 / (p : ℝ))⁻¹ = M / ((p : ℝ) - 1) := by
      have h1 : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p := by
        field_simp
      rw [h1, inv_div]
      field_simp
    rw [e] at h
    exact h
  have hmain : ∀ i : ℕ, (φ k : ℝ) / k * kapF (Hsym w.h) / ((p : ℝ) ^ (i + 1) * u)
      = M / p * (1 / (p : ℝ)) ^ i := by
    intro i
    rw [kapF_Hsym, hM, hu_def]
    unfold Xk
    rw [one_div, inv_pow, pow_succ]
    field_simp
  have hge : ∀ e ∈ k.divisors,
      Summable (fun i : ℕ => min ((e : ℝ) * u * (p : ℝ) ^ (i + 1))
        (1 / ((e : ℝ) * u * (p : ℝ) ^ (i + 1)))) ∧
      ∑' i : ℕ, min ((e : ℝ) * u * (p : ℝ) ^ (i + 1)) (1 / ((e : ℝ) * u * (p : ℝ) ^ (i + 1)))
        ≤ 4 := by
    intro e he
    have he0 : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_mem_divisors he
    exact tsum_min_geometric_le (mul_pos he0 hu) hp.two_le
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun i : ℕ => |A * CH| * ∑ e ∈ k.divisors,
      min ((e : ℝ) * u * (p : ℝ) ^ (i + 1)) (1 / ((e : ℝ) * u * (p : ℝ) ^ (i + 1))) := ⟨_, rfl⟩
  have hgs : Summable g := by
    rw [hg]
    exact (summable_sum fun e he => (hge e he).1).mul_left _
  have hgt : ∑' i : ℕ, g i ≤ 4 * |A * CH| * k := by
    rw [hg, tsum_mul_left, Summable.tsum_finsetSum (fun e he => (hge e he).1)]
    calc |A * CH| * ∑ e ∈ k.divisors, ∑' i : ℕ, min ((e : ℝ) * u * (p : ℝ) ^ (i + 1))
            (1 / ((e : ℝ) * u * (p : ℝ) ^ (i + 1)))
        ≤ |A * CH| * ∑ _e ∈ k.divisors, (4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he => (hge e he).2) (abs_nonneg _)
      _ = |A * CH| * ((k.divisors.card : ℝ) * 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ |A * CH| * ((k : ℝ) * 4) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self k)
            (by norm_num)
      _ = 4 * |A * CH| * k := by ring
  have hterm : ∀ i : ℕ,
      ‖Gk w k ((p : ℝ) ^ (i + 1) * u) - M / p * (1 / (p : ℝ)) ^ i‖ ≤ g i := by
    intro i
    have hui : 0 < (p : ℝ) ^ (i + 1) * u := by positivity
    have h := hA (Hsym w.h) CH hH k hk _ hui
    rw [hmain i] at h
    rw [Real.norm_eq_abs]
    unfold Gk
    refine le_trans h ?_
    have hnn : 0 ≤ ∑ e ∈ k.divisors, min ((e : ℝ) * ((p : ℝ) ^ (i + 1) * u))
        (1 / ((e : ℝ) * ((p : ℝ) ^ (i + 1) * u))) := Finset.sum_nonneg fun e he => by
      have he0 : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_mem_divisors he
      exact le_min (by positivity) (by positivity)
    have e1 : ∑ e ∈ k.divisors, min ((e : ℝ) * ((p : ℝ) ^ (i + 1) * u))
          (1 / ((e : ℝ) * ((p : ℝ) ^ (i + 1) * u)))
        = ∑ e ∈ k.divisors, min ((e : ℝ) * u * (p : ℝ) ^ (i + 1))
          (1 / ((e : ℝ) * u * (p : ℝ) ^ (i + 1))) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [show (e : ℝ) * ((p : ℝ) ^ (i + 1) * u) = (e : ℝ) * u * (p : ℝ) ^ (i + 1) by ring]
    rw [hg]
    simp only
    rw [← e1]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hnn
  have hdiff : Sp w T k p - M / ((p : ℝ) - 1)
      = ∑' i : ℕ, (Gk w k ((p : ℝ) ^ (i + 1) * u) - M / p * (1 / (p : ℝ)) ^ i) := by
    rw [hsum.tsum_sub hgeo.summable, ← heq, hgeo.tsum_eq]
  rw [hdiff, ← Real.norm_eq_abs]
  exact le_trans (tsum_of_norm_bounded hgs.hasSum hterm) hgt
theorem S2_eq_tsum (w : Weight) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ => if Nat.Coprime n k
      then Λ n * Real.log n * Gk w k ((n : ℝ) * (2 * π / ((k : ℝ) * T))) else 0) ∧
    S2 w T k = ∑' n : ℕ, if Nat.Coprime n k
      then Λ n * Real.log n * Gk w k ((n : ℝ) * (2 * π / ((k : ℝ) * T))) else 0 := by
  obtain ⟨CH, hH⟩ := tameBy_Hsym w
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = 2 * π / ((k : ℝ) * T) := ⟨_, rfl⟩
  have hu : 0 < u := by
    rw [hu_def]
    positivity
  rw [← hu_def]
  obtain ⟨c, hc_def⟩ : ∃ c : ℕ → ℝ, c = fun n : ℕ => Λ n * Real.log n := ⟨_, rfl⟩
  have hcn : ∀ n : ℕ, c n = Λ n * Real.log n := fun n => by rw [hc_def]
  have hc0 : c 0 = 0 := by
    rw [hcn]
    simp
  have hcb : ∀ n : ℕ, |c n| ≤ (n : ℝ) ^ 2 := by
    intro n
    have h1 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have h2 : (Λ n : ℝ) ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    have h3 : Real.log n ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        simp
      · have h4 : (0 : ℝ) < n := by exact_mod_cast h0
        linarith [Real.log_le_sub_one_of_pos h4]
    rw [hcn, abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg h1)]
    calc Λ n * Real.log n ≤ Real.log n * Real.log n := mul_le_mul_of_nonneg_right h2 h1
      _ ≤ (n : ℝ) * n := mul_le_mul h3 h3 h1 (Nat.cast_nonneg n)
      _ = (n : ℝ) ^ 2 := by ring
  obtain ⟨hsum, heq⟩ := SU.tsum_divisors_mul hc0 (SU.summable_pair_Wk w hH k hu hcb)
  have hterm : ∀ n : ℕ, c n * ∑' i : ℕ, SU.Wk w k u ((i + 1) * n)
      = if Nat.Coprime n k then Λ n * Real.log n * Gk w k ((n : ℝ) * u) else 0 := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      rw [hc0, zero_mul]
      simp
    · by_cases hc : Nat.Coprime n k
      · rw [if_pos hc, SU.tsum_Wk_mul w hH h0 hc hu, hcn]
      · rw [if_neg hc, SU.tsum_Wk_mul_of_not_coprime w hc u, mul_zero]
  constructor
  · exact hsum.congr hterm
  · have h1 : S2 w T k = ∑' m : ℕ, (∑ n ∈ m.divisors, c n) * SU.Wk w k u m := by
      unfold S2
      refine tsum_congr fun m => ?_
      unfold SU.Wk kap2
      rw [Hk_eq, hu_def, Finset.sum_congr rfl fun n _ => hcn n]
      split_ifs
      · ring
      · ring
    rw [h1, heq]
    exact tsum_congr hterm
theorem S2_head (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ T →
    |∑ n ∈ (Finset.Icc 1 ⌊Xk T k⌋₊).filter (fun n => Nat.Coprime n k),
        Λ n * Real.log n * Gk w k ((n : ℝ) * (2 * π / ((k : ℝ) * T)))
      - (φ k : ℝ) / k * w.kap1 * Xk T k * Real.log (Xk T k) ^ 2 / 2|
      ≤ C * Xk T k * Real.log T * s1 k := by
  obtain ⟨A, hA⟩ := smooth_sum_coprime
  obtain ⟨CH, hH⟩ := tameBy_Hsym w
  obtain ⟨A₁, hA₁⟩ := sum_vonMangoldt_log_div_coprime
  obtain ⟨A₂, hA₂⟩ := sum_vonMangoldt_log_min_le
  refine ⟨2 * |A * CH| * |A₂| + 4 * |w.kap1| * |A₁|, max (2 * π) (Real.exp 1),
    fun T hT k hk hkT => ?_⟩
  have hT2 : 2 * π ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp 1 ≤ T := le_trans (le_max_right _ _) hT
  have hπ := Real.pi_pos
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hX1, hl0, hl2, hlX0, hlX2⟩ := SU.scale_facts hT2 hk hkT
  have hX : 0 < Xk T k := Xk_pos hT0 hk
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = 2 * π / ((k : ℝ) * T) := ⟨_, rfl⟩
  have hu : 0 < u := by
    rw [hu_def]
    positivity
  have huX : u = 1 / Xk T k := by
    rw [hu_def]
    exact inv_Xk hT0 hk
  rw [← hu_def]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (φ k : ℝ) / k * w.kap1 * Xk T k := ⟨_, rfl⟩
  rw [← hM]
  have hs1 : 1 ≤ s1 k := one_le_s1 hk
  have hXL : 0 ≤ Xk T k * Real.log T := mul_nonneg hX.le (by linarith)
  obtain ⟨mm, hmm⟩ : ∃ mm : ℕ → ℕ → ℝ, mm = fun n e : ℕ =>
      min ((n : ℝ) / (Xk T k / e)) (Xk T k / e / n) := ⟨_, rfl⟩
  have hmm0 : ∀ n e : ℕ, 0 ≤ mm n e := by
    intro n e
    rw [hmm]
    exact le_min (by positivity) (by positivity)
  have hΛ0 : ∀ n : ℕ, 0 ≤ Λ n * Real.log n := fun n =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n)
  have hGn : ∀ n : ℕ, 1 ≤ n →
      |Gk w k ((n : ℝ) * u) - M / n| ≤ |A * CH| * ∑ e ∈ k.divisors, mm n e := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h := hA (Hsym w.h) CH hH k hk _ (mul_pos hn0 hu)
    have e1 : (φ k : ℝ) / k * kapF (Hsym w.h) / ((n : ℝ) * u) = M / n := by
      rw [kapF_Hsym, hM, huX]
      field_simp
    have e2 : ∑ e ∈ k.divisors, min ((e : ℝ) * ((n : ℝ) * u)) (1 / ((e : ℝ) * ((n : ℝ) * u)))
        = ∑ e ∈ k.divisors, mm n e := by
      refine Finset.sum_congr rfl fun e he => ?_
      have he0 : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_mem_divisors he
      rw [hmm]
      simp only
      congr 1
      · rw [huX]
        field_simp
      · rw [huX]
        field_simp
    rw [e1, e2] at h
    unfold Gk
    refine le_trans h ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self _)
      (Finset.sum_nonneg fun e _ => hmm0 n e)
  obtain ⟨I, hI⟩ : ∃ I : Finset ℕ, I = Finset.Icc 1 ⌊Xk T k⌋₊ := ⟨_, rfl⟩
  rw [← hI]
  have hI1 : ∀ n ∈ I.filter (fun n => Nat.Coprime n k), 1 ≤ n := by
    intro n hn
    rw [hI, Finset.mem_filter, Finset.mem_Icc] at hn
    exact hn.1.1
  have hsplit : ∑ n ∈ I.filter (fun n => Nat.Coprime n k),
        Λ n * Real.log n * Gk w k ((n : ℝ) * u) - M * Real.log (Xk T k) ^ 2 / 2
      = ∑ n ∈ I.filter (fun n => Nat.Coprime n k),
          Λ n * Real.log n * (Gk w k ((n : ℝ) * u) - M / n)
        + M * (∑ n ∈ I.filter (fun n => Nat.Coprime n k), Λ n * Real.log n / n
          - Real.log (Xk T k) ^ 2 / 2) := by
    have h1 : ∑ n ∈ I.filter (fun n => Nat.Coprime n k),
          Λ n * Real.log n * (Gk w k ((n : ℝ) * u) - M / n)
        = ∑ n ∈ I.filter (fun n => Nat.Coprime n k), Λ n * Real.log n * Gk w k ((n : ℝ) * u)
          - M * ∑ n ∈ I.filter (fun n => Nat.Coprime n k), Λ n * Real.log n / n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [h1]
    ring
  rw [hsplit]
  have hfirst : |∑ n ∈ I.filter (fun n => Nat.Coprime n k),
        Λ n * Real.log n * (Gk w k ((n : ℝ) * u) - M / n)|
      ≤ 2 * |A * CH| * |A₂| * (Xk T k * Real.log T * s1 k) := by
    have hpere : ∀ e ∈ k.divisors, ∑ n ∈ I, Λ n * Real.log n * mm n e
        ≤ |A₂| * (Xk T k * (2 * Real.log T) * ((1 + Real.log e) / e)) := by
      intro e he
      have he0 : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_mem_divisors he
      have he1 : (1 : ℝ) ≤ e := by exact_mod_cast Nat.pos_of_mem_divisors he
      have hek : (e : ℝ) ≤ k := by exact_mod_cast Nat.divisor_le he
      have hY1 : 1 ≤ Xk T k / e := by
        rw [le_div_iff₀ he0, one_mul]
        refine le_trans hek ?_
        unfold Xk
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have hYX : Xk T k / e ≤ Xk T k := div_le_self hX.le he1
      have h := hA₂ (Xk T k / e) (Xk T k) hY1 hYX
      rw [div_div_cancel₀ hX.ne'] at h
      have hle0 : 0 ≤ Real.log e := Real.log_nonneg he1
      rw [hI, hmm]
      refine le_trans h ?_
      have e3 : A₂ * (Xk T k / e) * Real.log (2 * Xk T k) * (1 + Real.log e)
          = A₂ * (Xk T k * Real.log (2 * Xk T k) * ((1 + Real.log e) / e)) := by
        field_simp
      rw [e3]
      have hq : 0 ≤ (1 + Real.log e) / (e : ℝ) := div_nonneg (by linarith) he0.le
      calc A₂ * (Xk T k * Real.log (2 * Xk T k) * ((1 + Real.log e) / e))
          ≤ |A₂| * (Xk T k * Real.log (2 * Xk T k) * ((1 + Real.log e) / e)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _)
              (mul_nonneg (mul_nonneg hX.le hl0) hq)
        _ ≤ |A₂| * (Xk T k * (2 * Real.log T) * ((1 + Real.log e) / e)) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2 hX.le) hq
    calc |∑ n ∈ I.filter (fun n => Nat.Coprime n k),
            Λ n * Real.log n * (Gk w k ((n : ℝ) * u) - M / n)|
        ≤ ∑ n ∈ I.filter (fun n => Nat.Coprime n k),
            |Λ n * Real.log n * (Gk w k ((n : ℝ) * u) - M / n)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ I.filter (fun n => Nat.Coprime n k),
            Λ n * Real.log n * (|A * CH| * ∑ e ∈ k.divisors, mm n e) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [abs_mul, abs_of_nonneg (hΛ0 n)]
          exact mul_le_mul_of_nonneg_left (hGn n (hI1 n hn)) (hΛ0 n)
      _ ≤ ∑ n ∈ I, Λ n * Real.log n * (|A * CH| * ∑ e ∈ k.divisors, mm n e) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro n _ _
          exact mul_nonneg (hΛ0 n)
            (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun e _ => hmm0 n e))
      _ = ∑ n ∈ I, ∑ e ∈ k.divisors, |A * CH| * (Λ n * Real.log n * mm n e) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          ring
      _ = ∑ e ∈ k.divisors, ∑ n ∈ I, |A * CH| * (Λ n * Real.log n * mm n e) := Finset.sum_comm
      _ = |A * CH| * ∑ e ∈ k.divisors, ∑ n ∈ I, Λ n * Real.log n * mm n e := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
      _ ≤ |A * CH| * ∑ e ∈ k.divisors,
            |A₂| * (Xk T k * (2 * Real.log T) * ((1 + Real.log e) / e)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpere) (abs_nonneg _)
      _ = 2 * |A * CH| * |A₂| * (Xk T k * Real.log T * s1 k) := by
          unfold s1
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
  have hsecond : |M * (∑ n ∈ I.filter (fun n => Nat.Coprime n k), Λ n * Real.log n / n
        - Real.log (Xk T k) ^ 2 / 2)|
      ≤ 4 * |w.kap1| * |A₁| * (Xk T k * Real.log T * s1 k) := by
    have h := hA₁ k hk (Xk T k) hX1
    rw [← hI] at h
    have hMle : |M| ≤ |w.kap1| * Xk T k := by
      have hφ0 : (0 : ℝ) ≤ (φ k : ℝ) / k := by positivity
      have hφ1 : (φ k : ℝ) / k ≤ 1 := by
        rw [div_le_one hk0]
        exact_mod_cast Nat.totient_le k
      rw [hM, abs_mul, abs_mul, abs_of_nonneg hφ0, abs_of_pos hX]
      have : (φ k : ℝ) / k * |w.kap1| ≤ 1 * |w.kap1| :=
        mul_le_mul_of_nonneg_right hφ1 (abs_nonneg _)
      rw [one_mul] at this
      exact mul_le_mul_of_nonneg_right this hX.le
    have hlk0 : 0 ≤ Real.log k := Real.log_nonneg hk1
    have hlk : Real.log k ≤ Real.log T := Real.log_le_log hk0 hkT
    have hB : A₁ * (1 + Real.log (Xk T k) + Real.log k) ≤ |A₁| * (4 * Real.log T) :=
      mul_le_mul (le_abs_self _) (by linarith) (by linarith) (abs_nonneg _)
    rw [abs_mul]
    calc |M| * |∑ n ∈ I.filter (fun n => Nat.Coprime n k), Λ n * Real.log n / n
            - Real.log (Xk T k) ^ 2 / 2|
        ≤ (|w.kap1| * Xk T k) * (|A₁| * (4 * Real.log T)) :=
          mul_le_mul hMle (h.trans hB) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hX.le)
      _ = 4 * |w.kap1| * |A₁| * (Xk T k * Real.log T) := by ring
      _ ≤ 4 * |w.kap1| * |A₁| * (Xk T k * Real.log T * s1 k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := mul_le_mul_of_nonneg_left hs1 hXL
          rw [mul_one] at this
          exact this
  refine le_trans (abs_add_le _ _) ?_
  have e : (2 * |A * CH| * |A₂| + 4 * |w.kap1| * |A₁|) * Xk T k * Real.log T * s1 k
      = 2 * |A * CH| * |A₂| * (Xk T k * Real.log T * s1 k)
        + 4 * |w.kap1| * |A₁| * (Xk T k * Real.log T * s1 k) := by ring
  rw [e]
  exact add_le_add hfirst hsecond
theorem S2_tail (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ T →
    |∑' n : ℕ, if Xk T k < (n : ℝ) ∧ Nat.Coprime n k
        then Λ n * Real.log n * Gk w k ((n : ℝ) * (2 * π / ((k : ℝ) * T))) else 0|
      ≤ C * Xk T k * Real.log T := by
  obtain ⟨A, hA⟩ := sum_vonMangoldt_log_tail_le
  obtain ⟨CH, hH⟩ := tameBy_Hsym w
  have hCH := hH.nonneg
  refine ⟨4 * CH * |A|, 2 * π, fun T hT k hk hkT => ?_⟩
  have hπ := Real.pi_pos
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hX1, hl0, hl2, -, -⟩ := SU.scale_facts hT hk hkT
  have hX : 0 < Xk T k := Xk_pos hT0 hk
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = 2 * π / ((k : ℝ) * T) := ⟨_, rfl⟩
  have huX : u = 1 / Xk T k := by
    rw [hu_def]
    exact inv_Xk hT0 hk
  rw [← hu_def]
  obtain ⟨hs, hle⟩ := hA (Xk T k) hX1
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun n : ℕ => 2 * CH * Xk T k ^ 2
      * (if Xk T k < (n : ℝ) then Λ n * Real.log n / (n : ℝ) ^ 2 else 0) := ⟨_, rfl⟩
  have hgs : Summable g := by
    rw [hg]
    exact hs.mul_left _
  have hterm : ∀ n : ℕ, ‖(if Xk T k < (n : ℝ) ∧ Nat.Coprime n k
      then Λ n * Real.log n * Gk w k ((n : ℝ) * u) else 0)‖ ≤ g n := by
    intro n
    rw [Real.norm_eq_abs, hg]
    simp only
    by_cases hn : Xk T k < (n : ℝ)
    · rw [if_pos hn]
      have hn0 : (0 : ℝ) < n := lt_trans hX hn
      have hnn : 0 ≤ Λ n * Real.log n :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n)
      have hv : 1 ≤ (n : ℝ) * u := by
        rw [huX, mul_one_div, one_le_div hX]
        exact hn.le
      have hG := SU.abs_Gk_le w hH k hv
      have hb : |Λ n * Real.log n * Gk w k ((n : ℝ) * u)|
          ≤ Λ n * Real.log n * (2 * CH / ((n : ℝ) * u) ^ 2) := by
        rw [abs_mul, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left hG hnn
      have e : Λ n * Real.log n * (2 * CH / ((n : ℝ) * u) ^ 2)
          = 2 * CH * Xk T k ^ 2 * (Λ n * Real.log n / (n : ℝ) ^ 2) := by
        rw [huX]
        field_simp
      by_cases hc : Nat.Coprime n k
      · rw [if_pos ⟨hn, hc⟩]
        exact hb.trans e.le
      · rw [if_neg (fun h => hc h.2), abs_zero]
        exact mul_nonneg (by positivity) (div_nonneg hnn (by positivity))
    · rw [if_neg hn, if_neg (fun h => hn h.1), abs_zero, mul_zero]
  have h1 := tsum_of_norm_bounded hgs.hasSum hterm
  rw [Real.norm_eq_abs] at h1
  refine le_trans h1 ?_
  rw [hg, tsum_mul_left]
  calc 2 * CH * Xk T k ^ 2
        * ∑' n : ℕ, (if Xk T k < (n : ℝ) then Λ n * Real.log n / (n : ℝ) ^ 2 else 0)
      ≤ 2 * CH * Xk T k ^ 2 * (A * Real.log (2 * Xk T k) / Xk T k) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * CH * Xk T k * (A * Real.log (2 * Xk T k)) := by
        field_simp
    _ ≤ 2 * CH * Xk T k * (|A| * (2 * Real.log T)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (le_abs_self A) hl2 hl0 (abs_nonneg A)
    _ = 4 * CH * |A| * Xk T k * Real.log T := by ring
theorem S2_asymp (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ T →
    |S2 w T k - (φ k : ℝ) / k * w.kap1 * Xk T k * Real.log (Xk T k) ^ 2 / 2|
      ≤ C * Xk T k * Real.log T * s1 k := by
  obtain ⟨C₁, T₁, h1⟩ := S2_head w
  obtain ⟨C₂, T₂, h2⟩ := S2_tail w
  refine ⟨C₁ + |C₂|, max (max T₁ T₂) (Real.exp 1), fun T hT k hk hkT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTe : Real.exp 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hX : 0 < Xk T k := Xk_pos hT0 hk
  have a1 := h1 T hT1 k hk hkT
  have a2 := h2 T hT2 k hk hkT
  obtain ⟨hsum, heq⟩ := S2_eq_tsum w hT0 hk
  set a : ℕ → ℝ := fun n =>
    Λ n * Real.log n * Gk w k ((n : ℝ) * (2 * π / ((k : ℝ) * T))) with ha
  set s : Finset ℕ := (Finset.Icc 1 ⌊Xk T k⌋₊).filter (fun n => Nat.Coprime n k) with hs
  have hpt : ∀ n : ℕ, (if Nat.Coprime n k then a n else 0)
      = (if n ∈ s then a n else 0) + (if Xk T k < (n : ℝ) ∧ Nat.Coprime n k then a n else 0) := by
    intro n
    by_cases hc : Nat.Coprime n k
    · by_cases hn : Xk T k < (n : ℝ)
      · have hns : n ∉ s := by
          rw [hs, Finset.mem_filter, Finset.mem_Icc]
          rintro ⟨⟨_, h⟩, _⟩
          have := (Nat.le_floor_iff hX.le).mp h
          linarith
        rw [if_pos hc, if_neg hns, if_pos ⟨hn, hc⟩, zero_add]
      · rcases Nat.eq_zero_or_pos n with h0 | h0
        · have ha0 : a n = 0 := by
            rw [ha, h0]
            simp
          simp [ha0]
        · have hns : n ∈ s := by
            rw [hs, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨h0, (Nat.le_floor_iff hX.le).mpr (not_lt.mp hn)⟩, hc⟩
          have hn' : ¬ (Xk T k < (n : ℝ) ∧ Nat.Coprime n k) := fun h => hn h.1
          rw [if_pos hc, if_pos hns, if_neg hn', add_zero]
    · have hns : n ∉ s := by
        rw [hs, Finset.mem_filter]
        exact fun h => hc h.2
      have hn' : ¬ (Xk T k < (n : ℝ) ∧ Nat.Coprime n k) := fun h => hc h.2
      rw [if_neg hc, if_neg hns, if_neg hn', add_zero]
  have hs1 : Summable (fun n : ℕ => if n ∈ s then a n else 0) :=
    summable_of_ne_finset_zero (s := s) (fun n hn => if_neg hn)
  have hs2 : Summable (fun n : ℕ => if Xk T k < (n : ℝ) ∧ Nat.Coprime n k then a n else 0) := by
    have := hsum.sub hs1
    refine this.congr fun n => ?_
    rw [hpt n]
    ring
  have hsplit : S2 w T k = ∑ n ∈ s, a n
      + ∑' n : ℕ, if Xk T k < (n : ℝ) ∧ Nat.Coprime n k then a n else 0 := by
    rw [heq, tsum_congr hpt, hs1.tsum_add hs2, tsum_eq_sum (s := s) (fun n hn => if_neg hn)]
    congr 1
    exact Finset.sum_congr rfl fun n hn => if_pos hn
  rw [hsplit]
  have hs1k : 1 ≤ s1 k := one_le_s1 hk
  have hXL : 0 ≤ Xk T k * Real.log T := mul_nonneg hX.le (by linarith)
  have a2' : |∑' n : ℕ, if Xk T k < (n : ℝ) ∧ Nat.Coprime n k then a n else 0|
      ≤ |C₂| * Xk T k * Real.log T * s1 k := by
    calc |∑' n : ℕ, if Xk T k < (n : ℝ) ∧ Nat.Coprime n k then a n else 0|
        ≤ C₂ * Xk T k * Real.log T := a2
      _ = C₂ * (Xk T k * Real.log T) := by ring
      _ ≤ |C₂| * (Xk T k * Real.log T) := mul_le_mul_of_nonneg_right (le_abs_self _) hXL
      _ ≤ |C₂| * (Xk T k * Real.log T) * s1 k := by
          have h0 : 0 ≤ |C₂| * (Xk T k * Real.log T) := mul_nonneg (abs_nonneg _) hXL
          have := mul_le_mul_of_nonneg_left hs1k h0
          rw [mul_one] at this
          exact this
      _ = |C₂| * Xk T k * Real.log T * s1 k := by ring
  have e : ∑ n ∈ s, a n + (∑' n : ℕ, if Xk T k < (n : ℝ) ∧ Nat.Coprime n k then a n else 0)
        - (φ k : ℝ) / k * w.kap1 * Xk T k * Real.log (Xk T k) ^ 2 / 2
      = (∑ n ∈ s, a n - (φ k : ℝ) / k * w.kap1 * Xk T k * Real.log (Xk T k) ^ 2 / 2)
        + ∑' n : ℕ, if Xk T k < (n : ℝ) ∧ Nat.Coprime n k then a n else 0 := by ring
  rw [e]
  refine le_trans (abs_add_le _ _) ?_
  have : (C₁ + |C₂|) * Xk T k * Real.log T * s1 k
      = C₁ * Xk T k * Real.log T * s1 k + |C₂| * Xk T k * Real.log T * s1 k := by ring
  rw [this]
  exact add_le_add a1 a2'
end BHB.MT
end
end Src_BHB_MainT1_SumsM
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
