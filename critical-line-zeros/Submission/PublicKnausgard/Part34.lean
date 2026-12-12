/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part33
section Src_BHB_MainTP_ZetaBd
open MeasureTheory Complex
open scoped BigOperators Nat Real
noncomputable section
namespace BHB.MTP
namespace TB
theorem inv_sqrt_two_bounds : (7 / 10 : ℝ) ≤ 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 ≤ 71 / 100 := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hup : Real.sqrt 2 ≤ 10 / 7 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hlo : (100 / 71 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt' (by norm_num)]
    norm_num
  constructor
  · rw [le_div_iff₀ h2]
    linarith
  · rw [div_le_iff₀ h2]
    linarith
theorem norm_prime_cpow_neg_le {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : 1 / 2 ≤ u.re) :
    ‖(p : ℂ) ^ (-u)‖ ≤ 1 / Real.sqrt 2 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, Real.rpow_neg (Nat.cast_nonneg p),
    one_div]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : Real.sqrt 2 ≤ (p : ℝ) ^ u.re := by
    rw [Real.sqrt_eq_rpow]
    calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) h2 (by norm_num)
      _ ≤ (p : ℝ) ^ u.re := Real.rpow_le_rpow_of_exponent_le (by linarith) hu
  exact inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) h1
theorem norm_prime_cpow_neg_lt_one {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : 0 < u.re) :
    ‖(p : ℂ) ^ (-u)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
theorem one_sub_prime_cpow_ne_zero {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : 0 < u.re) :
    1 - (p : ℂ) ^ (-u) ≠ 0 := by
  intro h
  have h' : (p : ℂ) ^ (-u) = 1 := (sub_eq_zero.mp h).symm
  have hn := norm_prime_cpow_neg_lt_one hp hu
  rw [h', norm_one] at hn
  exact lt_irrefl _ hn
theorem differentiableAt_thp {p : ℕ} (hp : p.Prime) {α ν β s : ℂ} (h3 : 0 < (s + ν).re) :
    DifferentiableAt ℂ (thp α ν β p) s := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hneg : DifferentiableAt ℂ (fun s : ℂ => -s) s := differentiableAt_fun_id.fun_neg
  have e0 : DifferentiableAt ℂ (fun s : ℂ => 1 - (p : ℂ) ^ (-s)) s :=
    (differentiableAt_const _).fun_sub (hneg.const_cpow (Or.inl hp0))
  have e1 : DifferentiableAt ℂ (fun s : ℂ => 1 - (p : ℂ) ^ (-s - α)) s :=
    (differentiableAt_const _).fun_sub ((hneg.fun_sub (differentiableAt_const α)).const_cpow
      (Or.inl hp0))
  have e2 : DifferentiableAt ℂ (fun s : ℂ => 1 - (p : ℂ) ^ (-s - ν - β)) s :=
    (differentiableAt_const _).fun_sub
      (((hneg.fun_sub (differentiableAt_const ν)).fun_sub (differentiableAt_const β)).const_cpow
        (Or.inl hp0))
  have e3 : DifferentiableAt ℂ (fun s : ℂ => 1 - (p : ℂ) ^ (-s - ν)) s :=
    (differentiableAt_const _).fun_sub ((hneg.fun_sub (differentiableAt_const ν)).const_cpow
      (Or.inl hp0))
  have hne : 1 - (p : ℂ) ^ (-s - ν) ≠ 0 := by
    have := one_sub_prime_cpow_ne_zero hp h3
    rwa [show -(s + ν) = -s - ν by ring] at this
  unfold thp
  exact (differentiableAt_const _).fun_sub
    ((differentiableAt_const _).fun_mul (((e0.fun_mul e1).fun_mul e2).fun_div e3 hne))
theorem shift_facts {s z : ℂ} {δ : ℝ} (hz : ‖z‖ ≤ δ) :
    s.re - δ ≤ (s + z).re ∧ (s + z).re ≤ s.re + δ ∧ ‖s - 1‖ - δ ≤ ‖s + z - 1‖ ∧
      |(s + z).im| ≤ |s.im| + δ := by
  have hre : |z.re| ≤ δ := (Complex.abs_re_le_norm z).trans hz
  have him : |z.im| ≤ δ := (Complex.abs_im_le_norm z).trans hz
  have h1 := abs_le.mp hre
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Complex.add_re]
    linarith
  · rw [Complex.add_re]
    linarith
  · have h := norm_sub_norm_le (s - 1) (-z)
    rw [norm_neg, sub_neg_eq_add] at h
    have e : s + z - 1 = s - 1 + z := by ring
    rw [e]
    linarith
  · rw [Complex.add_im]
    exact (abs_add_le _ _).trans (by linarith)
end TB
theorem norm_one_sub_prime_cpow_le {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : 1 / 2 ≤ u.re) :
    ‖1 - (p : ℂ) ^ (-u)‖ ≤ 1 + 1 / Real.sqrt 2 ∧ 1 - 1 / Real.sqrt 2 ≤ ‖1 - (p : ℂ) ^ (-u)‖ := by
  have h := TB.norm_prime_cpow_neg_le hp hu
  constructor
  · calc ‖1 - (p : ℂ) ^ (-u)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-u)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 / Real.sqrt 2 := by
          rw [norm_one]
          linarith
  · have h2 := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-u))
    rw [norm_one] at h2
    linarith
theorem norm_thp_le {p : ℕ} (hp : p.Prime) {α ν β s : ℂ} (h0 : 1 / 2 ≤ s.re)
    (h1 : 1 / 2 ≤ (s + α).re) (h2 : 1 / 2 ≤ (s + ν + β).re) (h3 : 1 / 2 ≤ (s + ν).re) :
    ‖thp α ν β p s‖ ≤ 40 := by
  obtain ⟨hc1, hc2⟩ := TB.inv_sqrt_two_bounds
  set c : ℝ := 1 / Real.sqrt 2 with hc
  have hA := (norm_one_sub_prime_cpow_le hp h0).1
  have hB := (norm_one_sub_prime_cpow_le hp h1).1
  have hC := (norm_one_sub_prime_cpow_le hp h2).1
  have hD := (norm_one_sub_prime_cpow_le hp h3).2
  rw [show -(s + α) = -s - α by ring] at hB
  rw [show -(s + ν + β) = -s - ν - β by ring] at hC
  rw [show -(s + ν) = -s - ν by ring] at hD
  rw [← hc] at hA hB hC hD
  have hDpos : 0 < ‖1 - (p : ℂ) ^ (-s - ν)‖ := by linarith
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hfac : ‖(p : ℂ) / ((p : ℂ) - 1)‖ ≤ 2 := by
    have e : (p : ℂ) / ((p : ℂ) - 1) = (((p : ℝ) / ((p : ℝ) - 1) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (by linarith)),
      div_le_iff₀ (by linarith)]
    linarith
  have hnum : ‖1 - (p : ℂ) ^ (-s)‖ * ‖1 - (p : ℂ) ^ (-s - α)‖ * ‖1 - (p : ℂ) ^ (-s - ν - β)‖
      ≤ (1 + c) * (1 + c) * (1 + c) :=
    mul_le_mul (mul_le_mul hA hB (norm_nonneg _) (by linarith)) hC (norm_nonneg _)
      (by nlinarith)
  have hquot : ‖(1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-s - α)) * (1 - (p : ℂ) ^ (-s - ν - β))
      / (1 - (p : ℂ) ^ (-s - ν))‖ ≤ (1 + c) * (1 + c) * (1 + c) / (1 - c) := by
    rw [norm_div, norm_mul, norm_mul]
    exact div_le_div₀ (by nlinarith) hnum (by linarith) hD
  have hval : (1 + c) * (1 + c) * (1 + c) / (1 - c) ≤ 39 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h71 : (1 + c) * (1 + c) * (1 + c) ≤ (1 + 71 / 100) * (1 + 71 / 100) * (1 + 71 / 100) :=
      mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num))
        (by linarith) (by linarith) (by norm_num)
    linarith
  unfold thp
  calc ‖1 - (p : ℂ) / ((p : ℂ) - 1) *
        ((1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-s - α)) * (1 - (p : ℂ) ^ (-s - ν - β))
          / (1 - (p : ℂ) ^ (-s - ν)))‖
      ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) / ((p : ℂ) - 1) *
        ((1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-s - α)) * (1 - (p : ℂ) ^ (-s - ν - β))
          / (1 - (p : ℂ) ^ (-s - ν)))‖ := norm_sub_le _ _
    _ ≤ 1 + 2 * ((1 + c) * (1 + c) * (1 + c) / (1 - c)) := by
        rw [norm_one, norm_mul]
        have := mul_le_mul hfac hquot (norm_nonneg _) (by norm_num)
        linarith
    _ ≤ 40 := by linarith
theorem norm_Thq_le (q : ℕ) {α ν β s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : 1 / 2 ≤ (s + α).re)
    (h2 : 1 / 2 ≤ (s + ν + β).re) (h3 : 1 / 2 ≤ (s + ν).re) :
    ‖Thq α ν β q s‖ ≤ 40 ^ q.primeFactors.card := by
  unfold Thq
  rw [norm_prod]
  calc ∏ p ∈ q.primeFactors, ‖thp α ν β p s‖ ≤ ∏ _p ∈ q.primeFactors, (40 : ℝ) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun p hp => norm_thp_le (Nat.mem_primeFactors.mp hp).1 h0 h1 h2 h3)
    _ = 40 ^ q.primeFactors.card := by rw [Finset.prod_const]
theorem differentiableAt_Thq (q : ℕ) {α ν β s : ℂ} (h3 : 0 < (s + ν).re) :
    DifferentiableAt ℂ (Thq α ν β q) s := by
  unfold Thq
  exact DifferentiableAt.fun_finsetProd
    (fun p hp => TB.differentiableAt_thp (Nat.mem_primeFactors.mp hp).1 h3)
theorem pow_omega_le (K : ℝ) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q →
    K ^ q.primeFactors.card ≤ C * (q : ℝ) ^ η := by
  set K' : ℝ := max |K| 1 with hK'
  have hK1 : 1 ≤ K' := le_max_right _ _
  have hKK : |K| ≤ K' := le_max_left _ _
  have hK0 : 0 < K' := by linarith
  set P₀ : ℕ := ⌈K' ^ (1 / η)⌉₊ with hP₀
  refine ⟨K' ^ P₀, fun q hq => ?_⟩
  have h1 : K ^ q.primeFactors.card ≤ K' ^ q.primeFactors.card := by
    calc K ^ q.primeFactors.card ≤ |K ^ q.primeFactors.card| := le_abs_self _
      _ = |K| ^ q.primeFactors.card := abs_pow _ _
      _ ≤ K' ^ q.primeFactors.card := pow_le_pow_left₀ (abs_nonneg _) hKK _
  have h2 : ∀ p ∈ q.primeFactors, K' ≤ (if p ≤ P₀ then K' else 1) * (p : ℝ) ^ η := by
    intro p hp
    have hpp := (Nat.mem_primeFactors.mp hp).1
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
    have hpη : 1 ≤ (p : ℝ) ^ η := Real.one_le_rpow hp1 hη.le
    split_ifs with h
    · exact le_mul_of_one_le_right hK0.le hpη
    · rw [one_mul]
      rw [not_le] at h
      have h3 : K' ^ (1 / η) ≤ p := by
        calc K' ^ (1 / η) ≤ (P₀ : ℝ) := Nat.le_ceil _
          _ ≤ p := by exact_mod_cast h.le
      calc K' = (K' ^ (1 / η)) ^ η := by
            rw [← Real.rpow_mul hK0.le, one_div, inv_mul_cancel₀ hη.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ η := Real.rpow_le_rpow (Real.rpow_nonneg hK0.le _) h3 hη.le
  have hcard : (q.primeFactors.filter (fun p => p ≤ P₀)).card ≤ P₀ := by
    calc (q.primeFactors.filter (fun p => p ≤ P₀)).card ≤ (Finset.Icc 1 P₀).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_Icc]
          exact ⟨(Nat.mem_primeFactors.mp hp.1).1.one_le, hp.2⟩
      _ = P₀ := by simp
  have hprod : ∏ p ∈ q.primeFactors, (p : ℝ) ^ η ≤ (q : ℝ) ^ η := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
    apply Real.rpow_le_rpow (Finset.prod_nonneg fun p _ => Nat.cast_nonneg p) _ hη.le
    have h4 : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr h4
  calc K ^ q.primeFactors.card ≤ K' ^ q.primeFactors.card := h1
    _ = ∏ _p ∈ q.primeFactors, K' := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ q.primeFactors, ((if p ≤ P₀ then K' else 1) * (p : ℝ) ^ η) :=
        Finset.prod_le_prod (fun _ _ => hK0.le) h2
    _ = (∏ p ∈ q.primeFactors, (if p ≤ P₀ then K' else 1)) * ∏ p ∈ q.primeFactors, (p : ℝ) ^ η :=
        Finset.prod_mul_distrib
    _ ≤ K' ^ P₀ * (q : ℝ) ^ η := by
        apply mul_le_mul _ hprod
          (Finset.prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
          (pow_nonneg hK0.le _)
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        exact pow_le_pow_right₀ hK1 hcard
theorem differentiableAt_Zsh (hRH : RiemannHypothesis) {α ν β s : ℂ} (hs : 1 / 2 < (s + ν).re)
    (h1 : s ≠ 1) (h2 : s + α ≠ 1) (h3 : s + ν + β ≠ 1) (h4 : s + ν ≠ 1) :
    DifferentiableAt ℂ (Zsh α ν β) s := by
  have d0 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta s) s := differentiableAt_riemannZeta h1
  have d1 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s + α)) s :=
    (differentiableAt_riemannZeta h2).comp s (differentiableAt_fun_id.fun_add (differentiableAt_const α))
  have d2 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s + ν + β)) s :=
    (differentiableAt_riemannZeta h3).comp s
      ((differentiableAt_fun_id.fun_add (differentiableAt_const ν)).fun_add (differentiableAt_const β))
  have d3 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s + ν)) s :=
    (differentiableAt_riemannZeta h4).comp s (differentiableAt_fun_id.fun_add (differentiableAt_const ν))
  unfold Zsh
  exact ((d0.fun_mul d1).fun_mul d2).fun_div d3 (BHB.riemannZeta_ne_zero_of_RH hRH hs)
theorem norm_inv_riemannZeta_le_strip (hRH : RiemannHypothesis) {σ₁ : ℝ} (hσ₁ : 1 / 2 < σ₁) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧ ∀ u : ℂ, σ₁ ≤ u.re → u.re ≤ 3 → u ≠ 1 →
      ‖(riemannZeta u)⁻¹‖ ≤ C * (1 + |u.im|) ^ A := by
  obtain ⟨A, C₁, hA, hC₁, h1⟩ := BHB.norm_inv_riemannZeta_le_of_RH_halfplane hRH hσ₁
  have hK : IsCompact (Set.Icc σ₁ 3 ×ℂ Set.Icc (-2 : ℝ) 2) := isCompact_Icc.reProdIm isCompact_Icc
  have hcontK : ContinuousOn BHB.zetaInvReg (Set.Icc σ₁ 3 ×ℂ Set.Icc (-2 : ℝ) 2) := by
    apply (BHB.continuousOn_zetaInvReg hRH).mono
    intro w hw
    have := (Complex.mem_reProdIm.mp hw).1.1
    show (1 / 2 : ℝ) < w.re
    linarith
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hcontK
  have hC₀abs : 0 ≤ |C₀| := abs_nonneg _
  refine ⟨A, C₁ + 4 * |C₀| + 1, hA, by positivity, fun u hu1 hu2 hu => ?_⟩
  have habs : 0 ≤ |u.im| := abs_nonneg _
  have hpow1 : 1 ≤ (1 + |u.im|) ^ A := Real.one_le_rpow (by linarith) hA
  by_cases ht : 2 ≤ |u.im|
  · calc ‖(riemannZeta u)⁻¹‖ ≤ C₁ * |u.im| ^ A := h1 u hu1 ht
      _ ≤ C₁ * (1 + |u.im|) ^ A :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow habs (by linarith) hA) hC₁.le
      _ ≤ (C₁ + 4 * |C₀| + 1) * (1 + |u.im|) ^ A :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · rw [not_le] at ht
    have him := abs_le.mp ht.le
    have hmem : u ∈ Set.Icc σ₁ 3 ×ℂ Set.Icc (-2 : ℝ) 2 := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨hu1, hu2⟩, ⟨him.1, him.2⟩⟩
    have hb : ‖BHB.zetaInvReg u‖ ≤ |C₀| := (hC₀ u hmem).trans (le_abs_self _)
    rw [← BHB.sub_one_mul_zetaInvReg hu, norm_mul]
    have hn : ‖u - 1‖ ≤ 4 := by
      have hre : |(u - 1).re| ≤ 2 := by
        rw [Complex.sub_re, Complex.one_re, abs_le]
        constructor <;> linarith
      have him' : |(u - 1).im| ≤ 2 := by
        rw [Complex.sub_im, Complex.one_im, sub_zero]
        exact ht.le
      linarith [Complex.norm_le_abs_re_add_abs_im (u - 1)]
    calc ‖u - 1‖ * ‖BHB.zetaInvReg u‖ ≤ 4 * |C₀| :=
          mul_le_mul hn hb (norm_nonneg _) (by norm_num)
      _ ≤ (C₁ + 4 * |C₀| + 1) * 1 := by linarith
      _ ≤ (C₁ + 4 * |C₀| + 1) * (1 + |u.im|) ^ A :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)
theorem norm_riemannZeta_le_strip {u : ℂ} (h1 : 1 / 2 ≤ u.re) (h2 : u.re ≤ 3)
    (h3 : 1 / 4 ≤ ‖u - 1‖) : ‖riemannZeta u‖ ≤ 12 * (1 + |u.im|) := by
  have hpos : 0 < u.re := by linarith
  have hne : u ≠ 1 := by
    rintro rfl
    norm_num at h3
  have h := Zeta23.RvM.norm_riemannZeta_le_of_re_pos hpos hne
  have habs : 0 ≤ |u.im| := abs_nonneg _
  have ha : 1 / ‖1 - u‖ ≤ 4 := by
    rw [norm_sub_rev, div_le_iff₀ (by linarith)]
    linarith
  have hb : ‖u‖ / u.re ≤ 1 + 2 * |u.im| := by
    have hn : ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
    rw [abs_of_pos hpos] at hn
    rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg habs (sub_nonneg.mpr h1)]
  linarith
theorem norm_Zsh_le (hRH : RiemannHypothesis) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧ ∀ α ν β s : ℂ, ‖α‖ ≤ η / 4 → ‖ν‖ ≤ η / 4 → ‖β‖ ≤ η / 4 →
      1 / 2 + η ≤ s.re → s.re ≤ 2 → 3 / 8 ≤ ‖s - 1‖ →
      ‖Zsh α ν β s‖ ≤ C * (1 + |s.im|) ^ A := by
  obtain ⟨A₁, C₁, hA₁, hC₁, hinv⟩ :=
    norm_inv_riemannZeta_le_strip hRH (σ₁ := 1 / 2 + 3 * η / 4) (by linarith)
  have h2A : 0 < (2 : ℝ) ^ A₁ := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨A₁ + 3, 6912 * (C₁ * 2 ^ A₁), by linarith, by positivity, ?_⟩
  intro α ν β s hα hν hβ hs1 hs2 hs3
  set X : ℝ := 1 + |s.im| with hX
  have hX1 : 1 ≤ X := by
    rw [hX]
    linarith [abs_nonneg s.im]
  have hX0 : 0 < X := by linarith
  have hνβ : ‖ν + β‖ ≤ η / 2 := (norm_add_le ν β).trans (by linarith)
  obtain ⟨a1, a2, a3, a4⟩ := TB.shift_facts (s := s) hα
  obtain ⟨b1, b2, b3, b4⟩ := TB.shift_facts (s := s) hνβ
  obtain ⟨c1, c2, c3, c4⟩ := TB.shift_facts (s := s) hν
  rw [← add_assoc] at b1 b2 b3 b4
  have z0 : ‖riemannZeta s‖ ≤ 12 * X :=
    norm_riemannZeta_le_strip (by linarith) (by linarith) (by linarith)
  have z1 : ‖riemannZeta (s + α)‖ ≤ 24 * X :=
    (norm_riemannZeta_le_strip (by linarith) (by linarith) (by linarith)).trans (by
      rw [hX]
      linarith)
  have z2 : ‖riemannZeta (s + ν + β)‖ ≤ 24 * X :=
    (norm_riemannZeta_le_strip (by linarith) (by linarith) (by linarith)).trans (by
      rw [hX]
      linarith)
  have hne : s + ν ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at c3
    linarith
  have z3 : ‖(riemannZeta (s + ν))⁻¹‖ ≤ C₁ * 2 ^ A₁ * X ^ A₁ := by
    have h := hinv (s + ν) (by linarith) (by linarith) hne
    have hle : 1 + |(s + ν).im| ≤ 2 * X := by
      rw [hX]
      linarith
    calc ‖(riemannZeta (s + ν))⁻¹‖ ≤ C₁ * (1 + |(s + ν).im|) ^ A₁ := h
      _ ≤ C₁ * (2 * X) ^ A₁ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by linarith [abs_nonneg (s + ν).im]) hle hA₁) hC₁.le
      _ = C₁ * 2 ^ A₁ * X ^ A₁ := by
          rw [Real.mul_rpow (by norm_num) hX0.le]
          ring
  have hXpow : X ^ (A₁ + 3) = X ^ A₁ * (X * X * X) := by
    rw [Real.rpow_add hX0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  unfold Zsh
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, hXpow]
  have hXA : 0 ≤ X ^ A₁ := Real.rpow_nonneg hX0.le _
  have m1 : ‖riemannZeta s‖ * ‖riemannZeta (s + α)‖ ≤ 12 * X * (24 * X) :=
    mul_le_mul z0 z1 (norm_nonneg _) (by positivity)
  have m2 : ‖riemannZeta s‖ * ‖riemannZeta (s + α)‖ * ‖riemannZeta (s + ν + β)‖
      ≤ 12 * X * (24 * X) * (24 * X) :=
    mul_le_mul m1 z2 (norm_nonneg _) (by positivity)
  calc ‖riemannZeta s‖ * ‖riemannZeta (s + α)‖ * ‖riemannZeta (s + ν + β)‖
        * ‖(riemannZeta (s + ν))⁻¹‖
      ≤ 12 * X * (24 * X) * (24 * X) * (C₁ * 2 ^ A₁ * X ^ A₁) :=
        mul_le_mul m2 z3 (norm_nonneg _) (by positivity)
    _ = 6912 * (C₁ * 2 ^ A₁) * (X ^ A₁ * (X * X * X)) := by ring
end BHB.MTP
end
end Src_BHB_MainTP_ZetaBd
section Src_BHB_MainTP_Square
open MeasureTheory Complex
open scoped BigOperators Nat Real
noncomputable section
namespace BHB.MTP
theorem norm_ge_of_mem_sqBdy {r : ℝ} {ε : ℂ} (h : ε ∈ sqBdy r) : r ≤ ‖ε‖ := by
  have h' : max |ε.re| |ε.im| = r := h
  rw [← h']
  exact max_le (Complex.abs_re_le_norm ε) (Complex.abs_im_le_norm ε)
theorem norm_le_of_mem_sqBdy {r : ℝ} {ε : ℂ} (h : ε ∈ sqBdy r) : ‖ε‖ ≤ 3 / 2 * r := by
  have h' : max |ε.re| |ε.im| = r := h
  have h1 : |ε.re| ≤ r := h' ▸ le_max_left _ _
  have h2 : |ε.im| ≤ r := h' ▸ le_max_right _ _
  have hr : 0 ≤ r := (abs_nonneg _).trans h1
  have h3 : ‖ε‖ ^ 2 ≤ (3 / 2 * r) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have a1 : ε.re * ε.re ≤ r * r := by
      have := mul_self_le_mul_self (abs_nonneg _) h1
      rwa [abs_mul_abs_self] at this
    have a2 : ε.im * ε.im ≤ r * r := by
      have := mul_self_le_mul_self (abs_nonneg _) h2
      rwa [abs_mul_abs_self] at this
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3
theorem bottom_mem_sqBdy {r x : ℝ} (hx : |x| ≤ r) : (x : ℂ) + ((-r : ℝ) : ℂ) * I ∈ sqBdy r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hx
  change max |((x : ℂ) + ((-r : ℝ) : ℂ) * I).re| |((x : ℂ) + ((-r : ℝ) : ℂ) * I).im| = r
  simp [abs_of_nonneg hr, hx]
theorem top_mem_sqBdy {r x : ℝ} (hx : |x| ≤ r) : (x : ℂ) + (r : ℂ) * I ∈ sqBdy r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hx
  change max |((x : ℂ) + (r : ℂ) * I).re| |((x : ℂ) + (r : ℂ) * I).im| = r
  simp [abs_of_nonneg hr, hx]
theorem right_mem_sqBdy {r y : ℝ} (hy : |y| ≤ r) : (r : ℂ) + (y : ℂ) * I ∈ sqBdy r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hy
  change max |((r : ℂ) + (y : ℂ) * I).re| |((r : ℂ) + (y : ℂ) * I).im| = r
  simp [abs_of_nonneg hr, hy]
theorem left_mem_sqBdy {r y : ℝ} (hy : |y| ≤ r) : ((-r : ℝ) : ℂ) + (y : ℂ) * I ∈ sqBdy r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hy
  change max |(((-r : ℝ) : ℂ) + (y : ℂ) * I).re| |(((-r : ℝ) : ℂ) + (y : ℂ) * I).im| = r
  simp [abs_of_nonneg hr, hy]
theorem SQ.ne_zero_of_mem_sqBdy {r : ℝ} (hr : 0 < r) {ε : ℂ} (h : ε ∈ sqBdy r) : ε ≠ 0 := by
  intro h0
  have := norm_ge_of_mem_sqBdy h
  rw [h0, norm_zero] at this
  linarith
theorem sqInt_eq_rectangleIntegral (r : ℝ) (f : ℂ → ℂ) :
    sqInt r f = RectangleIntegral f (-(r : ℂ) - r * I) (r + r * I) := by
  unfold sqInt RectangleIntegral HIntegral VIntegral
  simp [smul_eq_mul]
theorem abs_le_of_mem_uIcc {r x : ℝ} (hr : 0 ≤ r) (hx : x ∈ Set.uIcc (-r) r) : |x| ≤ r := by
  rw [Set.uIcc_of_le (by linarith)] at hx
  exact abs_le.mpr hx
theorem abs_le_of_mem_uIoc {r x : ℝ} (hr : 0 ≤ r) (hx : x ∈ Set.uIoc (-r) r) : |x| ≤ r := by
  rw [Set.uIoc_of_le (by linarith)] at hx
  exact abs_le.mpr ⟨hx.1.le, hx.2⟩
theorem sqInt_congr {r : ℝ} (hr : 0 ≤ r) {f g : ℂ → ℂ} (h : ∀ ε ∈ sqBdy r, f ε = g ε) :
    sqInt r f = sqInt r g := by
  unfold sqInt
  rw [intervalIntegral.integral_congr fun x hx =>
      h _ (bottom_mem_sqBdy (abs_le_of_mem_uIcc hr hx)),
    intervalIntegral.integral_congr fun x hx => h _ (top_mem_sqBdy (abs_le_of_mem_uIcc hr hx)),
    intervalIntegral.integral_congr fun x hx => h _ (right_mem_sqBdy (abs_le_of_mem_uIcc hr hx)),
    intervalIntegral.integral_congr fun x hx => h _ (left_mem_sqBdy (abs_le_of_mem_uIcc hr hx))]
theorem norm_sqInt_le {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ} {B : ℝ} (h : ∀ ε ∈ sqBdy r, ‖f ε‖ ≤ B) :
    ‖sqInt r f‖ ≤ 8 * r * B := by
  have e : |r - -r| = 2 * r := by
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]
    ring
  have b1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -r) (b := r) (C := B)
    (f := fun x : ℝ => f ((x : ℂ) + ((-r : ℝ) : ℂ) * I))
    (fun x hx => h _ (bottom_mem_sqBdy (abs_le_of_mem_uIoc hr hx)))
  have b2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -r) (b := r) (C := B)
    (f := fun x : ℝ => f ((x : ℂ) + (r : ℂ) * I))
    (fun x hx => h _ (top_mem_sqBdy (abs_le_of_mem_uIoc hr hx)))
  have b3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -r) (b := r) (C := B)
    (f := fun y : ℝ => f ((r : ℂ) + (y : ℂ) * I))
    (fun x hx => h _ (right_mem_sqBdy (abs_le_of_mem_uIoc hr hx)))
  have b4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -r) (b := r) (C := B)
    (f := fun y : ℝ => f (((-r : ℝ) : ℂ) + (y : ℂ) * I))
    (fun x hx => h _ (left_mem_sqBdy (abs_le_of_mem_uIoc hr hx)))
  rw [e] at b1 b2 b3 b4
  unfold sqInt
  have n3 : ‖I * ∫ y in (-r)..r, f ((r : ℂ) + (y : ℂ) * I)‖
      = ‖∫ y in (-r)..r, f ((r : ℂ) + (y : ℂ) * I)‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
  have n4 : ‖I * ∫ y in (-r)..r, f (((-r : ℝ) : ℂ) + (y : ℂ) * I)‖
      = ‖∫ y in (-r)..r, f (((-r : ℝ) : ℂ) + (y : ℂ) * I)‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
  have t1 := norm_sub_le
    ((∫ x in (-r)..r, f ((x : ℂ) + ((-r : ℝ) : ℂ) * I)) - (∫ x in (-r)..r, f ((x : ℂ) + (r : ℂ) * I))
      + I * (∫ y in (-r)..r, f ((r : ℂ) + (y : ℂ) * I)))
    (I * (∫ y in (-r)..r, f (((-r : ℝ) : ℂ) + (y : ℂ) * I)))
  have t2 := norm_add_le
    ((∫ x in (-r)..r, f ((x : ℂ) + ((-r : ℝ) : ℂ) * I)) - (∫ x in (-r)..r, f ((x : ℂ) + (r : ℂ) * I)))
    (I * (∫ y in (-r)..r, f ((r : ℂ) + (y : ℂ) * I)))
  have t3 := norm_sub_le
    (∫ x in (-r)..r, f ((x : ℂ) + ((-r : ℝ) : ℂ) * I)) (∫ x in (-r)..r, f ((x : ℂ) + (r : ℂ) * I))
  rw [n4] at t1
  rw [n3] at t2
  linarith
theorem sqInt_const_mul (r : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    sqInt r (fun ε => c * f ε) = c * sqInt r f := by
  unfold sqInt
  simp only [intervalIntegral.integral_const_mul]
  ring
namespace SQ
theorem continuousOn_bottom {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ} (hf : ContinuousOn f (sqBdy r)) :
    ContinuousOn (fun x : ℝ => f ((x : ℂ) + ((-r : ℝ) : ℂ) * I)) (Set.uIcc (-r) r) :=
  hf.comp (by fun_prop) fun _ hx => bottom_mem_sqBdy (abs_le_of_mem_uIcc hr hx)
theorem continuousOn_top {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ} (hf : ContinuousOn f (sqBdy r)) :
    ContinuousOn (fun x : ℝ => f ((x : ℂ) + (r : ℂ) * I)) (Set.uIcc (-r) r) :=
  hf.comp (by fun_prop) fun _ hx => top_mem_sqBdy (abs_le_of_mem_uIcc hr hx)
theorem continuousOn_right {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ} (hf : ContinuousOn f (sqBdy r)) :
    ContinuousOn (fun y : ℝ => f ((r : ℂ) + (y : ℂ) * I)) (Set.uIcc (-r) r) :=
  hf.comp (by fun_prop) fun _ hx => right_mem_sqBdy (abs_le_of_mem_uIcc hr hx)
theorem continuousOn_left {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ} (hf : ContinuousOn f (sqBdy r)) :
    ContinuousOn (fun y : ℝ => f (((-r : ℝ) : ℂ) + (y : ℂ) * I)) (Set.uIcc (-r) r) :=
  hf.comp (by fun_prop) fun _ hx => left_mem_sqBdy (abs_le_of_mem_uIcc hr hx)
end SQ
theorem sqInt_add {r : ℝ} (hr : 0 ≤ r) {f g : ℂ → ℂ} (hf : ContinuousOn f (sqBdy r))
    (hg : ContinuousOn g (sqBdy r)) : sqInt r (fun ε => f ε + g ε) = sqInt r f + sqInt r g := by
  unfold sqInt
  rw [intervalIntegral.integral_add (SQ.continuousOn_bottom hr hf).intervalIntegrable
      (SQ.continuousOn_bottom hr hg).intervalIntegrable,
    intervalIntegral.integral_add (SQ.continuousOn_top hr hf).intervalIntegrable
      (SQ.continuousOn_top hr hg).intervalIntegrable,
    intervalIntegral.integral_add (SQ.continuousOn_right hr hf).intervalIntegrable
      (SQ.continuousOn_right hr hg).intervalIntegrable,
    intervalIntegral.integral_add (SQ.continuousOn_left hr hf).intervalIntegrable
      (SQ.continuousOn_left hr hg).intervalIntegrable]
  ring
theorem sqInt_sub {r : ℝ} (hr : 0 ≤ r) {f g : ℂ → ℂ} (hf : ContinuousOn f (sqBdy r))
    (hg : ContinuousOn g (sqBdy r)) : sqInt r (fun ε => f ε - g ε) = sqInt r f - sqInt r g := by
  unfold sqInt
  rw [intervalIntegral.integral_sub (SQ.continuousOn_bottom hr hf).intervalIntegrable
      (SQ.continuousOn_bottom hr hg).intervalIntegrable,
    intervalIntegral.integral_sub (SQ.continuousOn_top hr hf).intervalIntegrable
      (SQ.continuousOn_top hr hg).intervalIntegrable,
    intervalIntegral.integral_sub (SQ.continuousOn_right hr hf).intervalIntegrable
      (SQ.continuousOn_right hr hg).intervalIntegrable,
    intervalIntegral.integral_sub (SQ.continuousOn_left hr hf).intervalIntegrable
      (SQ.continuousOn_left hr hg).intervalIntegrable]
  ring
theorem SQ.sqInt_zero (r : ℝ) : sqInt r (fun _ => 0) = 0 := by
  simp [sqInt]
theorem sqInt_finset_sum {r : ℝ} (hr : 0 ≤ r) {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (sqBdy r)) :
    sqInt r (fun ε => ∑ i ∈ s, f i ε) = ∑ i ∈ s, sqInt r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SQ.sqInt_zero]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, ContinuousOn (f i) (sqBdy r) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : ContinuousOn (fun ε => ∑ i ∈ s, f i ε) (sqBdy r) := continuousOn_finsetSum s hs
    simp only [Finset.sum_insert ha]
    rw [sqInt_add hr (hf a (Finset.mem_insert_self a s)) hsum, ih hs]
namespace SQ
theorem continuousOn_inv_pow_sqBdy {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ContinuousOn (fun ε : ℂ => (ε ^ n)⁻¹) (sqBdy r) :=
  ContinuousOn.inv₀ (by fun_prop) fun _ hε => pow_ne_zero _ (ne_zero_of_mem_sqBdy hr hε)
theorem continuousOn_exp_div_pow_sqBdy {r : ℝ} (hr : 0 < r) (a : ℂ) (n : ℕ) :
    ContinuousOn (fun ε : ℂ => exp (a * ε) / ε ^ n) (sqBdy r) :=
  ContinuousOn.div (by fun_prop) (by fun_prop)
    fun _ hε => pow_ne_zero _ (ne_zero_of_mem_sqBdy hr hε)
theorem sqInt_eq_zero_of_hasDerivAt {r : ℝ} (hr : 0 ≤ r) {F f : ℂ → ℂ}
    (hF : ∀ ε ∈ sqBdy r, HasDerivAt F (f ε) ε) (hf : ContinuousOn f (sqBdy r)) :
    sqInt r f = 0 := by
  have hH : ∀ (c : ℂ) (x : ℝ), HasDerivAt (fun x : ℝ => (x : ℂ) + c) 1 x := fun c x => by
    simpa using ((hasDerivAt_id x).ofReal_comp).add_const c
  have hV : ∀ (c : ℂ) (y : ℝ), HasDerivAt (fun y : ℝ => c + (y : ℂ) * I) I y := fun c y => by
    simpa using (((hasDerivAt_id y).ofReal_comp).mul_const I).const_add c
  have e1 : ∫ x in (-r)..r, f ((x : ℂ) + ((-r : ℝ) : ℂ) * I)
      = F ((r : ℂ) + ((-r : ℝ) : ℂ) * I) - F (((-r : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * I) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => F ((x : ℂ) + ((-r : ℝ) : ℂ) * I))
    · intro x hx
      have h1 := hF _ (bottom_mem_sqBdy (abs_le_of_mem_uIcc hr hx))
      exact (h1.scomp x (hH _ x)).congr_deriv (one_smul _ _)
    · exact (continuousOn_bottom hr hf).intervalIntegrable
  have e2 : ∫ x in (-r)..r, f ((x : ℂ) + (r : ℂ) * I)
      = F ((r : ℂ) + (r : ℂ) * I) - F (((-r : ℝ) : ℂ) + (r : ℂ) * I) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => F ((x : ℂ) + (r : ℂ) * I))
    · intro x hx
      have h1 := hF _ (top_mem_sqBdy (abs_le_of_mem_uIcc hr hx))
      exact (h1.scomp x (hH _ x)).congr_deriv (one_smul _ _)
    · exact (continuousOn_top hr hf).intervalIntegrable
  have e3 : I * ∫ y in (-r)..r, f ((r : ℂ) + (y : ℂ) * I)
      = F ((r : ℂ) + (r : ℂ) * I) - F ((r : ℂ) + ((-r : ℝ) : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => F ((r : ℂ) + (y : ℂ) * I))
    · intro y hy
      have h1 := hF _ (right_mem_sqBdy (abs_le_of_mem_uIcc hr hy))
      exact (h1.scomp y (hV _ y)).congr_deriv (smul_eq_mul _ _)
    · exact (continuousOn_const.mul (continuousOn_right hr hf)).intervalIntegrable
  have e4 : I * ∫ y in (-r)..r, f (((-r : ℝ) : ℂ) + (y : ℂ) * I)
      = F (((-r : ℝ) : ℂ) + (r : ℂ) * I) - F (((-r : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => F (((-r : ℝ) : ℂ) + (y : ℂ) * I))
    · intro y hy
      have h1 := hF _ (left_mem_sqBdy (abs_le_of_mem_uIcc hr hy))
      exact (h1.scomp y (hV _ y)).congr_deriv (smul_eq_mul _ _)
    · exact (continuousOn_const.mul (continuousOn_left hr hf)).intervalIntegrable
  unfold sqInt
  rw [e1, e2, e3, e4]
  ring
end SQ
theorem sqInt_inv_pow {r : ℝ} (hr : 0 < r) (n : ℕ) :
    sqInt r (fun ε => (ε ^ (n + 1))⁻¹) = if n = 0 then 2 * π * I else 0 := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    rw [if_pos rfl, sqInt_eq_rectangleIntegral]
    have e : (fun ε : ℂ => (ε ^ (0 + 1))⁻¹) = fun s : ℂ => (1 : ℂ) / s := by
      funext s
      simp
    rw [e, ResidueTheoremAtOrigin' (by simpa using hr) (by simpa using hr) (by simpa using hr)
      (by simpa using hr)]
    ring
  · rw [if_neg hpos.ne']
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    apply SQ.sqInt_eq_zero_of_hasDerivAt hr.le
      (F := fun ε : ℂ => -((m + 1 : ℕ) : ℂ)⁻¹ * (ε ^ (m + 1))⁻¹)
    · intro ε hε
      have hε0 : ε ≠ 0 := SQ.ne_zero_of_mem_sqBdy hr hε
      have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have h1 := ((hasDerivAt_pow (m + 1) ε).inv (pow_ne_zero _ hε0)).const_mul
        (-((m + 1 : ℕ) : ℂ)⁻¹)
      refine h1.congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      field_simp
      ring
    · exact SQ.continuousOn_inv_pow_sqBdy hr _
theorem sqInt_eq_zero_of_differentiable {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    sqInt r f = 0 := by
  have _ := hr
  rw [sqInt_eq_rectangleIntegral]
  exact HolomorphicOn.vanishesOnRectangle (U := Set.univ) hf.differentiableOn (Set.subset_univ _)
theorem sqInt_exp_div_pow {r : ℝ} (hr : 0 < r) (a : ℂ) (n : ℕ) :
    sqInt r (fun ε => exp (a * ε) / ε ^ (n + 1)) = 2 * π * I * (a ^ n / (n ! : ℂ)) := by
  induction n with
  | zero =>
    have hd : Differentiable ℂ (dslope (fun z : ℂ => exp (a * z)) 0) := by
      have h := (Complex.differentiableOn_dslope (c := (0 : ℂ)) (s := Set.univ) Filter.univ_mem
        (f := fun z : ℂ => exp (a * z))).mpr
        (by fun_prop : Differentiable ℂ fun z : ℂ => exp (a * z)).differentiableOn
      exact differentiableOn_univ.mp h
    have e : sqInt r (fun ε => exp (a * ε) / ε ^ (0 + 1))
        = sqInt r (fun ε => (ε ^ (0 + 1))⁻¹ + dslope (fun z : ℂ => exp (a * z)) 0 ε) := by
      apply sqInt_congr hr.le
      intro ε hε
      have hε0 : ε ≠ 0 := SQ.ne_zero_of_mem_sqBdy hr hε
      rw [dslope_of_ne _ hε0, slope_def_field]
      simp only [mul_zero, Complex.exp_zero, sub_zero, zero_add, pow_one]
      field_simp
      ring
    rw [e, sqInt_add hr.le (SQ.continuousOn_inv_pow_sqBdy hr _) hd.continuous.continuousOn,
      sqInt_inv_pow hr 0, sqInt_eq_zero_of_differentiable hr.le hd]
    simp
  | succ n ih =>
    have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hD : sqInt r (fun ε => a / ((n + 1 : ℕ) : ℂ) * (exp (a * ε) / ε ^ (n + 1))
        - exp (a * ε) / ε ^ (n + 1 + 1)) = 0 := by
      apply SQ.sqInt_eq_zero_of_hasDerivAt hr.le
        (F := fun ε : ℂ => ((n + 1 : ℕ) : ℂ)⁻¹ * (exp (a * ε) / ε ^ (n + 1)))
      · intro ε hε
        have hε0 : ε ≠ 0 := SQ.ne_zero_of_mem_sqBdy hr hε
        have h1 : HasDerivAt (fun ε : ℂ => exp (a * ε)) (exp (a * ε) * a) ε := by
          simpa using ((hasDerivAt_id ε).const_mul a).cexp
        have h2 := ((h1.div (hasDerivAt_pow (n + 1) ε) (pow_ne_zero _ hε0)).const_mul
          (((n + 1 : ℕ) : ℂ)⁻¹))
        refine h2.congr_deriv ?_
        simp only [Nat.add_sub_cancel]
        field_simp
        ring
      · exact (continuousOn_const.mul (SQ.continuousOn_exp_div_pow_sqBdy hr a _)).sub
          (SQ.continuousOn_exp_div_pow_sqBdy hr a _)
    have hc1 : ContinuousOn (fun ε : ℂ => a / ((n + 1 : ℕ) : ℂ) * (exp (a * ε) / ε ^ (n + 1)))
        (sqBdy r) := continuousOn_const.mul (SQ.continuousOn_exp_div_pow_sqBdy hr a _)
    rw [sqInt_sub hr.le hc1 (SQ.continuousOn_exp_div_pow_sqBdy hr a _), sqInt_const_mul, ih,
      sub_eq_zero] at hD
    rw [← hD, Nat.factorial_succ]
    push_cast
    field_simp
    ring
theorem sqInt_exp_Xi {r : ℝ} (hr : 0 < r) {ly : ℝ} (hly : ly ≠ 0) (L₀ : ℝ) :
    (2 * π * I)⁻¹ * sqInt r (fun ε => exp (ε * (L₀ : ℂ)) * Xi ly ε) = (leadPoly L₀ ly : ℂ) := by
  have hc := fun n : ℕ => SQ.continuousOn_exp_div_pow_sqBdy hr (L₀ : ℂ) n
  have e : (fun ε : ℂ => exp (ε * (L₀ : ℂ)) * Xi ly ε)
      = fun ε : ℂ => (13 / 4 : ℂ) / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1))
        + (1 / 2 : ℂ) * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1))
        - (19 / 120 : ℂ) * ly * (exp ((L₀ : ℂ) * ε) / ε ^ (2 + 1))
        - (49 / 288 : ℂ) * ly ^ 2 * (exp ((L₀ : ℂ) * ε) / ε ^ (1 + 1)) := by
    funext ε
    unfold Xi
    rw [mul_comm ε (L₀ : ℂ)]
    ring
  have h1 : ContinuousOn (fun ε : ℂ => (13 / 4 : ℂ) / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (4 + 1))
  have h2 : ContinuousOn (fun ε : ℂ => (1 / 2 : ℂ) * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (3 + 1))
  have h3 : ContinuousOn (fun ε : ℂ => (19 / 120 : ℂ) * ly * (exp ((L₀ : ℂ) * ε) / ε ^ (2 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (2 + 1))
  have h4 : ContinuousOn (fun ε : ℂ => (49 / 288 : ℂ) * ly ^ 2 * (exp ((L₀ : ℂ) * ε) / ε ^ (1 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (1 + 1))
  have h12 : ContinuousOn (fun ε : ℂ => (13 / 4 : ℂ) / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1))
      + (1 / 2 : ℂ) * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1))) (sqBdy r) := h1.add h2
  have h123 : ContinuousOn (fun ε : ℂ => (13 / 4 : ℂ) / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1))
      + (1 / 2 : ℂ) * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1))
      - (19 / 120 : ℂ) * ly * (exp ((L₀ : ℂ) * ε) / ε ^ (2 + 1))) (sqBdy r) := h12.sub h3
  rw [e, sqInt_sub hr.le h123 h4, sqInt_sub hr.le h12 h3,
    sqInt_add hr.le h1 h2, sqInt_const_mul, sqInt_const_mul, sqInt_const_mul, sqInt_const_mul,
    sqInt_exp_div_pow hr, sqInt_exp_div_pow hr, sqInt_exp_div_pow hr, sqInt_exp_div_pow hr]
  have hπ : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hly' : (ly : ℂ) ≠ 0 := by exact_mod_cast hly
  unfold leadPoly
  simp only [Nat.factorial]
  push_cast
  field_simp
  ring
namespace SQ
theorem isCompact_polyD (ρ : ℝ) : IsCompact (polyD ρ) := by
  have e : polyD ρ = Metric.closedBall (0 : ℂ) ρ ×ˢ Metric.closedBall (0 : ℂ) ρ ×ˢ
      Metric.closedBall (0 : ℂ) ρ ×ˢ Metric.closedBall (0 : ℂ) ρ := by
    ext x
    simp [polyD]
  rw [e]
  exact (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
theorem continuousOn_intervalIntegral {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {s : Set X} (hs : IsCompact s) {a b : ℝ} (hab : a ≤ b) {G : ℝ → X → ℂ}
    (hG : ContinuousOn (fun p : ℝ × X => G p.1 p.2) (Set.Icc a b ×ˢ s)) :
    ContinuousOn (fun x => ∫ t in a..b, G t x) s := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hs).exists_bound_of_continuousOn hG
  simp only [intervalIntegral.integral_of_le hab]
  apply MeasureTheory.continuousOn_of_dominated (bound := fun _ => M)
  · intro x hx
    have h : ContinuousOn (fun t => G t x) (Set.Ioc a b) :=
      hG.comp (by fun_prop : Continuous fun t : ℝ => (t, x)).continuousOn
        (fun t ht => ⟨Set.Ioc_subset_Icc_self ht, hx⟩)
    exact h.aestronglyMeasurable measurableSet_Ioc
  · intro x hx
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun t ht => hM (t, x) ⟨Set.Ioc_subset_Icc_self ht, hx⟩)
  · exact integrableOn_const (by simp)
  · exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun t ht =>
        hG.comp (by fun_prop : Continuous fun x : X => (t, x)).continuousOn
          (fun x hx => ⟨Set.Ioc_subset_Icc_self ht, hx⟩))
theorem cc_intervalIntegral {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {a b : ℝ} (hab : a ≤ b) {G : ℝ → ℂ → ℂ}
    (hG : ContinuousOn (fun p : ℝ × ℂ => G p.1 p.2) (Set.Icc a b ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    cc ρ n (fun z => ∫ t in a..b, G t z) = ∫ t in a..b, cc ρ n (G t) := by
  unfold cc circleIntegral
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have e : ∀ θ : ℝ, deriv (circleMap 0 ρ) θ •
        ((∫ t in a..b, G t (circleMap 0 ρ θ)) / circleMap 0 ρ θ ^ (n + 1))
      = ∫ t in a..b, deriv (circleMap 0 ρ) θ • (G t (circleMap 0 ρ θ) / circleMap 0 ρ θ ^ (n + 1)) := by
    intro θ
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_div]
  simp only [e]
  apply intervalIntegral_intervalIntegral_swap
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  rw [Set.uIoc_of_le hπ, Set.uIoc_of_le hab]
  have hcont : ContinuousOn (Function.uncurry fun (θ t : ℝ) =>
      deriv (circleMap 0 ρ) θ • (G t (circleMap 0 ρ θ) / circleMap 0 ρ θ ^ (n + 1)))
      (Set.Icc 0 (2 * π) ×ˢ Set.Icc a b) := by
    have hd : deriv (circleMap 0 ρ) = fun θ => circleMap 0 ρ θ * I := by
      funext θ
      exact deriv_circleMap 0 ρ θ
    rw [hd]
    have h1 : ContinuousOn (fun p : ℝ × ℝ => G p.2 (circleMap 0 ρ p.1))
        (Set.Icc 0 (2 * π) ×ˢ Set.Icc a b) :=
      hG.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2, circleMap 0 ρ p.1)).continuousOn
        (fun p hp => ⟨hp.2, circleMap_mem_sphere 0 hρ.le p.1⟩)
    have h2 : Continuous fun p : ℝ × ℝ => circleMap 0 ρ p.1 :=
      (continuous_circleMap 0 ρ).comp continuous_fst
    have h3 : ContinuousOn (fun p : ℝ × ℝ => G p.2 (circleMap 0 ρ p.1) / circleMap 0 ρ p.1 ^ (n + 1))
        (Set.Icc 0 (2 * π) ×ˢ Set.Icc a b) :=
      h1.div (h2.pow _).continuousOn fun p _ => pow_ne_zero _ (circleMap_ne_center hρ.ne')
    exact ((h2.mul continuous_const).continuousOn).smul h3
  exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
theorem cc_sqInt {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) (n : ℕ) {K : ℂ → ℂ → ℂ}
    (hK : ContinuousOn (fun x : ℂ × ℂ => K x.1 x.2) (sqBdy r ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    cc ρ n (fun z => sqInt r (fun ε => K ε z)) = sqInt r (fun ε => cc ρ n (K ε)) := by
  have hrr : -r ≤ r := by linarith
  have hS := isCompact_sphere (0 : ℂ) ρ
  have c1 : ContinuousOn (fun p : ℝ × ℂ => K ((p.1 : ℂ) + ((-r : ℝ) : ℂ) * I) p.2)
      (Set.Icc (-r) r ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    hK.comp (by fun_prop : Continuous fun p : ℝ × ℂ => ((p.1 : ℂ) + ((-r : ℝ) : ℂ) * I, p.2)).continuousOn
      (fun p hp => ⟨bottom_mem_sqBdy (abs_le.mpr hp.1), hp.2⟩)
  have c2 : ContinuousOn (fun p : ℝ × ℂ => K ((p.1 : ℂ) + (r : ℂ) * I) p.2)
      (Set.Icc (-r) r ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    hK.comp (by fun_prop : Continuous fun p : ℝ × ℂ => ((p.1 : ℂ) + (r : ℂ) * I, p.2)).continuousOn
      (fun p hp => ⟨top_mem_sqBdy (abs_le.mpr hp.1), hp.2⟩)
  have c3 : ContinuousOn (fun p : ℝ × ℂ => K ((r : ℂ) + (p.1 : ℂ) * I) p.2)
      (Set.Icc (-r) r ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    hK.comp (by fun_prop : Continuous fun p : ℝ × ℂ => ((r : ℂ) + (p.1 : ℂ) * I, p.2)).continuousOn
      (fun p hp => ⟨right_mem_sqBdy (abs_le.mpr hp.1), hp.2⟩)
  have c4 : ContinuousOn (fun p : ℝ × ℂ => K (((-r : ℝ) : ℂ) + (p.1 : ℂ) * I) p.2)
      (Set.Icc (-r) r ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    hK.comp (by fun_prop : Continuous fun p : ℝ × ℂ => (((-r : ℝ) : ℂ) + (p.1 : ℂ) * I, p.2)).continuousOn
      (fun p hp => ⟨left_mem_sqBdy (abs_le.mpr hp.1), hp.2⟩)
  have s1 : ContinuousOn (fun z => ∫ x in (-r)..r, K ((x : ℂ) + ((-r : ℝ) : ℂ) * I) z)
      (Metric.sphere (0 : ℂ) ρ) := continuousOn_intervalIntegral hS hrr c1
  have s2 : ContinuousOn (fun z => ∫ x in (-r)..r, K ((x : ℂ) + (r : ℂ) * I) z)
      (Metric.sphere (0 : ℂ) ρ) := continuousOn_intervalIntegral hS hrr c2
  have s3 : ContinuousOn (fun z => I * ∫ y in (-r)..r, K ((r : ℂ) + (y : ℂ) * I) z)
      (Metric.sphere (0 : ℂ) ρ) := continuousOn_const.mul (continuousOn_intervalIntegral hS hrr c3)
  have s4 : ContinuousOn (fun z => I * ∫ y in (-r)..r, K (((-r : ℝ) : ℂ) + (y : ℂ) * I) z)
      (Metric.sphere (0 : ℂ) ρ) := continuousOn_const.mul (continuousOn_intervalIntegral hS hrr c4)
  have s12 : ContinuousOn (fun z => (∫ x in (-r)..r, K ((x : ℂ) + ((-r : ℝ) : ℂ) * I) z)
      - ∫ x in (-r)..r, K ((x : ℂ) + (r : ℂ) * I) z) (Metric.sphere (0 : ℂ) ρ) := s1.sub s2
  have s123 : ContinuousOn (fun z => (∫ x in (-r)..r, K ((x : ℂ) + ((-r : ℝ) : ℂ) * I) z)
      - (∫ x in (-r)..r, K ((x : ℂ) + (r : ℂ) * I) z)
      + I * ∫ y in (-r)..r, K ((r : ℂ) + (y : ℂ) * I) z) (Metric.sphere (0 : ℂ) ρ) := s12.add s3
  unfold sqInt
  rw [cc_sub hρ n s123 s4, cc_add hρ n s12 s3, cc_sub hρ n s1 s2, cc_const_mul, cc_const_mul,
    cc_intervalIntegral hρ n hrr c1, cc_intervalIntegral hρ n hrr c2,
    cc_intervalIntegral hρ n hrr c3, cc_intervalIntegral hρ n hrr c4]
theorem cc_cc_sqInt {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) (m n : ℕ) {G : ℂ → ℂ → ℂ → ℂ}
    (hG : ContinuousOn (fun x : ℂ × ℂ × ℂ => G x.1 x.2.1 x.2.2)
      (sqBdy r ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    ContinuousOn (fun ε => cc ρ m (fun a => cc ρ n (fun b => G ε a b))) (sqBdy r) ∧
    cc ρ m (fun a => cc ρ n (fun b => sqInt r (fun ε => G ε a b)))
      = sqInt r (fun ε => cc ρ m (fun a => cc ρ n (fun b => G ε a b))) := by
  have h1 : ContinuousOn (fun x : ℂ × ℂ => cc ρ n (fun b => G x.1 x.2 b))
      (sqBdy r ×ˢ Metric.sphere (0 : ℂ) ρ) := by
    apply continuousOn_cc hρ n (f := fun (x : ℂ × ℂ) b => G x.1 x.2 b)
    exact hG.comp (by fun_prop : Continuous fun x : (ℂ × ℂ) × ℂ => (x.1.1, x.1.2, x.2)).continuousOn
      (fun x hx => ⟨hx.1.1, hx.1.2, hx.2⟩)
  refine ⟨continuousOn_cc hρ m (f := fun ε a => cc ρ n (fun b => G ε a b)) h1, ?_⟩
  have e : cc ρ m (fun a => cc ρ n (fun b => sqInt r (fun ε => G ε a b)))
      = cc ρ m (fun a => sqInt r (fun ε => cc ρ n (fun b => G ε a b))) := by
    apply cc_congr hρ.le
    intro a ha
    apply cc_sqInt hρ hr n (K := fun ε b => G ε a b)
    exact hG.comp (by fun_prop : Continuous fun x : ℂ × ℂ => (x.1, a, x.2)).continuousOn
      (fun x hx => ⟨hx.1, by simpa using ha, hx.2⟩)
  rw [e]
  exact cc_sqInt hρ hr m (K := fun ε a => cc ρ n (fun b => G ε a b)) h1
theorem cc_cc_cc_sqInt {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) (l m n : ℕ) {G : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hG : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ => G x.1 x.2.1 x.2.2.1 x.2.2.2)
      (sqBdy r ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    ContinuousOn (fun ε => cc ρ l (fun a => cc ρ m (fun b => cc ρ n (fun c => G ε a b c))))
      (sqBdy r) ∧
    cc ρ l (fun a => cc ρ m (fun b => cc ρ n (fun c => sqInt r (fun ε => G ε a b c))))
      = sqInt r (fun ε => cc ρ l (fun a => cc ρ m (fun b => cc ρ n (fun c => G ε a b c)))) := by
  have h1 : ContinuousOn (fun x : ℂ × ℂ × ℂ => cc ρ n (fun c => G x.1 x.2.1 x.2.2 c))
      (sqBdy r ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) := by
    apply continuousOn_cc hρ n (f := fun (x : ℂ × ℂ × ℂ) c => G x.1 x.2.1 x.2.2 c)
    exact hG.comp
      (by fun_prop : Continuous fun x : (ℂ × ℂ × ℂ) × ℂ => (x.1.1, x.1.2.1, x.1.2.2, x.2)).continuousOn
      (fun x hx => ⟨hx.1.1, hx.1.2.1, hx.1.2.2, hx.2⟩)
  obtain ⟨h2, h3⟩ := cc_cc_sqInt hρ hr l m (G := fun ε a b => cc ρ n (fun c => G ε a b c)) h1
  refine ⟨h2, ?_⟩
  have e : cc ρ l (fun a => cc ρ m (fun b => cc ρ n (fun c => sqInt r (fun ε => G ε a b c))))
      = cc ρ l (fun a => cc ρ m (fun b => sqInt r (fun ε => cc ρ n (fun c => G ε a b c)))) := by
    apply cc_congr hρ.le
    intro a ha
    apply cc_congr hρ.le
    intro b hb
    apply cc_sqInt hρ hr n (K := fun ε c => G ε a b c)
    exact hG.comp (by fun_prop : Continuous fun x : ℂ × ℂ => (x.1, a, b, x.2)).continuousOn
      (fun x hx => ⟨hx.1, by simpa using ha, by simpa using hb, hx.2⟩)
  rw [e]
  exact h3
end SQ
theorem polyCont_sqInt {ρ r : ℝ} (hr : 0 ≤ r) {K : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ}
    (hK : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ × ℂ => K x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (sqBdy r ×ˢ polyD ρ)) :
    PolyCont ρ (fun α ν β w => sqInt r (fun ε => K ε α ν β w)) := by
  have hrr : -r ≤ r := by linarith
  have hc := SQ.isCompact_polyD ρ
  have c1 : ContinuousOn (fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
      K ((p.1 : ℂ) + ((-r : ℝ) : ℂ) * I) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (Set.Icc (-r) r ×ˢ polyD ρ) :=
    hK.comp (by fun_prop : Continuous fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
        ((p.1 : ℂ) + ((-r : ℝ) : ℂ) * I, p.2)).continuousOn
      (fun p hp => ⟨bottom_mem_sqBdy (abs_le.mpr hp.1), hp.2⟩)
  have c2 : ContinuousOn (fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
      K ((p.1 : ℂ) + (r : ℂ) * I) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (Set.Icc (-r) r ×ˢ polyD ρ) :=
    hK.comp (by fun_prop : Continuous fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
        ((p.1 : ℂ) + (r : ℂ) * I, p.2)).continuousOn
      (fun p hp => ⟨top_mem_sqBdy (abs_le.mpr hp.1), hp.2⟩)
  have c3 : ContinuousOn (fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
      K ((r : ℂ) + (p.1 : ℂ) * I) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (Set.Icc (-r) r ×ˢ polyD ρ) :=
    hK.comp (by fun_prop : Continuous fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
        ((r : ℂ) + (p.1 : ℂ) * I, p.2)).continuousOn
      (fun p hp => ⟨right_mem_sqBdy (abs_le.mpr hp.1), hp.2⟩)
  have c4 : ContinuousOn (fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
      K (((-r : ℝ) : ℂ) + (p.1 : ℂ) * I) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (Set.Icc (-r) r ×ˢ polyD ρ) :=
    hK.comp (by fun_prop : Continuous fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
        (((-r : ℝ) : ℂ) + (p.1 : ℂ) * I, p.2)).continuousOn
      (fun p hp => ⟨left_mem_sqBdy (abs_le.mpr hp.1), hp.2⟩)
  have s1 := SQ.continuousOn_intervalIntegral hc hrr (G := fun (t : ℝ) (x : ℂ × ℂ × ℂ × ℂ) =>
    K ((t : ℂ) + ((-r : ℝ) : ℂ) * I) x.1 x.2.1 x.2.2.1 x.2.2.2) c1
  have s2 := SQ.continuousOn_intervalIntegral hc hrr (G := fun (t : ℝ) (x : ℂ × ℂ × ℂ × ℂ) =>
    K ((t : ℂ) + (r : ℂ) * I) x.1 x.2.1 x.2.2.1 x.2.2.2) c2
  have s3 := SQ.continuousOn_intervalIntegral hc hrr (G := fun (t : ℝ) (x : ℂ × ℂ × ℂ × ℂ) =>
    K ((r : ℂ) + (t : ℂ) * I) x.1 x.2.1 x.2.2.1 x.2.2.2) c3
  have s4 := SQ.continuousOn_intervalIntegral hc hrr (G := fun (t : ℝ) (x : ℂ × ℂ × ℂ × ℂ) =>
    K (((-r : ℝ) : ℂ) + (t : ℂ) * I) x.1 x.2.1 x.2.2.1 x.2.2.2) c4
  unfold PolyCont sqInt
  exact ((s1.sub s2).add (continuousOn_const.mul s3)).sub (continuousOn_const.mul s4)
theorem DDc_sqInt {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) {K : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ}
    (hK : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ × ℂ => K x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (sqBdy r ×ˢ polyD ρ)) :
    DDc ρ (fun α ν β w => sqInt r (fun ε => K ε α ν β w)) = sqInt r (fun ε => DDc ρ (K ε)) := by
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ.le
  have hS : ∀ {z : ℂ}, z ∈ Metric.sphere (0 : ℂ) ρ → ‖z‖ ≤ ρ := fun hz =>
    (mem_sphere_zero_iff_norm.mp hz).le
  have g1 : ContinuousOn (fun x : ℂ × ℂ × ℂ => K x.1 x.2.1 0 x.2.2 0)
      (sqBdy r ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    hK.comp (by fun_prop : Continuous fun x : ℂ × ℂ × ℂ =>
        (x.1, x.2.1, (0 : ℂ), x.2.2, (0 : ℂ))).continuousOn
      (fun x hx => ⟨hx.1, hS hx.2.1, h0, hS hx.2.2, h0⟩)
  have g2 : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ => K x.1 x.2.1 x.2.2.1 x.2.2.2 0)
      (sqBdy r ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    hK.comp (by fun_prop : Continuous fun x : ℂ × ℂ × ℂ × ℂ =>
        (x.1, x.2.1, x.2.2.1, x.2.2.2, (0 : ℂ))).continuousOn
      (fun x hx => ⟨hx.1, hS hx.2.1, hS hx.2.2.1, hS hx.2.2.2, h0⟩)
  have g3 : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ => K x.1 x.2.1 0 x.2.2.2 x.2.2.1)
      (sqBdy r ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    hK.comp (by fun_prop : Continuous fun x : ℂ × ℂ × ℂ × ℂ =>
        (x.1, x.2.1, (0 : ℂ), x.2.2.2, x.2.2.1)).continuousOn
      (fun x hx => ⟨hx.1, hS hx.2.1, h0, hS hx.2.2.2, hS hx.2.2.1⟩)
  obtain ⟨a1, b1⟩ := SQ.cc_cc_sqInt hρ hr 2 1 (G := fun ε a b => K ε a 0 b 0) g1
  obtain ⟨a2, b2⟩ := SQ.cc_cc_cc_sqInt hρ hr 1 1 1 (G := fun ε a b c => K ε a b c 0) g2
  obtain ⟨a3, b3⟩ := SQ.cc_cc_cc_sqInt hρ hr 1 1 1 (G := fun ε a b c => K ε a 0 c b) g3
  have a1' : ContinuousOn (fun ε => 2 * cc ρ 2 (fun α => cc ρ 1 (fun β => K ε α 0 β 0)))
      (sqBdy r) := continuousOn_const.mul a1
  have a12 : ContinuousOn (fun ε => 2 * cc ρ 2 (fun α => cc ρ 1 (fun β => K ε α 0 β 0))
      + cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => K ε α ν β 0)))) (sqBdy r) := a1'.add a2
  have e : (fun ε => DDc ρ (K ε)) = fun ε => (-1 : ℂ) *
      (2 * cc ρ 2 (fun α => cc ρ 1 (fun β => K ε α 0 β 0))
        + cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => K ε α ν β 0)))
        + cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => K ε α 0 β w)))) := by
    funext ε
    unfold DDc
    ring
  rw [e, sqInt_const_mul, sqInt_add hr a12 a3, sqInt_add hr a1' a2, sqInt_const_mul]
  unfold DDc
  rw [b1, b2, b3]
  ring
end BHB.MTP
end
end Src_BHB_MainTP_Square
section Src_BHB_MainTP_Contour
open MeasureTheory Complex
open scoped BigOperators Nat Real
noncomputable section
namespace BHB.MTP
namespace TC
open Filter Topology
theorem rpow_neg_two {x : ℝ} (hx : 0 ≤ x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [Real.rpow_neg hx, Real.rpow_two]
theorem integral_one_add_abs_rpow_neg_two : ∫ t : ℝ, (1 + |t|) ^ (-2 : ℝ) = 2 := by
  rw [integral_comp_abs (f := fun x : ℝ => (1 + x) ^ (-2 : ℝ))]
  have h1 : ∫ x in Set.Ioi (0 : ℝ), (1 + x) ^ (-2 : ℝ) = ∫ x in Set.Ioi (1 : ℝ), x ^ (-2 : ℝ) := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) 1).setIntegral_preimage_emb
      (measurableEmbedding_addRight 1) (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioi 1)
    simp only [Set.preimage_add_const_Ioi, sub_self] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp only [add_comm]
  rw [h1, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num
theorem integrable_decay (K : ℝ) : Integrable (fun t : ℝ => K * (1 + |t|) ^ (-2 : ℝ)) := by
  have h : Integrable (fun t : ℝ => K * (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    (integrable_one_add_norm (by simp)).const_mul K
  simpa only [Real.norm_eq_abs] using h
theorem integrableOn_of_decay {g : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hg : ContinuousOn g s) {K : ℝ} (hK : ∀ t ∈ s, ‖g t‖ ≤ K * (1 + |t|) ^ (-2 : ℝ)) :
    IntegrableOn g s := by
  refine Integrable.mono' (integrable_decay K).integrableOn (hg.aestronglyMeasurable hs) ?_
  exact (ae_restrict_iff' hs).mpr (Eventually.of_forall hK)
theorem tendsto_decay_atTop (B r : ℝ) :
    Tendsto (fun U : ℝ => B * (1 + |U|) ^ (-2 : ℝ) * |r - -r|) atTop (𝓝 0) := by
  have h1 : Tendsto (fun U : ℝ => 1 + |U|) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_abs_atTop_atTop
  have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp h1
  have h3 := (h2.const_mul B).mul_const |r - -r|
  simpa using h3
theorem middle_strip_zero {Ψ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ s : ℂ, -r ≤ s.re → s.re ≤ r → r ≤ |s.im| → DifferentiableAt ℂ Ψ s)
    (hcont : ContinuousOn Ψ (sqBdy r))
    {B : ℝ} (hB : ∀ s : ℂ, -r ≤ s.re → s.re ≤ r → r ≤ |s.im| →
      ‖Ψ s‖ ≤ B * (1 + |s.im|) ^ (-2 : ℝ)) :
    (∫ t : ℝ, Ψ ((r : ℂ) + t * I)) - ∫ t : ℝ, Ψ (((-r : ℝ) : ℂ) + t * I) = -I * sqInt r Ψ := by
  have hr0 : (0 : ℝ) ≤ r := hr.le
  have hrr : -r ≤ r := by linarith
  have hline : ∀ σ : ℝ, -r ≤ σ → σ ≤ r →
      IntegrableOn (fun t : ℝ => Ψ ((σ : ℂ) + t * I)) (Set.Ioi r) ∧
      IntegrableOn (fun t : ℝ => Ψ ((σ : ℂ) + t * I)) (Set.Iic (-r)) := by
    intro σ h1 h2
    have hc : ∀ t : ℝ, r ≤ |t| → ContinuousAt (fun t : ℝ => Ψ ((σ : ℂ) + t * I)) t := by
      intro t ht
      have hd := hdiff ((σ : ℂ) + t * I) (by simpa using h1) (by simpa using h2) (by simpa using ht)
      have hc1 : ContinuousAt (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) t := by fun_prop
      exact ContinuousAt.comp (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) hd.continuousAt hc1
    have hb : ∀ t : ℝ, r ≤ |t| → ‖Ψ ((σ : ℂ) + t * I)‖ ≤ B * (1 + |t|) ^ (-2 : ℝ) := by
      intro t ht
      have := hB ((σ : ℂ) + t * I) (by simpa using h1) (by simpa using h2) (by simpa using ht)
      simpa using this
    constructor
    · refine integrableOn_of_decay measurableSet_Ioi
        (fun t ht => (hc t ?_).continuousWithinAt) (fun t ht => hb t ?_)
      · exact (le_of_lt ht).trans (le_abs_self t)
      · exact (le_of_lt ht).trans (le_abs_self t)
    · refine integrableOn_of_decay measurableSet_Iic
        (fun t ht => (hc t ?_).continuousWithinAt) (fun t ht => hb t ?_)
      · have : t ≤ -r := ht
        exact (by linarith : r ≤ -t).trans (neg_le_abs t)
      · have : t ≤ -r := ht
        exact (by linarith : r ≤ -t).trans (neg_le_abs t)
  obtain ⟨hRp, hRm⟩ := hline r hrr le_rfl
  obtain ⟨hLp, hLm⟩ := hline (-r) le_rfl hrr
  have hRmid : IntervalIntegrable (fun t : ℝ => Ψ ((r : ℂ) + t * I)) volume (-r) r := by
    apply ContinuousOn.intervalIntegrable
    refine hcont.comp (by fun_prop) (fun t ht => ?_)
    exact right_mem_sqBdy (abs_le_of_mem_uIcc hr0 ht)
  have hLmid : IntervalIntegrable (fun t : ℝ => Ψ (((-r : ℝ) : ℂ) + t * I)) volume (-r) r := by
    apply ContinuousOn.intervalIntegrable
    refine hcont.comp (by fun_prop) (fun t ht => ?_)
    exact left_mem_sqBdy (abs_le_of_mem_uIcc hr0 ht)
  have hbound : ∀ U : ℝ, r ≤ |U| →
      ‖∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((U : ℝ) : ℂ) * I)‖
        ≤ B * (1 + |U|) ^ (-2 : ℝ) * |r - -r| := by
    intro U hU
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hrr] at hx
    have := hB ((x : ℂ) + ((U : ℝ) : ℂ) * I) (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using hU)
    simpa using this
  have hH2 : Tendsto (fun U : ℝ => ∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((U : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_decay_atTop B r)
    filter_upwards [eventually_ge_atTop r] with U hU using hbound U (hU.trans (le_abs_self U))
  have hH1 : Tendsto (fun U : ℝ => ∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_decay_atTop B r)
    filter_upwards [eventually_ge_atTop r] with U hU
    have := hbound (-U) (by rw [abs_neg]; exact hU.trans (le_abs_self U))
    simpa using this
  have hup : ∀ U : ℝ, r ≤ U →
      (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + (r : ℂ) * I))
        - (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((U : ℝ) : ℂ) * I))
        + I • (∫ y : ℝ in r..U, Ψ ((r : ℂ) + y * I))
        - I • (∫ y : ℝ in r..U, Ψ (((-r : ℝ) : ℂ) + y * I)) = 0 := by
    intro U hU
    have := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable Ψ
      (⟨-r, r⟩ : ℂ) (⟨r, U⟩ : ℂ) ∅ Set.countable_empty ?_ ?_
    · simpa using this
    · intro s hs
      rw [Complex.mem_reProdIm] at hs
      obtain ⟨h1, h2⟩ := hs
      simp only [Set.uIcc_of_le hrr, Set.uIcc_of_le hU, Set.mem_Icc] at h1 h2
      exact (hdiff s h1.1 h1.2 (h2.1.trans (le_abs_self _))).continuousAt.continuousWithinAt
    · intro s hs
      have h0 := hs.1
      rw [Complex.mem_reProdIm] at h0
      obtain ⟨h1, h2⟩ := h0
      simp only [min_eq_left hrr, max_eq_right hrr, min_eq_left hU, max_eq_right hU,
        Set.mem_Ioo] at h1 h2
      exact hdiff s h1.1.le h1.2.le (h2.1.le.trans (le_abs_self _))
  have hlow : ∀ U : ℝ, r ≤ U →
      (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
        - (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((-r : ℝ) : ℂ) * I))
        + I • (∫ y : ℝ in (-U)..(-r), Ψ ((r : ℂ) + y * I))
        - I • (∫ y : ℝ in (-U)..(-r), Ψ (((-r : ℝ) : ℂ) + y * I)) = 0 := by
    intro U hU
    have hU' : -U ≤ -r := by linarith
    have := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable Ψ
      (⟨-r, -U⟩ : ℂ) (⟨r, -r⟩ : ℂ) ∅ Set.countable_empty ?_ ?_
    · simpa using this
    · intro s hs
      rw [Complex.mem_reProdIm] at hs
      obtain ⟨h1, h2⟩ := hs
      simp only [Set.uIcc_of_le hrr, Set.uIcc_of_le hU', Set.mem_Icc] at h1 h2
      exact (hdiff s h1.1 h1.2
        ((by linarith [h2.2] : r ≤ -s.im).trans (neg_le_abs _))).continuousAt.continuousWithinAt
    · intro s hs
      have h0 := hs.1
      rw [Complex.mem_reProdIm] at h0
      obtain ⟨h1, h2⟩ := h0
      simp only [min_eq_left hrr, max_eq_right hrr, min_eq_left hU', max_eq_right hU',
        Set.mem_Ioo] at h1 h2
      exact hdiff s h1.1.le h1.2.le ((by linarith [h2.2] : r ≤ -s.im).trans (neg_le_abs _))
  have hVRp := intervalIntegral_tendsto_integral_Ioi r hRp tendsto_id
  have hVLp := intervalIntegral_tendsto_integral_Ioi r hLp tendsto_id
  have hVRm := intervalIntegral_tendsto_integral_Iic (-r) hRm tendsto_neg_atTop_atBot
  have hVLm := intervalIntegral_tendsto_integral_Iic (-r) hLm tendsto_neg_atTop_atBot
  have E1 : (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + (r : ℂ) * I)) - 0
      + I • (∫ y in Set.Ioi r, Ψ ((r : ℂ) + y * I))
      - I • (∫ y in Set.Ioi r, Ψ (((-r : ℝ) : ℂ) + y * I)) = 0 := by
    have hlim := ((tendsto_const_nhds (x := ∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + (r : ℂ) * I))
      (f := (atTop : Filter ℝ))).sub hH2).add (hVRp.const_smul I) |>.sub (hVLp.const_smul I)
    have hzero : Tendsto (fun U : ℝ =>
        (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + (r : ℂ) * I))
          - (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((U : ℝ) : ℂ) * I))
          + I • (∫ y : ℝ in r..U, Ψ ((r : ℂ) + y * I))
          - I • (∫ y : ℝ in r..U, Ψ (((-r : ℝ) : ℂ) + y * I))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop r] with U hU using (hup U hU).symm
    exact tendsto_nhds_unique hlim hzero
  have E2 : 0 - (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((-r : ℝ) : ℂ) * I))
      + I • (∫ y in Set.Iic (-r), Ψ ((r : ℂ) + y * I))
      - I • (∫ y in Set.Iic (-r), Ψ (((-r : ℝ) : ℂ) + y * I)) = 0 := by
    have hlim := (hH1.sub (tendsto_const_nhds
      (x := ∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((-r : ℝ) : ℂ) * I))
      (f := (atTop : Filter ℝ)))).add (hVRm.const_smul I) |>.sub (hVLm.const_smul I)
    have hzero : Tendsto (fun U : ℝ =>
        (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
          - (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((-r : ℝ) : ℂ) * I))
          + I • (∫ y : ℝ in (-U)..(-r), Ψ ((r : ℂ) + y * I))
          - I • (∫ y : ℝ in (-U)..(-r), Ψ (((-r : ℝ) : ℂ) + y * I))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop r] with U hU using (hlow U hU).symm
    exact tendsto_nhds_unique hlim hzero
  have hRsplit : ∫ t : ℝ, Ψ ((r : ℂ) + t * I)
      = (∫ y in Set.Iic (-r), Ψ ((r : ℂ) + y * I)) + (∫ y in (-r)..r, Ψ ((r : ℂ) + y * I))
        + ∫ y in Set.Ioi r, Ψ ((r : ℂ) + y * I) := by
    have hI : IntegrableOn (fun t : ℝ => Ψ ((r : ℂ) + t * I)) (Set.Ioi (-r)) := by
      have := hRmid.1.union hRp
      rwa [Set.Ioc_union_Ioi_eq_Ioi hrr] at this
    rw [← intervalIntegral.integral_Iic_add_Ioi hRm hI,
      ← intervalIntegral.integral_interval_add_Ioi hI hRp]
    ring
  have hLsplit : ∫ t : ℝ, Ψ (((-r : ℝ) : ℂ) + t * I)
      = (∫ y in Set.Iic (-r), Ψ (((-r : ℝ) : ℂ) + y * I))
        + (∫ y in (-r)..r, Ψ (((-r : ℝ) : ℂ) + y * I))
        + ∫ y in Set.Ioi r, Ψ (((-r : ℝ) : ℂ) + y * I) := by
    have hI : IntegrableOn (fun t : ℝ => Ψ (((-r : ℝ) : ℂ) + t * I)) (Set.Ioi (-r)) := by
      have := hLmid.1.union hLp
      rwa [Set.Ioc_union_Ioi_eq_Ioi hrr] at this
    rw [← intervalIntegral.integral_Iic_add_Ioi hLm hI,
      ← intervalIntegral.integral_interval_add_Ioi hI hLp]
    ring
  rw [hRsplit, hLsplit]
  unfold sqInt
  simp only [smul_eq_mul] at E1 E2
  linear_combination (-I) * E1 + (-I) * E2
    + ((∫ y in Set.Ioi r, Ψ ((r : ℂ) + y * I)) - (∫ y in Set.Ioi r, Ψ (((-r : ℝ) : ℂ) + y * I))
      + (∫ y in Set.Iic (-r), Ψ ((r : ℂ) + y * I))
      - (∫ y in Set.Iic (-r), Ψ (((-r : ℝ) : ℂ) + y * I))
      + (∫ y in (-r)..r, Ψ ((r : ℂ) + y * I))
      - (∫ y in (-r)..r, Ψ (((-r : ℝ) : ℂ) + y * I))) * Complex.I_mul_I
end TC
theorem exists_strip_bound {Φ : ℂ → ℂ} {σ₀ c r₀ : ℝ}
    (hcont : ContinuousOn Φ {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ c ∧ ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀)})
    {B : ℝ} (hB : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → 1 ≤ |s.im| →
      ‖Φ s‖ ≤ B * (1 + |s.im|) ^ (-2 : ℝ)) :
    ∃ B' : ℝ, ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀) →
      ‖Φ s‖ ≤ B' * (1 + |s.im|) ^ (-2 : ℝ) := by
  have hclosed : IsClosed {s : ℂ | ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀)} := by
    have e : {s : ℂ | ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀)}
        = ({s : ℂ | |s.re - 1| < r₀} ∩ {s : ℂ | |s.im| < r₀})ᶜ := by
      ext s
      simp
    rw [e]
    apply IsOpen.isClosed_compl
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have hK : IsCompact ((Set.Icc σ₀ c ×ℂ Set.Icc (-1 : ℝ) 1)
      ∩ {s : ℂ | ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀)}) :=
    (isCompact_Icc.reProdIm isCompact_Icc).inter_right hclosed
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := Φ) (hcont.mono (by
    intro s hs
    have h1 := hs.1
    rw [Complex.mem_reProdIm] at h1
    exact ⟨h1.1.1, h1.1.2, hs.2⟩))
  refine ⟨max B (4 * M), ?_⟩
  intro s h1 h2 h3
  have hpos : (0 : ℝ) < (1 + |s.im|) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  by_cases him : 1 ≤ |s.im|
  · exact (hB s h1 h2 him).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
  · have him' : |s.im| ≤ 1 := (not_le.mp him).le
    have hsK : s ∈ (Set.Icc σ₀ c ×ℂ Set.Icc (-1 : ℝ) 1)
        ∩ {s : ℂ | ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀)} := by
      refine ⟨?_, h3⟩
      rw [Complex.mem_reProdIm]
      exact ⟨⟨h1, h2⟩, abs_le.mp him'⟩
    have hΦ := hM s hsK
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hΦ
    have hquarter : (1 / 4 : ℝ) ≤ (1 + |s.im|) ^ (-2 : ℝ) := by
      rw [TC.rpow_neg_two (by positivity)]
      rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]
      have : 0 ≤ |s.im| := abs_nonneg _
      nlinarith
    calc ‖Φ s‖ ≤ M := hΦ
      _ = 4 * M * (1 / 4) := by ring
      _ ≤ 4 * M * (1 + |s.im|) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left hquarter (by positivity)
      _ ≤ max B (4 * M) * (1 + |s.im|) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
theorem norm_integral_le_of_decay {f : ℝ → ℂ} {K : ℝ}
    (h : ∀ t : ℝ, ‖f t‖ ≤ K * (1 + |t|) ^ (-2 : ℝ)) : ‖∫ t : ℝ, f t‖ ≤ 2 * K := by
  calc ‖∫ t : ℝ, f t‖ ≤ ∫ t : ℝ, K * (1 + |t|) ^ (-2 : ℝ) :=
        norm_integral_le_of_norm_le (TC.integrable_decay K) (Filter.Eventually.of_forall h)
    _ = 2 * K := by
        rw [integral_const_mul, TC.integral_one_add_abs_rpow_neg_two]
        ring
theorem middle_strip_eq_sqInt {Φ : ℂ → ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hdiff : ∀ s : ℂ, 1 - r₀ ≤ s.re → s.re ≤ 1 + r₀ → r₀ ≤ |s.im| → DifferentiableAt ℂ Φ s)
    (hcont : ContinuousOn Φ {s : ℂ | max |s.re - 1| |s.im| = r₀})
    {B : ℝ} (hB : ∀ s : ℂ, 1 - r₀ ≤ s.re → s.re ≤ 1 + r₀ → r₀ ≤ |s.im| →
      ‖Φ s‖ ≤ B * (1 + |s.im|) ^ (-2 : ℝ)) :
    (∫ t : ℝ, Φ (((1 + r₀ : ℝ) : ℂ) + t * I)) - ∫ t : ℝ, Φ (((1 - r₀ : ℝ) : ℂ) + t * I)
      = -I * sqInt r₀ (fun ε => Φ (1 + ε)) := by
  have key := TC.middle_strip_zero (Ψ := fun ε => Φ (1 + ε)) hr₀ ?_ ?_ (B := B) ?_
  · rw [← key]
    congr 1
    · refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      show Φ (((1 + r₀ : ℝ) : ℂ) + t * I) = Φ (1 + ((r₀ : ℂ) + t * I))
      congr 1
      push_cast
      ring
    · refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      show Φ (((1 - r₀ : ℝ) : ℂ) + t * I) = Φ (1 + (((-r₀ : ℝ) : ℂ) + t * I))
      congr 1
      push_cast
      ring
  · intro s h1 h2 h3
    have hd := hdiff (1 + s) (by simp; linarith) (by simp; linarith) (by simpa using h3)
    have hd1 : DifferentiableAt ℂ (fun ε : ℂ => 1 + ε) s := by fun_prop
    exact DifferentiableAt.comp (f := fun ε : ℂ => 1 + ε) s hd hd1
  · refine hcont.comp (by fun_prop) (fun ε hε => ?_)
    have h' : max |ε.re| |ε.im| = r₀ := hε
    show max |(1 + ε).re - 1| |(1 + ε).im| = r₀
    simpa using h'
  · intro s h1 h2 h3
    have := hB (1 + s) (by simp; linarith) (by simp; linarith) (by simpa using h3)
    simpa using this
theorem vertical_sub_vertical_eq_sqInt {Φ : ℂ → ℂ} {σ₀ c r₀ : ℝ} (hr₀ : 0 < r₀)
    (h1 : σ₀ < 1 - r₀) (h2 : 1 + r₀ < c) {S : Set ℂ}
    (hS : ∀ s ∈ S, |s.re - 1| < r₀ ∧ |s.im| < r₀)
    (hdiff : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → s ∉ S → DifferentiableAt ℂ Φ s)
    {B : ℝ} (hB : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → 1 ≤ |s.im| →
      ‖Φ s‖ ≤ B * (1 + |s.im|) ^ (-2 : ℝ)) :
    Integrable (fun t : ℝ => Φ ((c : ℂ) + t * I)) ∧
    Integrable (fun t : ℝ => Φ ((σ₀ : ℂ) + t * I)) ∧
    (∫ t : ℝ, Φ ((c : ℂ) + t * I)) - ∫ t : ℝ, Φ ((σ₀ : ℂ) + t * I)
      = -I * sqInt r₀ (fun ε => Φ (1 + ε)) := by
  have hnotS : ∀ s : ℂ, ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀) → s ∉ S := fun s hs h => hs (hS s h)
  have hcont : ContinuousOn Φ
      {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ c ∧ ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀)} :=
    fun s hs => (hdiff s hs.1 hs.2.1 (hnotS s hs.2.2)).continuousAt.continuousWithinAt
  obtain ⟨B', hB'⟩ := exists_strip_bound hcont hB
  have houtR : ∀ s : ℂ, 1 + r₀ ≤ s.re → ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀) := by
    intro s hs h
    have := (abs_lt.mp h.1).2
    linarith
  have houtL : ∀ s : ℂ, s.re ≤ 1 - r₀ → ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀) := by
    intro s hs h
    have := (abs_lt.mp h.1).1
    linarith
  have hcontR : ContinuousOn Φ {s : ℂ | 1 + r₀ ≤ s.re ∧ s.re ≤ c} := fun s hs =>
    (hdiff s (by linarith [hs.1]) hs.2 (hnotS s (houtR s hs.1))).continuousAt.continuousWithinAt
  have hBR : ∀ s : ℂ, 1 + r₀ ≤ s.re → s.re ≤ c → ‖Φ s‖ ≤ B' * (1 + |s.im|) ^ (-(2 : ℝ)) :=
    fun s hs1 hs2 => hB' s (by linarith) hs2 (houtR s hs1)
  have hR : ∫ t : ℝ, Φ ((c : ℂ) + t * I) = ∫ t : ℝ, Φ (((1 + r₀ : ℝ) : ℂ) + t * I) :=
    BHB.vertical_integral_shift h2.le Set.countable_empty hcontR
      (fun s hs1 hs2 _ => hdiff s (by linarith) hs2.le (hnotS s (houtR s hs1.le)))
      (by norm_num : (1 : ℝ) < 2) hBR
  have hcontL : ContinuousOn Φ {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 1 - r₀} := fun s hs =>
    (hdiff s hs.1 (by linarith [hs.2]) (hnotS s (houtL s hs.2))).continuousAt.continuousWithinAt
  have hBL : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 1 - r₀ → ‖Φ s‖ ≤ B' * (1 + |s.im|) ^ (-(2 : ℝ)) :=
    fun s hs1 hs2 => hB' s hs1 (by linarith) (houtL s hs2)
  have hL : ∫ t : ℝ, Φ (((1 - r₀ : ℝ) : ℂ) + t * I) = ∫ t : ℝ, Φ ((σ₀ : ℂ) + t * I) :=
    BHB.vertical_integral_shift h1.le Set.countable_empty hcontL
      (fun s hs1 hs2 _ => hdiff s hs1.le (by linarith) (hnotS s (houtL s hs2.le)))
      (by norm_num : (1 : ℝ) < 2) hBL
  have hM := middle_strip_eq_sqInt (Φ := Φ) hr₀
    (fun s hs1 hs2 hs3 => hdiff s (by linarith) (by linarith)
      (hnotS s (fun h => absurd h.2 (not_lt.mpr hs3))))
    (fun s hs => by
      have hs' : max |s.re - 1| |s.im| = r₀ := hs
      have ha : |s.re - 1| ≤ r₀ := hs' ▸ le_max_left _ _
      have hb := abs_le.mp ha
      refine (hdiff s (by linarith [hb.1]) (by linarith [hb.2])
        (hnotS s ?_)).continuousAt.continuousWithinAt
      intro h
      have := max_lt h.1 h.2
      rw [hs'] at this
      exact lt_irrefl _ this)
    (B := B') (fun s hs1 hs2 hs3 => hB' s (by linarith) (by linarith)
      (fun h => absurd h.2 (not_lt.mpr hs3)))
  refine ⟨?_, ?_, ?_⟩
  · exact BHB.integrable_of_strip_bound (σ := c) ⟨h2.le, le_rfl⟩ hcontR
      (by norm_num : (1 : ℝ) < 2) hBR
  · exact BHB.integrable_of_strip_bound (σ := σ₀) ⟨le_rfl, h1.le⟩ hcontL
      (by norm_num : (1 : ℝ) < 2) hBL
  · rw [hR, ← hL]
    exact hM
end BHB.MTP
end
end Src_BHB_MainTP_Contour
section Src_BHB_MainTP_Twisted
open MeasureTheory Complex
open scoped BigOperators Nat Real
noncomputable section
namespace BHB.MTP
open BHB.MT
def PhiT (h : ℝ → ℝ) (q : ℕ) (Y : ℝ) (α ν β s : ℂ) : ℂ :=
  Ht h s * (Y : ℂ) ^ s * Zsh α ν β s * Thq α ν β q s
theorem Vsh_eq_line_integral (w : Weight) {q : ℕ} (hq : Squarefree q) {Y : ℝ} (hY : 0 < Y)
    {α ν β : ℂ} (hα : ‖α‖ ≤ 1 / 16) (hν : ‖ν‖ ≤ 1 / 16) (hβ : ‖β‖ ≤ 1 / 16) :
    Vsh w.h q Y α ν β
      = (1 / (2 * π) : ℂ) * ∫ t : ℝ, PhiT w.h q Y α ν β (((2 : ℝ) : ℂ) + t * I) := by
  have hre : ∀ t : ℝ, (3 / 2 : ℝ) ≤ (((2 : ℝ) : ℂ) + t * I).re := by
    intro t
    simp
    norm_num
  have hsum : LSeriesSummable (fun M => ash α ν β M * ((rmean q M : ℝ) : ℂ)) ((2 : ℝ) : ℂ) :=
    LSeriesSummable_ash_rmean q hα hν hβ (by simp; norm_num)
  have h := tsum_eq_mellin_line w (a := fun M => ash α ν β M * ((rmean q M : ℝ) : ℂ)) (c := 2)
    (by norm_num) hsum hY
  have e1 : Vsh w.h q Y α ν β
      = ∑' M : ℕ, (ash α ν β M * ((rmean q M : ℝ) : ℂ)) * ((Hsym w.h ((M : ℝ) / Y) : ℝ) : ℂ) := by
    unfold Vsh
    refine tsum_congr fun M => ?_
    push_cast
    ring
  rw [e1, h]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  show Ht w.h (((2 : ℝ) : ℂ) + t * I) * (Y : ℂ) ^ (((2 : ℝ) : ℂ) + t * I)
      * LSeries (fun M => ash α ν β M * ((rmean q M : ℝ) : ℂ)) (((2 : ℝ) : ℂ) + t * I)
    = PhiT w.h q Y α ν β (((2 : ℝ) : ℂ) + t * I)
  rw [LSeries_ash_rmean hq hα hν hβ (hre t)]
  unfold PhiT
  ring
theorem differentiableAt_PhiT (hRH : RiemannHypothesis) (w : Weight) (q : ℕ) {Y : ℝ} (hY : 0 < Y)
    {η : ℝ} (hη : 0 < η) {α ν β s : ℂ} (hν : ‖ν‖ ≤ η / 4) (hs : 1 / 2 + η ≤ s.re)
    (h1 : s ≠ 1) (h2 : s + α ≠ 1) (h3 : s + ν + β ≠ 1) (h4 : s + ν ≠ 1) :
    DifferentiableAt ℂ (PhiT w.h q Y α ν β) s := by
  have hνre : -(η / 4) ≤ ν.re := (abs_le.mp ((Complex.abs_re_le_norm ν).trans hν)).1
  have hsν : 1 / 2 < (s + ν).re := by
    rw [Complex.add_re]
    linarith
  have hH : DifferentiableAt ℂ (Ht w.h) s := Ht_differentiableAt w (by linarith)
  have hYc : DifferentiableAt ℂ (fun s : ℂ => (Y : ℂ) ^ s) s :=
    differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hY.ne'))
  have hZ : DifferentiableAt ℂ (Zsh α ν β) s := differentiableAt_Zsh hRH hsν h1 h2 h3 h4
  have hT : DifferentiableAt ℂ (Thq α ν β q) s := differentiableAt_Thq q (by linarith)
  show DifferentiableAt ℂ (fun s => Ht w.h s * (Y : ℂ) ^ s * Zsh α ν β s * Thq α ν β q s) s
  exact ((hH.fun_mul hYc).fun_mul hZ).fun_mul hT
theorem norm_PhiT_le (hRH : RiemannHypothesis) (w : Weight) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 8) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (Y : ℝ), 0 < Y → ∀ α ν β s : ℂ, ‖α‖ ≤ η / 4 →
      ‖ν‖ ≤ η / 4 → ‖β‖ ≤ η / 4 → 1 / 2 + η ≤ s.re → s.re ≤ 2 → 3 / 8 ≤ ‖s - 1‖ →
      ‖PhiT w.h q Y α ν β s‖
        ≤ C * 40 ^ q.primeFactors.card * Y ^ s.re * (1 + |s.im|) ^ (-2 : ℝ) := by
  obtain ⟨A, CZ, hA, hCZ, hZ⟩ := norm_Zsh_le hRH hη hη'
  obtain ⟨CH, hH⟩ := Ht_decay w (⌈A⌉₊ + 2)
  refine ⟨max CH 0 * CZ, mul_nonneg (le_max_right _ _) hCZ.le, ?_⟩
  intro q Y hY α ν β s hα hν hβ hs1 hs2 hs3
  have hαre : -(η / 4) ≤ α.re := (abs_le.mp ((Complex.abs_re_le_norm α).trans hα)).1
  have hνre : -(η / 4) ≤ ν.re := (abs_le.mp ((Complex.abs_re_le_norm ν).trans hν)).1
  have hβre : -(η / 4) ≤ β.re := (abs_le.mp ((Complex.abs_re_le_norm β).trans hβ)).1
  have hT : ‖Thq α ν β q s‖ ≤ 40 ^ q.primeFactors.card :=
    norm_Thq_le q (by linarith) (by rw [Complex.add_re]; linarith)
      (by rw [Complex.add_re, Complex.add_re]; linarith) (by rw [Complex.add_re]; linarith)
  have hHs := hH s (by linarith) hs2
  have hZs := hZ α ν β s hα hν hβ hs1 hs2 hs3
  have hYn : ‖(Y : ℂ) ^ s‖ = Y ^ s.re := Complex.norm_cpow_eq_rpow_re_of_pos hY s
  have hx1 : (1 : ℝ) ≤ 1 + |s.im| := le_add_of_nonneg_right (abs_nonneg _)
  have hx0 : (0 : ℝ) < 1 + |s.im| := by linarith
  have hY0 : (0 : ℝ) ≤ Y ^ s.re := Real.rpow_nonneg hY.le _
  have hq0 : (0 : ℝ) ≤ 40 ^ q.primeFactors.card := by positivity
  have hxk : (0 : ℝ) ≤ (1 + |s.im|) ^ (-((⌈A⌉₊ + 2 : ℕ) : ℝ)) := Real.rpow_nonneg hx0.le _
  have hxA : (0 : ℝ) ≤ (1 + |s.im|) ^ A := Real.rpow_nonneg hx0.le _
  have hpow : (1 + |s.im|) ^ (-((⌈A⌉₊ + 2 : ℕ) : ℝ)) * (1 + |s.im|) ^ A
      ≤ (1 + |s.im|) ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    have := Nat.le_ceil A
    push_cast
    linarith
  have hHs' : ‖Ht w.h s‖ ≤ max CH 0 * (1 + |s.im|) ^ (-((⌈A⌉₊ + 2 : ℕ) : ℝ)) :=
    hHs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hxk)
  have hm0 : (0 : ℝ) ≤ max CH 0 := le_max_right _ _
  unfold PhiT
  rw [norm_mul, norm_mul, norm_mul, hYn]
  calc ‖Ht w.h s‖ * Y ^ s.re * ‖Zsh α ν β s‖ * ‖Thq α ν β q s‖
      ≤ (max CH 0 * (1 + |s.im|) ^ (-((⌈A⌉₊ + 2 : ℕ) : ℝ))) * Y ^ s.re
          * (CZ * (1 + |s.im|) ^ A) * 40 ^ q.primeFactors.card := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hHs' hY0) hZs
          (norm_nonneg _) (mul_nonneg (mul_nonneg hm0 hxk) hY0)) hT (norm_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg hm0 hxk) hY0) (mul_nonneg hCZ.le hxA))
    _ = max CH 0 * CZ * 40 ^ q.primeFactors.card * Y ^ s.re
          * ((1 + |s.im|) ^ (-((⌈A⌉₊ + 2 : ℕ) : ℝ)) * (1 + |s.im|) ^ A) := by ring
    _ ≤ max CH 0 * CZ * 40 ^ q.primeFactors.card * Y ^ s.re * (1 + |s.im|) ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow
          (mul_nonneg (mul_nonneg (mul_nonneg hm0 hCZ.le) hq0) hY0)
theorem twisted_sum (hRH : RiemannHypothesis) (w : Weight) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, Squarefree q → ∀ Y : ℝ, 1 ≤ Y → ∀ α ν β : ℂ, ‖α‖ ≤ η / 4 →
      ‖ν‖ ≤ η / 4 → ‖β‖ ≤ η / 4 → ∀ r₀ : ℝ, ‖α‖ < r₀ → ‖ν‖ + ‖β‖ < r₀ → r₀ ≤ 1 / 4 →
      ‖Vsh w.h q Y α ν β - (2 * π * I)⁻¹ * sqInt r₀ (fun ε => PhiT w.h q Y α ν β (1 + ε))‖
        ≤ C * 40 ^ q.primeFactors.card * Y ^ (1 / 2 + η) := by
  obtain ⟨C, hC0, hC⟩ := norm_PhiT_le hRH w hη hη'
  refine ⟨C, hC0, ?_⟩
  intro q hq Y hY α ν β hα hν hβ r₀ hαr hνβr hr₀
  have hY0 : 0 < Y := by linarith
  have hr₀pos : 0 < r₀ := lt_of_le_of_lt (norm_nonneg α) hαr
  have hνr : ‖ν‖ < r₀ := lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg β)) hνβr
  have hνβ : ‖ν + β‖ < r₀ := lt_of_le_of_lt (norm_add_le ν β) hνβr
  set S : Set ℂ := {s | s = 1 ∨ s + α = 1 ∨ s + ν + β = 1 ∨ s + ν = 1} with hSdef
  have hpt : ∀ z : ℂ, ‖z‖ < r₀ → ∀ s : ℂ, s + z = 1 → |s.re - 1| < r₀ ∧ |s.im| < r₀ := by
    intro z hz s hs
    have e : s = 1 - z := by rw [← hs]; ring
    constructor
    · have : s.re - 1 = -z.re := by rw [e]; simp
      rw [this, abs_neg]
      exact lt_of_le_of_lt (Complex.abs_re_le_norm z) hz
    · have : s.im = -z.im := by rw [e]; simp
      rw [this, abs_neg]
      exact lt_of_le_of_lt (Complex.abs_im_le_norm z) hz
  have hS : ∀ s ∈ S, |s.re - 1| < r₀ ∧ |s.im| < r₀ := by
    rintro s (h | h | h | h)
    · exact hpt 0 (by simpa using hr₀pos) s (by rw [h, add_zero])
    · exact hpt α hαr s h
    · exact hpt (ν + β) hνβ s (by rw [← h]; ring)
    · exact hpt ν hνr s h
  have hdiff : ∀ s : ℂ, 1 / 2 + η ≤ s.re → s.re ≤ 2 → s ∉ S →
      DifferentiableAt ℂ (PhiT w.h q Y α ν β) s := by
    intro s h1 _ hs
    have hs' : ¬ (s = 1 ∨ s + α = 1 ∨ s + ν + β = 1 ∨ s + ν = 1) := hs
    rw [not_or, not_or, not_or] at hs'
    exact differentiableAt_PhiT hRH w q hY0 hη hν h1 hs'.1 hs'.2.1 hs'.2.2.1 hs'.2.2.2
  have hq0 : (0 : ℝ) ≤ 40 ^ q.primeFactors.card := by positivity
  have hB : ∀ s : ℂ, 1 / 2 + η ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖PhiT w.h q Y α ν β s‖
        ≤ C * 40 ^ q.primeFactors.card * Y ^ (2 : ℝ) * (1 + |s.im|) ^ (-2 : ℝ) := by
    intro s h1 h2 h3
    have h38 : 3 / 8 ≤ ‖s - 1‖ := by
      have h4 : |(s - 1).im| ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
      have h5 : (s - 1).im = s.im := by simp
      rw [h5] at h4
      linarith
    refine (hC q Y hY0 α ν β s hα hν hβ h1 h2 h38).trans ?_
    have h6 : Y ^ s.re ≤ Y ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY h2
    have h7 : (0 : ℝ) ≤ (1 + |s.im|) ^ (-2 : ℝ) := Real.rpow_nonneg (by positivity) _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h6 (mul_nonneg hC0 hq0)) h7
  obtain ⟨-, -, hEq⟩ := vertical_sub_vertical_eq_sqInt (Φ := PhiT w.h q Y α ν β)
    (σ₀ := 1 / 2 + η) (c := 2) hr₀pos (by linarith) (by linarith) hS hdiff hB
  have hV := Vsh_eq_line_integral w hq hY0 (α := α) (ν := ν) (β := β) (by linarith) (by linarith)
    (by linarith)
  have hI : (2 * π * I : ℂ)⁻¹ = (1 / (2 * π) : ℂ) * (-I) := by
    rw [mul_inv, Complex.inv_I]
    ring
  have e : Vsh w.h q Y α ν β - (2 * π * I)⁻¹ * sqInt r₀ (fun ε => PhiT w.h q Y α ν β (1 + ε))
      = (1 / (2 * π) : ℂ) * ∫ t : ℝ, PhiT w.h q Y α ν β (((1 / 2 + η : ℝ) : ℂ) + t * I) := by
    rw [hV, hI]
    linear_combination (1 / (2 * π) : ℂ) * hEq
  rw [e]
  have hline : ∀ t : ℝ, ‖PhiT w.h q Y α ν β (((1 / 2 + η : ℝ) : ℂ) + t * I)‖
      ≤ C * 40 ^ q.primeFactors.card * Y ^ (1 / 2 + η) * (1 + |t|) ^ (-2 : ℝ) := by
    intro t
    have hre : ((((1 / 2 + η : ℝ) : ℂ) + t * I)).re = 1 / 2 + η := by simp
    have him : ((((1 / 2 + η : ℝ) : ℂ) + t * I)).im = t := by simp
    have h38 : 3 / 8 ≤ ‖(((1 / 2 + η : ℝ) : ℂ) + t * I) - 1‖ := by
      have h4 := Complex.abs_re_le_norm ((((1 / 2 + η : ℝ) : ℂ) + t * I) - 1)
      have h5 : ((((1 / 2 + η : ℝ) : ℂ) + t * I) - 1).re = η - 1 / 2 := by
        simp
        ring
      rw [h5, abs_of_nonpos (by linarith)] at h4
      linarith
    have h := hC q Y hY0 α ν β (((1 / 2 + η : ℝ) : ℂ) + t * I) hα hν hβ (by rw [hre])
      (by rw [hre]; linarith) h38
    rwa [hre, him] at h
  have hint := norm_integral_le_of_decay hline
  have hK0 : 0 ≤ C * 40 ^ q.primeFactors.card * Y ^ (1 / 2 + η) :=
    mul_nonneg (mul_nonneg hC0 hq0) (Real.rpow_nonneg hY0.le _)
  have hn : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [norm_mul, hn]
  have hπ : (3 : ℝ) < π := Real.pi_gt_three
  calc 1 / (2 * π) * ‖∫ t : ℝ, PhiT w.h q Y α ν β (((1 / 2 + η : ℝ) : ℂ) + t * I)‖
      ≤ 1 / (2 * π) * (2 * (C * 40 ^ q.primeFactors.card * Y ^ (1 / 2 + η))) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 1 / π * (C * 40 ^ q.primeFactors.card * Y ^ (1 / 2 + η)) := by
        field_simp
    _ ≤ 1 * (C * 40 ^ q.primeFactors.card * Y ^ (1 / 2 + η)) := by
        apply mul_le_mul_of_nonneg_right _ hK0
        rw [div_le_one Real.pi_pos]
        linarith
    _ = C * 40 ^ q.primeFactors.card * Y ^ (1 / 2 + η) := one_mul _
end BHB.MTP
end
end Src_BHB_MainTP_Twisted
section Src_BHB_MainTP_SumK
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.MTP
open BHB.MT
namespace SK
theorem mem_Krange_real {θ T : ℝ} {k : ℕ} (hk : k ∈ Krange θ T) :
    1 ≤ k ∧ (k : ℝ) ≤ ymol θ T := by
  unfold Krange at hk
  rw [Finset.mem_Icc] at hk
  refine ⟨hk.1, ?_⟩
  have h2 : (k : ℝ) ≤ (⌊ymol θ T⌋₊ : ℝ) := by exact_mod_cast hk.2
  have h3 : 0 ≤ ymol θ T := by
    by_contra hneg
    have : ⌊ymol θ T⌋₊ = 0 := Nat.floor_of_nonpos (not_le.mp hneg).le
    omega
  exact le_trans h2 (Nat.floor_le h3)
theorem abs_bcoef_le_one {θ T : ℝ} {k : ℕ} (hk : k ∈ Krange θ T) : |bcoef θ T k| ≤ 1 := by
  obtain ⟨hk1, hky⟩ := mem_Krange_real hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hy1 : 1 ≤ ymol θ T := le_trans hk1' hky
  have hy0 : 0 < ymol θ T := by linarith
  have hlogy : 0 ≤ Real.log (ymol θ T) := Real.log_nonneg hy1
  have h1 : 0 ≤ Real.log (ymol θ T / k) :=
    Real.log_nonneg (by rw [le_div_iff₀ hk0]; linarith)
  have h2 : Real.log (ymol θ T / k) ≤ Real.log (ymol θ T) :=
    Real.log_le_log (by positivity) (div_le_self hy0.le hk1')
  have hx0 : 0 ≤ Real.log (ymol θ T / k) / Real.log (ymol θ T) := div_nonneg h1 hlogy
  have hx1 : Real.log (ymol θ T / k) / Real.log (ymol θ T) ≤ 1 := div_le_one_of_le₀ h2 hlogy
  obtain ⟨hP0, hP1⟩ := Ppoly_mem hx0 hx1
  have hmu : |(μ k : ℝ)| ≤ 1 := by
    have := @ArithmeticFunction.abs_moebius_le_one k
    exact_mod_cast this
  unfold bcoef
  rw [abs_mul, abs_of_nonneg hP0]
  calc |(μ k : ℝ)| * Ppoly (Real.log (ymol θ T / k) / Real.log (ymol θ T))
      ≤ 1 * 1 := mul_le_mul hmu hP1 hP0 zero_le_one
    _ = 1 := one_mul 1
theorem sum_Icc_inv_sqrt_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, 1 / Real.sqrt k ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 : 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)
        ≤ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt n := by
      have hs : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      rw [div_le_iff₀ hs]
      have ha : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = n + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hb : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
      nlinarith [sq_nonneg (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ))]
    linarith
theorem sum_Krange_inv_sqrt_le {θ T : ℝ} (hT : 0 ≤ T) :
    ∑ k ∈ Krange θ T, 1 / Real.sqrt k ≤ 2 * Real.sqrt (ymol θ T) := by
  have hy0 : 0 ≤ ymol θ T := Real.rpow_nonneg hT θ
  have h1 : ((⌊ymol θ T⌋₊ : ℕ) : ℝ) ≤ ymol θ T := Nat.floor_le hy0
  have h2 := Real.sqrt_le_sqrt h1
  have h3 := sum_Icc_inv_sqrt_le ⌊ymol θ T⌋₊
  unfold Krange
  linarith
theorem ofReal_cpow_eq {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ((x : ℝ) : ℂ) ^ s = exp ((Real.log x : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]
theorem natCast_cpow_eq {k : ℕ} (hk : 1 ≤ k) (s : ℂ) :
    (k : ℂ) ^ s = exp ((Real.log k : ℂ) * s) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (k : ℂ) = ((k : ℝ) : ℂ) := by push_cast; rfl
  rw [e, ofReal_cpow_eq hk0]
theorem one_le_Y {θ T : ℝ} (hθ' : θ ≤ 1 / 2) (hT : 40 ≤ T) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ∈ Krange θ T) (hk₂ : 1 ≤ k₂) : 1 ≤ (k₂ : ℝ) * T / (2 * π * k₁) := by
  obtain ⟨h1, h1y⟩ := mem_Krange_real hk₁
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (1 : ℝ) ≤ k₂ := by exact_mod_cast hk₂
  have hT0 : (0 : ℝ) < T := by linarith
  have hs : ymol θ T ≤ Real.sqrt T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hθ'
  have hπ : 2 * π ≤ Real.sqrt T := by
    rw [Real.le_sqrt (by positivity) hT0.le]
    have h3 : π * π ≤ 3.15 * 3.15 :=
      mul_le_mul Real.pi_lt_d2.le Real.pi_lt_d2.le Real.pi_pos.le (by norm_num)
    have h4 : (2 * π) ^ 2 = 4 * (π * π) := by ring
    rw [h4]
    norm_num at h3
    linarith
  have hss : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
  rw [le_div_iff₀ (by positivity), one_mul]
  calc 2 * π * k₁ ≤ Real.sqrt T * Real.sqrt T :=
        mul_le_mul hπ (h1y.trans hs) hk1.le (Real.sqrt_nonneg _)
    _ = T := hss
    _ ≤ k₂ * T := by nlinarith
theorem norm_ratio_cpow_le {θ T : ℝ} (hθ' : θ ≤ 1) (hT : 1 < T) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ∈ Krange θ T) (hk₂ : k₂ ∈ Krange θ T) {ww : ℂ} (hww : ‖ww‖ ≤ rhoT T) :
    ‖((k₂ : ℂ) / (k₁ : ℂ)) ^ ww‖ ≤ 3 := by
  obtain ⟨h1, h1y⟩ := mem_Krange_real hk₁
  obtain ⟨h2, h2y⟩ := mem_Krange_real hk₂
  have hk1 : (1 : ℝ) ≤ k₁ := by exact_mod_cast h1
  have hk2 : (1 : ℝ) ≤ k₂ := by exact_mod_cast h2
  have hq : (0 : ℝ) < (k₂ : ℝ) / k₁ := by positivity
  have e1 : ((k₂ : ℂ) / (k₁ : ℂ)) = (((k₂ : ℝ) / k₁ : ℝ) : ℂ) := by push_cast; rfl
  rw [e1, Complex.norm_cpow_eq_rpow_re_of_pos hq, Real.rpow_def_of_pos hq]
  have l1 : 0 ≤ Real.log k₁ := Real.log_nonneg hk1
  have l1' : Real.log k₁ ≤ Real.log (ymol θ T) := Real.log_le_log (by positivity) h1y
  have l2 : 0 ≤ Real.log k₂ := Real.log_nonneg hk2
  have l2' : Real.log k₂ ≤ Real.log (ymol θ T) := Real.log_le_log (by positivity) h2y
  have hlog : |Real.log ((k₂ : ℝ) / k₁)| ≤ Real.log (ymol θ T) := by
    rw [Real.log_div (by positivity) (by positivity), abs_le]
    constructor <;> linarith
  have hre : |ww.re| ≤ rhoT T := (Complex.abs_re_le_norm ww).trans hww
  have hprod : Real.log ((k₂ : ℝ) / k₁) * ww.re ≤ 1 := by
    calc Real.log ((k₂ : ℝ) / k₁) * ww.re ≤ |Real.log ((k₂ : ℝ) / k₁) * ww.re| := le_abs_self _
      _ = |Real.log ((k₂ : ℝ) / k₁)| * |ww.re| := abs_mul _ _
      _ ≤ Real.log (ymol θ T) * rhoT T := mul_le_mul hlog hre (abs_nonneg _) (by linarith)
      _ = θ / 50 := by rw [mul_comm, rhoT_mul_log_ymol hT θ]
      _ ≤ 1 := by linarith
  calc Real.exp (Real.log ((k₂ : ℝ) / k₁) * ww.re) ≤ Real.exp 1 := Real.exp_le_exp.mpr hprod
    _ ≤ 3 := by
        have := Real.exp_one_lt_d9
        norm_num at this
        linarith
theorem continuousOn_PhiT (hRH : RiemannHypothesis) (w : Weight) (q : ℕ) {Y : ℝ} (hY : 0 < Y)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 32) {α ν β : ℂ} (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ)
    (hβ : ‖β‖ ≤ ρ) :
    ContinuousOn (fun ε => PhiT w.h q Y α ν β (1 + ε)) (sqBdy (4 * ρ)) := by
  intro ε hε
  have h4 : 4 * ρ ≤ ‖ε‖ := norm_ge_of_mem_sqBdy hε
  have h6 : ‖ε‖ ≤ 3 / 2 * (4 * ρ) := norm_le_of_mem_sqBdy hε
  have hne : ∀ z : ℂ, ‖z‖ < 4 * ρ → ε + z ≠ 0 := by
    intro z hz h0
    have e : ε = -z := by linear_combination h0
    rw [e, norm_neg] at h4
    linarith
  have hre : 1 / 2 + 1 / 8 ≤ (1 + ε).re := by
    have h7 : -ε.re ≤ ‖ε‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm ε)
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hνβ : ‖ν + β‖ < 4 * ρ := lt_of_le_of_lt (norm_add_le ν β) (by linarith)
  have h1 : (1 : ℂ) + ε ≠ 1 := by
    intro h0
    exact hne 0 (by simpa using hρ) (by linear_combination h0)
  have h2 : (1 : ℂ) + ε + α ≠ 1 := by
    intro h0
    exact hne α (by linarith) (by linear_combination h0)
  have h3 : (1 : ℂ) + ε + ν + β ≠ 1 := by
    intro h0
    exact hne (ν + β) hνβ (by linear_combination h0)
  have h4' : (1 : ℂ) + ε + ν ≠ 1 := by
    intro h0
    exact hne ν (by linarith) (by linear_combination h0)
  have hd := differentiableAt_PhiT hRH w q hY (η := 1 / 8) (by norm_num) (α := α) (ν := ν)
    (β := β) (s := 1 + ε) (by linarith) hre h1 h2 h3 h4'
  have hc : ContinuousAt (fun ε : ℂ => PhiT w.h q Y α ν β (1 + ε)) ε :=
    ContinuousAt.comp (f := fun ε : ℂ => 1 + ε) (g := PhiT w.h q Y α ν β) hd.continuousAt
      (by fun_prop)
  exact hc.continuousWithinAt
end SK
theorem innerSeries_eq_Vsh (h : ℝ → ℝ) {T : ℝ} (hT : 0 < T) {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁)
    (h2 : Squarefree k₂) (α ν β : ℂ) :
    ∑' M : ℕ, ash α ν β M *
        ((rmean k₂ (M * k₁) * Hsym h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)
      = Vsh h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β := by
  unfold Vsh
  refine tsum_congr fun M => ?_
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast Nat.pos_of_ne_zero h2.ne_zero
  have e : 2 * π * ((M : ℝ) * k₁ / k₂) / T = (M : ℝ) / ((k₂ : ℝ) * T / (2 * π * k₁)) := by
    field_simp
  rw [rmean_mul_right h2 M, e]
theorem cpow_identity {T : ℝ} (hT : 0 < T) {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (ε w : ℂ) :
    (1 / (k₂ : ℂ)) * ((k₂ : ℂ) / (k₁ : ℂ)) ^ w
        * (((k₂ : ℝ) * T / (2 * π * k₁) : ℝ) : ℂ) ^ (1 + ε)
      = ((T / (2 * π) : ℝ) : ℂ) * ((T / (2 * π) : ℝ) : ℂ) ^ ε
          * ((k₁ : ℂ) ^ (-1 - (ε + w)) * (k₂ : ℂ) ^ (ε + w)) := by
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hX : (0 : ℝ) < T / (2 * π) := by positivity
  have hY : (0 : ℝ) < (k₂ : ℝ) * T / (2 * π * k₁) := by positivity
  have hq : (0 : ℝ) < (k₂ : ℝ) / k₁ := by positivity
  have l1 : Real.log ((k₂ : ℝ) / k₁) = Real.log k₂ - Real.log k₁ :=
    Real.log_div hk2.ne' hk1.ne'
  have l2 : Real.log ((k₂ : ℝ) * T / (2 * π * k₁))
      = Real.log k₂ + Real.log (T / (2 * π)) - Real.log k₁ := by
    have e : (k₂ : ℝ) * T / (2 * π * k₁) = k₂ * (T / (2 * π)) / k₁ := by field_simp
    rw [e, Real.log_div (by positivity) hk1.ne', Real.log_mul hk2.ne' hX.ne']
  have f1 : (1 / (k₂ : ℂ)) = exp (-(Real.log k₂ : ℂ)) := by
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hk2]
    simp
  have f2 : ((k₂ : ℂ) / (k₁ : ℂ)) ^ w
      = exp (((Real.log k₂ : ℂ) - (Real.log k₁ : ℂ)) * w) := by
    have e1 : ((k₂ : ℂ) / (k₁ : ℂ)) = (((k₂ : ℝ) / k₁ : ℝ) : ℂ) := by push_cast; rfl
    rw [e1, SK.ofReal_cpow_eq hq, l1]
    push_cast
    rfl
  have f3 : (((k₂ : ℝ) * T / (2 * π * k₁) : ℝ) : ℂ) ^ (1 + ε)
      = exp (((Real.log k₂ : ℂ) + (Real.log (T / (2 * π)) : ℂ) - (Real.log k₁ : ℂ))
          * (1 + ε)) := by
    rw [SK.ofReal_cpow_eq hY, l2]
    push_cast
    rfl
  have f4 : ((T / (2 * π) : ℝ) : ℂ) = exp ((Real.log (T / (2 * π)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hX]
  have f5 : ((T / (2 * π) : ℝ) : ℂ) ^ ε = exp ((Real.log (T / (2 * π)) : ℂ) * ε) :=
    SK.ofReal_cpow_eq hX ε
  rw [f1, f2, f3, f5, SK.natCast_cpow_eq h1, SK.natCast_cpow_eq h2]
  conv_rhs => rw [f4]
  simp only [← Complex.exp_add]
  congr 1
  ring
namespace SK
def Gk (h : ℝ → ℝ) (θ T : ℝ) (α ν β ww : ℂ) (k₁ k₂ : ℕ) (ε : ℂ) : ℂ :=
  ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
    PhiT h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))
theorem sqInt_Gk (h : ℝ → ℝ) (θ T : ℝ) (α ν β ww : ℂ) (k₁ k₂ : ℕ) (r : ℝ) :
    ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
        (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ((2 * π * I)⁻¹ * sqInt r (fun ε =>
          PhiT h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))
      = (2 * π * I)⁻¹ * sqInt r (Gk h θ T α ν β ww k₁ k₂) := by
  have e1 := sqInt_const_mul r ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ)
    (fun ε => ((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
      PhiT h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))
  have e2 := sqInt_const_mul r (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww)
    (fun ε => PhiT h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))
  have e3 : sqInt r (Gk h θ T α ν β ww k₁ k₂)
      = ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
        sqInt r (fun ε =>
          PhiT h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))) := by
    rw [← e2]
    exact e1
  rw [e3]
  ring
theorem continuousOn_Gk (hRH : RiemannHypothesis) (w : Weight) {θ T : ℝ} (hT : 0 < T)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 32) {α ν β : ℂ} (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ)
    (hβ : ‖β‖ ≤ ρ) (ww : ℂ) {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) :
    ContinuousOn (Gk w.h θ T α ν β ww k₁ k₂) (sqBdy (4 * ρ)) := by
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hY : (0 : ℝ) < (k₂ : ℝ) * T / (2 * π * k₁) := by positivity
  exact continuousOn_const.mul
    (continuousOn_const.mul (continuousOn_PhiT hRH w _ hY hρ hρ' hα hν hβ))
theorem sum_Gk (h : ℝ → ℝ) (θ : ℝ) {T : ℝ} (hT : 0 < T) (α ν β ww ε : ℂ) :
    ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, Gk h θ T α ν β ww k₁ k₂ ε
      = ((T / (2 * π) : ℝ) : ℂ) * (Ht h (1 + ε) * ((T / (2 * π) : ℝ) : ℂ) ^ ε
          * Zsh α ν β (1 + ε) * SS (ymol θ T) ε α ν β ww) := by
  unfold SS
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
  have h1 := (mem_Krange_real hk₁).1
  have h2 := (mem_Krange_real hk₂).1
  have hid := cpow_identity hT h1 h2 ε ww
  have hb : ((μ k₁ : ℝ) * Pm (ymol θ T) k₁ * ((μ k₂ : ℝ) * Pm (ymol θ T) k₂) : ℝ)
      = bcoef θ T k₁ * bcoef θ T k₂ := rfl
  have hc : ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ)
      = ((bcoef θ T k₁ * bcoef θ T k₂ : ℝ) : ℂ) * (1 / (k₂ : ℂ)) := by
    push_cast
    ring
  unfold Gk PhiT
  rw [hb, hc]
  linear_combination (((bcoef θ T k₁ * bcoef θ T k₂ : ℝ) : ℂ) * Ht h (1 + ε)
    * Zsh α ν β (1 + ε) * Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε)) * hid
end SK
theorem sum_sqInt_eq_JJ (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) : ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T → ‖ν‖ ≤ rhoT T →
      ‖β‖ ≤ rhoT T → ‖ww‖ ≤ rhoT T →
      ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
          (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ((2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
            PhiT w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))
        = ((T / (2 * π) : ℝ) : ℂ) * JJ w.h θ T α ν β ww := by
  refine ⟨3, ?_⟩
  intro T hT α ν β ww hα hν hβ _
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  have hρ : 0 < rhoT T := rhoT_pos hT1
  have hρ32 : rhoT T ≤ 1 / 32 := by
    have hL : 1 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le hT0]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    unfold rhoT
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hr : (0 : ℝ) ≤ 4 * rhoT T := by positivity
  have hGc : ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      ContinuousOn (SK.Gk w.h θ T α ν β ww k₁ k₂) (sqBdy (4 * rhoT T)) := fun k₁ hk₁ k₂ hk₂ =>
    SK.continuousOn_Gk hRH w hT0 hρ hρ32 hα hν hβ ww (SK.mem_Krange_real hk₁).1
      (SK.mem_Krange_real hk₂).1
  have hGc1 : ∀ k₁ ∈ Krange θ T, ContinuousOn
      (fun ε => ∑ k₂ ∈ Krange θ T, SK.Gk w.h θ T α ν β ww k₁ k₂ ε) (sqBdy (4 * rhoT T)) :=
    fun k₁ hk₁ => continuousOn_finsetSum _ (hGc k₁ hk₁)
  have hs1 : sqInt (4 * rhoT T)
        (fun ε => ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, SK.Gk w.h θ T α ν β ww k₁ k₂ ε)
      = ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, sqInt (4 * rhoT T) (SK.Gk w.h θ T α ν β ww k₁ k₂) := by
    have a1 := sqInt_finset_sum hr (Krange θ T)
      (f := fun k₁ ε => ∑ k₂ ∈ Krange θ T, SK.Gk w.h θ T α ν β ww k₁ k₂ ε) hGc1
    refine a1.trans (Finset.sum_congr rfl fun k₁ hk₁ => ?_)
    exact sqInt_finset_sum hr (Krange θ T) (f := fun k₂ => SK.Gk w.h θ T α ν β ww k₁ k₂)
      (hGc k₁ hk₁)
  have hs2 : sqInt (4 * rhoT T)
        (fun ε => ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, SK.Gk w.h θ T α ν β ww k₁ k₂ ε)
      = ((T / (2 * π) : ℝ) : ℂ) * sqInt (4 * rhoT T) (fun ε => Ht w.h (1 + ε)
          * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε) * SS (ymol θ T) ε α ν β ww) := by
    rw [← sqInt_const_mul]
    congr 1
    funext ε
    exact SK.sum_Gk w.h θ hT0 α ν β ww ε
  calc ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
          (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ((2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
            PhiT w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))
      = ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (SK.Gk w.h θ T α ν β ww k₁ k₂) :=
        Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ =>
          SK.sqInt_Gk w.h θ T α ν β ww k₁ k₂ (4 * rhoT T)
    _ = (2 * π * I)⁻¹ * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          sqInt (4 * rhoT T) (SK.Gk w.h θ T α ν β ww k₁ k₂) := by
        simp only [Finset.mul_sum]
    _ = ((T / (2 * π) : ℝ) : ℂ) * JJ w.h θ T α ν β ww := by
        rw [← hs1, hs2]
        unfold JJ
        ring
theorem sum_error_le (K : ℝ) {θ η : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) (hη : 0 < η) :
    ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
    ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, (1 / (k₂ : ℝ))
        * K ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
        * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)
      ≤ C * T ^ (1 / 2 + θ + 3 * η) := by
  obtain ⟨C, hC⟩ := pow_omega_le K hη
  have hC1 : 1 ≤ C := by
    have := hC 1 le_rfl
    simpa using this
  have hC0 : 0 < C := by linarith
  refine ⟨4 * C, ?_⟩
  intro T hT
  have hT0 : 0 < T := by linarith
  have hy1 : 1 ≤ ymol θ T := Real.one_le_rpow hT hθ.le
  have hy0 : 0 < ymol θ T := by linarith
  have hterm : ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      (1 / (k₂ : ℝ)) * K ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
        * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)
      ≤ C * T ^ (1 / 2 + η) * ymol θ T ^ (2 * η)
          * (1 / Real.sqrt k₁ * (1 / Real.sqrt k₂)) := by
    intro k₁ hk₁ k₂ hk₂
    obtain ⟨h1, h1y⟩ := SK.mem_Krange_real hk₁
    obtain ⟨h2, h2y⟩ := SK.mem_Krange_real hk₂
    have hk1 : (1 : ℝ) ≤ k₁ := by exact_mod_cast h1
    have hk2 : (1 : ℝ) ≤ k₂ := by exact_mod_cast h2
    have hk1p : (0 : ℝ) < k₁ := by linarith
    have hk2p : (0 : ℝ) < k₂ := by linarith
    have hs1 : 0 < Real.sqrt k₁ := Real.sqrt_pos.mpr hk1p
    have hs2 : 0 < Real.sqrt k₂ := Real.sqrt_pos.mpr hk2p
    have hg : Nat.gcd k₁ k₂ ∣ k₂ := Nat.gcd_dvd_right _ _
    have hgpos : 0 < Nat.gcd k₁ k₂ := Nat.gcd_pos_of_pos_right _ h2
    have hq1 : 1 ≤ k₂ / Nat.gcd k₁ k₂ := Nat.div_pos (Nat.le_of_dvd h2 hg) hgpos
    have hqle : ((k₂ / Nat.gcd k₁ k₂ : ℕ) : ℝ) ≤ k₂ := by
      exact_mod_cast Nat.div_le_self _ _
    have hKb : K ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card ≤ C * (k₂ : ℝ) ^ η :=
      (hC _ hq1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hqle hη.le) hC0.le)
    have hYb : ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)
        ≤ (k₂ : ℝ) ^ (1 / 2 + η) * T ^ (1 / 2 + η) * (1 / Real.sqrt k₁) := by
      have hπ : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
      have a1 : (k₂ : ℝ) * T / (2 * π * k₁) ≤ (k₂ : ℝ) * T / k₁ := by
        apply div_le_div_of_nonneg_left (by positivity) hk1p
        nlinarith
      have a2 : ((k₂ : ℝ) * T / k₁) ^ (1 / 2 + η)
          = (k₂ : ℝ) ^ (1 / 2 + η) * T ^ (1 / 2 + η) / (k₁ : ℝ) ^ (1 / 2 + η) := by
        rw [Real.div_rpow (by positivity) hk1p.le, Real.mul_rpow hk2p.le hT0.le]
      have a3 : Real.sqrt k₁ ≤ (k₁ : ℝ) ^ (1 / 2 + η) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
      calc ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)
          ≤ ((k₂ : ℝ) * T / k₁) ^ (1 / 2 + η) :=
            Real.rpow_le_rpow (by positivity) a1 (by positivity)
        _ = (k₂ : ℝ) ^ (1 / 2 + η) * T ^ (1 / 2 + η) / (k₁ : ℝ) ^ (1 / 2 + η) := a2
        _ ≤ (k₂ : ℝ) ^ (1 / 2 + η) * T ^ (1 / 2 + η) / Real.sqrt k₁ :=
            div_le_div_of_nonneg_left (by positivity) hs1 a3
        _ = (k₂ : ℝ) ^ (1 / 2 + η) * T ^ (1 / 2 + η) * (1 / Real.sqrt k₁) := by
            rw [mul_one_div]
    have he : (1 / (k₂ : ℝ)) * ((k₂ : ℝ) ^ η * (k₂ : ℝ) ^ (1 / 2 + η))
        = (k₂ : ℝ) ^ (2 * η) * (1 / Real.sqrt k₂) := by
      have hss : Real.sqrt k₂ * Real.sqrt k₂ = k₂ := Real.mul_self_sqrt hk2p.le
      have e0 : (k₂ : ℝ) ^ η * (k₂ : ℝ) ^ (1 / 2 + η) = (k₂ : ℝ) ^ (2 * η) * Real.sqrt k₂ := by
        rw [← Real.rpow_add hk2p, Real.sqrt_eq_rpow, ← Real.rpow_add hk2p]
        congr 1
        ring
      rw [e0]
      field_simp
      nlinarith
    have hk2η : (k₂ : ℝ) ^ (2 * η) ≤ ymol θ T ^ (2 * η) :=
      Real.rpow_le_rpow hk2p.le h2y (by positivity)
    calc (1 / (k₂ : ℝ)) * K ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
          * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)
        ≤ (1 / (k₂ : ℝ)) * (C * (k₂ : ℝ) ^ η)
            * ((k₂ : ℝ) ^ (1 / 2 + η) * T ^ (1 / 2 + η) * (1 / Real.sqrt k₁)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hKb (by positivity)) hYb (by positivity)
            (by positivity)
      _ = C * T ^ (1 / 2 + η) * ((1 / (k₂ : ℝ)) * ((k₂ : ℝ) ^ η * (k₂ : ℝ) ^ (1 / 2 + η)))
            * (1 / Real.sqrt k₁) := by ring
      _ = C * T ^ (1 / 2 + η) * ((k₂ : ℝ) ^ (2 * η) * (1 / Real.sqrt k₂))
            * (1 / Real.sqrt k₁) := by rw [he]
      _ ≤ C * T ^ (1 / 2 + η) * (ymol θ T ^ (2 * η) * (1 / Real.sqrt k₂))
            * (1 / Real.sqrt k₁) := by gcongr
      _ = C * T ^ (1 / 2 + η) * ymol θ T ^ (2 * η)
            * (1 / Real.sqrt k₁ * (1 / Real.sqrt k₂)) := by ring
  have hS := SK.sum_Krange_inv_sqrt_le (θ := θ) hT0.le
  have hS0 : 0 ≤ ∑ k ∈ Krange θ T, 1 / Real.sqrt k :=
    Finset.sum_nonneg fun k _ => by positivity
  have hyy : Real.sqrt (ymol θ T) * Real.sqrt (ymol θ T) = ymol θ T := Real.mul_self_sqrt hy0.le
  have hpow : T ^ (1 / 2 + η) * ymol θ T ^ (2 * η) * ymol θ T ≤ T ^ (1 / 2 + θ + 3 * η) := by
    unfold ymol
    rw [← Real.rpow_mul hT0.le, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
    apply Real.rpow_le_rpow_of_exponent_le hT
    nlinarith [mul_le_mul_of_nonneg_right hθ' hη.le]
  calc ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, (1 / (k₂ : ℝ))
          * K ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
          * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)
      ≤ ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, C * T ^ (1 / 2 + η) * ymol θ T ^ (2 * η)
          * (1 / Real.sqrt k₁ * (1 / Real.sqrt k₂)) :=
        Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ => hterm k₁ hk₁ k₂ hk₂
    _ = C * T ^ (1 / 2 + η) * ymol θ T ^ (2 * η)
          * ((∑ k ∈ Krange θ T, 1 / Real.sqrt k) * (∑ k ∈ Krange θ T, 1 / Real.sqrt k)) := by
        rw [Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
    _ ≤ C * T ^ (1 / 2 + η) * ymol θ T ^ (2 * η)
          * ((2 * Real.sqrt (ymol θ T)) * (2 * Real.sqrt (ymol θ T))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hS hS hS0 (by positivity)) (by positivity)
    _ = 4 * C * (T ^ (1 / 2 + η) * ymol θ T ^ (2 * η) * ymol θ T) := by
        linear_combination (4 * C * T ^ (1 / 2 + η) * ymol θ T ^ (2 * η)) * hyy
    _ ≤ 4 * C * T ^ (1 / 2 + θ + 3 * η) := mul_le_mul_of_nonneg_left hpow (by positivity)
theorem MainPsh_approx (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) : ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀, ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T →
      ‖ν‖ ≤ rhoT T → ‖β‖ ≤ rhoT T → ‖ww‖ ≤ rhoT T →
      ‖MainPsh w.h θ T α ν β ww - (-2) * (((T / (2 * π) : ℝ) : ℂ) * JJ w.h θ T α ν β ww)‖
        ≤ C * T ^ (1 - η) := by
  have hη0 : 0 < min (1 / 8 : ℝ) ((1 / 2 - θ) / 4) := lt_min (by norm_num) (by linarith)
  have hη8 : min (1 / 8 : ℝ) ((1 / 2 - θ) / 4) ≤ 1 / 8 := min_le_left _ _
  have hηθ : min (1 / 8 : ℝ) ((1 / 2 - θ) / 4) ≤ (1 / 2 - θ) / 4 := min_le_right _ _
  generalize min (1 / 8 : ℝ) ((1 / 2 - θ) / 4) = η at hη0 hη8 hηθ
  obtain ⟨C₁, hC₁, htw⟩ := twisted_sum hRH w hη0 hη8
  obtain ⟨C₂, hC₂⟩ := sum_error_le 40 hθ (by linarith) hη0
  obtain ⟨T₁, hJJ⟩ := sum_sqInt_eq_JJ hRH w hθ hθ'
  refine ⟨2 * (3 * C₁ * max C₂ 0), η, max (max T₁ 40) (Real.exp (2 / (25 * η))), hη0, ?_⟩
  intro T hT α ν β ww hα hν hβ hww
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT40 : (40 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTe : Real.exp (2 / (25 * η)) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hTone : 1 < T := by linarith
  have hL : 2 / (25 * η) ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hTe
  have hLpos : 0 < Real.log T := Real.log_pos hTone
  have hρ : 0 < rhoT T := rhoT_pos hTone
  have hρη : rhoT T ≤ η / 4 := by
    unfold rhoT
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hL
    nlinarith
  have hD : MainPsh w.h θ T α ν β ww - (-2) * (((T / (2 * π) : ℝ) : ℂ) * JJ w.h θ T α ν β ww)
      = (-2) * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
            ((∑' M : ℕ, ash α ν β M *
                ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ))
              - (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
                PhiT w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε)))) := by
    rw [← hJJ T hT1 α ν β ww hα hν hβ hww]
    unfold MainPsh
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    ring
  have hterm : ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      ‖((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
          ((∑' M : ℕ, ash α ν β M *
              ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ))
            - (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
              PhiT w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))‖
        ≤ 3 * C₁ * ((1 / (k₂ : ℝ)) * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
            * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by
    intro k₁ hk₁ k₂ hk₂
    obtain ⟨h1, -⟩ := SK.mem_Krange_real hk₁
    obtain ⟨h2, -⟩ := SK.mem_Krange_real hk₂
    have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
    have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
    have hY1 : 1 ≤ (k₂ : ℝ) * T / (2 * π * k₁) := SK.one_le_Y hθ'.le hT40 hk₁ h2
    have hRHS : 0 ≤ 3 * C₁ * ((1 / (k₂ : ℝ)) * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
        * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by positivity
    by_cases hsq : Squarefree k₂
    · rw [innerSeries_eq_Vsh w.h hT0 h1 hsq α ν β]
      have hq : Squarefree (k₂ / Nat.gcd k₁ k₂) :=
        hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
      have hV := htw _ hq _ hY1 α ν β (hα.trans hρη) (hν.trans hρη) (hβ.trans hρη)
        (4 * rhoT T) (by linarith) (by linarith) (by linarith)
      have hc : ‖((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ)‖ ≤ 1 / (k₂ : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hk2]
        apply div_le_div_of_nonneg_right _ hk2.le
        calc |bcoef θ T k₁| * |bcoef θ T k₂| ≤ 1 * 1 :=
              mul_le_mul (SK.abs_bcoef_le_one hk₁) (SK.abs_bcoef_le_one hk₂) (abs_nonneg _)
                zero_le_one
          _ = 1 := one_mul 1
      have hpw := SK.norm_ratio_cpow_le (by linarith : θ ≤ 1) hTone hk₁ hk₂ hww
      rw [norm_mul, norm_mul]
      calc ‖((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ)‖ * (‖((k₂ : ℂ) / (k₁ : ℂ)) ^ ww‖
            * ‖Vsh w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β
              - (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
                PhiT w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))‖)
          ≤ (1 / (k₂ : ℝ)) * (3 * (C₁ * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
              * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η))) :=
            mul_le_mul hc (mul_le_mul hpw hV (norm_nonneg _) (by norm_num))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = 3 * C₁ * ((1 / (k₂ : ℝ)) * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
              * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by ring
    · have hb : bcoef θ T k₂ = 0 := by
        unfold bcoef
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp
      rw [hb]
      simpa using hRHS
  have hS := hC₂ T hTone.le
  have hpow : T ^ (1 / 2 + θ + 3 * η) ≤ T ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hTone.le (by linarith)
  have hS' : ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, (1 / (k₂ : ℝ))
        * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
        * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η) ≤ max C₂ 0 * T ^ (1 - η) :=
    calc _ ≤ C₂ * T ^ (1 / 2 + θ + 3 * η) := hS
      _ ≤ max C₂ 0 * T ^ (1 / 2 + θ + 3 * η) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C₂ 0 * T ^ (1 - η) := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
  rw [hD, norm_mul]
  have h2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  calc 2 * ‖∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
            ((∑' M : ℕ, ash α ν β M *
                ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ))
              - (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
                PhiT w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))‖
      ≤ 2 * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          3 * C₁ * ((1 / (k₂ : ℝ)) * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
            * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => hterm k₁ hk₁ k₂ hk₂)
    _ = 2 * (3 * C₁ * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, (1 / (k₂ : ℝ))
          * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
          * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by
        simp only [Finset.mul_sum]
    _ ≤ 2 * (3 * C₁ * (max C₂ 0 * T ^ (1 - η))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS' (by positivity)) (by norm_num)
    _ = 2 * (3 * C₁ * max C₂ 0) * T ^ (1 - η) := by ring
end BHB.MTP
end
end Src_BHB_MainTP_SumK
section Src_BHB_MainTP_Diag
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.MTP
def u2 (ε α ν β w : ℂ) (q : ℕ) : ℂ := ∏ p ∈ q.primeFactors, taup ε α ν β w p / (p : ℂ)
namespace DG
theorem cpow_eq_prod {m : ℕ} (hm : Squarefree m) (s : ℂ) :
    (m : ℂ) ^ s = ∏ p ∈ m.primeFactors, (p : ℂ) ^ s := by
  have key : ∀ t : Finset ℕ, (((∏ p ∈ t, p : ℕ) : ℕ) : ℂ) ^ s = ∏ p ∈ t, (p : ℂ) ^ s := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, ih]
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
  exact key _
theorem sum_divisors_prod_mul_prod {g : ℕ} (hg : Squarefree g) (F H : ℕ → ℂ) :
    ∑ n ∈ g.divisors, (∏ p ∈ n.primeFactors, F p) * ∏ p ∈ (g / n).primeFactors, H p
      = ∏ p ∈ g.primeFactors, (F p + H p) := by
  have hm := (ArithmeticFunction.IsMultiplicative.prodPrimeFactors F).mul
    (ArithmeticFunction.IsMultiplicative.prodPrimeFactors H)
  have h1 : (ArithmeticFunction.prodPrimeFactors F * ArithmeticFunction.prodPrimeFactors H) g
      = ∑ n ∈ g.divisors, (∏ p ∈ n.primeFactors, F p) * ∏ p ∈ (g / n).primeFactors, H p := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (f := fun a b => ArithmeticFunction.prodPrimeFactors F a
        * ArithmeticFunction.prodPrimeFactors H b)]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨⟨m, hm⟩, hg0⟩ := Nat.mem_divisors.mp hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hm
      exact hg0 hm
    have hgn : g / n = m := by
      rw [hm]
      exact Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hn0)
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hm
      exact hg0 hm
    rw [hgn, ArithmeticFunction.prodPrimeFactors_apply hn0,
      ArithmeticFunction.prodPrimeFactors_apply hm0]
  have h2 : (ArithmeticFunction.prodPrimeFactors F * ArithmeticFunction.prodPrimeFactors H) g
      = ∏ p ∈ g.primeFactors,
          (ArithmeticFunction.prodPrimeFactors F * ArithmeticFunction.prodPrimeFactors H) p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hg]
    exact hm.map_prod_of_prime _ fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [← h1, h2]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp1 : ∀ K : ℕ → ℂ, ArithmeticFunction.prodPrimeFactors K p = K p := by
    intro K
    rw [ArithmeticFunction.prodPrimeFactors_apply hpp.ne_zero, hpp.primeFactors,
      Finset.prod_singleton]
  have h11 : ∀ K : ℕ → ℂ, ArithmeticFunction.prodPrimeFactors K 1 = 1 := by
    intro K
    rw [ArithmeticFunction.prodPrimeFactors_apply one_ne_zero, Nat.primeFactors_one,
      Finset.prod_empty]
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (f := fun a b => ArithmeticFunction.prodPrimeFactors F a
        * ArithmeticFunction.prodPrimeFactors H b),
    hpp.sum_divisors, Nat.div_self hpp.pos, Nat.div_one, hp1, hp1, h11, h11]
  ring
theorem u2_mul {m q : ℕ} (h : Nat.Coprime m q) (ε α ν β w : ℂ) :
    u2 ε α ν β w (m * q) = u2 ε α ν β w m * u2 ε α ν β w q := by
  unfold u2
  rw [Nat.Coprime.primeFactors_mul h, Finset.prod_union h.disjoint_primeFactors]
theorem u2_eq_div {q : ℕ} (hq : Squarefree q) (ε α ν β w : ℂ) :
    u2 ε α ν β w q = (∏ p ∈ q.primeFactors, taup ε α ν β w p) / (q : ℂ) := by
  unfold u2
  rw [Finset.prod_div_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq]
end DG
theorem cpow_mul_Thq_eq_u2 {q : ℕ} (hq : Squarefree q) (ε α ν β w : ℂ) :
    (q : ℂ) ^ (ε + w) * Thq α ν β q (1 + ε) = u2 ε α ν β w q := by
  rw [DG.cpow_eq_prod hq, Thq, u2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  unfold taup
  rw [Complex.cpow_add 1 (ε + w) hp0, Complex.cpow_one]
  field_simp
theorem psi_add_prime {p : ℕ} (hp : p.Prime) (ε α ν β w : ℂ) :
    (1 - thp α ν β p (1 + ε)) / (p : ℂ)
        + (p : ℂ) ^ (-1 - (ε + w)) * (taup ε α ν β w p / (p : ℂ))
      = 1 / (p : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h : (p : ℂ) ^ (-1 - (ε + w)) * (p : ℂ) ^ (1 + (ε + w)) = 1 := by
    rw [← Complex.cpow_add _ _ hp0, show -1 - (ε + w) + (1 + (ε + w)) = 0 by ring,
      Complex.cpow_zero]
  unfold taup
  linear_combination (thp α ν β p (1 + ε) / (p : ℂ)) * h
namespace DG
theorem sum_psi_eq {g : ℕ} (hg : Squarefree g) (ε α ν β w : ℂ) :
    ∑ n ∈ g.divisors, psiN ε α ν β n * ((g / n : ℕ) : ℂ) ^ (-1 - (ε + w)) * u2 ε α ν β w (g / n)
      = 1 / (g : ℂ) := by
  have h := sum_divisors_prod_mul_prod hg (fun p => (1 - thp α ν β p (1 + ε)) / (p : ℂ))
    (fun p => (p : ℂ) ^ (-1 - (ε + w)) * (taup ε α ν β w p / (p : ℂ)))
  have e1 : ∀ n ∈ g.divisors,
      psiN ε α ν β n * ((g / n : ℕ) : ℂ) ^ (-1 - (ε + w)) * u2 ε α ν β w (g / n)
        = (∏ p ∈ n.primeFactors, (1 - thp α ν β p (1 + ε)) / (p : ℂ))
          * ∏ p ∈ (g / n).primeFactors, (p : ℂ) ^ (-1 - (ε + w)) * (taup ε α ν β w p / (p : ℂ)) := by
    intro n hn
    have hsq : Squarefree (g / n) :=
      hg.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hn))
    rw [cpow_eq_prod hsq, u2, mul_assoc, ← Finset.prod_mul_distrib]
    rfl
  calc _ = ∏ p ∈ g.primeFactors, ((1 - thp α ν β p (1 + ε)) / (p : ℂ)
          + (p : ℂ) ^ (-1 - (ε + w)) * (taup ε α ν β w p / (p : ℂ))) := by
        rw [Finset.sum_congr rfl e1]
        exact h
    _ = ∏ p ∈ g.primeFactors, (1 / (p : ℂ)) :=
        Finset.prod_congr rfl fun p hp => psi_add_prime (Nat.prime_of_mem_primeFactors hp) ε α ν β w
    _ = 1 / (g : ℂ) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree hg]
theorem pair_identity_aux {g a q : ℕ} (h1 : Squarefree (g * a)) (h2 : Squarefree (g * q))
    (ε α ν β w : ℂ) :
    ((g * a : ℕ) : ℂ) ^ (-1 - (ε + w)) * ((g * q : ℕ) : ℂ) ^ (ε + w) * Thq α ν β q (1 + ε)
      = ∑ n ∈ g.divisors, psiN ε α ν β n * ((g * a / n : ℕ) : ℂ) ^ (-1 - (ε + w))
          * u2 ε α ν β w (g * q / n) := by
  have hgq : Nat.Coprime g q := Nat.coprime_of_squarefree_mul h2
  have hgs : Squarefree g := h1.of_mul_left
  have hqs : Squarefree q := h2.of_mul_right
  have hg0c : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hgs.ne_zero
  have hR : ∀ n ∈ g.divisors,
      psiN ε α ν β n * ((g * a / n : ℕ) : ℂ) ^ (-1 - (ε + w)) * u2 ε α ν β w (g * q / n)
        = (a : ℂ) ^ (-1 - (ε + w)) * u2 ε α ν β w q
          * (psiN ε α ν β n * ((g / n : ℕ) : ℂ) ^ (-1 - (ε + w)) * u2 ε α ν β w (g / n)) := by
    intro n hn
    have hnd : n ∣ g := Nat.dvd_of_mem_divisors hn
    have hn0 : 0 < n := Nat.pos_of_mem_divisors hn
    obtain ⟨m, hm⟩ := hnd
    have e0 : g / n = m := by
      rw [hm]
      exact Nat.mul_div_cancel_left m hn0
    have e1 : g * a / n = m * a := by
      rw [hm, mul_assoc]
      exact Nat.mul_div_cancel_left _ hn0
    have e2 : g * q / n = m * q := by
      rw [hm, mul_assoc]
      exact Nat.mul_div_cancel_left _ hn0
    have hcop : Nat.Coprime m q :=
      Nat.Coprime.coprime_dvd_left ⟨n, by rw [hm, mul_comm]⟩ hgq
    rw [e0, e1, e2, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, u2_mul hcop]
    ring
  rw [Finset.sum_congr rfl hR, ← Finset.mul_sum, sum_psi_eq hgs]
  have hgg : (g : ℂ) ^ (-1 - (ε + w)) * (g : ℂ) ^ (ε + w) = 1 / (g : ℂ) := by
    rw [← Complex.cpow_add _ _ hg0c, show -1 - (ε + w) + (ε + w) = -1 by ring,
      Complex.cpow_neg_one, one_div]
  have hq' := cpow_mul_Thq_eq_u2 hqs ε α ν β w
  rw [Nat.cast_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
    Complex.natCast_mul_natCast_cpow]
  linear_combination ((a : ℂ) ^ (-1 - (ε + w)) * (q : ℂ) ^ (ε + w) * Thq α ν β q (1 + ε)) * hgg
    + ((a : ℂ) ^ (-1 - (ε + w)) * (1 / (g : ℂ))) * hq'
end DG
theorem pair_identity {k₁ k₂ : ℕ} (h1 : Squarefree k₁) (h2 : Squarefree k₂) (ε α ν β w : ℂ) :
    (k₁ : ℂ) ^ (-1 - (ε + w)) * (k₂ : ℂ) ^ (ε + w) * Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε)
      = ∑ n ∈ (Nat.gcd k₁ k₂).divisors, psiN ε α ν β n * ((k₁ / n : ℕ) : ℂ) ^ (-1 - (ε + w))
          * u2 ε α ν β w (k₂ / n) := by
  have hg0 : 0 < Nat.gcd k₁ k₂ := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero h1.ne_zero)
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left k₁ k₂
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_right k₁ k₂
  have hqq : k₂ / Nat.gcd k₁ k₂ = q := Nat.div_eq_of_eq_mul_right hg0 hq
  rw [hqq]
  generalize Nat.gcd k₁ k₂ = g at ha hq ⊢
  subst ha hq
  exact DG.pair_identity_aux h1 h2 ε α ν β w
namespace DG
theorem sum_divisors_gcd (f : ℕ → ℂ) {N k₁ k₂ : ℕ} (h₁ : k₁ ∈ Finset.Icc 1 N) :
    ∑ n ∈ (Nat.gcd k₁ k₂).divisors, f n
      = ∑ n ∈ Finset.Icc 1 N, if n ∣ k₁ ∧ n ∣ k₂ then f n else 0 := by
  rw [Finset.mem_Icc] at h₁
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨hn1, hn2⟩, _⟩
    have hk : 0 < k₁ := h₁.1
    exact ⟨⟨Nat.pos_of_dvd_of_pos hn1 hk, (Nat.le_of_dvd hk hn1).trans h₁.2⟩, hn1, hn2⟩
  · rintro ⟨_, hn1, hn2⟩
    refine ⟨⟨hn1, hn2⟩, ?_⟩
    exact Nat.gcd_ne_zero_left (by omega)
theorem sum_multiples (f : ℕ → ℂ) (N : ℕ) {n : ℕ} (hn0 : 0 < n) :
    ∑ k ∈ Finset.Icc 1 N, (if n ∣ k then f k else 0) = ∑ a ∈ Finset.Icc 1 (N / n), f (n * a) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun a => n * a) (fun k => k / n) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.mul_pos hn0 ha.1, ?_⟩, dvd_mul_right n a⟩
    calc n * a ≤ n * (N / n) := Nat.mul_le_mul_left n ha.2
      _ ≤ N := Nat.mul_div_le N n
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_Icc]
    obtain ⟨⟨hk1, hkN⟩, c, rfl⟩ := hk
    rw [Nat.mul_div_cancel_left c hn0]
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos c with h | h
      · subst h
        simp at hk1
      · exact h
    · exact (Nat.le_div_iff_mul_le hn0).mpr (by rw [mul_comm]; exact hkN)
  · intro a _
    exact Nat.mul_div_cancel_left a hn0
  · intro k hk
    rw [Finset.mem_filter] at hk
    exact Nat.mul_div_cancel' hk.2
  · intro a _
    rfl
theorem sum_moebius_mul (G : ℕ → ℂ) (M n : ℕ) :
    ∑ a ∈ Finset.Icc 1 M, (μ (n * a) : ℂ) * G a
      = (μ n : ℂ) * ∑ a ∈ (Finset.Icc 1 M).filter (fun a => Nat.Coprime a n), (μ a : ℂ) * G a := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hc : Nat.Coprime a n
  · rw [if_pos hc, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc.symm]
    push_cast
    ring
  · rw [if_neg hc]
    have h0 : μ (n * a) = 0 := by
      apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
      intro hsq
      exact hc (Nat.coprime_of_squarefree_mul hsq).symm
    rw [h0]
    simp
theorem sum_A (y : ℝ) (lam : ℂ) {n : ℕ} (hn0 : 0 < n) :
    ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (if n ∣ k then (μ k : ℂ) * (Pm y k : ℂ) * ((k / n : ℕ) : ℂ) ^ (-1 - lam)
        else 0)
      = (μ n : ℂ) * AAn y lam n := by
  rw [sum_multiples _ _ hn0]
  have e : ∀ a ∈ Finset.Icc 1 (⌊y⌋₊ / n),
      (μ (n * a) : ℂ) * (Pm y (n * a) : ℂ) * ((n * a / n : ℕ) : ℂ) ^ (-1 - lam)
        = (μ (n * a) : ℂ) * ((a : ℂ) ^ (-1 - lam) * (Pm y (n * a) : ℂ)) := by
    intro a _
    rw [Nat.mul_div_cancel_left a hn0]
    ring
  rw [Finset.sum_congr rfl e, sum_moebius_mul, AAn, Nat.floor_div_natCast]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  ring
theorem sum_B (y : ℝ) (ε α ν β w : ℂ) {n : ℕ} (hn0 : 0 < n) :
    ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (if n ∣ k then (μ k : ℂ) * (Pm y k : ℂ) * u2 ε α ν β w (k / n)
        else 0)
      = (μ n : ℂ) * QQn y ε α ν β w n := by
  rw [sum_multiples _ _ hn0]
  have e : ∀ a ∈ Finset.Icc 1 (⌊y⌋₊ / n),
      (μ (n * a) : ℂ) * (Pm y (n * a) : ℂ) * u2 ε α ν β w (n * a / n)
        = (μ (n * a) : ℂ) * (u2 ε α ν β w a * (Pm y (n * a) : ℂ)) := by
    intro a _
    rw [Nat.mul_div_cancel_left a hn0]
    ring
  rw [Finset.sum_congr rfl e, sum_moebius_mul, QQn, Nat.floor_div_natCast]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hs : Squarefree a
  · rw [u2_eq_div hs]
    ring
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    simp
end DG
theorem SS_diag (y : ℝ) (ε α ν β w : ℂ) :
    SS y ε α ν β w
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℂ)) ^ 2 * psiN ε α ν β n * AAn y (ε + w) n
          * QQn y ε α ν β w n := by
  set N := ⌊y⌋₊ with hN
  set A : ℕ → ℕ → ℂ := fun n k =>
    if n ∣ k then (μ k : ℂ) * (Pm y k : ℂ) * ((k / n : ℕ) : ℂ) ^ (-1 - (ε + w)) else 0 with hA
  set B : ℕ → ℕ → ℂ := fun n k =>
    if n ∣ k then (μ k : ℂ) * (Pm y k : ℂ) * u2 ε α ν β w (k / n) else 0 with hB
  have hstep : ∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N,
      (((μ k₁ : ℝ) * Pm y k₁ * ((μ k₂ : ℝ) * Pm y k₂) : ℝ) : ℂ) *
        ((k₁ : ℂ) ^ (-1 - (ε + w)) * (k₂ : ℂ) ^ (ε + w) * Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε))
      = ∑ n ∈ Finset.Icc 1 N, psiN ε α ν β n * A n k₁ * B n k₂ := by
    intro k₁ h₁ k₂ _
    by_cases hs : Squarefree k₁ ∧ Squarefree k₂
    · rw [pair_identity hs.1 hs.2, Finset.mul_sum, DG.sum_divisors_gcd _ h₁]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases c1 : n ∣ k₁
      · by_cases c2 : n ∣ k₂
        · rw [if_pos ⟨c1, c2⟩, hA, hB]
          simp only [if_pos c1, if_pos c2]
          push_cast
          ring
        · rw [if_neg (fun h => c2 h.2), hB]
          simp only [if_neg c2]
          ring
      · rw [if_neg (fun h => c1 h.1), hA]
        simp only [if_neg c1]
        ring
    · have h0 : (μ k₁ : ℂ) = 0 ∨ (μ k₂ : ℂ) = 0 := by
        rcases not_and_or.mp hs with h | h
        · left
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
          simp
        · right
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
          simp
      have hl : (((μ k₁ : ℝ) * Pm y k₁ * ((μ k₂ : ℝ) * Pm y k₂) : ℝ) : ℂ)
          = (μ k₁ : ℂ) * (Pm y k₁ : ℂ) * ((μ k₂ : ℂ) * (Pm y k₂ : ℂ)) := by
        push_cast
        ring
      rw [hl]
      symm
      rcases h0 with h | h
      · rw [h]
        simp only [zero_mul]
        refine Finset.sum_eq_zero fun n _ => ?_
        rw [hA]
        simp only [h, zero_mul, ite_self, mul_zero]
      · rw [h]
        simp only [zero_mul, mul_zero]
        refine Finset.sum_eq_zero fun n _ => ?_
        rw [hB]
        simp only [h, zero_mul, ite_self, mul_zero]
  unfold SS
  rw [Finset.sum_congr rfl fun k₁ h₁ => Finset.sum_congr rfl fun k₂ h₂ => hstep k₁ h₁ k₂ h₂]
  rw [Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  have e2 : ∑ k₁ ∈ Finset.Icc 1 N, ∑ k₂ ∈ Finset.Icc 1 N, psiN ε α ν β n * A n k₁ * B n k₂
      = psiN ε α ν β n * ((∑ k₁ ∈ Finset.Icc 1 N, A n k₁) * (∑ k₂ ∈ Finset.Icc 1 N, B n k₂)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    ring
  rw [e2, hA, hB, DG.sum_A y (ε + w) hn0, DG.sum_B y ε α ν β w hn0]
  ring
end BHB.MTP
end
end Src_BHB_MainTP_Diag
section Src_BHB_MainTP_Local
open MeasureTheory Complex
open scoped BigOperators Nat Real
noncomputable section
namespace BHB.MTP
namespace LO
theorem exp_le_of_le {x : ℝ} (hx : x ≤ 7 / 100) : Real.exp x ≤ 27 / 25 := by
  have h1 : Real.exp x ≤ Real.exp (7 / 100) := Real.exp_le_exp.mpr hx
  have h2 : 1 - 7 / 100 ≤ Real.exp (-(7 / 100 : ℝ)) := by
    have := Real.add_one_le_exp (-(7 / 100 : ℝ))
    linarith
  have h3 : Real.exp (7 / 100) * Real.exp (-(7 / 100 : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h4 := Real.exp_pos (7 / 100 : ℝ)
  nlinarith
theorem hasDerivAt_cexp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => exp (c * (t : ℂ))) (c * exp (c * (t : ℂ))) t := by
  have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) (c * 1) t := h0.const_mul c
  exact h1.cexp.congr_deriv (by ring)
theorem hasDerivAt_mul_cexp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => c * exp (c * (t : ℂ))) (c * (c * exp (c * (t : ℂ)))) t :=
  (hasDerivAt_cexp_mul c t).const_mul c
theorem contDiff_cexp_mul (c : ℂ) (n : ℕ) : ContDiff ℝ n (fun t : ℝ => exp (c * (t : ℂ))) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
theorem norm_cexp_mul_le {ρ ly : ℝ} (hρ : 0 < ρ) (hly : ρ * ly ≤ 1 / 100) {c : ℂ}
    (hc : ‖c‖ ≤ 7 * ρ) {t : ℝ} (ht : t ∈ Set.Icc 0 ly) : ‖exp (c * (t : ℂ))‖ ≤ 27 / 25 := by
  rw [Complex.norm_exp]
  apply exp_le_of_le
  have h1 : (c * (t : ℂ)).re ≤ ‖c * (t : ℂ)‖ := Complex.re_le_norm _
  have h2 : ‖c * (t : ℂ)‖ = ‖c‖ * t := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have h3 : ‖c‖ * t ≤ 7 * ρ * ly := mul_le_mul hc ht.2 ht.1 (by positivity)
  linarith
theorem norm_five_le (a b c d e : ℂ) :
    ‖a - b + (c - d) - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  have h1 := norm_sub_le (a - b + (c - d)) e
  have h2 := norm_add_le (a - b) (c - d)
  have h3 := norm_sub_le a b
  have h4 := norm_sub_le c d
  linarith
theorem norm_exponents {ρ : ℝ} {ε α ν β w : ℂ}
    (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    ‖ε + w‖ ≤ 7 * ρ ∧ ‖w - ν‖ ≤ 2 * ρ ∧ ‖w - ν - β‖ ≤ 3 * ρ ∧ ‖w - α‖ ≤ 2 * ρ := by
  have h1 := norm_add_le ε w
  have h2 := norm_sub_le w ν
  have h3 := norm_sub_le (w - ν) β
  have h4 := norm_sub_le w α
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
end LO
theorem msh_zero (ε α ν β w : ℂ) : msh ε α ν β w 0 = 0 := by
  unfold msh
  simp
theorem contDiff_msh (ε α ν β w : ℂ) (n : ℕ) : ContDiff ℝ n (msh ε α ν β w) := by
  have h : ContDiff ℝ n (fun t : ℝ =>
      (exp ((ε + w) * (t : ℂ)) - exp (w * (t : ℂ)))
        + (exp ((w - ν) * (t : ℂ)) - exp ((w - ν - β) * (t : ℂ)))
        + (1 - exp ((w - α) * (t : ℂ)))) :=
    (((LO.contDiff_cexp_mul (ε + w) n).sub (LO.contDiff_cexp_mul w n)).add
      ((LO.contDiff_cexp_mul (w - ν) n).sub (LO.contDiff_cexp_mul (w - ν - β) n))).add
      (contDiff_const.sub (LO.contDiff_cexp_mul (w - α) n))
  exact h
theorem hasDerivAt_msh (ε α ν β w : ℂ) (t : ℝ) :
    HasDerivAt (msh ε α ν β w)
      ((ε + w) * exp ((ε + w) * t) - w * exp (w * t) + ((w - ν) * exp ((w - ν) * t)
        - (w - ν - β) * exp ((w - ν - β) * t)) - (w - α) * exp ((w - α) * t)) t := by
  have h : HasDerivAt (fun t : ℝ =>
      (exp ((ε + w) * (t : ℂ)) - exp (w * (t : ℂ)))
        + (exp ((w - ν) * (t : ℂ)) - exp ((w - ν - β) * (t : ℂ)))
        + (1 - exp ((w - α) * (t : ℂ))))
      (((ε + w) * exp ((ε + w) * t) - w * exp (w * t))
        + ((w - ν) * exp ((w - ν) * t) - (w - ν - β) * exp ((w - ν - β) * t))
        + (0 - (w - α) * exp ((w - α) * t))) t :=
    (((LO.hasDerivAt_cexp_mul (ε + w) t).fun_sub (LO.hasDerivAt_cexp_mul w t)).fun_add
      ((LO.hasDerivAt_cexp_mul (w - ν) t).fun_sub (LO.hasDerivAt_cexp_mul (w - ν - β) t))).fun_add
      ((hasDerivAt_const t (1 : ℂ)).fun_sub (LO.hasDerivAt_cexp_mul (w - α) t))
  have h' : HasDerivAt (msh ε α ν β w)
      (((ε + w) * exp ((ε + w) * t) - w * exp (w * t))
        + ((w - ν) * exp ((w - ν) * t) - (w - ν - β) * exp ((w - ν - β) * t))
        + (0 - (w - α) * exp ((w - α) * t))) t := h
  exact h'.congr_deriv (by ring)
theorem deriv_msh (ε α ν β w : ℂ) :
    deriv (msh ε α ν β w) = fun t : ℝ =>
      (ε + w) * exp ((ε + w) * t) - w * exp (w * t) + ((w - ν) * exp ((w - ν) * t)
        - (w - ν - β) * exp ((w - ν - β) * t)) - (w - α) * exp ((w - α) * t) :=
  funext fun t => (hasDerivAt_msh ε α ν β w t).deriv
theorem hasDerivAt_deriv_msh (ε α ν β w : ℂ) (t : ℝ) :
    HasDerivAt (deriv (msh ε α ν β w))
      ((ε + w) * ((ε + w) * exp ((ε + w) * t)) - w * (w * exp (w * t))
        + ((w - ν) * ((w - ν) * exp ((w - ν) * t))
          - (w - ν - β) * ((w - ν - β) * exp ((w - ν - β) * t)))
        - (w - α) * ((w - α) * exp ((w - α) * t))) t := by
  rw [deriv_msh]
  exact (((LO.hasDerivAt_mul_cexp_mul (ε + w) t).fun_sub (LO.hasDerivAt_mul_cexp_mul w t)).fun_add
    ((LO.hasDerivAt_mul_cexp_mul (w - ν) t).fun_sub
      (LO.hasDerivAt_mul_cexp_mul (w - ν - β) t))).fun_sub
    (LO.hasDerivAt_mul_cexp_mul (w - α) t)
theorem norm_deriv_msh_le {ρ ly : ℝ} (hρ : 0 < ρ) (hly : ρ * ly ≤ 1 / 100) {ε α ν β w : ℂ}
    (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 ly) : ‖deriv (msh ε α ν β w) t‖ ≤ 20 * ρ := by
  obtain ⟨n1, n2, n3, n4⟩ := LO.norm_exponents hε hα hν hβ hw
  rw [(hasDerivAt_msh ε α ν β w t).deriv]
  have hterm : ∀ {c : ℂ} {a : ℝ}, ‖c‖ ≤ a → a ≤ 7 * ρ →
      ‖c * exp (c * (t : ℂ))‖ ≤ a * (27 / 25) := by
    intro c a hc ha
    rw [norm_mul]
    exact mul_le_mul hc (LO.norm_cexp_mul_le hρ hly (hc.trans ha) ht) (norm_nonneg _)
      ((norm_nonneg _).trans hc)
  have t1 := hterm n1 le_rfl
  have t2 := hterm hw (by linarith)
  have t3 := hterm n2 (by linarith)
  have t4 := hterm n3 (by linarith)
  have t5 := hterm n4 (by linarith)
  have h5 := LO.norm_five_le ((ε + w) * exp ((ε + w) * t)) (w * exp (w * t))
    ((w - ν) * exp ((w - ν) * t)) ((w - ν - β) * exp ((w - ν - β) * t))
    ((w - α) * exp ((w - α) * t))
  linarith
theorem norm_deriv2_msh_le {ρ ly : ℝ} (hρ : 0 < ρ) (hly : ρ * ly ≤ 1 / 100) {ε α ν β w : ℂ}
    (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 ly) : ‖deriv (deriv (msh ε α ν β w)) t‖ * ly ≤ ρ := by
  obtain ⟨n1, n2, n3, n4⟩ := LO.norm_exponents hε hα hν hβ hw
  have hly0 : 0 ≤ ly := ht.1.trans ht.2
  rw [(hasDerivAt_deriv_msh ε α ν β w t).deriv]
  have hterm : ∀ {c : ℂ} {a : ℝ}, ‖c‖ ≤ a → a ≤ 7 * ρ →
      ‖c * (c * exp (c * (t : ℂ)))‖ ≤ a ^ 2 * (27 / 25) := by
    intro c a hc ha
    have ha0 : 0 ≤ a := (norm_nonneg _).trans hc
    rw [norm_mul, norm_mul, ← mul_assoc, pow_two]
    exact mul_le_mul (mul_le_mul hc hc (norm_nonneg _) ha0)
      (LO.norm_cexp_mul_le hρ hly (hc.trans ha) ht) (norm_nonneg _) (mul_nonneg ha0 ha0)
  have t1 := hterm n1 le_rfl
  have t2 := hterm hw (by linarith)
  have t3 := hterm n2 (by linarith)
  have t4 := hterm n3 (by linarith)
  have t5 := hterm n4 (by linarith)
  have h5 := LO.norm_five_le ((ε + w) * ((ε + w) * exp ((ε + w) * t))) (w * (w * exp (w * t)))
    ((w - ν) * ((w - ν) * exp ((w - ν) * t)))
    ((w - ν - β) * ((w - ν - β) * exp ((w - ν - β) * t)))
    ((w - α) * ((w - α) * exp ((w - α) * t)))
  have hb : ‖(ε + w) * ((ε + w) * exp ((ε + w) * t)) - w * (w * exp (w * t))
        + ((w - ν) * ((w - ν) * exp ((w - ν) * t))
          - (w - ν - β) * ((w - ν - β) * exp ((w - ν - β) * t)))
        - (w - α) * ((w - α) * exp ((w - α) * t))‖ ≤ 67 * (27 / 25) * ρ ^ 2 := by
    nlinarith
  calc _ ≤ 67 * (27 / 25) * ρ ^ 2 * ly := mul_le_mul_of_nonneg_right hb hly0
    _ = 67 * (27 / 25) * ρ * (ρ * ly) := by ring
    _ ≤ 67 * (27 / 25) * ρ * (1 / 100) := mul_le_mul_of_nonneg_left hly (by positivity)
    _ ≤ ρ := by linarith
theorem norm_msh_le {ρ ly : ℝ} (hρ : 0 < ρ) (hly : ρ * ly ≤ 1 / 100) {ε α ν β w : ℂ}
    (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 ly) : ‖msh ε α ν β w t‖ ≤ 20 * ρ * t := by
  have h := (convex_Icc (0 : ℝ) ly).norm_image_sub_le_of_norm_deriv_le
    (f := msh ε α ν β w) (C := 20 * ρ)
    (fun x _ => (hasDerivAt_msh ε α ν β w x).differentiableAt)
    (fun x hx => norm_deriv_msh_le hρ hly hε hα hν hβ hw hx)
    (Set.left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  rw [msh_zero, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
  exact h
theorem thp_one_add_eq {p : ℕ} (hp : p.Prime) (ε α ν β : ℂ) :
    thp α ν β p (1 + ε)
      = 1 - (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε)) * (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε - α))
          * (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε - ν - β))
          / ((1 - (p : ℂ)⁻¹) * (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε - ν))) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have key : ∀ z : ℂ, (p : ℂ) ^ (-(1 + ε) - z) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε - z) := by
    intro z
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hp0]
    congr 1
    ring
  have k0 : (p : ℂ) ^ (-(1 + ε)) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε) := by
    have := key 0
    simpa using this
  have k3 : (p : ℂ) ^ (-(1 + ε) - ν - β) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε - ν - β) := by
    have := key (ν + β)
    rwa [show -(1 + ε) - (ν + β) = -(1 + ε) - ν - β by ring,
      show -ε - (ν + β) = -ε - ν - β by ring] at this
  have hfrac : (p : ℂ) / ((p : ℂ) - 1) = (1 - (p : ℂ)⁻¹)⁻¹ := by
    have : 1 - (p : ℂ)⁻¹ = ((p : ℂ) - 1) / p := by
      field_simp
    rw [this, inv_div]
  have hdd : ∀ a b c : ℂ, a / (b * c) = b⁻¹ * (a / c) := by
    intro a b c
    rw [mul_comm b c, ← div_div]
    ring
  unfold thp
  rw [k0, key α, k3, key ν, hfrac, hdd]
theorem one_sub_cpow_mul_Ep {p : ℕ} (hp : p.Prime) (ε α ν β w : ℂ) :
    1 - (p : ℂ) ^ (ε + w) * ((p : ℂ) ^ (-ε) * (1 + (p : ℂ) ^ (-α) + (p : ℂ) ^ (-ν - β)
        - (p : ℂ) ^ (-ν)) - 1)
      = msh ε α ν β w (Real.log p) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have key : ∀ z : ℂ, (p : ℂ) ^ z = exp (z * ((Real.log p : ℝ) : ℂ)) := by
    intro z
    rw [Complex.cpow_def_of_ne_zero hp0, ← Complex.natCast_log, mul_comm]
  unfold msh
  rw [key (ε + w), key (-ε), key (-α), key (-ν - β), key (-ν)]
  set L : ℂ := ((Real.log p : ℝ) : ℂ) with hL
  have h1 : exp ((ε + w) * L) * exp (-ε * L) = exp (w * L) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h2 : exp ((ε + w) * L) * exp (-ε * L) * exp (-α * L) = exp ((w - α) * L) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have h3 : exp ((ε + w) * L) * exp (-ε * L) * exp ((-ν - β) * L) = exp ((w - ν - β) * L) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have h4 : exp ((ε + w) * L) * exp (-ε * L) * exp (-ν * L) = exp ((w - ν) * L) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  linear_combination -h1 - h2 - h3 + h4
namespace LO
theorem norm_cpow_neg_sub_one_le {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : ‖u‖ * Real.log p ≤ 1) :
    ‖(p : ℂ) ^ (-u) - 1‖ ≤ 2 * (‖u‖ * Real.log p) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  rw [Complex.cpow_def_of_ne_zero hp0, ← Complex.natCast_log]
  have hn : ‖((Real.log p : ℝ) : ℂ) * (-u)‖ = ‖u‖ * Real.log p := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog, mul_comm]
  have := Complex.norm_exp_sub_one_le (x := ((Real.log p : ℝ) : ℂ) * (-u)) (by rw [hn]; exact hu)
  rwa [hn] at this
theorem norm_cpow_le {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : ‖z‖ * Real.log p ≤ 7 / 100) :
    ‖(p : ℂ) ^ z‖ ≤ 27 / 25 := by
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Real.rpow_def_of_pos hpr]
  apply exp_le_of_le
  have h1 : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have h2 : Real.log p * z.re ≤ Real.log p * ‖z‖ := mul_le_mul_of_nonneg_left h1 hlog
  linarith
def numA (X d₁ d₂ d₃ d₄ : ℂ) : ℂ :=
  (1 - X) ^ 2 * (d₁ + d₂ + d₃ - d₄) - (1 - X) * X * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃)
    + X ^ 2 * (d₁ * d₂ * d₃)
def numB (X d₁ d₂ d₃ d₄ : ℂ) : ℂ :=
  -((1 - X) * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃)) + X * (d₁ * d₂ * d₃)
    + (1 - X) * ((d₁ + d₂ + d₃) * d₄) - (1 - X) * d₄ ^ 2
def den (X d₄ : ℂ) : ℂ := (1 - X) * (1 - X * (1 + d₄))
theorem alg_a (X d₁ d₂ d₃ d₄ : ℂ) (hD : den X d₄ ≠ 0) :
    1 - (1 - X * (1 + d₁)) * (1 - X * (1 + d₂)) * (1 - X * (1 + d₃)) / den X d₄ - X
      = X * numA X d₁ d₂ d₃ d₄ / den X d₄ := by
  rw [eq_div_iff hD, sub_mul, sub_mul, div_mul_cancel₀ _ hD]
  unfold numA den
  ring
theorem alg_b (X d₁ d₂ d₃ d₄ : ℂ) (hX : X ≠ 0) (hD : den X d₄ ≠ 0) :
    X⁻¹ * (1 - (1 - X * (1 + d₁)) * (1 - X * (1 + d₂)) * (1 - X * (1 + d₃)) / den X d₄)
        - (1 + d₁ + d₂ + d₃ - d₄)
      = X * numB X d₁ d₂ d₃ d₄ / den X d₄ := by
  rw [eq_div_iff hD, sub_mul, mul_assoc, sub_mul, div_mul_cancel₀ _ hD]
  unfold numB den
  field_simp
  ring
theorem bounds {x D : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) (hD : D ≤ 16 / 100) {d₁ d₂ d₃ d₄ : ℂ}
    (h₁ : ‖d₁‖ ≤ D) (h₂ : ‖d₂‖ ≤ D) (h₃ : ‖d₃‖ ≤ D) (h₄ : ‖d₄‖ ≤ D) :
    0 < ‖den x d₄‖ ∧ ‖numA x d₁ d₂ d₃ d₄‖ ≤ 6 * D * ‖den x d₄‖
      ∧ ‖numA x d₁ d₂ d₃ d₄‖ ≤ ‖den x d₄‖ ∧ ‖numB x d₁ d₂ d₃ d₄‖ ≤ 3 * D * ‖den x d₄‖ := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans h₁
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 - x := ⟨_, rfl⟩
  have ha1 : 1 / 2 ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hxa : x ≤ a := by linarith
  have hac : (1 - (x : ℂ)) = (a : ℂ) := by
    rw [ha]
    push_cast
    ring
  have hna : ‖(a : ℂ)‖ = a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
  have hnx : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0.le]
  have hD2 : D ^ 2 ≤ 16 / 100 * D := by nlinarith
  have hD3 : D ^ 3 ≤ 16 / 100 * (16 / 100 * D) := by nlinarith [mul_nonneg hD0 hD0]
  have hden : a ^ 2 * (1 - D) ≤ ‖den x d₄‖ := by
    unfold den
    have e : (1 : ℂ) - x * (1 + d₄) = (a : ℂ) - x * d₄ := by
      rw [← hac]
      ring
    rw [hac, norm_mul, hna, e]
    have h := norm_sub_norm_le (a : ℂ) ((x : ℂ) * d₄)
    rw [hna, norm_mul, hnx] at h
    have h' : x * ‖d₄‖ ≤ a * D := mul_le_mul hxa h₄ (norm_nonneg _) ha0
    have h'' : a - a * D ≤ ‖(a : ℂ) - x * d₄‖ := by linarith
    calc a ^ 2 * (1 - D) = a * (a - a * D) := by ring
      _ ≤ a * ‖(a : ℂ) - x * d₄‖ := mul_le_mul_of_nonneg_left h'' ha0
  have ha2 : (1 : ℝ) / 4 ≤ a ^ 2 := by nlinarith
  have hdenpos : 0 < ‖den x d₄‖ := by
    have : 0 < a ^ 2 * (1 - D) := by
      have : (0 : ℝ) < 1 - D := by linarith
      positivity
    linarith
  have hmul : ∀ {u v : ℂ}, ‖u‖ ≤ D → ‖v‖ ≤ D → ‖u * v‖ ≤ D ^ 2 := by
    intro u v hu hv
    rw [norm_mul, pow_two]
    exact mul_le_mul hu hv (norm_nonneg _) hD0
  have hs0 : ‖d₁ + d₂ + d₃‖ ≤ 3 * D := by
    have h1 := norm_add_le (d₁ + d₂) d₃
    have h2 := norm_add_le d₁ d₂
    linarith
  have hs1 : ‖d₁ + d₂ + d₃ - d₄‖ ≤ 4 * D := by
    have h1 := norm_sub_le (d₁ + d₂ + d₃) d₄
    linarith
  have hs2 : ‖d₁ * d₂ + d₁ * d₃ + d₂ * d₃‖ ≤ 3 * D ^ 2 := by
    have h1 := norm_add_le (d₁ * d₂ + d₁ * d₃) (d₂ * d₃)
    have h2 := norm_add_le (d₁ * d₂) (d₁ * d₃)
    have h3 := hmul h₁ h₂
    have h4 := hmul h₁ h₃
    have h5 := hmul h₂ h₃
    linarith
  have hs3 : ‖d₁ * d₂ * d₃‖ ≤ D ^ 3 := by
    rw [norm_mul, pow_succ]
    exact mul_le_mul (hmul h₁ h₂) h₃ (norm_nonneg _) (by positivity)
  have hs4 : ‖(d₁ + d₂ + d₃) * d₄‖ ≤ 3 * D ^ 2 := by
    rw [norm_mul]
    calc ‖d₁ + d₂ + d₃‖ * ‖d₄‖ ≤ 3 * D * D :=
          mul_le_mul hs0 h₄ (norm_nonneg _) (by positivity)
      _ = 3 * D ^ 2 := by ring
  have hs5 : ‖d₄ ^ 2‖ ≤ D ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h₄ 2
  have hax : a * x ≤ a ^ 2 := by nlinarith
  have hxx : x ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hx0.le hxa 2
  have hA : ‖numA x d₁ d₂ d₃ d₄‖ ≤ a ^ 2 * (4 * D + 3 * D ^ 2 + D ^ 3) := by
    unfold numA
    rw [hac]
    have t1 : ‖(a : ℂ) ^ 2 * (d₁ + d₂ + d₃ - d₄)‖ ≤ a ^ 2 * (4 * D) := by
      rw [norm_mul, norm_pow, hna]
      exact mul_le_mul_of_nonneg_left hs1 (by positivity)
    have t2 : ‖(a : ℂ) * x * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃)‖ ≤ a ^ 2 * (3 * D ^ 2) := by
      rw [norm_mul, norm_mul, hna, hnx]
      exact mul_le_mul hax hs2 (norm_nonneg _) (by positivity)
    have t3 : ‖(x : ℂ) ^ 2 * (d₁ * d₂ * d₃)‖ ≤ a ^ 2 * D ^ 3 := by
      rw [norm_mul, norm_pow, hnx]
      exact mul_le_mul hxx hs3 (norm_nonneg _) (by positivity)
    have h1 := norm_add_le ((a : ℂ) ^ 2 * (d₁ + d₂ + d₃ - d₄)
      - (a : ℂ) * x * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃)) ((x : ℂ) ^ 2 * (d₁ * d₂ * d₃))
    have h2 := norm_sub_le ((a : ℂ) ^ 2 * (d₁ + d₂ + d₃ - d₄))
      ((a : ℂ) * x * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃))
    calc _ ≤ a ^ 2 * (4 * D) + a ^ 2 * (3 * D ^ 2) + a ^ 2 * D ^ 3 := by linarith
      _ = a ^ 2 * (4 * D + 3 * D ^ 2 + D ^ 3) := by ring
  have hB : ‖numB x d₁ d₂ d₃ d₄‖ ≤ a * (7 * D ^ 2 + D ^ 3) := by
    unfold numB
    rw [hac]
    have t1 : ‖(a : ℂ) * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃)‖ ≤ a * (3 * D ^ 2) := by
      rw [norm_mul, hna]
      exact mul_le_mul_of_nonneg_left hs2 ha0
    have t2 : ‖(x : ℂ) * (d₁ * d₂ * d₃)‖ ≤ a * D ^ 3 := by
      rw [norm_mul, hnx]
      exact mul_le_mul hxa hs3 (norm_nonneg _) ha0
    have t3 : ‖(a : ℂ) * ((d₁ + d₂ + d₃) * d₄)‖ ≤ a * (3 * D ^ 2) := by
      rw [norm_mul, hna]
      exact mul_le_mul_of_nonneg_left hs4 ha0
    have t4 : ‖(a : ℂ) * d₄ ^ 2‖ ≤ a * D ^ 2 := by
      rw [norm_mul, hna]
      exact mul_le_mul_of_nonneg_left hs5 ha0
    have h1 := norm_sub_le (-((a : ℂ) * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃)) + (x : ℂ) * (d₁ * d₂ * d₃)
      + (a : ℂ) * ((d₁ + d₂ + d₃) * d₄)) ((a : ℂ) * d₄ ^ 2)
    have h2 := norm_add_le (-((a : ℂ) * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃))
      + (x : ℂ) * (d₁ * d₂ * d₃)) ((a : ℂ) * ((d₁ + d₂ + d₃) * d₄))
    have h3 := norm_add_le (-((a : ℂ) * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃)))
      ((x : ℂ) * (d₁ * d₂ * d₃))
    rw [norm_neg] at h3
    calc _ ≤ a * (3 * D ^ 2) + a * D ^ 3 + a * (3 * D ^ 2) + a * D ^ 2 := by linarith
      _ = a * (7 * D ^ 2 + D ^ 3) := by ring
  refine ⟨hdenpos, ?_, ?_, ?_⟩
  ·
    have h1 : 4 * D + 3 * D ^ 2 + D ^ 3 ≤ 6 * D * (1 - D) := by nlinarith
    calc ‖numA x d₁ d₂ d₃ d₄‖ ≤ a ^ 2 * (4 * D + 3 * D ^ 2 + D ^ 3) := hA
      _ ≤ a ^ 2 * (6 * D * (1 - D)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 6 * D * (a ^ 2 * (1 - D)) := by ring
      _ ≤ 6 * D * ‖den x d₄‖ := mul_le_mul_of_nonneg_left hden (by positivity)
  · have h1 : 4 * D + 3 * D ^ 2 + D ^ 3 ≤ 1 - D := by nlinarith
    calc ‖numA x d₁ d₂ d₃ d₄‖ ≤ a ^ 2 * (4 * D + 3 * D ^ 2 + D ^ 3) := hA
      _ ≤ a ^ 2 * (1 - D) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ‖den x d₄‖ := hden
  ·
    have h1 : 7 * D ^ 2 + D ^ 3 ≤ 3 / 2 * D * (1 - D) := by nlinarith
    have h2 : 3 / 2 * D * (1 - D) ≤ 3 * a * D * (1 - D) := by
      have : 0 ≤ D * (1 - D) := mul_nonneg hD0 (by linarith)
      nlinarith
    calc ‖numB x d₁ d₂ d₃ d₄‖ ≤ a * (7 * D ^ 2 + D ^ 3) := hB
      _ ≤ a * (3 * a * D * (1 - D)) := mul_le_mul_of_nonneg_left (h1.trans h2) ha0
      _ = 3 * D * (a ^ 2 * (1 - D)) := by ring
      _ ≤ 3 * D * ‖den x d₄‖ := mul_le_mul_of_nonneg_left hden (by positivity)
theorem core {ρ : ℝ} {p : ℕ} (hp : p.Prime) (hρ : 0 < ρ) (hρp : ρ * Real.log p ≤ 1 / 100)
    {ε α ν β : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) :
    ‖thp α ν β p (1 + ε) - (p : ℂ)⁻¹‖ ≤ 96 * (ρ * Real.log p) / p
    ∧ ‖1 - thp α ν β p (1 + ε)‖ ≤ 1
    ∧ ‖(p : ℂ) * thp α ν β p (1 + ε) - ((p : ℂ) ^ (-ε) * (1 + (p : ℂ) ^ (-α)
          + (p : ℂ) ^ (-ν - β) - (p : ℂ) ^ (-ν)) - 1)‖ ≤ 48 * (ρ * Real.log p) / p := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ρ * Real.log p := ⟨_, rfl⟩
  rw [← hη] at hρp ⊢
  have hη0 : 0 ≤ η := by
    rw [hη]
    exact mul_nonneg hρ.le hlog
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (p : ℝ)⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hx]
    positivity
  have hx2 : x ≤ 1 / 2 := by
    rw [hx, one_div]
    exact inv_anti₀ (by norm_num) hpr
  have hXc : (p : ℂ)⁻¹ = ((x : ℝ) : ℂ) := by
    rw [hx]
    push_cast
    rfl
  have hXc0 : ((x : ℝ) : ℂ) ≠ 0 := by
    rw [← hXc]
    exact inv_ne_zero hp0
  have hpX : (p : ℂ) = ((x : ℝ) : ℂ)⁻¹ := by
    rw [← hXc, inv_inv]
  have hnx : ‖((x : ℝ) : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0.le]
  have hdivp : ∀ c : ℝ, c / (p : ℝ) = c * x := by
    intro c
    rw [hx, div_eq_mul_inv]
  have hu : ∀ u : ℂ, ‖u‖ ≤ 8 * ρ → ‖(p : ℂ) ^ (-u) - 1‖ ≤ 16 * η := by
    intro u hu
    have h1 : ‖u‖ * Real.log p ≤ 8 * η := by
      calc ‖u‖ * Real.log p ≤ 8 * ρ * Real.log p := mul_le_mul_of_nonneg_right hu hlog
        _ = 8 * η := by rw [hη]; ring
    have := norm_cpow_neg_sub_one_le hp (u := u) (by linarith)
    linarith
  have n1 : ‖ε‖ ≤ 8 * ρ := by linarith
  have n2 : ‖ε + α‖ ≤ 8 * ρ := (norm_add_le _ _).trans (by linarith)
  have n4 : ‖ε + ν‖ ≤ 8 * ρ := (norm_add_le _ _).trans (by linarith)
  have n3 : ‖ε + ν + β‖ ≤ 8 * ρ := by
    have h1 := norm_add_le (ε + ν) β
    have h2 := norm_add_le ε ν
    linarith
  obtain ⟨d₁, hd₁⟩ : ∃ d : ℂ, d = (p : ℂ) ^ (-ε) - 1 := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d : ℂ, d = (p : ℂ) ^ (-ε - α) - 1 := ⟨_, rfl⟩
  obtain ⟨d₃, hd₃⟩ : ∃ d : ℂ, d = (p : ℂ) ^ (-ε - ν - β) - 1 := ⟨_, rfl⟩
  obtain ⟨d₄, hd₄⟩ : ∃ d : ℂ, d = (p : ℂ) ^ (-ε - ν) - 1 := ⟨_, rfl⟩
  have b₁ : ‖d₁‖ ≤ 16 * η := by
    rw [hd₁]
    exact hu ε n1
  have b₂ : ‖d₂‖ ≤ 16 * η := by
    rw [hd₂, show -ε - α = -(ε + α) by ring]
    exact hu _ n2
  have b₃ : ‖d₃‖ ≤ 16 * η := by
    rw [hd₃, show -ε - ν - β = -(ε + ν + β) by ring]
    exact hu _ n3
  have b₄ : ‖d₄‖ ≤ 16 * η := by
    rw [hd₄, show -ε - ν = -(ε + ν) by ring]
    exact hu _ n4
  have e₁ : (p : ℂ) ^ (-ε) = 1 + d₁ := by rw [hd₁]; ring
  have e₂ : (p : ℂ) ^ (-ε - α) = 1 + d₂ := by rw [hd₂]; ring
  have e₃ : (p : ℂ) ^ (-ε - ν - β) = 1 + d₃ := by rw [hd₃]; ring
  have e₄ : (p : ℂ) ^ (-ε - ν) = 1 + d₄ := by rw [hd₄]; ring
  obtain ⟨hden, hA6, hA1, hB⟩ :=
    bounds hx0 hx2 (by linarith : 16 * η ≤ 16 / 100) b₁ b₂ b₃ b₄
  have hden0 : den x d₄ ≠ 0 := norm_pos_iff.mp hden
  have hth : thp α ν β p (1 + ε)
      = 1 - (1 - (x : ℂ) * (1 + d₁)) * (1 - (x : ℂ) * (1 + d₂)) * (1 - (x : ℂ) * (1 + d₃))
          / den x d₄ := by
    rw [thp_one_add_eq hp, e₁, e₂, e₃, e₄, hXc]
    rfl
  have hquotA : ‖(x : ℂ) * numA x d₁ d₂ d₃ d₄ / den x d₄‖ ≤ x * (6 * (16 * η)) := by
    rw [norm_div, norm_mul, hnx, div_le_iff₀ hden]
    calc x * ‖numA x d₁ d₂ d₃ d₄‖ ≤ x * (6 * (16 * η) * ‖den x d₄‖) :=
          mul_le_mul_of_nonneg_left hA6 hx0.le
      _ = x * (6 * (16 * η)) * ‖den x d₄‖ := by ring
  have hquotA1 : ‖(x : ℂ) * numA x d₁ d₂ d₃ d₄ / den x d₄‖ ≤ x := by
    rw [norm_div, norm_mul, hnx, div_le_iff₀ hden]
    exact mul_le_mul_of_nonneg_left hA1 hx0.le
  have hquotB : ‖(x : ℂ) * numB x d₁ d₂ d₃ d₄ / den x d₄‖ ≤ x * (3 * (16 * η)) := by
    rw [norm_div, norm_mul, hnx, div_le_iff₀ hden]
    calc x * ‖numB x d₁ d₂ d₃ d₄‖ ≤ x * (3 * (16 * η) * ‖den x d₄‖) :=
          mul_le_mul_of_nonneg_left hB hx0.le
      _ = x * (3 * (16 * η)) * ‖den x d₄‖ := by ring
  have hA := alg_a (x : ℂ) d₁ d₂ d₃ d₄ hden0
  have hBB := alg_b (x : ℂ) d₁ d₂ d₃ d₄ hXc0 hden0
  refine ⟨?_, ?_, ?_⟩
  · rw [hth, hXc, hA, hdivp]
    linarith
  · have e : 1 - thp α ν β p (1 + ε)
        = ((1 - x : ℝ) : ℂ) - (x : ℂ) * numA x d₁ d₂ d₃ d₄ / den x d₄ := by
      rw [← hA, hth]
      push_cast
      ring
    rw [e]
    have h1 := norm_sub_le (((1 - x : ℝ) : ℂ)) ((x : ℂ) * numA x d₁ d₂ d₃ d₄ / den x d₄)
    have h2 : ‖((1 - x : ℝ) : ℂ)‖ = 1 - x := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  · have c2 : (p : ℂ) ^ (-ε) * (p : ℂ) ^ (-α) = 1 + d₂ := by
      rw [← e₂, ← Complex.cpow_add _ _ hp0]
      congr 1
    have c3 : (p : ℂ) ^ (-ε) * (p : ℂ) ^ (-ν - β) = 1 + d₃ := by
      rw [← e₃, ← Complex.cpow_add _ _ hp0]
      congr 1
      ring
    have c4 : (p : ℂ) ^ (-ε) * (p : ℂ) ^ (-ν) = 1 + d₄ := by
      rw [← e₄, ← Complex.cpow_add _ _ hp0]
      congr 1
    have e : (p : ℂ) * thp α ν β p (1 + ε) - ((p : ℂ) ^ (-ε) * (1 + (p : ℂ) ^ (-α)
          + (p : ℂ) ^ (-ν - β) - (p : ℂ) ^ (-ν)) - 1)
        = (x : ℂ) * numB x d₁ d₂ d₃ d₄ / den x d₄ := by
      rw [← hBB, hth]
      linear_combination (1 - (1 - (x : ℂ) * (1 + d₁)) * (1 - (x : ℂ) * (1 + d₂))
        * (1 - (x : ℂ) * (1 + d₃)) / den x d₄) * hpX - c2 - c3 + c4 - e₁
    rw [e, hdivp]
    linarith
end LO
theorem norm_one_sub_thp_le {ρ : ℝ} {p : ℕ} (hp : p.Prime) (hρ : 0 < ρ)
    (hρp : ρ * Real.log p ≤ 1 / 100) {ε α ν β : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ)
    (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) : ‖1 - thp α ν β p (1 + ε)‖ ≤ 1 :=
  (LO.core hp hρ hρp hε hα hν hβ).2.1
theorem norm_tfac_sub_one_le : ∃ C : ℝ, ∀ (ρ : ℝ) (p : ℕ), p.Prime → 0 < ρ →
    ρ * Real.log p ≤ 1 / 100 → ∀ ε α ν β : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖(1 - thp α ν β p (1 + ε)) * ((p : ℂ) / ((p : ℂ) - 1)) - 1‖ ≤ C * ρ * Real.log p / p := by
  refine ⟨192, ?_⟩
  intro ρ p hp hρ hρp ε α ν β hε hα hν hβ
  have h := (LO.core hp hρ hρp hε hα hν hβ).1
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    have : (p : ℂ) ≠ 1 := by exact_mod_cast hp.ne_one
    exact sub_ne_zero.mpr this
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have e : (1 - thp α ν β p (1 + ε)) * ((p : ℂ) / ((p : ℂ) - 1)) - 1
      = -(thp α ν β p (1 + ε) - (p : ℂ)⁻¹) * ((p : ℂ) / ((p : ℂ) - 1)) := by
    field_simp
    ring
  have hn : ‖(p : ℂ) / ((p : ℂ) - 1)‖ ≤ 2 := by
    have e1 : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_div, e1, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), div_le_iff₀ (by linarith)]
    linarith
  have h0 : 0 ≤ 96 * (ρ * Real.log p) / p := by positivity
  rw [e, norm_mul, norm_neg]
  calc _ ≤ 96 * (ρ * Real.log p) / p * 2 := mul_le_mul h hn (norm_nonneg _) h0
    _ = 192 * ρ * Real.log p / p := by ring
theorem norm_delta_sub_msh_le : ∃ C : ℝ, ∀ (ρ : ℝ) (p : ℕ), p.Prime → 0 < ρ →
    ρ * Real.log p ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖w‖ ≤ ρ →
    ‖(1 - taup ε α ν β w p) - msh ε α ν β w (Real.log p)‖ ≤ C * ρ * Real.log p / p := by
  refine ⟨52, ?_⟩
  intro ρ p hp hρ hρp ε α ν β w hε hα hν hβ hw
  have h := (LO.core hp hρ hρp hε hα hν hβ).2.2
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hlam : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
  have hcp : ‖(p : ℂ) ^ (ε + w)‖ ≤ 27 / 25 := by
    apply LO.norm_cpow_le hp
    calc ‖ε + w‖ * Real.log p ≤ 7 * ρ * Real.log p := mul_le_mul_of_nonneg_right hlam hlog
      _ = 7 * (ρ * Real.log p) := by ring
      _ ≤ 7 / 100 := by linarith
  have e : (1 - taup ε α ν β w p) - msh ε α ν β w (Real.log p)
      = -((p : ℂ) ^ (ε + w) * ((p : ℂ) * thp α ν β p (1 + ε) - ((p : ℂ) ^ (-ε) * (1 + (p : ℂ) ^ (-α)
          + (p : ℂ) ^ (-ν - β) - (p : ℂ) ^ (-ν)) - 1))) := by
    rw [← one_sub_cpow_mul_Ep hp ε α ν β w]
    unfold taup
    rw [Complex.cpow_add _ _ hp0, Complex.cpow_one]
    ring
  have h0 : 0 ≤ 48 * (ρ * Real.log p) / p := by positivity
  rw [e, norm_neg, norm_mul]
  calc _ ≤ 27 / 25 * (48 * (ρ * Real.log p) / p) := mul_le_mul hcp h (norm_nonneg _) (by norm_num)
    _ = 27 / 25 * 48 * (ρ * Real.log p / p) := by ring
    _ ≤ 52 * (ρ * Real.log p / p) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 52 * ρ * Real.log p / p := by ring
theorem norm_delta_le : ∃ C : ℝ, ∀ (ρ : ℝ) (p : ℕ), p.Prime → 0 < ρ →
    ρ * Real.log p ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖w‖ ≤ ρ → ‖1 - taup ε α ν β w p‖ ≤ C * ρ * Real.log p := by
  obtain ⟨C, hC⟩ := norm_delta_sub_msh_le
  refine ⟨|C| + 20, ?_⟩
  intro ρ p hp hρ hρp ε α ν β w hε hα hν hβ hw
  have h1 := hC ρ p hp hρ hρp ε α ν β w hε hα hν hβ hw
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h2 := norm_msh_le hρ hρp hε hα hν hβ hw (t := Real.log p) ⟨hlog, le_rfl⟩
  have hX : 0 ≤ ρ * Real.log p := mul_nonneg hρ.le hlog
  have h3 : C * ρ * Real.log p / p ≤ |C| * (ρ * Real.log p) := by
    rw [div_le_iff₀ (by linarith)]
    calc C * ρ * Real.log p = C * (ρ * Real.log p) := by ring
      _ ≤ |C| * (ρ * Real.log p) := mul_le_mul_of_nonneg_right (le_abs_self C) hX
      _ = |C| * (ρ * Real.log p) * 1 := by ring
      _ ≤ |C| * (ρ * Real.log p) * p :=
          mul_le_mul_of_nonneg_left hpr (mul_nonneg (abs_nonneg C) hX)
  have h4 : 1 - taup ε α ν β w p
      = ((1 - taup ε α ν β w p) - msh ε α ν β w (Real.log p)) + msh ε α ν β w (Real.log p) := by
    ring
  rw [h4]
  have h5 := norm_add_le ((1 - taup ε α ν β w p) - msh ε α ν β w (Real.log p))
    (msh ε α ν β w (Real.log p))
  calc _ ≤ |C| * (ρ * Real.log p) + 20 * ρ * Real.log p := by linarith
    _ = (|C| + 20) * ρ * Real.log p := by ring
theorem norm_dp_sub_le : ∃ C : ℝ, ∀ (ρ : ℝ) (p : ℕ), p.Prime → 0 < ρ →
    ρ * Real.log p ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖w‖ ≤ ρ →
    ‖(1 - taup ε α ν β w p) / ((p : ℂ) - 1) - msh ε α ν β w (Real.log p) / (p : ℂ)‖
      ≤ C * ρ * Real.log p / (p : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := norm_delta_sub_msh_le
  refine ⟨2 * (|C| + 20), ?_⟩
  intro ρ p hp hρ hρp ε α ν β w hε hα hν hβ hw
  have h1 := hC ρ p hp hρ hρp ε α ν β w hε hα hν hβ hw
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0r : (0 : ℝ) < p := by linarith
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    have : (p : ℂ) ≠ 1 := by exact_mod_cast hp.ne_one
    exact sub_ne_zero.mpr this
  have h2 := norm_msh_le hρ hρp hε hα hν hβ hw (t := Real.log p) ⟨hlog, le_rfl⟩
  have hX : 0 ≤ ρ * Real.log p := mul_nonneg hρ.le hlog
  have hnp1 : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
    have e1 : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have e : (1 - taup ε α ν β w p) / ((p : ℂ) - 1) - msh ε α ν β w (Real.log p) / (p : ℂ)
      = ((1 - taup ε α ν β w p) - msh ε α ν β w (Real.log p)) / ((p : ℂ) - 1)
        + msh ε α ν β w (Real.log p) / ((p : ℂ) * ((p : ℂ) - 1)) := by
    field_simp
    ring
  rw [e]
  have h3 := norm_add_le (((1 - taup ε α ν β w p) - msh ε α ν β w (Real.log p)) / ((p : ℂ) - 1))
    (msh ε α ν β w (Real.log p) / ((p : ℂ) * ((p : ℂ) - 1)))
  have hC1 : C * ρ * Real.log p / p ≤ |C| * (ρ * Real.log p) / p := by
    apply div_le_div_of_nonneg_right _ hp0r.le
    calc C * ρ * Real.log p = C * (ρ * Real.log p) := by ring
      _ ≤ |C| * (ρ * Real.log p) := mul_le_mul_of_nonneg_right (le_abs_self C) hX
  have hpp : (p : ℝ) ^ 2 ≤ 2 * ((p : ℝ) * ((p : ℝ) - 1)) := by nlinarith
  have hpp0 : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
  have t1 : ‖((1 - taup ε α ν β w p) - msh ε α ν β w (Real.log p)) / ((p : ℂ) - 1)‖
      ≤ |C| * (ρ * Real.log p) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [norm_div, hnp1, div_le_div_iff₀ (by linarith) hpp0]
    have := mul_le_mul_of_nonneg_right (h1.trans hC1) (by nlinarith : (0 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1))
    calc _ ≤ |C| * (ρ * Real.log p) / p * ((p : ℝ) * ((p : ℝ) - 1)) := this
      _ = |C| * (ρ * Real.log p) * ((p : ℝ) - 1) := by field_simp
  have t2 : ‖msh ε α ν β w (Real.log p) / ((p : ℂ) * ((p : ℂ) - 1))‖
      ≤ 20 * (ρ * Real.log p) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [norm_div, norm_mul, hnp1, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ hpp0.le
    linarith
  have hK : 0 ≤ (|C| + 20) * (ρ * Real.log p) := by positivity
  calc _ ≤ (|C| + 20) * (ρ * Real.log p) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [add_mul, add_div]
        linarith
    _ ≤ (|C| + 20) * (ρ * Real.log p) / ((p : ℝ) ^ 2 / 2) :=
        div_le_div_of_nonneg_left hK (by positivity) (by linarith)
    _ = 2 * (|C| + 20) * ρ * Real.log p / (p : ℝ) ^ 2 := by
        field_simp
end BHB.MTP
end
end Src_BHB_MainTP_Local
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
