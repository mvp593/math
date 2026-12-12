/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part50
section Src_Distinct67_WPD_Principal_IdentTerm
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace Distinct67.WPD
open LowBand BHB BHB.Red
namespace Ident
def term (β : Betas) (T : ℝ) (b : ℝ) (k n : ℕ) : ℝ :=
  b * Gdiv β (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k) / (Nat.totient (kred k n) : ℝ)
    + (if k ∣ n then b * (-(Real.log T - Real.log (2 * π)) * Real.log (n / k : ℕ)
        + (Real.log (n / k : ℕ) ^ 2 - varpi (n / k))) else 0)
    - b * ckn T k n
def C0 (β : Betas) : ℝ :=
  Real.log (2 * π) + Real.log (2 * π) ^ 2 / 2 + |β.β₁| * (1 + Real.log (2 * π)) + |β.β₀| + |β.βL|
def C1 (β : Betas) : ℝ := |Real.log (2 * π) - β.β₁| + 1
theorem log_two_pi_pos : 0 < Real.log (2 * π) := Real.log_pos (by linarith [Real.pi_gt_three])
theorem C0_nonneg (β : Betas) : 0 ≤ C0 β := by
  have := log_two_pi_pos
  unfold C0; positivity
theorem C1_nonneg (β : Betas) : 0 ≤ C1 β := by unfold C1; positivity
theorem log_Y {T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    Real.log (k * T / (2 * π * n)) = Real.log k + Real.log T - Real.log (2 * π) - Real.log n := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2π : 0 < 2 * π := by positivity
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hk'.ne' hT.ne',
    Real.log_mul h2π.ne' hn'.ne']
  ring
theorem log_div_nat {n g : ℕ} (hg : g ∣ n) (hn : 0 < n) :
    Real.log (n / g : ℕ) = Real.log n - Real.log g := by
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg hn
  rw [Nat.cast_div hg (by exact_mod_cast hg0.ne'),
    Real.log_div (by exact_mod_cast hn.ne') (by exact_mod_cast hg0.ne')]
theorem term_one (β : Betas) {T : ℝ} (hT : 3 ≤ T) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hnT : (n : ℝ) ≤ T) (hkn : k ∣ n) {b : ℝ} (hb : |b| ≤ 1) :
    |term β T b k n| ≤ C0 β * Real.log T := by
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hK : kred k n = 1 := (kred_eq_one_iff hk).mpr hkn
  have hg : Nat.gcd k n = k := Nat.gcd_eq_left hkn
  set L := Real.log T
  set c₀ := Real.log (2 * π)
  set lk := Real.log k
  set ln := Real.log n
  have hlk0 : 0 ≤ lk := Real.log_natCast_nonneg k
  have hlkn : lk ≤ ln := Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast Nat.le_of_dvd hn hkn)
  have hlnL : ln ≤ L := Real.log_le_log (by exact_mod_cast hn) hnT
  have hν : Real.log (n / k : ℕ) = ln - lk := log_div_nat hkn hn
  have hck : ckn T k n = (L - (ln - lk)) ^ 2 / 2 - varpi (n / k) := by
    simp only [ckn, hg, Nat.div_self hk, if_true]
    rw [hν]
  have hc₀ := log_two_pi_pos
  unfold term
  rw [hK, Gdiv_one, if_pos hkn, hck, hν, log_Y hT0 hk hn, Nat.totient_one, Nat.cast_one, div_one]
  simp only [Qpoly]
  have hid : b * ((lk + L - c₀ - ln) ^ 2 / 2 + β.β₁ * (lk + L - c₀ - ln) + β.β₀ +
      (ln - lk) * (lk + L - c₀ - ln + β.βL)) +
      b * (-(L - c₀) * (ln - lk) + ((ln - lk) ^ 2 - varpi (n / k))) -
      b * ((L - (ln - lk)) ^ 2 / 2 - varpi (n / k)) =
      b * (-c₀ * (L - (ln - lk)) + c₀ ^ 2 / 2 + β.β₁ * (L - c₀ - (ln - lk)) + β.β₀ + (ln - lk) * β.βL) := by
    ring
  rw [hid, abs_mul]
  have hν0 : 0 ≤ ln - lk := by linarith
  have hνL : ln - lk ≤ L := by linarith
  have hin : |-c₀ * (L - (ln - lk)) + c₀ ^ 2 / 2 + β.β₁ * (L - c₀ - (ln - lk)) + β.β₀ + (ln - lk) * β.βL|
      ≤ C0 β * L := by
    have e1 : |-c₀ * (L - (ln - lk))| ≤ c₀ * L := by
      rw [abs_mul, abs_neg, abs_of_pos hc₀, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) hc₀.le
    have e2 : |β.β₁ * (L - c₀ - (ln - lk))| ≤ |β.β₁| * (L + c₀) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]; constructor <;> linarith
    have e3 : |(ln - lk) * β.βL| ≤ L * |β.βL| := by
      rw [abs_mul, abs_of_nonneg hν0]
      exact mul_le_mul_of_nonneg_right hνL (abs_nonneg _)
    have e4 : c₀ ^ 2 / 2 ≤ c₀ ^ 2 / 2 * L := le_mul_of_one_le_right (by positivity) hL1
    have e5 : |β.β₀| ≤ |β.β₀| * L := le_mul_of_one_le_right (abs_nonneg _) hL1
    have e6 : |β.β₁| * c₀ ≤ |β.β₁| * c₀ * L := le_mul_of_one_le_right (by positivity) hL1
    calc _ ≤ |-c₀ * (L - (ln - lk))| + |c₀ ^ 2 / 2| + |β.β₁ * (L - c₀ - (ln - lk))| + |β.β₀|
          + |(ln - lk) * β.βL| := by
          have := abs_add_le (-c₀ * (L - (ln - lk)) + c₀ ^ 2 / 2 + β.β₁ * (L - c₀ - (ln - lk)) + β.β₀)
            ((ln - lk) * β.βL)
          have := abs_add_le (-c₀ * (L - (ln - lk)) + c₀ ^ 2 / 2 + β.β₁ * (L - c₀ - (ln - lk))) β.β₀
          have := abs_add_le (-c₀ * (L - (ln - lk)) + c₀ ^ 2 / 2) (β.β₁ * (L - c₀ - (ln - lk)))
          have := abs_add_le (-c₀ * (L - (ln - lk))) (c₀ ^ 2 / 2)
          linarith
      _ ≤ C0 β * L := by
          rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ c₀ ^ 2 / 2)]
          unfold C0
          nlinarith [abs_nonneg β.β₁, abs_nonneg β.βL, abs_nonneg β.β₀]
  calc |b| * _ ≤ 1 * (C0 β * L) := mul_le_mul hb hin (abs_nonneg _) zero_le_one
    _ = C0 β * L := one_mul _
theorem log_le_pred (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Real.log ℓ ≤ (ℓ : ℝ) - 1 :=
  Real.log_le_sub_one_of_pos (by exact_mod_cast hℓ)
theorem term_prime (β : Betas) {T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hK : (kred k n).Prime) {b : ℝ} (hb : |b| ≤ 1) :
    |term β T b k n| ≤ C1 β * (Real.log (kred k n) / ((kred k n : ℝ) - 1)) := by
  set ℓ := kred k n with hℓdef
  set g := Nat.gcd k n with hgdef
  have hkn : ¬ k ∣ n := by
    intro h
    have := (kred_eq_one_iff hk).mpr h
    rw [← hℓdef] at this
    exact hK.one_lt.ne' this
  have hgk : g * ℓ = k := gcd_mul_kred k n
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left n hk
  have hgn : g ∣ n := Nat.gcd_dvd_right k n
  have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hK.two_le
  set D := (ℓ : ℝ) - 1 with hD
  have hD1 : 1 ≤ D := by linarith
  set lam := Real.log ℓ with hlam
  have hlam0 : 0 ≤ lam := Real.log_nonneg (by linarith)
  have hlamD : lam ≤ D := log_le_pred ℓ hK.one_lt.le
  set c₀ := Real.log (2 * π)
  have hlk : Real.log k = Real.log g + lam := by
    rw [← hgk, Nat.cast_mul, Real.log_mul (by exact_mod_cast hg0.ne') (by exact_mod_cast hK.ne_zero)]
  have hν : Real.log (n / g : ℕ) = Real.log n - Real.log g := log_div_nat hgn hn
  have hck : ckn T k n = lam / D * (Real.log (n / g : ℕ) - Real.log T + lam / 2) := by
    simp only [ckn, ← hgdef]
    have hK' : k / g = ℓ := rfl
    rw [hK', if_neg hK.one_lt.ne', if_pos hK]
  have hφ : (Nat.totient ℓ : ℝ) = D := by
    rw [Nat.totient_prime hK, Nat.cast_sub hK.one_lt.le, Nat.cast_one]
  unfold term
  rw [← hℓdef, Gdiv_prime β hK, if_neg hkn, add_zero, hck, hφ, log_Y hT hk hn, hlk, hν]
  have hqq : (ℓ : ℝ) / ((ℓ : ℝ) - 1) = 1 + 1 / D := by
    rw [← hD]; field_simp; ring
  rw [hqq]
  have hD0 : D ≠ 0 := by linarith
  have hid : b * (-lam * (Real.log g + lam + Real.log T - c₀ - Real.log n) + lam ^ 2 / 2 - β.β₁ * lam
      + lam ^ 2 * (1 + 1 / D)) / D - b * (lam / D * (Real.log n - Real.log g - Real.log T + lam / 2)) =
      b * (lam * (c₀ - β.β₁) / D + lam / D * (lam / D)) := by
    field_simp
    ring
  rw [hid, abs_mul]
  have hq0 : 0 ≤ lam / D := div_nonneg hlam0 (by linarith)
  have hq1 : lam / D ≤ 1 := (div_le_one (by linarith)).mpr hlamD
  have hin : |lam * (c₀ - β.β₁) / D + lam / D * (lam / D)| ≤ C1 β * (lam / D) := by
    have e : lam * (c₀ - β.β₁) / D = (c₀ - β.β₁) * (lam / D) := by ring
    rw [e]
    calc |(c₀ - β.β₁) * (lam / D) + lam / D * (lam / D)|
        ≤ |(c₀ - β.β₁) * (lam / D)| + |lam / D * (lam / D)| := abs_add_le _ _
      _ = |c₀ - β.β₁| * (lam / D) + lam / D * (lam / D) := by
          rw [abs_mul, abs_of_nonneg hq0, abs_of_nonneg (mul_nonneg hq0 hq0)]
      _ ≤ |c₀ - β.β₁| * (lam / D) + 1 * (lam / D) := by nlinarith
      _ = C1 β * (lam / D) := by unfold C1; ring
  calc |b| * _ ≤ 1 * (C1 β * (lam / D)) := mul_le_mul hb hin (abs_nonneg _) zero_le_one
    _ = C1 β * (lam / D) := one_mul _
theorem term_two (β : Betas) (T : ℝ) {k n : ℕ} (hk : 0 < k) (hsq : Squarefree k)
    (hK1 : kred k n ≠ 1) (hKp : ¬ (kred k n).Prime) (h2 : (kred k n).primeFactors.card = 2) (b : ℝ) :
    term β T b k n = 0 := by
  set K := kred k n with hKdef
  have hKdvd : K ∣ k := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k n)
  have hKsq : Squarefree K := hsq.squarefree_of_dvd hKdvd
  have hkn : ¬ k ∣ n := fun h => hK1 ((kred_eq_one_iff hk).mpr h)
  obtain ⟨ℓ₁, ℓ₂, hne, hpf⟩ := Finset.card_eq_two.mp h2
  have hK12 : K = ℓ₁ * ℓ₂ := by
    rw [← Nat.prod_primeFactors_of_squarefree hKsq, hpf, Finset.prod_pair hne]
  have h₁ : ℓ₁.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have h₂ : ℓ₂.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hck : ckn T k n = Real.log ℓ₁ / ((ℓ₁ : ℝ) - 1) * (Real.log ℓ₂ / ((ℓ₂ : ℝ) - 1)) := by
    simp only [ckn]
    have hK' : k / Nat.gcd k n = K := rfl
    rw [hK', if_neg hK1, if_neg hKp, if_pos ⟨hKsq, h2⟩, hpf, Finset.prod_pair hne]
  have hcop : Nat.Coprime ℓ₁ ℓ₂ := (Nat.coprime_primes h₁ h₂).mpr hne
  have hφ : (Nat.totient K : ℝ) = ((ℓ₁ : ℝ) - 1) * ((ℓ₂ : ℝ) - 1) := by
    rw [hK12, Nat.totient_mul hcop, Nat.totient_prime h₁, Nat.totient_prime h₂, Nat.cast_mul,
      Nat.cast_sub h₁.one_lt.le, Nat.cast_sub h₂.one_lt.le, Nat.cast_one]
  have hd1 : (ℓ₁ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ ℓ₁ := by exact_mod_cast h₁.two_le
    linarith
  have hd2 : (ℓ₂ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ ℓ₂ := by exact_mod_cast h₂.two_le
    linarith
  unfold term
  rw [← hKdef, hK12, Gdiv_two β h₁ h₂ hne, if_neg hkn, add_zero, hck, ← hK12, hφ]
  field_simp
  ring
theorem term_three (β : Betas) (T : ℝ) {k n : ℕ} (hk : 0 < k) (hsq : Squarefree k)
    (hK1 : kred k n ≠ 1) (hKp : ¬ (kred k n).Prime) (h2 : (kred k n).primeFactors.card ≠ 2) (b : ℝ) :
    term β T b k n = 0 := by
  set K := kred k n with hKdef
  have hKdvd : K ∣ k := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k n)
  have hKsq : Squarefree K := hsq.squarefree_of_dvd hKdvd
  have hK0 : K ≠ 0 := hKsq.ne_zero
  have hkn : ¬ k ∣ n := fun h => hK1 ((kred_eq_one_iff hk).mpr h)
  have h3 : 3 ≤ K.primeFactors.card := by
    have hc0 : K.primeFactors.card ≠ 0 := by
      intro h
      rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h
      rcases h with h | h
      · exact hK0 h
      · exact hK1 h
    have hc1 : K.primeFactors.card ≠ 1 := by
      intro h
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
      apply hKp
      have : K = p := by rw [← Nat.prod_primeFactors_of_squarefree hKsq, hp, Finset.prod_singleton]
      rw [this]
      exact Nat.prime_of_mem_primeFactors (by rw [hp]; simp)
    omega
  have hck : ckn T k n = 0 := by
    simp only [ckn]
    have hK' : k / Nat.gcd k n = K := rfl
    rw [hK', if_neg hK1, if_neg hKp, if_neg (fun h => h2 h.2)]
  unfold term
  rw [← hKdef, Gdiv_three β hKsq h3, if_neg hkn, add_zero, hck]
  simp
end Ident
end Distinct67.WPD
end
end Src_Distinct67_WPD_Principal_IdentTerm
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
