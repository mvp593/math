/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51e
section Src_Distinct67_WPD_LongDev_SCUSplit
noncomputable section
open Filter
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
namespace SCU
def Qset (d Z m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun p => m.factorization p = 1 ∧ ¬ p ∣ d ∧ Z < p
def Qsup (d Z m : ℕ) : ℕ := (Qset d Z m).sup id
def uu (T θ₁ : ℝ) (a : ℕ → ℝ) (d Dm m : ℕ) : ℝ :=
  if Nat.Coprime m Dm then (if T ^ θ₁ < ((d * m : ℕ) : ℝ) then a (d * m) else 0) else 0
def lo (T θ₁ : ℝ) (d Z m₀ : ℕ) : ℕ := max Z (max (Qsup d Z m₀) ⌊T ^ θ₁ / ((d * m₀ : ℕ) : ℝ)⌋₊)
def hi (T h : ℝ) (d m₀ : ℕ) : ℕ := ⌊T ^ h / ((d * m₀ : ℕ) : ℝ)⌋₊
open Classical in
def prange (T θ₁ h : ℝ) (d Dm Z m₀ : ℕ) : Finset ℕ :=
  (Finset.Ioc (lo T θ₁ d Z m₀) (hi T h d m₀)).filter fun p => p.Prime ∧ Nat.Coprime p (d * m₀ * Dm)
theorem le_Qsup {d Z m p : ℕ} (hp : p ∈ Qset d Z m) : p ≤ Qsup d Z m :=
  Finset.le_sup (f := id) hp
theorem Qsup_mem {d Z m : ℕ} (hg : (Qset d Z m).Nonempty) : Qsup d Z m ∈ Qset d Z m := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup _ hg id
  unfold Qsup; rw [he]; exact hp
theorem Qset_mul {d Z m₀ p : ℕ} (hm₀ : m₀ ≠ 0) (hp : p.Prime) (hpm : ¬ p ∣ m₀) (hpd : ¬ p ∣ d)
    (hZ : Z < p) : Qset d Z (m₀ * p) = insert p (Qset d Z m₀) := by
  have hfac : ∀ q, (m₀ * p).factorization q = m₀.factorization q + p.factorization q := by
    intro q; rw [Nat.factorization_mul hm₀ hp.ne_zero]; rfl
  have hpp : m₀.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpm
  ext q
  simp only [Qset, Finset.mem_filter, Finset.mem_insert, Nat.mem_primeFactors, hfac]
  constructor
  · rintro ⟨⟨hq, hqd, _⟩, h1, h2, h3⟩
    by_cases hqp : q = p
    · exact Or.inl hqp
    · right
      have hpq : p.factorization q = 0 := by
        rw [hp.factorization]; simp [Ne.symm hqp]
      rw [hpq, add_zero] at h1
      refine ⟨⟨hq, ?_, hm₀⟩, h1, h2, h3⟩
      exact (Nat.Prime.dvd_mul hq).mp hqd |>.resolve_right fun h =>
        hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  · rintro (rfl | ⟨⟨hq, hqd, _⟩, h1, h2, h3⟩)
    · refine ⟨⟨hp, dvd_mul_left _ _, mul_ne_zero hm₀ hp.ne_zero⟩, ?_, hpd, hZ⟩
      rw [hpp, hp.factorization]; simp
    · have hqp : q ≠ p := fun h => hpm (h ▸ (Nat.dvd_of_mem_primeFactors
        (Nat.mem_primeFactors.mpr ⟨hq, hqd, hm₀⟩)))
      have hpq : p.factorization q = 0 := by
        rw [hp.factorization]; simp [Ne.symm hqp]
      refine ⟨⟨hq, Dvd.dvd.mul_right hqd p, mul_ne_zero hm₀ hp.ne_zero⟩, ?_, h2, h3⟩
      rw [hpq, add_zero]; exact h1
theorem Qsup_mul {d Z m₀ p : ℕ} (hm₀ : m₀ ≠ 0) (hp : p.Prime) (hpm : ¬ p ∣ m₀) (hpd : ¬ p ∣ d)
    (hZ : Z < p) (hlt : Qsup d Z m₀ < p) : Qsup d Z (m₀ * p) = p := by
  unfold Qsup
  rw [Qset_mul hm₀ hp hpm hpd hZ, Finset.sup_insert]
  exact max_eq_left (le_of_lt (by simpa [Qsup] using hlt))
theorem split_sum {T θ₁ h M : ℝ} {R : ℕ} {a : ℕ → ℝ} (hc : CondN h R M T a) (hT : 1 < T)
    (d Dm Z N : ℕ) (hd : 1 ≤ d) (hN : T ^ h ≤ N)
    (W : ℕ → ℝ → ℝ) (hW : ∀ m, 1 ≤ m → ∀ p, p.Prime → ¬ p ∣ m → a (p * m) = un T p * W m (un T p))
    (ψ : ℕ → ℂ) (hψ : ∀ x y, ψ (x * y) = ψ x * ψ y) (φ : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc 1 N, (uu T θ₁ a d Dm m : ℂ) * ψ m * φ m =
      ∑ m₀ ∈ Finset.Icc 1 N, (if Nat.Coprime m₀ Dm then ψ m₀ else 0) *
        ∑ p ∈ prange T θ₁ h d Dm Z m₀, ((un T p * W (d * m₀) (un T p) : ℝ) : ℂ) * ψ p * φ (m₀ * p) +
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => (Qset d Z m) = ∅), (uu T θ₁ a d Dm m : ℂ) * ψ m * φ m := by
  classical
  have hT0 : 0 < T := by linarith
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun m => (Qset d Z m).Nonempty)]
  have hbad : (Finset.Icc 1 N).filter (fun m => ¬ (Qset d Z m).Nonempty) =
      (Finset.Icc 1 N).filter (fun m => (Qset d Z m) = ∅) := by
    ext m; simp [Finset.not_nonempty_iff_eq_empty]
  rw [hbad]
  congr 1
  set c : ℕ → ℂ := fun m₀ => if Nat.Coprime m₀ Dm then ψ m₀ else 0
  set t : ℕ → ℕ → ℂ := fun m₀ p => ((un T p * W (d * m₀) (un T p) : ℝ) : ℂ) * ψ p * φ (m₀ * p)
  set g : ℕ → ℂ := fun m => (uu T θ₁ a d Dm m : ℂ) * ψ m * φ m
  have hpair : ∀ m₀ ∈ Finset.Icc 1 N, ∀ p ∈ prange T θ₁ h d Dm Z m₀,
      c m₀ * t m₀ p = g (m₀ * p) ∧ 1 ≤ m₀ * p ∧ m₀ * p ≤ N ∧ Qsup d Z (m₀ * p) = p ∧
        (Qset d Z (m₀ * p)).Nonempty := by
    intro m₀ hm₀ p hp
    have hm₀' := Finset.mem_Icc.mp hm₀
    have hp' := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hp'.1
    obtain ⟨hpr, hcop⟩ := hp'.2
    have hm₀0 : m₀ ≠ 0 := by omega
    have hcop' := (Nat.Prime.coprime_iff_not_dvd hpr).mp hcop
    have hpd : ¬ p ∣ d := fun h => hcop' (Dvd.dvd.mul_right (Dvd.dvd.mul_right h m₀) Dm)
    have hpm : ¬ p ∣ m₀ := fun h => hcop' (Dvd.dvd.mul_right (Dvd.dvd.mul_left h d) Dm)
    have hpD : ¬ p ∣ Dm := fun h => hcop' (Dvd.dvd.mul_left h (d * m₀))
    have hZ : Z < p := lt_of_le_of_lt (le_max_left _ _) hlo
    have hQ : Qsup d Z m₀ < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlo
    have hfl : ⌊T ^ θ₁ / ((d * m₀ : ℕ) : ℝ)⌋₊ < p :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlo
    have hdm0 : (0 : ℝ) < ((d * m₀ : ℕ) : ℝ) := by
      have : 0 < d * m₀ := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hlow : T ^ θ₁ < ((d * m₀ * p : ℕ) : ℝ) := by
      have h1 := (Nat.floor_lt (div_nonneg (Real.rpow_nonneg hT0.le _) hdm0.le)).mp hfl
      rw [div_lt_iff₀ hdm0] at h1
      push_cast at h1 ⊢; linarith
    have hup : ((d * m₀ * p : ℕ) : ℝ) ≤ T ^ h := by
      have h1 := (Nat.le_floor_iff (div_nonneg (Real.rpow_nonneg hT0.le _) hdm0.le)).mp hhi
      rw [le_div_iff₀ hdm0] at h1
      push_cast at h1 ⊢; linarith
    have hmp1 : 1 ≤ m₀ * p := Nat.mul_pos (by omega) hpr.pos
    have hmpN : m₀ * p ≤ N := by
      have : ((m₀ * p : ℕ) : ℝ) ≤ ((d * m₀ * p : ℕ) : ℝ) := by
        have : m₀ * p ≤ d * m₀ * p := by
          rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
        exact_mod_cast this
      exact_mod_cast this.trans (hup.trans hN)
    refine ⟨?_, hmp1, hmpN, Qsup_mul hm₀0 hpr hpm hpd hZ hQ, ?_⟩
    · simp only [c, t, g, uu]
      have hcop2 : Nat.Coprime (m₀ * p) Dm ↔ Nat.Coprime m₀ Dm :=
        ⟨fun h => Nat.Coprime.coprime_mul_right h, fun h =>
          Nat.Coprime.mul_left h ((Nat.Prime.coprime_iff_not_dvd hpr).mpr hpD)⟩
      have hdm : d * (m₀ * p) = p * (d * m₀) := by ring
      have hW' := hW (d * m₀) (Nat.mul_pos (by omega) (by omega)) p hpr
        (fun h => (Nat.Prime.dvd_mul hpr).mp h |>.elim hpd hpm)
      by_cases hc0 : Nat.Coprime m₀ Dm
      · rw [if_pos hc0, if_pos (hcop2.mpr hc0), if_pos (by rw [← mul_assoc]; exact hlow), hdm, hW', hψ]
        push_cast; ring
      · rw [if_neg hc0, if_neg (fun h => hc0 (hcop2.mp h))]
        simp
    · rw [Qset_mul hm₀0 hpr hpm hpd hZ]; exact Finset.insert_nonempty _ _
  rw [show (∑ m₀ ∈ Finset.Icc 1 N, c m₀ * ∑ p ∈ prange T θ₁ h d Dm Z m₀, t m₀ p) =
      ∑ x ∈ (Finset.Icc 1 N).sigma (prange T θ₁ h d Dm Z), c x.1 * t x.1 x.2 by
    rw [Finset.sum_sigma]; simp_rw [Finset.mul_sum]]
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => x.1 * x.2) ?_ ?_ ?_ ?_
  · intro x hx _
    obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
    obtain ⟨_, h1, h2, _, h4⟩ := hpair x.1 hx1 x.2 hx2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h4⟩
  · intro x hx _ y hy _ he
    obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hy1, hy2⟩ := Finset.mem_sigma.mp hy
    have qx := (hpair x.1 hx1 x.2 hx2).2.2.2.1
    have qy := (hpair y.1 hy1 y.2 hy2).2.2.2.1
    have hp : x.2 = y.2 := by rw [← qx, ← qy, he]
    have hp0 : 0 < x.2 := (Finset.mem_filter.mp hx2).2.1.pos
    have hm : x.1 = y.1 := by
      rw [hp] at he
      exact Nat.eq_of_mul_eq_mul_right (hp ▸ hp0) he
    exact Sigma.ext hm (heq_of_eq hp)
  · intro m hm hg
    obtain ⟨hmF, hgood⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hmF
    have hm0 : m ≠ 0 := by omega
    set p := Qsup d Z m with hpdef
    have hpQ := Qsup_mem hgood
    rw [← hpdef] at hpQ
    have hpQ' := Finset.mem_filter.mp hpQ
    have hpf := hpQ'.1
    obtain ⟨hfac, hpd, hZ⟩ := hpQ'.2
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hpf
    set m₀ := m / p with hm₀def
    have hmm : m₀ * p = m := Nat.div_mul_cancel hpm
    have hm₀0 : m₀ ≠ 0 := by intro h; rw [h, zero_mul] at hmm; omega
    have hpm₀ : ¬ p ∣ m₀ := by
      intro h
      have h2 : p * p ∣ m := by rw [← hmm]; exact Nat.mul_dvd_mul_right h p
      have := (Nat.Prime.pow_dvd_iff_le_factorization hpr hm0).mp (by rw [sq]; exact h2)
      omega
    have hQ : Qsup d Z m₀ < p := by
      have hins := Qset_mul hm₀0 hpr hpm₀ hpd hZ
      rw [hmm] at hins
      have hnot : p ∉ Qset d Z m₀ := fun h =>
        hpm₀ (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
      unfold Qsup
      rw [Finset.sup_lt_iff (show (⊥ : ℕ) < p from hpr.pos)]
      intro q hq
      have hqm : q ∈ Qset d Z m := by rw [hins]; exact Finset.mem_insert_of_mem hq
      have hle : q ≤ p := le_Qsup hqm
      exact lt_of_le_of_ne hle (fun h => hnot (h ▸ hq))
    have hu : uu T θ₁ a d Dm m ≠ 0 := by
      intro h; apply hg; simp only [g, h]; simp
    simp only [uu] at hu
    split_ifs at hu with hcop hlow
    rotate_left
    · exact absurd rfl hu
    · exact absurd rfl hu
    have hsupp := (hc.supp _ hu).2.1
    have hpD : ¬ p ∣ Dm := fun h => (Nat.Prime.coprime_iff_not_dvd hpr).mp
      (Nat.Coprime.coprime_dvd_left hpm hcop) h
    have hdm0 : (0 : ℝ) < ((d * m₀ : ℕ) : ℝ) := by
      have : 0 < d * m₀ := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hm₀0)
      exact_mod_cast this
    have hdm : ((d * m : ℕ) : ℝ) = ((d * m₀ : ℕ) : ℝ) * p := by
      rw [← hmm]; push_cast; ring
    refine ⟨⟨m₀, p⟩, ?_, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm₀0,
        (Nat.div_le_self m p).trans hmN⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr, ?_⟩⟩
      · refine max_lt hZ (max_lt hQ ?_)
        refine (Nat.floor_lt (div_nonneg (Real.rpow_nonneg hT0.le _) hdm0.le)).mpr ?_
        rw [div_lt_iff₀ hdm0]; rw [hdm] at hlow; linarith
      · refine Nat.le_floor ?_
        rw [le_div_iff₀ hdm0]; rw [hdm] at hsupp; linarith
      · refine (Nat.Prime.coprime_iff_not_dvd hpr).mpr fun h => ?_
        rcases (Nat.Prime.dvd_mul hpr).mp h with h1 | h1
        · rcases (Nat.Prime.dvd_mul hpr).mp h1 with h2 | h2
          · exact hpd h2
          · exact hpm₀ h2
        · exact hpD h1
    · have hx : (⟨m₀, p⟩ : (_ : ℕ) × ℕ) ∈ (Finset.Icc 1 N).sigma (prange T θ₁ h d Dm Z) := by
        refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm₀0,
          (Nat.div_le_self m p).trans hmN⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr, ?_⟩⟩
        · refine max_lt hZ (max_lt hQ ?_)
          refine (Nat.floor_lt (div_nonneg (Real.rpow_nonneg hT0.le _) hdm0.le)).mpr ?_
          rw [div_lt_iff₀ hdm0]; rw [hdm] at hlow; linarith
        · refine Nat.le_floor ?_
          rw [le_div_iff₀ hdm0]; rw [hdm] at hsupp; linarith
        · refine (Nat.Prime.coprime_iff_not_dvd hpr).mpr fun h => ?_
          rcases (Nat.Prime.dvd_mul hpr).mp h with h1 | h1
          · rcases (Nat.Prime.dvd_mul hpr).mp h1 with h2 | h2
            · exact hpd h2
            · exact hpm₀ h2
          · exact hpD h1
      obtain ⟨hv, -⟩ := hpair m₀ (Finset.mem_sigma.mp hx).1 p (Finset.mem_sigma.mp hx).2
      simp only
      rw [hv, hmm]; exact hg
    · simp only; exact hmm
  · intro x hx _
    obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
    exact (hpair x.1 hx1 x.2 hx2).1
end SCU
end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SCUSplit
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
