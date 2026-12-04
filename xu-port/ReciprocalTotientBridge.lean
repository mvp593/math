import Artin.ManuscriptDistribution
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.NumberTheory.Harmonic.Bounds

open scoped BigOperators

namespace PrimitiveRootPrimes

/-- For squarefree `n`, its totient times its divisor count dominates `n`.
This is the elementary finite Euler-product estimate used in the reciprocal-
totient average. -/
theorem squarefree_le_totient_mul_card_divisors
    {n : ℕ} (hn : Squarefree n) :
    n ≤ n.totient * n.divisors.card := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have htot : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,
      Nat.prod_primeFactors_of_squarefree hn,
      Nat.div_self (Nat.pos_of_ne_zero hn0), one_mul]
  have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, 2 := by
    rw [Nat.card_divisors hn0]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree hn
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
  calc
    n = ∏ p ∈ n.primeFactors, p :=
      (Nat.prod_primeFactors_of_squarefree hn).symm
    _ ≤ ∏ p ∈ n.primeFactors, ((p - 1) * 2) := by
      apply Finset.prod_le_prod
      intro p hp
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    _ = (∏ p ∈ n.primeFactors, (p - 1)) *
        ∏ p ∈ n.primeFactors, 2 := by rw [Finset.prod_mul_distrib]
    _ = n.totient * n.divisors.card := by rw [htot, hcard]

theorem inv_totient_le_card_divisors_div
    {n : ℕ} (hn : Squarefree n) :
    (Nat.totient n : ℝ)⁻¹ ≤ (n.divisors.card : ℝ) / n := by
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn.ne_zero
  rw [inv_eq_one_div, div_le_div_iff₀
    (by exact_mod_cast Nat.totient_pos.mpr hnpos) (by exact_mod_cast hnpos)]
  exact_mod_cast (by simpa [mul_comm] using squarefree_le_totient_mul_card_divisors hn)

def positiveFactorPairs (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc 0 Q ×ˢ Finset.Ioc 0 Q).filter (fun p => p.1 * p.2 ≤ Q)

theorem sum_divisorsAntidiagonal_up_to_eq_positiveFactorPairs
    {Q : ℕ} {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) :
    (∑ q ∈ Finset.Ioc 0 Q, ∑ p ∈ q.divisorsAntidiagonal, f p.1 p.2) =
      ∑ p ∈ positiveFactorPairs Q, f p.1 p.2 := by
  let T : Finset ℕ := Finset.Ioc 0 Q
  let g : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  have hmaps : ∀ p ∈ positiveFactorPairs Q, g p ∈ T := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hprod⟩
    rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    rw [Finset.mem_Ioc] at hp₁ hp₂
    exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos hp₁.1 hp₂.1, hprod⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := positiveFactorPairs Q) (t := T) hmaps (fun p => f p.1 p.2)
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (N := Q)]
  · apply Finset.sum_congr
    · ext p
      simp only [positiveFactorPairs, g, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hprod⟩
        exact ⟨⟨hp, hprod.le.trans (Finset.mem_Ioc.mp hq).2⟩, hprod⟩
      · rintro ⟨⟨hp, _⟩, hprod⟩
        exact ⟨hp, hprod⟩
    · intro p _
      rfl
  · exact (Finset.mem_Ioc.mp hq).1.ne'
  · exact (Finset.mem_Ioc.mp hq).2

theorem sum_divisors_up_to_eq_positiveFactorPairs
    {Q : ℕ} {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) :
    (∑ q ∈ Finset.Ioc 0 Q, ∑ d ∈ q.divisors, f q d) =
      ∑ p ∈ positiveFactorPairs Q, f (p.1 * p.2) p.1 := by
  calc
    (∑ q ∈ Finset.Ioc 0 Q, ∑ d ∈ q.divisors, f q d) =
        ∑ q ∈ Finset.Ioc 0 Q,
          ∑ p ∈ q.divisorsAntidiagonal, f (p.1 * p.2) p.1 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [← Nat.sum_divisorsAntidiagonal (f := fun d _k => f q d)]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Nat.mem_divisorsAntidiagonal] at hp
      rw [hp.1]
    _ = _ := sum_divisorsAntidiagonal_up_to_eq_positiveFactorPairs
      (fun d k => f (d * k) d)

noncomputable def squarefreeInvNatTotientSum (Q : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 Q,
    if Squarefree d then (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0

def boundedPositiveProductPairs (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)).filter (fun ab => ab.1 * ab.2 ≤ Q)

theorem one_div_nat_sq_le_two_mul_telescoping
    {m : ℕ} (hm : 0 < m) :
    (1 : ℝ) / (m : ℝ) ^ 2 ≤
      2 * ((1 : ℝ) / m - 1 / (m + 1)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmOneR : (1 : ℝ) ≤ m := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm.ne')
  have hm1R : (0 : ℝ) < m + 1 := by positivity
  field_simp [ne_of_gt hmR, ne_of_gt hm1R]
  ring_nf
  nlinarith

theorem sum_Ico_one_div_nat_sq_le
    {D Q : ℕ} (hD : 0 < D) (hDQ : D ≤ Q) :
    (∑ m ∈ Finset.Ico D Q, (1 : ℝ) / (m : ℝ) ^ 2) ≤
      2 / (D : ℝ) := by
  calc
    (∑ m ∈ Finset.Ico D Q, (1 : ℝ) / (m : ℝ) ^ 2) ≤
        ∑ m ∈ Finset.Ico D Q,
          2 * ((1 : ℝ) / m - 1 / (m + 1)) := by
      apply Finset.sum_le_sum
      intro m hm
      exact one_div_nat_sq_le_two_mul_telescoping
        (lt_of_lt_of_le hD (Finset.mem_Ico.mp hm).1)
    _ = 2 * ((1 : ℝ) / D - 1 / Q) := by
      rw [← Finset.mul_sum]
      have htel := Finset.sum_Ico_sub (fun m : ℕ => -((1 : ℝ) / m)) hDQ
      simpa only [neg_sub_neg, Nat.cast_add, Nat.cast_one] using
        congrArg (fun x : ℝ => 2 * x) htel
    _ ≤ 2 / (D : ℝ) := by
      have hQnonneg : (0 : ℝ) ≤ 1 / Q := by positivity
      have hle : 2 * ((1 : ℝ) / D - 1 / Q) ≤ 2 * (1 / D) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ hQnonneg) (by norm_num)
      calc
        2 * ((1 : ℝ) / D - 1 / Q) ≤ 2 * (1 / D) := hle
        _ = 2 / (D : ℝ) := by ring

theorem sum_card_divisors_div_sq_eq_productPairSum (Q : ℕ) :
    (∑ n ∈ Finset.Icc 1 Q, (n.divisors.card : ℝ) / (n : ℝ) ^ 2) =
      ∑ ab ∈ boundedPositiveProductPairs Q,
        (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2) := by
  have h := sum_divisors_up_to_eq_positiveFactorPairs (Q := Q)
    (fun n _ => (1 : ℝ) / (n : ℝ) ^ 2)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div, Nat.cast_mul, mul_pow] at h
  simpa only [boundedPositiveProductPairs, positiveFactorPairs,
    ← Finset.Icc_add_one_left_eq_Ioc, Nat.zero_add] using h

theorem sum_card_divisors_div_sq_le_four (Q : ℕ) :
    (∑ n ∈ Finset.Icc 1 Q, (n.divisors.card : ℝ) / (n : ℝ) ^ 2) ≤ 4 := by
  rw [sum_card_divisors_div_sq_eq_productPairSum]
  calc
    (∑ ab ∈ boundedPositiveProductPairs Q,
        (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2)) ≤
        ∑ ab ∈ (Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q),
          (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro ab hab habNot
        positivity
    _ = (∑ a ∈ Finset.Icc 1 Q, (1 : ℝ) / (a : ℝ) ^ 2) ^ 2 := by
      rw [Finset.sum_product]
      calc
        (∑ a ∈ Finset.Icc 1 Q,
            ∑ b ∈ Finset.Icc 1 Q,
              (1 : ℝ) / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) =
            ∑ a ∈ Finset.Icc 1 Q,
              ((1 : ℝ) / (a : ℝ) ^ 2) *
                (∑ b ∈ Finset.Icc 1 Q, (1 : ℝ) / (b : ℝ) ^ 2) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          ring
        _ = (∑ a ∈ Finset.Icc 1 Q, (1 : ℝ) / (a : ℝ) ^ 2) ^ 2 := by
          rw [← Finset.sum_mul, pow_two]
    _ ≤ 4 := by
      have htail := sum_Ico_one_div_nat_sq_le (D := 1) (Q := Q + 1)
        Nat.zero_lt_one (by omega)
      have hsum : (∑ a ∈ Finset.Icc 1 Q,
          (1 : ℝ) / (a : ℝ) ^ 2) ≤ 2 := by
        have hinterval : Finset.Ico 1 (Q + 1) = Finset.Icc 1 Q := by
          ext x
          simp
        rw [hinterval] at htail
        norm_num at htail
        simpa only [one_div] using htail
      have hnonneg : 0 ≤ ∑ a ∈ Finset.Icc 1 Q,
          (1 : ℝ) / (a : ℝ) ^ 2 := by
        apply Finset.sum_nonneg
        intro a ha
        exact div_nonneg zero_le_one (sq_nonneg (a : ℝ))
      nlinarith

theorem squarefreeInvNatTotientSum_le_four (Q : ℕ) :
    squarefreeInvNatTotientSum Q ≤ 4 := by
  unfold squarefreeInvNatTotientSum
  calc
    (∑ d ∈ Finset.Icc 1 Q,
        if Squarefree d then (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0) ≤
        ∑ d ∈ Finset.Icc 1 Q,
          (d.divisors.card : ℝ) / (d : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      by_cases hsq : Squarefree d
      · rw [ite_eq_left hsq]
        have hinv := inv_totient_le_card_divisors_div hsq
        have hdNonneg : (0 : ℝ) ≤ 1 / d := by positivity
        calc
          (1 : ℝ) / ((d : ℝ) * Nat.totient d) =
              (1 / (d : ℝ)) * (Nat.totient d : ℝ)⁻¹ := by ring
          _ ≤ (1 / (d : ℝ)) * ((d.divisors.card : ℝ) / d) :=
            mul_le_mul_of_nonneg_left hinv hdNonneg
          _ = (d.divisors.card : ℝ) / (d : ℝ) ^ 2 := by ring
      · rw [ite_eq_right hsq]
        positivity
    _ ≤ 4 := sum_card_divisors_div_sq_le_four Q

theorem squarefree_div_totient_eq_sum_divisors_inv_totient
    {n : ℕ} (hn : Squarefree n) :
    (n : ℝ) / (Nat.totient n : ℝ) =
      ∑ a ∈ n.divisors, (Nat.totient a : ℝ)⁻¹ := by
  classical
  have hn0 : n ≠ 0 := hn.ne_zero
  have hterm : ∀ a ∈ n.divisors,
      (Nat.totient a : ℝ)⁻¹ =
        (Nat.totient (n / a) : ℝ) / (Nat.totient n : ℝ) := by
    intro a ha
    have hadvd : a ∣ n := Nat.dvd_of_mem_divisors ha
    have hmul : a * (n / a) = n := Nat.mul_div_cancel' hadvd
    have hcop : Nat.Coprime a (n / a) := by
      apply Nat.coprime_of_squarefree_mul
      rwa [hmul]
    have hphi : Nat.totient n =
        Nat.totient a * Nat.totient (n / a) := by
      calc
        Nat.totient n = Nat.totient (a * (n / a)) :=
          congrArg Nat.totient hmul.symm
        _ = Nat.totient a * Nat.totient (n / a) := Nat.totient_mul hcop
    have hapos : 0 < a := Nat.pos_of_mem_divisors ha
    have hqpos : 0 < n / a := Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hadvd) hapos
    have hphiA0 : (Nat.totient a : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr hapos))
    have hphiQ0 : (Nat.totient (n / a) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr hqpos))
    rw [hphi]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_div]
  have hsum : (∑ a ∈ n.divisors,
      (Nat.totient (n / a) : ℝ)) = (n : ℝ) := by
    exact_mod_cast
      (Nat.sum_div_divisors n Nat.totient).trans (Nat.sum_totient n)
  rw [hsum]

theorem div_totient_eq_radical_div_totient_radical {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / (n.totient : ℝ) =
      ((UniqueFactorizationMonoid.radical (M := ℕ) n : ℕ) : ℝ) /
        (Nat.totient (UniqueFactorizationMonoid.radical (M := ℕ) n) : ℝ) := by
  let r : ℕ := UniqueFactorizationMonoid.radical (M := ℕ) n
  have hr : 0 < r := Nat.radical_pos n
  have hphiNQ : (n.totient : ℚ) =
      (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors n
  have hphiRQ : (r.totient : ℚ) =
      (r : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) := by
    rw [Nat.totient_eq_mul_prod_factors r]
    congr 2
    exact Nat.primeFactors_radical n
  have hphiN : (n.totient : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (Rat.castHom ℝ) hphiNQ
  have hphiR : (r.totient : ℝ) =
      (r : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (Rat.castHom ℝ) hphiRQ
  have hphiN0 : (n.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  have hphiR0 : (r.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hr).ne'
  apply (div_eq_div_iff hphiN0 hphiR0).2
  rw [hphiN, hphiR]
  ring

theorem inv_totient_eq_sum_squarefree_divisors
    {n : ℕ} (hn : 0 < n) :
    (Nat.totient n : ℝ)⁻¹ =
      ∑ d ∈ n.divisors.filter Squarefree,
        (1 : ℝ) / ((n : ℝ) * Nat.totient d) := by
  let r : ℕ := UniqueFactorizationMonoid.radical (M := ℕ) n
  have hr : 0 < r := Nat.radical_pos n
  have hratio := div_totient_eq_radical_div_totient_radical hn
  have hfilter : n.divisors.filter Squarefree = r.divisors := by
    ext d
    constructor
    · intro hd
      have hdf := Finset.mem_filter.mp hd
      have hdn := (Nat.mem_divisors.mp hdf.1).1
      have hdr : d ∣ r :=
        (UniqueFactorizationMonoid.dvd_radical_iff
          hdf.2.isRadical hn.ne').2 hdn
      exact Nat.mem_divisors.mpr ⟨hdr, (Nat.radical_pos n).ne'⟩
    · intro hd
      have hdr := (Nat.mem_divisors.mp hd).1
      have hsq : Squarefree d :=
        UniqueFactorizationMonoid.squarefree_radical.squarefree_of_dvd hdr
      have hdn : d ∣ n :=
        (UniqueFactorizationMonoid.dvd_radical_iff
          hsq.isRadical hn.ne').1 hdr
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hdn, hn.ne'⟩, hsq⟩
  have hsum := squarefree_div_totient_eq_sum_divisors_inv_totient
    (UniqueFactorizationMonoid.squarefree_radical (a := n))
  calc
    (Nat.totient n : ℝ)⁻¹ =
        (1 / (n : ℝ)) * ((n : ℝ) / Nat.totient n) := by field_simp
    _ = (1 / (n : ℝ)) * ((r : ℝ) / Nat.totient r) := by
      rw [show r = UniqueFactorizationMonoid.radical (M := ℕ) n by rfl]
      rw [hratio]
    _ = (1 / (n : ℝ)) *
        ∑ d ∈ r.divisors, (Nat.totient d : ℝ)⁻¹ := by rw [hsum]
    _ = ∑ d ∈ n.divisors.filter Squarefree,
        (1 : ℝ) / ((n : ℝ) * Nat.totient d) := by
      rw [hfilter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring

def squarefreePositiveDivisors (K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).filter Squarefree

noncomputable def reciprocalTotientPrefix (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ioc 0 K, (Nat.totient k : ℝ)⁻¹

theorem reciprocalTotientPrefix_le_coefficient_mul_harmonic (K : ℕ) :
    reciprocalTotientPrefix K ≤
      squarefreeInvNatTotientSum K * ((harmonic K : ℚ) : ℝ) := by
  classical
  let S : Finset (Σ _n : ℕ, ℕ) :=
    (Finset.Ioc 0 K).sigma (fun n => n.divisors.filter Squarefree)
  let f : (Σ _n : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
  let A : Finset ℕ := squarefreePositiveDivisors K
  let B : Finset ℕ := Finset.Icc 1 K
  let g : ℕ × ℕ → ℝ := fun ab =>
    (1 : ℝ) / ((ab.1 : ℝ) * Nat.totient ab.1) * (1 / (ab.2 : ℝ))
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    have hxmem := Finset.mem_sigma.mp hx
    have hymem := Finset.mem_sigma.mp hy
    have hd : x.2 = y.2 := congrArg Prod.fst hxy
    have hprod : x.2 * (x.1 / x.2) = y.2 * (y.1 / y.2) :=
      congrArg (fun z : ℕ × ℕ => z.1 * z.2) hxy
    apply Sigma.ext
    · calc
        x.1 = x.2 * (x.1 / x.2) :=
          (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors
            (Finset.mem_filter.mp hxmem.2).1)).symm
        _ = y.2 * (y.1 / y.2) := hprod
        _ = y.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors
          (Finset.mem_filter.mp hymem.2).1)
    · simp [hd]
  have himage : S.image f ⊆ A ×ˢ B := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hxmem := Finset.mem_sigma.mp hx
    have hn := Finset.mem_Ioc.mp hxmem.1
    have hdmem := Finset.mem_filter.mp hxmem.2
    have hdvd := Nat.dvd_of_mem_divisors hdmem.1
    have hnpos : 0 < x.1 := hn.1
    have hdpos : 0 < x.2 := Nat.pos_of_dvd_of_pos hdvd hnpos
    have hdle : x.2 ≤ x.1 := Nat.le_of_dvd hnpos hdvd
    have hmpos : 0 < x.1 / x.2 := Nat.div_pos hdle hdpos
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hdpos, hdle.trans hn.2⟩, hdmem.2⟩, ?_⟩
    exact Finset.mem_Icc.mpr
      ⟨hmpos, (Nat.div_le_self _ _).trans hn.2⟩
  calc
    reciprocalTotientPrefix K =
        ∑ n ∈ Finset.Ioc 0 K,
          ∑ d ∈ n.divisors.filter Squarefree,
            (1 : ℝ) / ((n : ℝ) * Nat.totient d) := by
      unfold reciprocalTotientPrefix
      apply Finset.sum_congr rfl
      intro n hn
      exact inv_totient_eq_sum_squarefree_divisors (Finset.mem_Ioc.mp hn).1
    _ = ∑ x ∈ S, (1 : ℝ) / ((x.1 : ℝ) * Nat.totient x.2) := by
      unfold S
      rw [Finset.sum_sigma']
    _ = ∑ x ∈ S, g (f x) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxmem := Finset.mem_sigma.mp hx
      have hdvd := Nat.dvd_of_mem_divisors
        (Finset.mem_filter.mp hxmem.2).1
      have hprod : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hdvd
      have hprodR : (x.1 : ℝ) = (x.2 : ℝ) * (x.1 / x.2 : ℕ) := by
        exact_mod_cast hprod.symm
      dsimp [g, f]
      rw [hprodR]
      ring
    _ = ∑ z ∈ S.image f, g z := by
      rw [Finset.sum_image]
      intro a ha b hb hab
      exact hinj ha hb hab
    _ ≤ ∑ z ∈ A ×ˢ B, g z := by
      apply Finset.sum_le_sum_of_subset_of_nonneg himage
      intro z hz hznot
      unfold g
      positivity
    _ = squarefreeInvNatTotientSum K * ((harmonic K : ℚ) : ℝ) := by
      unfold A B g squarefreePositiveDivisors
      rw [Finset.sum_product]
      calc
        (∑ d ∈ (Finset.Icc 1 K).filter Squarefree,
            ∑ m ∈ Finset.Icc 1 K,
              (1 : ℝ) / ((d : ℝ) * Nat.totient d) * (1 / (m : ℝ))) =
            ∑ d ∈ (Finset.Icc 1 K).filter Squarefree,
              ((1 : ℝ) / ((d : ℝ) * Nat.totient d)) *
                (∑ m ∈ Finset.Icc 1 K, (1 / (m : ℝ))) := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [Finset.mul_sum]
        _ = (∑ d ∈ Finset.Icc 1 K,
              if Squarefree d then
                (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0) *
            (∑ m ∈ Finset.Icc 1 K, (1 / (m : ℝ))) := by
          rw [← Finset.sum_filter]
          rw [Finset.sum_mul]
        _ = squarefreeInvNatTotientSum K * ((harmonic K : ℚ) : ℝ) := by
          rw [show (∑ d ∈ Finset.Icc 1 K,
                if Squarefree d then
                  (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0) =
              squarefreeInvNatTotientSum K by rfl]
          rw [harmonic_eq_sum_Icc]
          norm_num [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem reciprocalTotientPrefix_le_four_mul_harmonic (K : ℕ) :
    reciprocalTotientPrefix K ≤ 4 * ((harmonic K : ℚ) : ℝ) :=
  (reciprocalTotientPrefix_le_coefficient_mul_harmonic K).trans
    (mul_le_mul_of_nonneg_right (squarefreeInvNatTotientSum_le_four K)
      (by unfold harmonic; positivity))

theorem reciprocalTotientPrefix_le_four_mul_one_add_log
    {K : ℕ} (hK : 0 < K) :
    reciprocalTotientPrefix K ≤ 4 * (1 + Real.log K) := by
  calc
    reciprocalTotientPrefix K ≤ 4 * ((harmonic K : ℚ) : ℝ) :=
      reciprocalTotientPrefix_le_four_mul_harmonic K
    _ ≤ 4 * (1 + Real.log K) := by
      apply mul_le_mul_of_nonneg_left
      · have hKreal : (0 : ℝ) < K := by exact_mod_cast hK
        simpa [ne_of_gt hKreal] using harmonic_le_one_add_log K
      · norm_num

end PrimitiveRootPrimes

namespace Artin.ManuscriptDistribution

open Filter

/-- The elementary reciprocal-totient estimate required by the manuscript's
weighted distribution argument. -/
theorem reciprocalTotientSource_proved : ReciprocalTotientSource := by
  refine ⟨8, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  let K : ℕ := ⌊x⌋₊
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hKone : 1 ≤ K := by
    have hexp : (1 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1x : (↑(1 : ℕ) : ℝ) ≤ x := by exact_mod_cast hexp.trans hx
    exact Nat.le_floor h1x
  have hKpos : 0 < K := by omega
  have hKle : (K : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hlog : 1 ≤ Real.log x := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (by positivity) hx
  have hprefix :
      (∑ ℓ ∈ Finset.Icc 1 K, 1 / (ℓ.totient : ℝ)) =
        PrimitiveRootPrimes.reciprocalTotientPrefix K := by
    simp [PrimitiveRootPrimes.reciprocalTotientPrefix,
      ← Finset.Icc_add_one_left_eq_Ioc, one_div]
  calc
    (∑ ℓ ∈ Finset.Icc 1 K, 1 / (ℓ.totient : ℝ)) =
        PrimitiveRootPrimes.reciprocalTotientPrefix K := hprefix
    _ ≤ 4 * (1 + Real.log K) :=
      PrimitiveRootPrimes.reciprocalTotientPrefix_le_four_mul_one_add_log hKpos
    _ ≤ 8 * Real.log x := by
      have hlogK : Real.log (K : ℝ) ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast hKone) hKle
      nlinarith

end Artin.ManuscriptDistribution
