import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-CANCEL».C2
import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-POISSON».P2
import ArtinPrimitiveRoots.Proofs.qs_c_p.C2bHelpers

/-!
Local cutoff facts for the C3 remainder estimates.
-/

set_option autoImplicit false
set_option maxHeartbeats 20000000

open scoped NumberField ComplexConjugate
open NumberField IsDedekindDomain
open ClassFieldTheory

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.qs_c_p

open ArtinPrimitiveRoots.A2

/-- A nonzero divisor inside the dual upper cutoff forces the row-scale bound used
when estimating the dual remainders. -/
theorem qs_c3_dual_cutoff_support (M A E n Λ : ℝ) (hM : 0 < M) (hA : 0 < A)
    (hE : 0 ≤ E) (_hΛ : 0 < Λ)
    (hsupport : 1 ≤ 2 * Λ * Real.sqrt (E * n ^ 2 / (M * A))) :
    M * A ≤ 4 * E * n ^ 2 * Λ ^ 2 := by
  have hden : 0 < M * A := mul_pos hM hA
  have hratio : 0 ≤ E * n ^ 2 / (M * A) :=
    div_nonneg (mul_nonneg hE (sq_nonneg n)) hden.le
  have hsqrt := Real.sq_sqrt hratio
  have hsqrt_nonneg := Real.sqrt_nonneg (E * n ^ 2 / (M * A))
  have hsq : 1 ≤ 4 * Λ ^ 2 * (E * n ^ 2 / (M * A)) := by
    nlinarith [sq_nonneg (2 * Λ * Real.sqrt (E * n ^ 2 / (M * A)) - 1)]
  have hquot : 1 ≤ (4 * Λ ^ 2 * (E * n ^ 2)) / (M * A) := by
    simpa only [mul_div_assoc] using hsq
  have hmul := (le_div_iff₀ hden).mp hquot
  nlinarith

/-- A dyadic C2 norm can be put in the orientation needed by the exponent hypothesis. -/
theorem qs_c3_norm_symm_exp_bound {K : Type} [Field K] [NumberField K]
    {m : ClassFieldTheory.RayClassModulus K} {qS : Ideal (𝓞 K)}
    (F : QSFamily m qS) (hrf : ∀ g h, F.rayFactor g h = 1)
    (α ε B n D : ℝ) (hε : 0 < ε) (hB : 1 ≤ B) (_hn : 1 ≤ n)
    (hD : 1 ≤ D) (hDn : D ≤ n) (hexp : QSHasExponent F α) :
    ∃ C : ℝ, 0 < C ∧
      qsNorm F (2 * B) (2 * n / D) ≤
        C * ((2 * n / D) * (2 * B)) ^ ε * ((2 * n / D) + (2 * B) ^ α) := by
  obtain ⟨C, hC, hbound⟩ := hexp ε hε
  refine ⟨C, hC, ?_⟩
  have hDpos : 0 < D := by linarith
  have hnD : 1 ≤ n / D := (one_le_div₀ hDpos).2 (by nlinarith)
  have hfirst : 1 ≤ 2 * n / D := by
    rw [show 2 * n / D = 2 * (n / D) by ring]
    nlinarith
  have hsecond : 1 ≤ 2 * B := by nlinarith
  rw [qs_norm_symm_M0 F hrf (2 * B) (2 * n / D)]
  exact hbound (2 * n / D) (2 * B) hfirst hsecond

/-- Rows in an original kernel's squarefree support are admissible when the coprimality
modulus contains the bad radical. -/
theorem qs_c3_orig_row_admissible {K : Type} [Field K] [NumberField K]
    {m : ClassFieldTheory.RayClassModulus K} {qS q a : Ideal (𝓞 K)}
    (hqS : qS ≠ ⊥) (hbad : qsBadRad m qS ∣ q) (κ : ℝ)
    (ha : a ∈ qsSqfUpTo κ q) : QSAdm m qS a ∧ qsN a ≤ κ := by
  have ha' := ha
  simp only [qsSqfUpTo, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha'
  rcases ha' with ⟨_, ⟨ha0, hasqf, haq, hNa⟩⟩
  exact ⟨qs_c2b_row_admissible hqS hbad ha0 hasqf haq, hNa⟩

theorem qs_c3_sqfUpTo_norm_le_nat {K : Type} [Field K] [NumberField K]
    {κ : ℝ} {q a : Ideal (𝓞 K)} (ha : a ∈ qsSqfUpTo κ q) :
    Ideal.absNorm a ≤ ⌊κ⌋₊ := by
  have ha' := ha
  simp only [qsSqfUpTo, Finset.mem_filter, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq] at ha'
  exact ha'.1

theorem qs_c3_divisor_norm_le_of_col {K : Type} [Field K] [NumberField K]
    {m : ClassFieldTheory.RayClassModulus K} {qS : Ideal (𝓞 K)}
    {c e : Ideal (𝓞 K)} (hc : QSAdm m qS c)
    (he : e ∈ qsDivisors c) : qsN e ≤ qsN c := by
  have hc0 := QSC2.ne_bot_of_QSAdm hc
  have hediv := (QSC2.mem_qsDivisors hc0).1 he
  have hcNpos : 0 < Ideal.absNorm c := by
    exact Nat.pos_iff_ne_zero.mpr (fun hz => hc0 (Ideal.absNorm_eq_zero_iff.mp hz))
  have hnat := Nat.le_of_dvd hcNpos (map_dvd Ideal.absNorm hediv)
  exact_mod_cast hnat

/-- Every divisor of a product can be represented by a pair of factor divisors. -/
theorem qs_c3_divisor_product_exists {K : Type} [Field K] [NumberField K]
    {I J e : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (he : e ∈ qsDivisors (I * J)) :
    ∃ p : Ideal (𝓞 K) × Ideal (𝓞 K),
      p.1 ∈ qsDivisors I ∧ p.2 ∈ qsDivisors J ∧ e = p.1 * p.2 := by
  have hediv := (QSC2.mem_qsDivisors (mul_ne_zero hI hJ)).1 he
  obtain ⟨eI, eJ, hIdiv, hJdiv, heq⟩ := exists_dvd_and_dvd_of_dvd_mul hediv
  exact ⟨(eI, eJ), (QSC2.mem_qsDivisors hI).2 hIdiv,
    (QSC2.mem_qsDivisors hJ).2 hJdiv, heq⟩

/-- Coprimality makes the divisor product representation unique. -/
theorem qs_c3_divisor_product_unique {K : Type} [Field K] [NumberField K]
    {I J eI eJ fI fJ : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hcop : IsCoprime I J)
    (heI : eI ∈ qsDivisors I) (heJ : eJ ∈ qsDivisors J)
    (hfI : fI ∈ qsDivisors I) (hfJ : fJ ∈ qsDivisors J)
    (hprod : eI * eJ = fI * fJ) : eI = fI ∧ eJ = fJ := by
  have heIdiv := (QSC2.mem_qsDivisors hI).1 heI
  have heJdiv := (QSC2.mem_qsDivisors hJ).1 heJ
  have hfIdiv := (QSC2.mem_qsDivisors hI).1 hfI
  have hfJdiv := (QSC2.mem_qsDivisors hJ).1 hfJ
  have hrelE := hcop.isRelPrime.of_dvd_left heIdiv
  have hrelEF := hrelE.of_dvd_right hfJdiv
  have heI_fI : eI ∣ fI := hrelEF.dvd_of_dvd_mul_right (by
    rw [← hprod]
    exact dvd_mul_right eI eJ)
  have hrelF := hcop.isRelPrime.of_dvd_left hfIdiv
  have hrelFE := hrelF.of_dvd_right heJdiv
  have hfI_eI : fI ∣ eI := hrelFE.dvd_of_dvd_mul_right (by
    rw [hprod]
    exact dvd_mul_right fI fJ)
  have heIf : eI = fI := le_antisymm
    (Ideal.dvd_iff_le.mp hfI_eI) (Ideal.dvd_iff_le.mp heI_fI)
  have heI0 : eI ≠ ⊥ := by
    intro hz
    have : I = ⊥ := by
      rw [hz] at heIdiv
      exact bot_unique (Ideal.le_of_dvd heIdiv)
    exact hI this
  have heJfJ : eJ = fJ := by
    apply mul_left_cancel₀ heI0
    simpa [heIf] using hprod
  exact ⟨heIf, heJfJ⟩

/-- Reindex the divisors of a coprime product by the pair of factor divisors. -/
theorem qs_c3_divisor_sum_reindex {K : Type} [Field K] [NumberField K]
    {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hcop : IsCoprime I J) {A : Type*} [AddCommMonoid A]
    (f : Ideal (𝓞 K) → A) :
    (∑ e ∈ qsDivisors (I * J), f e) =
      ∑ eI ∈ qsDivisors I, ∑ eJ ∈ qsDivisors J, f (eI * eJ) := by
  classical
  let S : Finset (Ideal (𝓞 K)) := qsDivisors (I * J)
  let T : Finset (Ideal (𝓞 K) × Ideal (𝓞 K)) := qsDivisors I ×ˢ qsDivisors J
  let i : (e : Ideal (𝓞 K)) → e ∈ S → Ideal (𝓞 K) × Ideal (𝓞 K) := fun e he =>
    Classical.choose (qs_c3_divisor_product_exists hI hJ (by simpa [S] using he))
  let j : (p : Ideal (𝓞 K) × Ideal (𝓞 K)) → p ∈ T → Ideal (𝓞 K) := fun p _ => p.1 * p.2
  have hi : ∀ e he, i e he ∈ T := by
    intro e he
    have hs := Classical.choose_spec
      (qs_c3_divisor_product_exists hI hJ (by simpa [S] using he))
    exact Finset.mem_product.mpr ⟨hs.1, hs.2.1⟩
  have hj : ∀ p hp, j p hp ∈ S := by
    intro p hp
    rcases Finset.mem_product.mp (show p ∈ T by simpa [T] using hp) with ⟨hpi, hpj⟩
    have hpidiv := (QSC2.mem_qsDivisors hI).1 hpi
    have hpjdiv := (QSC2.mem_qsDivisors hJ).1 hpj
    apply (QSC2.mem_qsDivisors (mul_ne_zero hI hJ)).2
    simpa [j] using mul_dvd_mul hpidiv hpjdiv
  have hleft : ∀ e he, j (i e he) (hi e he) = e := by
    intro e he
    exact (Classical.choose_spec
      (qs_c3_divisor_product_exists hI hJ (by simpa [S] using he))).2.2.symm
  have hright : ∀ p hp, i (j p hp) (hj p hp) = p := by
    intro p hp
    rcases Finset.mem_product.mp (show p ∈ T by simpa [T] using hp) with ⟨hpi, hpj⟩
    let p' := i (j p hp) (hj p hp)
    have hp' : p' ∈ T := hi (j p hp) (hj p hp)
    have hs := Classical.choose_spec
      (qs_c3_divisor_product_exists hI hJ (by simpa [S] using hj p hp))
    rcases Finset.mem_product.mp (show p' ∈ T by exact hp') with ⟨hp'i, hp'j⟩
    have hprod : p.1 * p.2 = p'.1 * p'.2 := by
      simpa [j, p'] using hs.2.2
    have huniq := qs_c3_divisor_product_unique hI hJ hcop hpi hpj hp'i hp'j hprod
    exact Prod.ext huniq.1.symm huniq.2.symm
  have hsum : (∑ e ∈ S, f e) = ∑ p ∈ T, f (p.1 * p.2) := by
    apply Finset.sum_bij' i j hi hj hleft hright
    intro e he
    exact congrArg f (Classical.choose_spec
      (qs_c3_divisor_product_exists hI hJ (by simpa [S] using he))).2.2
  simpa [S, T, Finset.sum_product] using hsum

/-- Möbius multiplicativity for squarefree coprime ideal factors. -/
theorem qs_c3_qsMu_mul_of_squarefree {K : Type} [Field K] [NumberField K]
    {I J : Ideal (𝓞 K)} (hI : Squarefree I) (hJ : Squarefree J)
    (hcop : IsCoprime I J) : qsMu (I * J) = qsMu I * qsMu J := by
  have hIJ : Squarefree (I * J) :=
    squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hI, hJ⟩
  simp only [qsMu, hI, hJ, hIJ, if_pos]
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hI.ne_zero hJ.ne_zero,
    Multiset.card_add, pow_add]

theorem qs_c3_isCoprime_of_dvd {K : Type} [Field K] [NumberField K]
    {I J i j : Ideal (𝓞 K)} (hcop : IsCoprime I J) (hi : i ∣ I) (hj : j ∣ J) :
    IsCoprime i j := by
  rw [Ideal.isCoprime_iff_sup_eq] at hcop ⊢
  apply top_unique
  calc
    ⊤ = I ⊔ J := hcop.symm
    _ ≤ i ⊔ j := sup_le_sup (Ideal.le_of_dvd hi) (Ideal.le_of_dvd hj)



end ArtinPrimitiveRoots.Proofs.qs_c_p
