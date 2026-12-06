/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorQuadraticHeight

/-!
# The odd contact radical product and the raw modular height input

`SourceDetectorHeight.lean` isolates the sharp modular contact-height estimate
of the five-contact source as the hypothesis `sourceContactQuadraticPremise C`:

  `h(q) ≤ C · M₅(q)² · (1 + log M₅(q))²` for every rational `q` outside
  `{0, 1, 2401, -343/32}`,

and `SourceDetectorQuadraticHeight.lean` consumes it with `C ≤ 2^221231`.
The unconditional source of exactly this statement is Brox,
*Multiplicity of modular factors and quadratic contact-height bounds*
(10 November 2026, v19), Theorem 4.1. Its proof has two steps.

* The retained normalized compatible modular realization of the five-contact
  construction gives

    `h(a) ≤ 67 C₀ (B_* M₅(a))² E(B_* M₅(a)) log (B_* M₅(a))`   (`a ∉ 𝒟`),

  with `B_* = ∏_{p ≤ 76176} p`, `C₀ = 210^300` and
  `E(R) = ∏_{p ∣ R} (1 + 1/p)`.
* Two elementary inequalities, `E(M) ≤ 1 + log M` for squarefree `M` and
  `log (B_* M) ≤ log B_* · (1 + log M)`, convert the bound at `B_* M` into
  the quadratic shape at `M`, with the explicit constant
  `C₂ = 67 C₀ B_*² E(B_*) log B_*`.

This file proves the second step unconditionally and shows that it yields the
premise with exactly the manuscript's constant. The first step is retained as
the single explicit hypothesis `sourceRawContactBound C₀`, whose own
modular-realization input is a retained arithmetic input of the source. It is
therefore a conditional theorem, not an axiom: no new assumption is
introduced anywhere.

The numerical comparison `C₂ < 2^221231` quoted by v19 is a separate finite
certificate about `B_*`, `E(B_*)` and `log B_*`. It is a computation, not a
mathematical argument, so it enters the assembly theorems below as the
explicit hypothesis `sourceContactQuadraticConstant C₀ < 2^221231`; the
conversion itself does not need it. The certificate for `C₀ = 210^300` is
`log₂ C₂ ≈ 221229.78 < 221231`, i.e. `C₂ < 2^221231` with about `1.2` bits of
slack.
-/

namespace Quartic

set_option maxRecDepth 10000

/-! ## The cutoff product `B_*` and the Euler factor `E` -/

/-- The set of primes at most the source cutoff `76176`. -/
def sourceCutoffPrimes : Finset ℕ := (Finset.range 76177).filter Nat.Prime

/-- The fixed cutoff product `B_* = ∏_{p ≤ 76176} p` of the source. -/
def sourceCutoffProduct : ℕ := ∏ p ∈ sourceCutoffPrimes, p

theorem sourceCutoffProduct_primeFactors :
    sourceCutoffProduct.primeFactors = sourceCutoffPrimes := by
  rw [sourceCutoffProduct, Nat.primeFactors_prod]
  exact fun p hp => (Finset.mem_filter.mp hp).2

theorem sourceCutoffProduct_pos : 0 < sourceCutoffProduct := by
  rw [sourceCutoffProduct]
  refine Finset.prod_pos fun p hp => ?_
  have := (Finset.mem_filter.mp hp).2
  exact this.pos

theorem sourceCutoffProduct_ne_zero : sourceCutoffProduct ≠ 0 :=
  sourceCutoffProduct_pos.ne'

/-- Every prime dividing the cutoff product is at most `76176`. -/
theorem le_of_mem_sourceCutoffPrimes {p : ℕ} (hp : p ∈ sourceCutoffPrimes) : p ≤ 76176 := by
  have := (Finset.mem_filter.mp hp).1
  simpa using Nat.lt_succ_iff.mp (by simpa using this)

/-- `E(R) = ∏_{p ∣ R} (1 + 1/p)`, the finite Euler factor of the source
estimate. -/
noncomputable def sourceEulerFactor (R : ℕ) : ℝ :=
  ∏ p ∈ R.primeFactors, (1 + (p : ℝ)⁻¹)

theorem sourceEulerFactor_pos (R : ℕ) : 0 < sourceEulerFactor R := by
  refine Finset.prod_pos fun p _ => ?_
  have : (0 : ℝ) < 1 + (p : ℝ)⁻¹ := by positivity
  exact this

theorem sourceEulerFactor_nonneg (R : ℕ) : 0 ≤ sourceEulerFactor R :=
  (sourceEulerFactor_pos R).le

/-- Multiplicativity of the Euler factor for coprime arguments. -/
theorem sourceEulerFactor_mul {m n : ℕ} (h : Nat.Coprime m n) :
    sourceEulerFactor (m * n) = sourceEulerFactor m * sourceEulerFactor n := by
  rw [sourceEulerFactor, sourceEulerFactor, sourceEulerFactor, h.primeFactors_mul,
    Finset.prod_union (h.disjoint_primeFactors)]

/-- The cutoff product is coprime to every odd contact radical: the former is
supported at primes at most `76176`, the latter above. -/
theorem sourceCutoffProduct_coprime_oddRadical (q : ℚ) :
    Nat.Coprime sourceCutoffProduct (sourceContactOddRadical q) := by
  refine (Nat.disjoint_primeFactors sourceCutoffProduct_ne_zero
    (sourceContactOddRadical_pos q).ne').mp ?_
  rw [sourceCutoffProduct_primeFactors, sourceContactOddRadical_primeFactors]
  refine Finset.disjoint_left.mpr fun p hpB hpM => ?_
  have h1 : p ≤ 76176 := le_of_mem_sourceCutoffPrimes hpB
  have h2 : 76176 < p := (Finset.mem_filter.mp hpM).2.1
  omega

/-! ## The elementary estimates behind the shape conversion -/

/-- The harmonic sum is bounded by `1 + log`. -/
theorem sum_range_inv_succ_le_one_add_log (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ ≤ 1 + Real.log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hx : (0 : ℝ) < ((n : ℝ) + 1) / n := by positivity
    have hlog : Real.log (((n : ℝ) + 1) / n) = Real.log ((n : ℝ) + 1) - Real.log n :=
      Real.log_div (by positivity) (by positivity)
    have hstep : ((n : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
      rw [← hlog]
      have h := Real.one_sub_inv_le_log_of_pos hx
      have hsimp : 1 - (((n : ℝ) + 1) / n)⁻¹ = ((n : ℝ) + 1)⁻¹ := by
        rw [inv_div]
        field_simp
        ring
      rwa [hsimp] at h
    have hcast : (((n + 1 : ℕ)) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith

/-- The sum of `1/d` over the divisors of `M` is at most `1 + log M`. -/
theorem sum_divisors_inv_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ d ∈ M.divisors, ((d : ℝ))⁻¹ ≤ 1 + Real.log M := by
  have hsub : M.divisors ⊆ Finset.Ico 1 (M + 1) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨hdvd, -⟩ := hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hdle : d ≤ M := Nat.le_of_dvd (by omega) hdvd
    rw [Finset.mem_Ico]
    omega
  calc ∑ d ∈ M.divisors, ((d : ℝ))⁻¹
      ≤ ∑ d ∈ Finset.Ico 1 (M + 1), ((d : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => by positivity
    _ = ∑ k ∈ Finset.range M, ((k : ℝ) + 1)⁻¹ := by
        rw [Finset.sum_Ico_eq_sum_range, show M + 1 - 1 = M from by omega]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [Nat.cast_add, Nat.cast_one, add_comm]
    _ ≤ 1 + Real.log M := sum_range_inv_succ_le_one_add_log M

/-- For squarefree `M` the Euler factor equals the sum of `1/d` over the
divisors of `M`: the divisors of a squarefree number are exactly the
products of subsets of its prime factors. -/
theorem sourceEulerFactor_eq_sum_divisors_inv {M : ℕ} (hsq : Squarefree M) :
    sourceEulerFactor M = ∑ d ∈ M.divisors, ((d : ℝ))⁻¹ := by
  have h0 : M ≠ 0 := hsq.ne_zero
  have hnf : (UniqueFactorizationMonoid.normalizedFactors M).toFinset = M.primeFactors := by
    rw [Nat.factors_eq]
    rfl
  have hfilter : M.divisors.filter Squarefree = M.divisors :=
    Finset.filter_true_of_mem fun d hd =>
      hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
  have hkey := Nat.sum_divisors_filter_squarefree (n := M) h0 (α := ℝ) (f := fun d => ((d : ℝ))⁻¹)
  rw [hfilter, hnf] at hkey
  have hcast : ∀ t : Finset ℕ, ((t.val.prod : ℕ) : ℝ) = ∏ x ∈ t, (x : ℝ) := by
    intro t
    rw [Finset.prod_eq_multiset_prod, Nat.cast_multiset_prod]
  have hprod :
      ∑ t ∈ M.primeFactors.powerset, ((t.val.prod : ℕ) : ℝ)⁻¹ =
        ∏ p ∈ M.primeFactors, (1 + (p : ℝ)⁻¹) := by
    rw [Finset.prod_congr rfl (fun p (_ : p ∈ M.primeFactors) =>
      add_comm (1 : ℝ) ((p : ℝ)⁻¹))]
    rw [Finset.prod_add (f := fun p : ℕ => (p : ℝ)⁻¹) (g := fun _ => (1 : ℝ))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_inv_distrib, ← hcast]
    simp
  calc sourceEulerFactor M = ∏ p ∈ M.primeFactors, (1 + (p : ℝ)⁻¹) := rfl
    _ = ∑ t ∈ M.primeFactors.powerset, ((t.val.prod : ℕ) : ℝ)⁻¹ := hprod.symm
    _ = ∑ d ∈ M.divisors, ((d : ℝ))⁻¹ := hkey.symm

/-- The Euler factor of a squarefree number is at most `1 + log M`. -/
theorem sourceEulerFactor_le_one_add_log {M : ℕ} (hsq : Squarefree M) :
    sourceEulerFactor M ≤ 1 + Real.log M := by
  rw [sourceEulerFactor_eq_sum_divisors_inv hsq]
  exact sum_divisors_inv_le_one_add_log M (Nat.one_le_iff_ne_zero.mpr hsq.ne_zero)

/-- `3` divides the cutoff product. -/
theorem three_dvd_sourceCutoffProduct : 3 ∣ sourceCutoffProduct := by
  have hmem : 3 ∈ sourceCutoffPrimes := by
    rw [sourceCutoffPrimes, Finset.mem_filter]
    exact ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
  show (fun p : ℕ => p) 3 ∣ ∏ p ∈ sourceCutoffPrimes, (fun p : ℕ => p) p
  exact Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem

theorem three_le_sourceCutoffProduct : 3 ≤ sourceCutoffProduct :=
  Nat.le_of_dvd sourceCutoffProduct_pos three_dvd_sourceCutoffProduct

/-- The cutoff product is large enough for the logarithmic comparison of the
source: `1 ≤ log B_*`. -/
theorem one_le_log_sourceCutoffProduct : 1 ≤ Real.log (sourceCutoffProduct : ℝ) := by
  have h3 : (3 : ℝ) ≤ (sourceCutoffProduct : ℝ) := by
    exact_mod_cast three_le_sourceCutoffProduct
  have he : Real.exp 1 ≤ (3 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hlog3 : 1 ≤ Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).mpr he
  exact hlog3.trans (Real.log_le_log (by norm_num) h3)

/-- The logarithmic comparison `log (B_* M) ≤ (log B_*) (1 + log M)` of the
source, for `M ≥ 1`. -/
theorem log_mul_cutoff_le (M : ℝ) (hM : 1 ≤ M) :
    Real.log ((sourceCutoffProduct : ℝ) * M) ≤
      Real.log (sourceCutoffProduct : ℝ) * (1 + Real.log M) := by
  have hB1 : (0 : ℝ) < (sourceCutoffProduct : ℝ) :=
    Nat.cast_pos.mpr sourceCutoffProduct_pos
  have hM0 : (0 : ℝ) < M := zero_lt_one.trans_le hM
  have hlogB : 1 ≤ Real.log (sourceCutoffProduct : ℝ) := one_le_log_sourceCutoffProduct
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  rw [Real.log_mul hB1.ne' hM0.ne']
  nlinarith

/-! ## The raw modular bound and its conversion to the quadratic premise -/

/-- The raw bound produced by the modular-realization step of the source
(Brox, v19, proof of Theorem 4.1): with `R = B_* M₅(q)` and the coefficient
`210^300`,

  `h(q) ≤ 67 · C₀ · R² · E(R) · log R`

for every rational `q` outside the four contact values. This is the single
place where the modular input enters; everything below is elementary. -/
def sourceRawContactBound (C₀ : ℝ) : Prop :=
  ∀ q : ℚ, q ≠ 0 → q ≠ 1 → q ≠ 2401 → q ≠ -(343 : ℚ) / 32 →
    Height.logHeight₁ q ≤
      67 * C₀ * ((sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ)) ^ 2 *
        sourceEulerFactor (sourceCutoffProduct * sourceContactOddRadical q) *
        Real.log ((sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ))

/-- The constant `C₂ = 67 C₀ B_*² E(B_*) log B_*` of the source. -/
noncomputable def sourceContactQuadraticConstant (C₀ : ℝ) : ℝ :=
  67 * C₀ * (sourceCutoffProduct : ℝ) ^ 2 * sourceEulerFactor sourceCutoffProduct *
    Real.log (sourceCutoffProduct : ℝ)

/-- The elementary shape conversion of the source: the raw bound at
`R = B_* M₅(q)` implies the quadratic premise at `C₂`. -/
theorem sourceContactQuadraticPremise_of_rawContactBound (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hraw : sourceRawContactBound C₀) :
    sourceContactQuadraticPremise (sourceContactQuadraticConstant C₀) := by
  intro q h0 h1 h2401 h32
  set B : ℝ := (sourceCutoffProduct : ℝ)
  set M : ℝ := (sourceContactOddRadical q : ℝ)
  have hB1 : (1 : ℝ) ≤ B := by
    rw [show B = (sourceCutoffProduct : ℝ) from rfl]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr sourceCutoffProduct_ne_zero
  have hM1 : (1 : ℝ) ≤ M := by
    rw [show M = (sourceContactOddRadical q : ℝ) from rfl]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (sourceContactOddRadical_pos q).ne'
  have hrad_ne : sourceContactOddRadical q ≠ 0 := (sourceContactOddRadical_pos q).ne'
  have hE : sourceEulerFactor (sourceCutoffProduct * sourceContactOddRadical q) =
      sourceEulerFactor sourceCutoffProduct * sourceEulerFactor (sourceContactOddRadical q) :=
    sourceEulerFactor_mul (sourceCutoffProduct_coprime_oddRadical q)
  have hErad : sourceEulerFactor (sourceContactOddRadical q) ≤ 1 + Real.log M := by
    rw [show M = (sourceContactOddRadical q : ℝ) from rfl]
    exact sourceEulerFactor_le_one_add_log (sourceContactOddRadical_squarefree q)
  have hEB : (0 : ℝ) ≤ sourceEulerFactor sourceCutoffProduct := sourceEulerFactor_nonneg _
  have hlogB : (0 : ℝ) ≤ Real.log B := by
    rw [show B = (sourceCutoffProduct : ℝ) from rfl]
    exact zero_le_one.trans one_le_log_sourceCutoffProduct
  have hlogM : (0 : ℝ) ≤ Real.log M := Real.log_nonneg hM1
  have hlogBM : (0 : ℝ) ≤ Real.log (B * M) := Real.log_nonneg (by nlinarith)
  have hE2 : (0 : ℝ) ≤ sourceEulerFactor sourceCutoffProduct * (1 + Real.log M) :=
    mul_nonneg hEB (by linarith)
  have hlogstep : Real.log (B * M) ≤ Real.log B * (1 + Real.log M) := by
    rw [show B = (sourceCutoffProduct : ℝ) from rfl]
    exact log_mul_cutoff_le M hM1
  have hrawq : Height.logHeight₁ q ≤
      67 * C₀ * (B * M) ^ 2 * sourceEulerFactor (sourceCutoffProduct * sourceContactOddRadical q) *
        Real.log (B * M) := by
    exact hraw q h0 h1 h2401 h32
  have hAE : (0 : ℝ) ≤ 67 * C₀ * (B * M) ^ 2 := by
    have : (0 : ℝ) ≤ (B * M) ^ 2 := sq_nonneg _
    nlinarith
  calc Height.logHeight₁ q
      ≤ 67 * C₀ * (B * M) ^ 2 *
          sourceEulerFactor (sourceCutoffProduct * sourceContactOddRadical q) *
          Real.log (B * M) := hrawq
    _ ≤ 67 * C₀ * (B * M) ^ 2 *
          (sourceEulerFactor sourceCutoffProduct * (1 + Real.log M)) *
          Real.log (B * M) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hAE) hlogBM
        rw [hE]
        exact mul_le_mul_of_nonneg_left hErad hEB
    _ ≤ 67 * C₀ * (B * M) ^ 2 *
          (sourceEulerFactor sourceCutoffProduct * (1 + Real.log M)) *
          (Real.log B * (1 + Real.log M)) := by
        refine mul_le_mul_of_nonneg_left hlogstep ?_
        exact mul_nonneg hAE hE2
    _ = sourceContactQuadraticConstant C₀ * M ^ 2 * (1 + Real.log M) ^ 2 := by
        rw [sourceContactQuadraticConstant]
        ring

/-- Assembly: the raw modular bound plus the finite integer certificate give
the source's contact-height premise verbatim. -/
theorem sourceContactHeightPremise_of_rawContactBound (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hraw : sourceRawContactBound C₀)
    (hcert : sourceContactQuadraticConstant C₀ < sourceContactDyadic 221231) :
    sourceContactHeightPremise :=
  sourceContactHeightPremise_of_quadratic _ hcert
    (sourceContactQuadraticPremise_of_rawContactBound C₀ hC₀ hraw)

/-- The source's own constant: `C₀ = 210^300`. -/
theorem sourceContactHeightPremise_of_modularContactInput
    (hraw : sourceRawContactBound ((210 : ℝ) ^ 300))
    (hcert : sourceContactQuadraticConstant ((210 : ℝ) ^ 300) <
      sourceContactDyadic 221231) :
    sourceContactHeightPremise :=
  sourceContactHeightPremise_of_rawContactBound _ (by positivity) hraw hcert

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
