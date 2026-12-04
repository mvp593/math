import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart011

/-!
# Section 6: conductor growth, convexity, and zero detection
-/

set_option autoImplicit false

open NumberField IsDedekindDomain
open NumberField.Units Filter MeasureTheory Asymptotics
open scoped Classical
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

/-- **zf:detector-count** (06-zero-free.tex:266-333): in a dyadic family, the number of
characters with a zero at `Re s ≥ .996`, `|Im s| ≤ 4 U^ρ`, is `O(U^{.088+ρ+ε})`. Corrected per
rev-a2 to count nonprincipal continuation zeros and per sol-gate-a2 to require the convexity
growth bound for the supplied field exponent. -/
theorem zf_detector_count
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (η : ArtinPrimitiveRoots.A1.HeckeChar F) (hη : IsOfFinOrder η)
    (fd : FrequencyData S D η)
    (L : ∀ u : fd.U, fd.omega u ≠ 1 → HeckeLContinuation (fd.omega u))
    (A_F ρ ε : ℝ) (hAF : 0 < A_F)
    (hρ : 0 < ρ ∧ ρ < min (1 / 10) (1 / (A_F + 1)))
    (hε : 0 < ε)
    (hGrowth : ConductorHeightBound (F := F) A_F) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U →
      ∀ E : Finset fd.U,
        (∀ u ∈ E, U ≤ fd.q u ∧ fd.q u < 2 * U ∧
          ∃ hnon : fd.omega u ≠ 1, ∃ s : ℂ,
            996 / 1000 ≤ s.re ∧ |s.im| ≤ 4 * Real.rpow U ρ ∧ (L u hnon).value s = 0) →
        (E.card : ℝ) ≤ C * Real.rpow U (88 / 1000 + ρ + ε) := by
  obtain ⟨Cf, hCf, hcond⟩ := fd.conductor_bound
  have hAρ : A_F * ρ < 1 := by
    have h1 : ρ < 1 / (A_F + 1) := lt_of_lt_of_le hρ.2 (min_le_right _ _)
    have h2 : ρ * (A_F + 1) < 1 := by
      rwa [lt_div_iff₀ (by linarith)] at h1
    nlinarith [hρ.1]
  refine Proofs.A2ZeroDetect.detector_count_core S D η fd L A_F ρ ε hρ.1 hAρ hε
    ext_ideal_count ?_ ?_
  · intro δ hδ
    obtain ⟨C, hC, h⟩ := ext_divisor_bound (F := F) δ hδ
    exact ⟨C, hC, fun I hI => (h I hI).1⟩
  · intro δ hδ
    obtain ⟨C, hC, hsh⟩ := zf_detector_shift (F := F) A_F ρ δ (2 * Cf) hAF hδ (by positivity)
      hρ hGrowth
    refine ⟨C, hC, ?_⟩
    intro u hnon U β γ hU hq1 hq2 hz hβ hγ
    obtain ⟨𝔣, hprim, hnorm⟩ := hcond u
    have hN : (Ideal.absNorm 𝔣 : ℝ) ≤ 2 * Cf * U := by nlinarith
    have h := hsh (fd.omega u) 𝔣 hprim (fd.omega_finiteOrder u) hnon (L u hnon) U β γ hU hN hz
      hβ hγ (c := 2) (by norm_num)
    exact ⟨h.1, h.2.2⟩

/-- The exponent in the three-circles interpolation used for reciprocal bounds. -/
def reciprocalExponent : ℝ :=
  Real.log ((1002 / 1000 : ℝ) / (999 / 1000)) /
    Real.log ((1003 / 1000 : ℝ) / (999 / 1000))

open scoped ComplexOrder

theorem zeroFreeNodeAux_reciprocal_dedekindZeta_re_eq_tsum (σ : ℝ) (hσ : 1 < σ) :
    (NumberField.dedekindZeta F (σ : ℂ)).re =
      ∑' n : ℕ, ‖LSeries.term
        (fun n => (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ))
        (σ : ℂ) n‖ := by
  let count : ℕ → ℕ := fun n => Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n}
  have hs : LSeriesSummable (fun n => (count n : ℂ)) (σ : ℂ) := by
    exact_mod_cast DedekindResidue.count_LSeriesSummable F (by simpa using hσ)
  have hnonneg (n : ℕ) :
      0 ≤ LSeries.term (fun n => (count n : ℂ)) (σ : ℂ) n := by
    simpa using LSeries.term_nonneg (by positivity) σ
  calc
    (NumberField.dedekindZeta F (σ : ℂ)).re =
        (∑' n, LSeries.term (fun n => (count n : ℂ)) (σ : ℂ) n).re := rfl
    _ = ∑' n, (LSeries.term (fun n => (count n : ℂ)) (σ : ℂ) n).re :=
      Complex.re_tsum hs
    _ = ∑' n, ‖LSeries.term (fun n => (count n : ℂ)) (σ : ℂ) n‖ := by
      apply tsum_congr
      intro n
      exact congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (hnonneg n))

theorem zeroFreeNodeAux_reciprocal_dedekindZeta_re_antitone {σ₀ σ : ℝ}
    (hσ₀ : 1 < σ₀) (hle : σ₀ ≤ σ) :
    (NumberField.dedekindZeta F (σ : ℂ)).re ≤
      (NumberField.dedekindZeta F (σ₀ : ℂ)).re := by
  have hσ : 1 < σ := lt_of_lt_of_le hσ₀ hle
  rw [zeroFreeNodeAux_reciprocal_dedekindZeta_re_eq_tsum σ hσ,
    zeroFreeNodeAux_reciprocal_dedekindZeta_re_eq_tsum σ₀ hσ₀]
  have hσsum : LSeriesSummable
      (fun n => (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ)) (σ : ℂ) := by
    exact_mod_cast DedekindResidue.count_LSeriesSummable F (by simpa using hσ)
  have hterm (n : ℕ) :
      ‖LSeries.term
          (fun n => (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ))
          (σ : ℂ) n‖ ≤
        ‖LSeries.term
          (fun n => (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ))
          (σ₀ : ℂ) n‖ := by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    split_ifs with hn
    · rfl
    · have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
      have hpow : (n : ℝ) ^ σ₀ ≤ (n : ℝ) ^ σ :=
        Real.rpow_le_rpow_of_exponent_le hnreal hle
      have hnum : 0 ≤ ‖(Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ)‖ :=
        norm_nonneg _
      exact div_le_div_of_nonneg_left hnum (by positivity) hpow
  have hσ₀sum : LSeriesSummable
      (fun n => (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ)) (σ₀ : ℂ) := by
    exact_mod_cast DedekindResidue.count_LSeriesSummable F (by simpa using hσ₀)
  exact (hσsum.norm.tsum_le_tsum hterm
    hσ₀sum.norm)

theorem zeroFreeNodeAux_reciprocal_complex_log_norm_bound {z : ℂ} {B : ℝ}
    (hB : 1 ≤ B) (hz : z ≠ 0) (hup : ‖z‖ ≤ B) (hinv : ‖z⁻¹‖ ≤ B) :
    ‖Complex.log z‖ ≤ Real.log B + Real.pi := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hBp : 0 < B := by linarith
  have hinvp : 0 < ‖z‖⁻¹ := inv_pos.mpr hzp
  have hlogUpper : Real.log ‖z‖ ≤ Real.log B := Real.log_le_log hzp hup
  have hinvNorm : ‖z‖⁻¹ ≤ B := by simpa [norm_inv] using hinv
  have hlogInv : Real.log (‖z‖⁻¹) ≤ Real.log B :=
    Real.log_le_log hinvp hinvNorm
  have hlogLower : -Real.log B ≤ Real.log ‖z‖ := by
    rw [Real.log_inv] at hlogInv
    linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hre : |(Complex.log z).re| ≤ Real.log B := by
    rw [Complex.log_re]
    exact abs_le.mpr ⟨hlogLower, hlogUpper⟩
  have him : |(Complex.log z).im| ≤ Real.pi := by
    rw [Complex.log_im]
    exact Complex.abs_arg_le_pi z
  have hdecomp : Complex.log z = (Complex.log z).re + (Complex.log z).im * Complex.I := by
    apply Complex.ext
    · simp
    · simp
  calc
    ‖Complex.log z‖ = ‖(Complex.log z).re + (Complex.log z).im * Complex.I‖ :=
      congrArg norm hdecomp
    _ ≤ ‖((Complex.log z).re : ℂ)‖ + ‖((Complex.log z).im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |(Complex.log z).re| + |(Complex.log z).im| := by simp
    _ ≤ Real.log B + Real.pi := add_le_add hre him

theorem zeroFreeNodeAux_reciprocal_omitted_factor_bound
    (χ : ArtinPrimitiveRoots.A1.HeckeChar F) (hχ : IsOfFinOrder χ)
    (ξ : ℂ) (hξ : 998 / 1000 ≤ ξ.re) (v : ArtinPrimitiveRoots.A1.FinPlace F) :
    (1 - χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-ξ)) ≠ 0 ∧
      ‖(1 - χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-ξ))⁻¹‖ ≤
        (1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-(998 / 1000 : ℝ)))⁻¹ := by
  have hN : 1 < Ideal.absNorm v.asIdeal :=
    NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hNr : 1 < (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < Ideal.absNorm v.asIdeal := by omega
  have hpowNorm : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-ξ)‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-ξ.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hNpos]
    rfl
  have hpow : (Ideal.absNorm v.asIdeal : ℝ) ^ (-ξ.re) ≤
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-(998 / 1000 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith [hξ])
  have hr : (Ideal.absNorm v.asIdeal : ℝ) ^ (-(998 / 1000 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hNr (by norm_num)
  have hz : ‖χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-ξ)‖ ≤
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-(998 / 1000 : ℝ)) := by
    rw [norm_mul, hpowNorm]
    calc
      _ ≤ 1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-ξ.re) :=
        mul_le_mul_of_nonneg_right
          (ArtinPrimitiveRoots.Proofs.A2FreqP.reciprocal_primeValue_norm_le_one χ hχ v)
          (by positivity)
      _ ≤ 1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(998 / 1000 : ℝ)) := by gcongr
      _ = _ := by ring
  have hden : 0 < ‖1 - χ.primeValue v *
      (Ideal.absNorm v.asIdeal : ℂ) ^ (-ξ)‖ := by
    have htriangle := norm_sub_norm_le (1 : ℂ)
      (χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-ξ))
    have hlow : 0 < 1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-(998 / 1000 : ℝ)) :=
      sub_pos.mpr hr
    rw [norm_one] at htriangle
    nlinarith
  constructor
  · exact norm_pos_iff.mp hden
  · rw [norm_inv]
    have hlowpos : 0 < 1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-(998 / 1000 : ℝ)) :=
      sub_pos.mpr hr
    have htriangle := norm_sub_norm_le (1 : ℂ)
      (χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-ξ))
    rw [norm_one] at htriangle
    have hlow : 1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-(998 / 1000 : ℝ)) ≤
        ‖1 - χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-ξ)‖ := by
      nlinarith
    exact (inv_le_inv₀ hden hlowpos).2 hlow



end ArtinPrimitiveRoots.A2
