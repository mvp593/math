module

public import Artin.AcceptedSieveSources
public import Artin.ManuscriptCandidateAssembly
public import Artin.ManuscriptRough

@[expose] public section

namespace Artin

/-- The original candidate-prime estimate, with no intermediate sieve
estimate among its hypotheses. The coefficient and both fixed cutoffs are
chosen before `ε,Y` and the later zero-free width. -/
theorem candidate_estimate_of_accepted_sources
    (sources : AcceptedSieveSources) (a : ℤ) (ha : Admissible a) :
    ∃ C Y₀ ε₀ : ℝ, 0 < C ∧ 0 < Y₀ ∧ 0 < ε₀ ∧ CandidateEstimate a C Y₀ ε₀ := by
  obtain ⟨D⟩ := NonresidueProgression.progression_of_source sources.source2_4 ha
  obtain ⟨M₀, v, hM, hu, _, hv⟩ := D.normal_form
  have hM₀ : 0 < M₀ := by
    have hp := D.M_pos
    rw [hM] at hp
    exact Nat.pos_of_mul_pos_left hp
  let : NeZero M₀ := ⟨hM₀.ne'⟩
  have hc : 2 ≤ D.c := by rcases D.c_choice with h | h <;> omega
  have hu' : D.c * v + 1 < D.c * M₀ := by simpa only [hM, hu] using D.u_lt_M
  have hunit : (D.c * v + 1).Coprime (D.c * M₀) := by simpa only [hM, hu] using D.unit
  have hM2 : 2 ∣ D.M := dvd_trans (by norm_num : 2 ∣ 8) D.eight_dvd
  obtain ⟨S, hLocal⟩ := sources.localMertens D.M D.M_pos hM2
  have hS : 0 < S := hLocal.1
  rw [hM] at hLocal
  obtain ⟨c₀, Yc, hc₀, hYc, hmertens, hmoment⟩ := sources.cofactorProducts
  obtain ⟨C₂, hC₂, Ks, hKs, hsieve⟩ :=
    ManuscriptCandidateAssembly.candidate_reduction_from_sources
      sources.source10_2 sources.source10_3 sources.source11_1 sources.bandLower sources.bandUpper
      sources.fourier sources.primeBlock sources.mertensUpper sources.mertensLower
      sources.divisorSquareMoment sources.fixedModulusPNT D c₀ Yc hc₀ hYc hmertens hmoment
  obtain ⟨κ, hκ, hκsmall, hκloss⟩ := exists_semiprime_width hS hC₂.le
  obtain ⟨Cblock, _, hBlock⟩ := sources.initialPrimeBlock
  obtain ⟨τ, ε₀, hτ, hτsmall, hε₀, hε₀κ, hε₀small, Kr, hKr, hrough⟩ :=
    ManuscriptRough.actual_rough_lower_from_sources
      sources.source10_2 sources.source10_3 sources.source11_1 sources.bandLower sources.bandUpper
      sources.fourier sources.densityContinuity sources.buchstabFacts sources.buchstabRapid
      Cblock hBlock sources.bombieriVinogradov sources.fixedModulusPNT sources.reciprocalTotient
      sources.eulerMertens sources.shiftedPrimeMertens D.c_choice hu' hv hunit hLocal hκ hκsmall
  let K := max Ks Kr
  let bands := ManuscriptCandidateAssembly.standardBands K
  obtain ⟨c, d, B, hcpos, hd, hB, hdata⟩ := hsieve K (le_max_left _ _) bands
  let Y₀ := max Yc (max (D.M : ℝ) (10 / τ))
  have hY₀ : 0 < Y₀ := (by linarith : 0 < Yc).trans_le (le_max_left _ _)
  refine ⟨S * c * d / (2 * B), Y₀, ε₀, by positivity, hY₀, hε₀, ?_⟩
  apply candidate_estimate_of_intermediate_sieve_data hS hcpos hd hB hκloss.le
  intro ε Y hε hεmax hY hYone
  have hYclassic : Yc ≤ Y := (le_max_left _ _).trans hY
  have hYM : (D.M : ℝ) ≤ Y := (le_max_left _ _).trans ((le_max_right _ _).trans hY)
  have hYτ : 10 / τ ≤ Y := (le_max_right _ _).trans ((le_max_right _ _).trans hY)
  have hM₀M : M₀ ≤ D.M := by rw [hM]; nlinarith
  have hYM₀ : (M₀ : ℝ) ≤ Y := (by exact_mod_cast hM₀M : (M₀ : ℝ) ≤ D.M).trans hYM
  obtain ⟨e, he, hr⟩ := hrough K (le_max_right _ _) bands ε hε hεmax Y hYM₀
  rw [← hM, ← hu] at hr
  exact hdata κ hκ hκsmall.le τ hτ (by linarith) ε hε (hεmax.trans hε₀small).le
    Y hYclassic hYM hYτ S e he hr

end Artin
