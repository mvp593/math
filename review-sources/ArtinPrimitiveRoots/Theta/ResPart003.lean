import ArtinPrimitiveRoots.Spec.Main
import ArtinPrimitiveRoots.A1.ThetaInterface
import ArtinPrimitiveRoots.Spec.Interface
import ArtinPrimitiveRoots.Theta.Shared
import ArtinPrimitiveRoots.Theta.Reduction
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.square_pairing_nontrivial
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.root_square_lift
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.root_square_commutator
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.root_invariant_genuine_zero
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.residue_genuine
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.unitTorus_constant_of_nonzero_fourier_zero
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.totallyComplexMixedEquiv_embedding
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.mem_span_idealArchBasis
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.archimedean_trace_sum
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.idealTraceFrequency_pairing
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.idealTraceFrequency_ne_zero
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.idealTraceFrequency_coordinate_sum
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.idealTraceFrequency_fourier_character
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.idealTraceFrequency_period
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.unitTorus_lift_of_int_periodic
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.idealTorus_normalized_integral
import ArtinPrimitiveRoots.Theta.Proofs.«TH-RES-ACTION».ideal_periodic_normalized_integrals_eq
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.idealTorus_fourierCoeff_eq
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.idealTorus_constant_of_nonzero_fourier_zero
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.residue_right_of_scalar_invariant
import ArtinPrimitiveRoots.Theta.Proofs.«TH-RES-ACTION».residue_right_infCompact
import ArtinPrimitiveRoots.Theta.Proofs.«TH-RES-ACTION».scalar_section_affine
import ArtinPrimitiveRoots.Theta.Proofs.«TH-RES-ACTION».scalar_section_translate
import ArtinPrimitiveRoots.Theta.Proofs.«TH-RES-ACTION».family_series_linear_translate
import ArtinPrimitiveRoots.Theta.Proofs.«TH-RES-ACTION».residue_affine
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.residue_automorphic
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.residue_ideal_period
import ArtinPrimitiveRoots.Theta.Proofs.«TH-RES-ACTION».automorphic_ideal_period
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.residue_arch_invariant_of_nonzero_coeff_zero
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.residue_exterior_upper_invariant_of_arch_invariant
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.residue_exterior_lower_invariant_of_upper_invariant
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.exists_exterior_finPlace
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.lagrangian_vector_selector
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.bigCell_normalized_intertwine
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.tame_lagrangian_vector_selector
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.sphWeyl_lam_zero
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.sphC_right_root_smooth
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.spherical_section_param_analytic
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.zero_seed_analyticFamily
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.replace_at_S_bigCell
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.intertwined_scalar_q
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.lam_torus_nonzero_iff_mem_alag
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.rat_intertwined_scalar_nonzero_iff_mem_delta
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.normalized_intertwined_torus_sum_ne_zero
import ArtinPrimitiveRoots.Theta.Proofs.TH_NONZERO.normalized_bigCell_family
import ArtinPrimitiveRoots.Theta.Proofs.TH_RES_WHIT.theta_lambda_descent
import ArtinPrimitiveRoots.Theta.Proofs.TH_RES_WHIT.theta_lambda_whittaker
import ArtinPrimitiveRoots.Theta.Proofs.TH_RES_WHIT.thetaWhit_section_multilinear
import ArtinPrimitiveRoots.Theta.Proofs.TH_RES_WHIT.thetaWhit_jacquet_factorization
import ArtinPrimitiveRoots.Hecke.Continuation
import ArtinPrimitiveRoots.Theta.Proofs.TH_CONTINUE.continuedEis_uniform_level_components
import ArtinPrimitiveRoots.Theta.Proofs.TH_CONTINUE.continuedEis_component_reconstruction
import ArtinPrimitiveRoots.Theta.Proofs.TH_CONTINUE.continuedEis_series_analytic
import ArtinPrimitiveRoots.Theta.Proofs.TH_CONTINUE.continuedEis_torus_charts
import ArtinPrimitiveRoots.Theta.Proofs.TH_CONTINUE.continuedEis_laurent_torus
import ArtinPrimitiveRoots.Theta.Proofs.TH_CONTINUE.continuedEis_theta_cont
import ArtinPrimitiveRoots.Theta.Proofs.TH_RES_FOURIER.theta_constantTerm
import ArtinPrimitiveRoots.Theta.Proofs.TH_RES_FOURIER.thetaWhit_equiv
import ArtinPrimitiveRoots.Theta.ResPart002

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-RES -/

section Res

open MeasureTheory Filter Topology

variable {D : FieldData F} {CE : ℕ} {condη : Ideal (𝓞 F)} {S : SData F CE condη}
  {H : HilbertData F} {A : AddCharData F}

/-- **res:continuation** (existence, from P-REDUCTION `red:decompose` and P-SPEC
`exists_continuedEisenstein`). -/
theorem exists_continuedEis {P : CoverPackage D S H A} {G : GlobalDatum P}
    {μ : ∀ v : FinPlace F, LocHaar v} (Fam : AnalyticFamily P G μ) : Nonempty (ContinuedEis Fam) := by
  letI : IsTotallyComplex F := D.isTotallyComplex
  let I : ContinuedEisInput P G := {
    sec := Fam.sec
    T0 := Fam.T0
    T0_eq := Fam.T0_eq
    fC_sph := Fam.fC_sph
    f_analytic := Fam.f_analytic
    level := Fam.level }
  obtain ⟨C⟩ := continuedEis_uniform_level_components I
  obtain ⟨R⟩ := continuedEis_component_reconstruction C
  obtain ⟨hseries, hanalytic, hlaurent⟩ := continuedEis_series_analytic R
  obtain ⟨hcont, harch, hjoint⟩ := continuedEis_theta_cont R
  exact ⟨{
    ε := C.ε
    ε_pos := C.ε_pos
    E := R.E
    E_series := hseries
    E_analytic := hanalytic
    theta := R.theta
    laurent := hlaurent
    laurent_torus := continuedEis_laurent_torus R (continuedEis_torus_charts R)
    theta_cont := hcont
    archSmooth := harch
    jointRoots := hjoint }⟩

/-- The `M(1/6)`-data of a family: `M_v(1/6) f_v` at `v ∈ T0`, `f°'_v` elsewhere. -/
def famM {P : CoverPackage D S H A} {G : GlobalDatum P} {μ : ∀ v : FinPlace F, LocHaar v}
    (Fam : AnalyticFamily P G μ) (v : FinPlace F) : (P.loc v).L → (G.T v).V :=
  if hv : v ∈ Fam.T0 then intertwine (P.loc v) (μ v) ((Fam.sec (1 / 6)).f v)
  else sphWeyl P G v (fun h => hv ((Fam.T0_eq (1 / 6)) ▸ (Fam.sec (1 / 6)).sub h)) (1 / 6)

/-- Extract the same section family's hypotheses for the acyclic Fourier helper modules. -/
def AnalyticFamily.fourierHyp {P : CoverPackage D S H A} {G : GlobalDatum P}
    {μ : ∀ v : FinPlace F, LocHaar v} (Fam : AnalyticFamily P G μ) :
    FourierFamilyHyp μ Fam.sec Fam.T0 where
  T0_eq := Fam.T0_eq
  fC_sph := Fam.fC_sph
  f_analytic := Fam.f_analytic
  M_analytic := Fam.M_analytic
  J_analytic := Fam.J_analytic
  level := Fam.level

/-- Extract the existing continuation fields; all functions remain definitionally the same. -/
def ContinuedEis.fourierData {P : CoverPackage D S H A} {G : GlobalDatum P}
    {μ : ∀ v : FinPlace F, LocHaar v} {Fam : AnalyticFamily P G μ}
    (C : ContinuedEis Fam) : FourierResidueData Fam.sec where
  ε := C.ε
  ε_pos := C.ε_pos
  E := C.E
  E_series := C.E_series
  E_analytic := C.E_analytic
  theta := C.theta
  laurent := C.laurent
  laurent_torus := C.laurent_torus

/-- Euler regularization input, reusing the prior lane's partial-zeta identification.
Uses Hecke trivial continuation,
resAux_resLSeries_eq_zetaT0, and the frozen cprod_eq_zeta_ratio. -/
theorem fourierEuler_hyp (T0 : Finset (FinPlace F)) : FourierEulerHyp T0 := by
  let m := resAux_resModulus T0
  let η : ClassFieldTheory.RayClassGroup m →* ℂˣ := 1
  let L : ℂ → ℂ := ArtinPrimitiveRoots.Hecke.LSeriesRay η
  obtain ⟨N, hNdiff, hNeq, hN1⟩ :=
    ArtinPrimitiveRoots.Hecke.LSeriesRay_trivial_continuation (K := F) m
  have habsc : LSeries.abscissaOfAbsConv (ArtinPrimitiveRoots.Hecke.coeff η) ≤ 1 := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro y hy
    exact ArtinPrimitiveRoots.Hecke.LSeriesSummable_coeff η (s := (y : ℂ)) (by
      simpa using hy)
  have hLanalytic : AnalyticOnNhd ℂ L {z | 1 < z.re} := by
    have hsub : {z : ℂ | 1 < z.re} ⊆
        {z | LSeries.abscissaOfAbsConv (ArtinPrimitiveRoots.Hecke.coeff η) < z.re} := by
      intro z hz
      exact lt_of_le_of_lt habsc (by exact_mod_cast hz)
    convert! (LSeries_analyticOnNhd (ArtinPrimitiveRoots.Hecke.coeff η)).mono hsub using 1
      <;> simp only [L, ArtinPrimitiveRoots.Hecke.LSeriesRay]
  have hLnonzero : ∀ s : ℂ, 1 < s.re → L s ≠ 0 := by
    intro s hs
    exact (ArtinPrimitiveRoots.Hecke.norm_LSeriesRay_le (η := η) hs).2.1
  refine ⟨L, N, hLanalytic, hLnonzero, hNdiff, hNeq, ?_⟩
  intro s hs
  have h0 : 1 < (6 * s).re := by
    have hr : (6 * s).re = 6 * s.re := by simp
    rw [hr]; nlinarith
  have h1 : 1 < (6 * s + 1).re := by
    have hr : (6 * s + 1).re = 6 * s.re + 1 := by simp
    rw [hr]; nlinarith
  rw [cprod_eq_zeta_ratio T0 s hs]
  congr 1
  · exact (resAux_resLSeries_eq_zetaT0 T0 (6 * s) h0).symm
  · exact (resAux_resLSeries_eq_zetaT0 T0 (6 * s + 1) h1).symm

/-- **res:theta-constant**: the constant term of `θ` is `κ_F⁻¹ · res · Σ_δ Θ^M(a(δ)g)`. -/
theorem theta_constantTerm {P : CoverPackage D S H A} {G : GlobalDatum P}
    {μ : ∀ v : FinPlace F, LocHaar v} (Fam : AnalyticFamily P G μ) (C : ContinuedEis Fam)
    (g : P.tc.G) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ s, ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G (Fam.sec s).f (Fam.sec s).fC (h * (g⁻¹ * nFin P ξ * g)) =
        scalarOf P G (Fam.sec s).f (Fam.sec s).fC h)
    (Pd : Set (InfinitePlace F → ℂ))
    (hPd : IsAddFundamentalDomain ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom)
      Pd volume) (hb : Bornology.IsBounded Pd) :
    torusCoeff P C.theta g Pd 0 = (κF F)⁻¹ * resCprod Fam.T0 *
      ∑' δ : Fˣ ⧸ G.Δ, scalarOf P G (famM Fam) (fun _ => intertwineC (sphC (1 / 6)))
        (P.tc.rat (diagGL (Quotient.out δ)) * g) := by
  have h := theta_constantTerm_assembly Fam.fourierHyp (fourierEuler_hyp Fam.T0)
    C.fourierData g 𝔞 h𝔞 hfix Pd hPd hb
  have hM : fourierRawM μ Fam.sec (1 / 6) =
      scalarOf P G (famM Fam) (fun _ => intertwineC (sphC (1 / 6))) := by
    funext h
    unfold fourierRawM
    congr 1
    · funext v
      unfold famM
      simp only [Fam.T0_eq]
    · funext w
      rw [Fam.fC_sph]
  simpa only [ContinuedEis.fourierData, resCprod, hM] using h

/-- **res:theta-whittaker**: every torus coefficient of `θ` with `ν ≠ 0` over an adapted lattice is
`W_θ(a(ν) g)`; `W_θ` is genuine and `(N, ψ)`-equivariant at every place. -/
theorem theta_fourierCoeff {P : CoverPackage D S H A} {G : GlobalDatum P}
    {μ : ∀ v : FinPlace F, LocHaar v} (Fam : AnalyticFamily P G μ) (C : ContinuedEis Fam)
    (g : P.tc.G) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ s, ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G (Fam.sec s).f (Fam.sec s).fC (h * (g⁻¹ * nFin P ξ * g)) =
        scalarOf P G (Fam.sec s).f (Fam.sec s).fC h)
    (Pd : Set (InfinitePlace F → ℂ))
    (hPd : IsAddFundamentalDomain ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom)
      Pd volume) (hb : Bornology.IsBounded Pd)
    (ν : Fˣ) (hν : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), psiInf (ν : F) (infEmbA ξ) = 1) :
    torusCoeff P C.theta g Pd (ν : F) = thetaWhit C (P.tc.rat (diagGL ν) * g) := by
  change torusCoeff P C.fourierData.theta g Pd (ν : F) =
    fourierFirstCoeff C.fourierData (P.tc.rat (diagGL ν) * g)
  exact theta_fourierCoeff_assembly Fam.fourierHyp C.fourierData g 𝔞 Pd ν
    ⟨h𝔞, hfix, hPd, hb, hν⟩

theorem thetaWhit_equiv {P : CoverPackage D S H A} {G : GlobalDatum P}
    {μ : ∀ v : FinPlace F, LocHaar v} (Fam : AnalyticFamily P G μ) (C : ContinuedEis Fam) :
    (∀ ζ g, thetaWhit C (P.tc.z ζ * g) = ((ζ : ℂˣ) : ℂ) * thetaWhit C g) ∧
    (∀ x g, thetaWhit C (P.tc.nS (Multiplicative.ofAdd x) * g) = S.e A x * thetaWhit C g) ∧
    (∀ v, v ∉ S.Sf → ∀ x g, thetaWhit C (P.tc.n v (Multiplicative.ofAdd x) * g) =
      A.ψ v x * thetaWhit C g) := by
  change (∀ ζ g, fourierFirstCoeff C.fourierData (P.tc.z ζ * g) =
      ((ζ : ℂˣ) : ℂ) * fourierFirstCoeff C.fourierData g) ∧
    (∀ x g, fourierFirstCoeff C.fourierData (P.tc.nS (Multiplicative.ofAdd x) * g) =
      S.e A x * fourierFirstCoeff C.fourierData g) ∧
    (∀ v, v ∉ S.Sf → ∀ x g,
      fourierFirstCoeff C.fourierData (P.tc.n v (Multiplicative.ofAdd x) * g) =
        A.ψ v x * fourierFirstCoeff C.fourierData g)
  exact thetaWhit_equiv_assembly Fam.fourierHyp C.fourierData

/-- Equal local intertwiner data gives equal adapted constant torus coefficients. -/
theorem theta_constantCoeff_eq_of_M {P : CoverPackage D S H A} {G : GlobalDatum P}
    {μ : ∀ v : FinPlace F, LocHaar v} (Fam Fam' : AnalyticFamily P G μ)
    (C : ContinuedEis Fam) (C' : ContinuedEis Fam') (hT : Fam.T0 = Fam'.T0)
    (hM : ∀ v ∈ Fam.T0, intertwine (P.loc v) (μ v) ((Fam.sec (1 / 6)).f v) =
      intertwine (P.loc v) (μ v) ((Fam'.sec (1 / 6)).f v))
    (g : P.tc.G) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
    (h𝔞 : 𝔞 ≠ 0) (hfix : FourierIdealFix Fam.sec g 𝔞)
    (hfix' : FourierIdealFix Fam'.sec g 𝔞)
    (Pd : Set (InfinitePlace F → ℂ))
    (hPd : IsAddFundamentalDomain
      ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) Pd volume)
    (hb : Bornology.IsBounded Pd) :
    torusCoeff P C.theta g Pd 0 = torusCoeff P C'.theta g Pd 0 := by
  have hMf : famM Fam = famM Fam' := by
    funext v
    by_cases hv : v ∈ Fam.T0
    · have hv' : v ∈ Fam'.T0 := hT ▸ hv
      simpa only [famM, dite_eq_left hv, dite_eq_left hv'] using hM v hv
    · have hv' : v ∉ Fam'.T0 := hT ▸ hv
      simp only [famM, dite_eq_right hv, dite_eq_right hv']
  rw [theta_constantTerm Fam C g 𝔞 h𝔞 hfix Pd hPd hb,
    theta_constantTerm Fam' C' g 𝔞 h𝔞 hfix' Pd hPd hb, hT, hMf]


end Res

end ArtinPrimitiveRoots.A1.Theta
