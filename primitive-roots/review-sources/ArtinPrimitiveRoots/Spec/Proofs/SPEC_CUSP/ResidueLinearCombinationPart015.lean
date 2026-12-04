import ArtinPrimitiveRoots.Spec.Proofs.SPEC_CUSP.ResidueLinearCombinationPart014

/-! Common spectral data for the C3 residue argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Matrix MeasureTheory
open ArtinPrimitiveRoots.A1.Spec
open Classical
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

attribute [local instance] c3LogSpaceAddGroup
theorem specResidueAux_c3_seedTerm_identity_eq_radial
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    {Γ : Subgroup SL(2,𝓞 F)} {σ : SL(2,F)} {A₀ A : ℝ}
    {τ : ℝ → ℝ} (hA : 0 < A) (hτ : IsCuspCutoff A τ)
    (s₁ : ℝ) (z : X F) :
    seedTerm F Γ σ τ (s₁ : ℂ) z (specResidueAux_c3_identityCuspCoset Γ σ) =
      ((specResidueAux_c3CutoffRadialWeight A τ (1 + 2 * s₁)
        (normHeight F (σ⁻¹ • z)) : ℝ) : ℂ) := by
  let q₀ := specResidueAux_c3_identityCuspCoset Γ σ
  let H := normHeight F (σ⁻¹ • z)
  have hq₀ : specResidueAux_c3_cosetHeight q₀ z = H := specResidueAux_c3_identityCuspCoset_height Γ σ z
  have hH : 0 < H := specResidueAux_c3_normHeight_pos (σ⁻¹ • z)
  have hexp : (1 : ℂ) + 2 * (s₁ : ℂ) = ((1 + 2 * s₁ : ℝ) : ℂ) := by
    push_cast
    ring
  have hpow : ((H : ℂ) ^ (1 + 2 * (s₁ : ℂ))) =
      (((H ^ (1 + 2 * s₁) : ℝ) : ℂ)) := by
    rw [hexp]
    exact (Complex.ofReal_cpow hH.le (1 + 2 * s₁)).symm
  change ((τ (specResidueAux_c3_cosetHeight q₀ z) : ℝ) : ℂ) *
      ((specResidueAux_c3_cosetHeight q₀ z : ℝ) : ℂ) ^ (1 + 2 * (s₁ : ℂ)) =
    ((specResidueAux_c3CutoffRadialWeight A τ (1 + 2 * s₁) H : ℝ) : ℂ)
  rw [hq₀, hpow]
  have hraw := specResidueAux_c3CutoffRadialWeight_eq_raw hA hτ (1 + 2 * s₁) H
  calc
    ((τ H : ℝ) : ℂ) * ((H ^ (1 + 2 * s₁) : ℝ) : ℂ) =
        ((τ H * H ^ (1 + 2 * s₁) : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm
    _ = ((specResidueAux_c3CutoffRadialWeight A τ (1 + 2 * s₁) H : ℝ) : ℂ) :=
      congrArg Complex.ofReal hraw.symm

theorem specResidueAux_c3_radialLaplacianCoefficient {A : ℝ} (hA : 0 < A)
    {τ : ℝ → ℝ} (hτ : IsCuspCutoff A τ) (s₁ T : ℝ)
    (hs : 0 < s₁) (hT : A / 2 < T) :
    T * deriv (specResidueAux_c3CutoffRadialWeight A τ (1 + 2 * s₁)) T -
        T ^ 2 * deriv (deriv (specResidueAux_c3CutoffRadialWeight A τ (1 + 2 * s₁))) T -
          (1 - 4 * s₁ ^ 2) * specResidueAux_c3CutoffRadialWeight A τ (1 + 2 * s₁) T =
      -((T ^ 2 * deriv (deriv τ) T + (1 + 4 * s₁) * T * deriv τ T) *
        T ^ (1 + 2 * s₁)) := by
  let a : ℝ := 1 + 2 * s₁
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have hTpos : 0 < T := lt_trans (by linarith [hA]) hT
  have hTne : T ≠ 0 := hTpos.ne'
  have hψ1 := specResidueAux_c3_cutoffRadialWeight_deriv_at hA hτ (a := a) (t := T) ha hT
  have hψ2 := specResidueAux_c3_cutoffRadialWeight_secondDeriv_at hA hτ
    (a := a) (t := T) ha hT hTne
  have hψ0 := specResidueAux_c3CutoffRadialWeight_eq_raw hA hτ a T
  have hpow1 : T ^ (a - 1) = T ^ a / T := by
    simpa [pow_one] using Real.rpow_sub hTpos a 1
  have hpow2 : T ^ (a - 2) = T ^ a / T ^ 2 := by
    simpa [pow_two] using Real.rpow_sub hTpos a 2
  have hparam : 1 - 4 * s₁ ^ 2 = a * (2 - a) := by dsimp [a]; ring
  rw [hψ1, hψ2, hψ0, hpow1, hpow2, hparam]
  field_simp [hTne]
  ring

theorem specResidueAux_c3_eisSeed_eq_identity_on_high_cusp
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) (A₀ A : ℝ)
    (hA₀A : A₀ ≤ A)
    (hsep : ∀ γ γ' : Γ, ∀ z : X F,
      A₀ ≤ normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) →
      A₀ ≤ normHeight F (σ⁻¹ • ((γ' : SL(2,𝓞 F)) • z)) →
      γ' * γ⁻¹ ∈ cuspStab F Γ σ)
    (τ : ℝ → ℝ) (hτ : IsCuspCutoff A τ) (s : ℂ) (z : X F)
    (hz : A₀ < normHeight F (σ⁻¹ • z)) :
    eisSeed F Γ σ τ s z =
      seedTerm F Γ σ τ s z (specResidueAux_c3_identityCuspCoset Γ σ) := by
  classical
  let q₀ := specResidueAux_c3_identityCuspCoset Γ σ
  have htermZero (q : CuspCosets F Γ σ) (hq : q ≠ q₀) :
      seedTerm F Γ σ τ s z q = 0 := by
    by_contra hzero
    have hτne : τ (specResidueAux_c3_cosetHeight q z) ≠ 0 := by
      intro hτzero
      apply hzero
      have hτzero' : τ
          (normHeight F (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • z))) = 0 := by
        simpa [specResidueAux_c3_cosetHeight] using hτzero
      simp [seedTerm, hτzero']
    have hgt : A < specResidueAux_c3_cosetHeight q z := by
      by_contra hle
      exact hτne (hτ.2.2.1 _ (le_of_not_gt hle))
    have hqA₀ : A₀ ≤ specResidueAux_c3_cosetHeight q z := hA₀A.trans hgt.le
    have hstabInv : (1 : Γ) * q.out⁻¹ ∈ cuspStab F Γ σ := by
      simpa using hsep q.out 1 z hqA₀ (by simpa using hz.le)
    have hrel : Quotient.mk (QuotientGroup.rightRel (cuspStab F Γ σ)) q.out =
        Quotient.mk (QuotientGroup.rightRel (cuspStab F Γ σ)) (1 : Γ) :=
      Quotient.sound (QuotientGroup.rightRel_apply.mpr hstabInv)
    have hqeq : q = q₀ := by
      calc
        q = Quotient.mk (QuotientGroup.rightRel (cuspStab F Γ σ)) q.out :=
          (Quotient.out_eq q).symm
        _ = Quotient.mk (QuotientGroup.rightRel (cuspStab F Γ σ)) (1 : Γ) := hrel
        _ = q₀ := rfl
    exact hq hqeq
  unfold eisSeed
  exact tsum_eq_single q₀ htermZero

def specResidueAux_c3RadialDefectCoefficient (τ : ℝ → ℝ) (s t : ℝ) : ℝ :=
  (t ^ 2 * deriv (deriv τ) t +
    (1 + 4 * s) * t * deriv τ t) *
      t ^ (1 + 2 * s)

theorem specResidueAux_c3_eisSeedDefect_radial_on_cusp
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) (A₀ A : ℝ)
    (hA₀A : A₀ ≤ A) (hA : 0 < A)
    (hsep : ∀ γ γ' : Γ, ∀ z : X F,
      A₀ ≤ normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) →
      A₀ ≤ normHeight F (σ⁻¹ • ((γ' : SL(2,𝓞 F)) • z)) →
      γ' * γ⁻¹ ∈ cuspStab F Γ σ)
    (τ : ℝ → ℝ) (hτ : IsCuspCutoff A τ) (s₁ : ℝ) (hs₁ : 0 < s₁)
    (x : InfinitePlace F → ℂ) (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w)
    (hT : A < ∏ w, y w) :
    eisSeedDefect F Γ σ τ (s₁ : ℂ) (σ • ptX' F x y) =
      (((-(placeCount F * specResidueAux_c3RadialDefectCoefficient τ s₁ (∏ w, y w)) : ℝ) : ℂ)) := by
  let T : ℝ := ∏ w, y w
  let a : ℝ := 1 + 2 * s₁
  let ψ : ℝ → ℝ := specResidueAux_c3CutoffRadialWeight A τ a
  let z : X F := σ • ptX' F x y
  have hTpos : 0 < T := Finset.prod_pos fun w hw => hy w
  have hHeight : normHeight F (σ⁻¹ • z) = T := by
    dsimp [z, T]
    calc
      normHeight F (σ⁻¹ • (σ • ptX' F x y)) = normHeight F (ptX' F x y) := by simp
      _ = ∏ w, y w := specResidueAux_c3_normHeight_ptX' x y hy
  have hzHigh : A₀ < normHeight F (σ⁻¹ • z) := by rw [hHeight]; exact hA₀A.trans_lt hT
  let U : Set (X F) := {z' | A₀ < normHeight F (σ⁻¹ • z')}
  have hU : IsOpen U :=
    isOpen_lt continuous_const (specResidueAux_c3_normHeight_action_continuous (F := F) σ⁻¹)
  have hzU : z ∈ U := hzHigh
  have hseedEq : ∀ z' ∈ U,
      eisSeed F Γ σ τ (s₁ : ℂ) z' =
        ((ψ (normHeight F (σ⁻¹ • z')) : ℝ) : ℂ) := by
    intro z' hz'
    calc
      eisSeed F Γ σ τ (s₁ : ℂ) z' =
          seedTerm F Γ σ τ (s₁ : ℂ) z' (specResidueAux_c3_identityCuspCoset Γ σ) :=
        specResidueAux_c3_eisSeed_eq_identity_on_high_cusp Γ σ A₀ A hA₀A hsep τ hτ
          (s₁ : ℂ) z' hz'
      _ = ((ψ (normHeight F (σ⁻¹ • z')) : ℝ) : ℂ) := by
        simpa [ψ, a] using specResidueAux_c3_seedTerm_identity_eq_radial
          (Γ := Γ) (σ := σ) (A₀ := A₀) (A := A) hA hτ s₁ z'
  have hψsmooth : ContDiff ℝ ∞ ψ := specResidueAux_c3CutoffRadialWeight_smooth hA hτ a
  have hpartial (w : InfinitePlace F) :
      partialLap F w (eisSeed F Γ σ τ (s₁ : ℂ)) z =
        ((T * deriv ψ T - T ^ 2 * deriv (deriv ψ) T : ℝ) : ℂ) := by
    calc
      partialLap F w (eisSeed F Γ σ τ (s₁ : ℂ)) z =
          partialLap F w (fun z' => ((ψ (normHeight F (σ⁻¹ • z')) : ℝ) : ℂ)) z :=
        specResidueAux_c3_partialLap_congr_open w (eisSeed F Γ σ τ (s₁ : ℂ))
          (fun z' => ((ψ (normHeight F (σ⁻¹ • z')) : ℝ) : ℂ)) U hU hzU hseedEq
      _ = _ := by
        have h := specResidueAux_c3PartialLap_normHeight_action ψ hψsmooth σ⁻¹ z w
        rw [hHeight] at h
        exact h
  have htotal : totalLap F (eisSeed F Γ σ τ (s₁ : ℂ)) z =
      ((placeCount F : ℝ) : ℂ) *
        ((T * deriv ψ T - T ^ 2 * deriv (deriv ψ) T : ℝ) : ℂ) := by
    unfold totalLap
    simp_rw [hpartial]
    simp [placeCount]
    ring
  have hseedAt : eisSeed F Γ σ τ (s₁ : ℂ) z = ((ψ T : ℝ) : ℂ) := by
    calc
      eisSeed F Γ σ τ (s₁ : ℂ) z =
          ((ψ (normHeight F (σ⁻¹ • z)) : ℝ) : ℂ) := hseedEq z hzU
      _ = ((ψ T : ℝ) : ℂ) := by rw [hHeight]
  have hradial := specResidueAux_c3_radialLaplacianCoefficient hA hτ s₁ T hs₁
    (by dsimp [T]; linarith [hA, hT])
  have hcomplex : eisSeedDefect F Γ σ τ (s₁ : ℂ) z =
      ((placeCount F : ℝ) *
        ((T * deriv ψ T - T ^ 2 * deriv (deriv ψ) T) -
          (1 - 4 * s₁ ^ 2) * ψ T) : ℂ) := by
    rw [eisSeedDefect, htotal, hseedAt]
    simp [spectralParameter, placeCount, ψ, a, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_pow]
    ring
  have hradialFormula :
      T * deriv ψ T - T ^ 2 * deriv (deriv ψ) T -
          (1 - 4 * s₁ ^ 2) * ψ T =
        -specResidueAux_c3RadialDefectCoefficient τ s₁ T := by
    simpa [ψ, a, specResidueAux_c3RadialDefectCoefficient] using hradial
  have hradialMul : placeCount F *
      (T * deriv ψ T - T ^ 2 * deriv (deriv ψ) T -
        (1 - 4 * s₁ ^ 2) * ψ T) =
      -(placeCount F * specResidueAux_c3RadialDefectCoefficient τ s₁ T) := by
    calc
      _ = placeCount F * (-specResidueAux_c3RadialDefectCoefficient τ s₁ T) :=
        congrArg (fun q : ℝ => placeCount F * q) hradialFormula
      _ = _ := by ring
  have hradialC :
      ((placeCount F *
        (T * deriv ψ T - T ^ 2 * deriv (deriv ψ) T -
          (1 - 4 * s₁ ^ 2) * ψ T) : ℝ) : ℂ) =
        ((-(placeCount F * specResidueAux_c3RadialDefectCoefficient τ s₁ T) : ℝ) : ℂ) :=
    congrArg Complex.ofReal hradialMul
  rw [hcomplex]
  exact_mod_cast hradialMul



end ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

end
