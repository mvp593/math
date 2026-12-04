import ArtinPrimitiveRoots.Spec.Proofs.SPEC_CUSP.ResidueLinearCombinationPart013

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
theorem specResidueAux_c3PartialLap_normHeight_at {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : X F) (w : InfinitePlace F) :
    partialLap F w (fun x => (ψ (normHeight F x) : ℂ)) z =
      ((normHeight F z * deriv ψ (normHeight F z) -
        normHeight F z ^ 2 * deriv (deriv ψ) (normHeight F z) : ℝ) : ℂ) := by
  let p := coordsX F z
  have hp : p ∈ posSet F := by
    intro w
    change 0 < height (z w)
    rw [height_eq_hyperbolicHeight]
    exact OAI.CubicEisenstein.hyperbolicHeight_pos (z w)
  have hpt : ptX F p = z := by
    rcases G1_h3_basics (F := F) with ⟨_, _, _, _, _, _, _, hpt, _, _, _, _⟩
    exact hpt z
  have hN : specResidueAux_c3CoordHeight (F := F) p = normHeight F z := by
    calc
      specResidueAux_c3CoordHeight (F := F) p = normHeight F (ptX F p) := (specResidueAux_c3NormHeight_ptX p hp).symm
      _ = normHeight F z := congrArg (normHeight F) hpt
  rw [← hpt]
  rw [specResidueAux_c3PartialLap_normHeightBase ψ hψ p hp w]
  simp [hN, hpt]

theorem specResidueAux_c3PartialLap_normHeight_action {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (g : SL(2,F)) (z : X F) (w : InfinitePlace F) :
    partialLap F w (fun x => (ψ (normHeight F (g • x)) : ℂ)) z =
      ((normHeight F (g • z) * deriv ψ (normHeight F (g • z)) -
        normHeight F (g • z) ^ 2 * deriv (deriv ψ) (normHeight F (g • z)) : ℝ) : ℂ) := by
  let zero : X F → ℂ := fun _ => 0
  have hzsm : IsSmoothX F zero := by
    change ContDiffOn ℝ ∞ (fun _ => (0 : ℂ)) (posSet F)
    exact contDiffOn_const
  have hzcompact : HasCompactSupportX F zero := by
    refine ⟨∅, isCompact_empty, ?_⟩
    simp [zero]
  have h0 := G5_green_x zero zero hzsm hzsm hzcompact
  let F₀ : X F → ℂ := fun x => (ψ (normHeight F x) : ℂ)
  have hF₀ : IsSmoothX F F₀ := by
    change ContDiffOn ℝ ∞ (fun p => (ψ (normHeight F (ptX F p)) : ℂ)) (posSet F)
    have hnorm : IsSmoothRealX F (normHeight F) := by
      change ContDiffOn ℝ ∞ (fun p => normHeight F (ptX F p)) (posSet F)
      have hprod : ContDiff ℝ ∞ (specResidueAux_c3CoordHeight (F := F)) := by
        rw [show specResidueAux_c3CoordHeight (F := F) = specResidueAux_c3CoordHeightProd (F := F) Finset.univ by
          funext q; simp [specResidueAux_c3CoordHeight, specResidueAux_c3CoordHeightProd, specResidueAux_c3CoordY]]
        exact specResidueAux_c3CoordHeightProd_smooth Finset.univ
      apply hprod.contDiffOn.congr
      intro p hp
      exact specResidueAux_c3NormHeight_ptX p hp
    have hreal : ContDiffOn ℝ ∞ (fun p => ψ (normHeight F (ptX F p))) (posSet F) :=
      hψ.comp_contDiffOn hnorm
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn hreal
  let gPlaces : InfinitePlace F → SL(2,ℂ) := toInf F g
  have hcomm := h0.2.2 gPlaces F₀ hF₀ w z
  calc
    partialLap F w (fun x => (ψ (normHeight F (g • x)) : ℂ)) z =
        partialLap F w (fun x => F₀ (actAtPlaces F gPlaces x)) z := by rfl
    _ = partialLap F w F₀ (actAtPlaces F gPlaces z) := hcomm
    _ = _ := by
      rw [show actAtPlaces F gPlaces z = g • z from rfl]
      exact specResidueAux_c3PartialLap_normHeight_at ψ hψ (g • z) w

theorem specResidueAux_c3_cuspStab_normHeight {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (δ : cuspStab F Γ σ) (x : InfinitePlace F → ℂ) (y : InfinitePlace F → ℝ)
    (hy : ∀ w, 0 < y w) :
    normHeight F (σ⁻¹ • ((δ.1 : SL(2,𝓞 F)) • (σ • ptX' F x y))) = ∏ w, y w := by
  obtain ⟨ε, hε, μ, hform⟩ := cuspStab_unit_form Γ σ δ
  have hmove := specResidueAux_c3_cusp_conjugate_action Γ σ δ.1 (cuspUnitMatrix F ε μ) hform
    (ptX' F x y)
  have hEmbed (w : InfinitePlace F) :
      w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F)) ≠ 0 := by
    intro h
    apply ε.ne_zero
    apply FaithfulSMul.algebraMap_injective (𝓞 F) F
    apply w.embedding.injective
    simpa using h
  have hy' : ∀ w, 0 < unitHeightAction F ε y w := by
    intro w
    unfold unitHeightAction
    exact mul_pos (Complex.normSq_pos.mpr (hEmbed w)) (hy w)
  calc
    normHeight F (σ⁻¹ • ((δ.1 : SL(2,𝓞 F)) • (σ • ptX' F x y))) =
        normHeight F (cuspUnitMatrix F ε μ • ptX' F x y) := by
          rw [hmove]
          simp
    _ = normHeight F
        (ptX' F (fun w => (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) ^ 2 * x w +
          w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F)) * w.embedding μ)
          (unitHeightAction F ε y)) := by rw [specResidueAux_c3_cuspUnitMatrix_action ε μ x y hy]
    _ = ∏ w, unitHeightAction F ε y w := specResidueAux_c3_normHeight_ptX' _ _ hy'
    _ = ∏ w, y w := specResidueAux_c3_unitHeightAction_product ε y

theorem specResidueAux_c3_cuspStab_normHeight_action {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (δ : cuspStab F Γ σ) (z : X F) :
    normHeight F (σ⁻¹ • ((δ.1 : SL(2,𝓞 F)) • (σ • z))) =
      normHeight F z := by
  have htri : σ⁻¹ * toSLF F (δ.1 : SL(2,𝓞 F)) * σ ∈ borelSL F := by
    simpa [cuspStab, MulAut.conj_apply] using δ.property
  let b : SL(2,F) := σ⁻¹ * toSLF F (δ.1 : SL(2,𝓞 F)) * σ
  have hform : σ⁻¹ * toSLF F (δ.1 : SL(2,𝓞 F)) * σ = b := rfl
  have hmove := specResidueAux_c3_cusp_conjugate_action Γ σ δ.1 b hform z
  have hnorm := ((G2_x_action (F := F)).2.2.1 (δ.1 : SL(2,𝓞 F)) σ htri).2
  calc
    normHeight F (σ⁻¹ • ((δ.1 : SL(2,𝓞 F)) • (σ • z))) =
        normHeight F (σ⁻¹ • (σ • (b • z))) := by rw [hmove]
    _ = normHeight F (b • z) := by simp
    _ = normHeight F z := hnorm z

theorem specResidueAux_c3_normHeight_pos {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (z : X F) : 0 < normHeight F z := by
  unfold normHeight
  apply Finset.prod_pos
  intro w hw
  rw [height_eq_hyperbolicHeight]
  exact OAI.CubicEisenstein.hyperbolicHeight_pos (z w)

def specResidueAux_c3_identityCuspCoset {F : Type} [Field F] [NumberField F]
    (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) : CuspCosets F Γ σ :=
  Quotient.mk (QuotientGroup.rightRel (cuspStab F Γ σ)) (1 : Γ)

theorem specResidueAux_c3_identityCuspCoset_stab {F : Type} [Field F] [NumberField F]
    (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) :
    (specResidueAux_c3_identityCuspCoset Γ σ).out ∈ cuspStab F Γ σ := by
  let q₀ := specResidueAux_c3_identityCuspCoset Γ σ
  have hrel : Quotient.mk (QuotientGroup.rightRel (cuspStab F Γ σ)) (1 : Γ) =
      Quotient.mk (QuotientGroup.rightRel (cuspStab F Γ σ)) q₀.out := by
    calc
      _ = q₀ := rfl
      _ = _ := (Quotient.out_eq' q₀).symm
  have hmem : q₀.out ∈ cuspStab F Γ σ := by
    simpa using
      (QuotientGroup.rightRel_apply.mp (Quotient.exact hrel))
  simpa [q₀] using hmem

theorem specResidueAux_c3_identityCuspCoset_height {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) (z : X F) :
    specResidueAux_c3_cosetHeight (specResidueAux_c3_identityCuspCoset Γ σ) z = normHeight F (σ⁻¹ • z) := by
  let q₀ := specResidueAux_c3_identityCuspCoset Γ σ
  have hstab : q₀.out ∈ cuspStab F Γ σ := specResidueAux_c3_identityCuspCoset_stab Γ σ
  have h := specResidueAux_c3_cuspStab_normHeight_action Γ σ ⟨q₀.out, hstab⟩ (σ⁻¹ • z)
  simpa [specResidueAux_c3_cosetHeight, q₀, specResidueAux_c3_identityCuspCoset] using h

theorem specResidueAux_c3_seed_eq_identity_on_high_cusp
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



end ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

end
