import ArtinPrimitiveRoots.Spec.Proofs.SPEC_CUSP.ResidueLinearCombinationPart007

/-! Common spectral data for the C3 residue argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Matrix MeasureTheory
open ArtinPrimitiveRoots.A1.Spec
open Classical
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

def C3TailFormula {F : Type} [Field F] [NumberField F]
    {Γ : Subgroup SL(2,𝓞 F)} {σ : SL(2,F)} {A₀ : ℝ} (τ : ℝ → ℝ) : Prop :=
  ∀ s z, z ∈ cuspTail F Γ σ A₀ →
    ∃ γ : Γ,
      eisSeedDefect F Γ σ τ s z =
        -(placeCount F : ℂ) *
          (((normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) : ℝ) : ℂ) ^ 2 *
              deriv (deriv (fun t : ℝ => (τ t : ℂ)))
                (normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) ) +
            (1 + 4 * s) *
              ((normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) : ℝ) : ℂ) *
              deriv (fun t : ℝ => (τ t : ℂ))
                (normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z))) ) *
          ((normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) : ℝ) : ℂ) ^
            (1 + 2 * s)

def specResidueAux_c3CutoffRadialWeight (A : ℝ) (τ : ℝ → ℝ) (a : ℝ) (t : ℝ) : ℝ :=
  τ t * (max t (A / 2)) ^ a

theorem specResidueAux_c3CutoffRadialWeight_smooth {A : ℝ} (hA : 0 < A)
    {τ : ℝ → ℝ} (hτ : IsCuspCutoff A τ) (a : ℝ) :
    ContDiff ℝ ∞ (specResidueAux_c3CutoffRadialWeight A τ a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t < A
  · have hloc : specResidueAux_c3CutoffRadialWeight A τ a =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_Iio.mem_nhds ht)] with x hx
      simp [specResidueAux_c3CutoffRadialWeight, hτ.2.2.1 x (le_of_lt hx)]
    exact contDiffAt_const.congr_of_eventuallyEq hloc
  · have htA : A ≤ t := le_of_not_gt ht
    have hhalf : A / 2 < t := by linarith
    have hloc : specResidueAux_c3CutoffRadialWeight A τ a =ᶠ[𝓝 t]
        (fun x => τ x * x ^ a) := by
      filter_upwards [isOpen_Ioi.mem_nhds hhalf] with x hx
      have hx' : A / 2 < x := by simpa using hx
      simp [specResidueAux_c3CutoffRadialWeight, max_eq_left (le_of_lt hx')]
    have hpow : ContDiffAt ℝ ∞ (fun x : ℝ => x ^ a) t :=
      Real.contDiffAt_rpow_const_of_ne (ne_of_gt (by linarith [hA, htA]))
    have hbase : ContDiffAt ℝ ∞ (fun x : ℝ => τ x * x ^ a) t :=
      hτ.1.contDiffAt.mul hpow
    exact hbase.congr_of_eventuallyEq hloc

theorem specResidueAux_c3CutoffRadialWeight_eq_raw {A : ℝ} (hA : 0 < A)
    {τ : ℝ → ℝ} (hτ : IsCuspCutoff A τ) (a t : ℝ) :
    specResidueAux_c3CutoffRadialWeight A τ a t = τ t * t ^ a := by
  by_cases ht : t ≤ A
  · simp [specResidueAux_c3CutoffRadialWeight, hτ.2.2.1 t ht]
  · have hhalf : A / 2 ≤ t := by linarith
    simp [specResidueAux_c3CutoffRadialWeight, max_eq_left hhalf]

theorem specResidueAux_c3_rawCutoffPower_deriv {A : ℝ} {τ : ℝ → ℝ}
    (hτ : IsCuspCutoff A τ) {a t : ℝ} (ha : 1 ≤ a) :
    deriv (fun x => τ x * x ^ a) t =
      deriv τ t * t ^ a + τ t * (a * t ^ (a - 1)) := by
  have hτD : HasDerivAt τ (deriv τ t) t :=
    (hτ.1.differentiable (by norm_num) t).hasDerivAt
  have hpowD : HasDerivAt (fun x : ℝ => x ^ a) (a * t ^ (a - 1)) t :=
    Real.hasDerivAt_rpow_const (x := t) (p := a) (Or.inr ha)
  exact (hτD.mul hpowD).deriv

theorem specResidueAux_c3_rawCutoffPower_secondDeriv {A : ℝ} {τ : ℝ → ℝ}
    (hτ : IsCuspCutoff A τ) {a t : ℝ} (ha : 1 ≤ a) (ht : t ≠ 0) :
    deriv (deriv (fun x => τ x * x ^ a)) t =
      deriv (deriv τ) t * t ^ a +
        2 * a * deriv τ t * t ^ (a - 1) +
          τ t * (a * (a - 1) * t ^ (a - 2)) := by
  have hτD : HasDerivAt τ (deriv τ t) t :=
    (hτ.1.differentiable (by norm_num) t).hasDerivAt
  have hτsmooth' : ContDiff ℝ ∞ (deriv τ) := hτ.1.deriv'
  have hτ'D : HasDerivAt (deriv τ) (deriv (deriv τ) t) t :=
    (hτsmooth'.differentiable (by norm_num) t).hasDerivAt
  have hpowD : HasDerivAt (fun x : ℝ => x ^ a) (a * t ^ (a - 1)) t :=
    Real.hasDerivAt_rpow_const (x := t) (p := a) (Or.inr ha)
  have hpow'D : HasDerivAt (fun x : ℝ => x ^ (a - 1))
      ((a - 1) * t ^ (a - 2)) t :=
    by
      simpa only [show a - 1 - 1 = a - 2 by ring] using
        Real.hasDerivAt_rpow_const (x := t) (p := a - 1) (Or.inl ht)
  have hfirst : (deriv (fun x => τ x * x ^ a)) =
      (fun x => deriv τ x * x ^ a + τ x * (a * x ^ (a - 1)) ) := by
    funext x
    exact specResidueAux_c3_rawCutoffPower_deriv hτ (a := a) (t := x) ha
  rw [hfirst]
  have hprod₁ := hτ'D.mul hpowD
  have hprod₂ := hτD.mul (hpow'D.const_mul a)
  have hsum := hprod₁.add hprod₂
  have h := hsum.deriv
  calc
    deriv (fun x => deriv τ x * x ^ a + τ x * (a * x ^ (a - 1))) t =
        (deriv (deriv τ) t * t ^ a + deriv τ t * (a * t ^ (a - 1))) +
          (deriv τ t * (a * t ^ (a - 1)) +
            τ t * (a * ((a - 1) * t ^ (a - 2)))) := h
    _ = _ := by ring

theorem specResidueAux_c3_cutoffRadialWeight_deriv_at {A : ℝ} (hA : 0 < A)
    {τ : ℝ → ℝ} (hτ : IsCuspCutoff A τ) {a t : ℝ}
    (ha : 1 ≤ a) (ht : A / 2 < t) :
    deriv (specResidueAux_c3CutoffRadialWeight A τ a) t =
      deriv τ t * t ^ a + τ t * (a * t ^ (a - 1)) := by
  have hEq : specResidueAux_c3CutoffRadialWeight A τ a =ᶠ[𝓝 t] (fun x => τ x * x ^ a) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
    have hx' : A / 2 < x := by simpa using hx
    simp [specResidueAux_c3CutoffRadialWeight, max_eq_left (le_of_lt hx')]
  rw [hEq.deriv_eq]
  exact specResidueAux_c3_rawCutoffPower_deriv hτ (a := a) (t := t) ha

theorem specResidueAux_c3_cutoffRadialWeight_secondDeriv_at {A : ℝ} (hA : 0 < A)
    {τ : ℝ → ℝ} (hτ : IsCuspCutoff A τ) {a t : ℝ}
    (ha : 1 ≤ a) (ht : A / 2 < t) (ht0 : t ≠ 0) :
    deriv (deriv (specResidueAux_c3CutoffRadialWeight A τ a)) t =
      deriv (deriv τ) t * t ^ a +
        2 * a * deriv τ t * t ^ (a - 1) +
          τ t * (a * (a - 1) * t ^ (a - 2)) := by
  have hlocal (x : ℝ) (hx : A / 2 < x) :
      specResidueAux_c3CutoffRadialWeight A τ a =ᶠ[𝓝 x] (fun u => τ u * u ^ a) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu
    have hu' : A / 2 < u := by simpa using hu
    simp [specResidueAux_c3CutoffRadialWeight, max_eq_left (le_of_lt hu')]
  have hderivAt (x : ℝ) (hx : A / 2 < x) :
      deriv (specResidueAux_c3CutoffRadialWeight A τ a) x =
        deriv (fun u => τ u * u ^ a) x := (hlocal x hx).deriv_eq
  have hderivEventually :
      (fun x => deriv (specResidueAux_c3CutoffRadialWeight A τ a) x) =ᶠ[𝓝 t]
        (fun x => deriv (fun u => τ u * u ^ a) x) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
    exact hderivAt x hx
  rw [hderivEventually.deriv_eq]
  exact specResidueAux_c3_rawCutoffPower_secondDeriv hτ ha ht0

theorem specResidueAux_c3_cutoff_deriv_zero {A : ℝ} {τ : ℝ → ℝ}
    (hτ : IsCuspCutoff A τ) {t : ℝ} (ht : t ≤ A) :
    deriv (fun x : ℝ => (τ x : ℂ)) t = 0 := by
  refine HasDerivWithinAt.deriv_eq_zero ?_ (uniqueDiffOn_Iic A t ht)
  refine (hasDerivWithinAt_const t (Set.Iic A) (0 : ℂ)).congr_of_mem ?_ ht
  intro x hx
  simp [hτ.2.2.1 x hx]

theorem specResidueAux_c3_cutoff_secondDeriv_zero {A : ℝ} {τ : ℝ → ℝ}
    (hτ : IsCuspCutoff A τ) {t : ℝ} (ht : t ≤ A) :
    deriv (deriv (fun x : ℝ => (τ x : ℂ))) t = 0 := by
  refine HasDerivWithinAt.deriv_eq_zero ?_ (uniqueDiffOn_Iic A t ht)
  refine (hasDerivWithinAt_const t (Set.Iic A) (0 : ℂ)).congr_of_mem ?_ ht
  intro x hx
  simp [specResidueAux_c3_cutoff_deriv_zero hτ hx]

set_option genSizeOf false in
set_option genInjectivity false in
structure C3CuspData {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    {Γ : Subgroup SL(2,𝓞 F)} [Γ.FiniteIndex] (s₁ : ℝ)
    (setup : C3SpectralSetup F Γ s₁) (hfree : FreeAction F Γ) (σ : SL(2,F)) where
  A₀ : ℝ
  A : ℝ
  A₀_ge : 1 ≤ A₀
  A₀_le_A : A₀ ≤ A
  A₀_lt_A : A₀ < A
  A_pos : 0 < A
  separation : ∀ γ γ' : Γ, ∀ z : X F,
    A₀ ≤ normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) →
    A₀ ≤ normHeight F (σ⁻¹ • ((γ' : SL(2,𝓞 F)) • z)) →
    γ' * γ⁻¹ ∈ cuspStab F Γ σ
  τ : ℝ → ℝ
  hτ : IsCuspCutoff A τ
  k₀ : ℝ → ℝ
  G : ℂ → L2Space F setup.D
  hG : AnalyticOnNhd ℂ G Set.univ
  hsource : ∀ s, ∀ᵐ z ∂(volX F), z ∈ setup.D →
    G s z = eisSeedDefect F Γ σ τ s z
  hseed : ∀ s, IsSmoothX F (eisSeed F Γ σ τ s) ∧
    IsGammaInvariant F Γ (eisSeed F Γ σ τ s) ∧
    ∀ z, totalLap F (eisSeed F Γ σ τ s) z -
      spectralParameter F s * eisSeed F Γ σ τ s z =
        eisSeedDefect F Γ σ τ s z
  hseedAnalytic : ∀ K : Set (Coord F), IsCompact K → K ⊆ posSet F →
    ∀ n : ℕ, ∀ v : Fin n → Coord F,
      ∃ Φ : ℂ → (K →ᵇ ℂ), AnalyticOnNhd ℂ Φ Set.univ ∧
        ∀ s p, Φ s p = iteratedFDeriv ℝ n
          (fun q => eisSeed F Γ σ τ s (ptX F q)) p v
  htail : C3TailFormula (F := F) (Γ := Γ) (σ := σ) (A₀ := A₀) τ
  ε : ℝ
  ε_pos : 0 < ε
  ε_le : ε ≤ s₁
  d : ContinuedEisenstein F Γ σ s₁
  d_res : d.res = (fun z => (radialTransform F k₀ (1 + 2 * s₁))⁻¹ *
      smoothingOperator F k₀
        (l2Lift F Γ setup.D
          (-setup.κ • (setup.E.M.comp (setup.P.comp setup.E.M.adjoint))
            (G (s₁ : ℂ)))) z)
  d_res_ae : d.res =ᵐ[volX F] l2Lift F Γ setup.D
    (-setup.κ • (setup.E.M.comp (setup.P.comp setup.E.M.adjoint))
      (G (s₁ : ℂ)))



end ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

end
