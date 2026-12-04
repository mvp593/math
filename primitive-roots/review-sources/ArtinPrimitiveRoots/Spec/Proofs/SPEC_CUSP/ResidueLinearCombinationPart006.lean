import ArtinPrimitiveRoots.Spec.Proofs.SPEC_CUSP.ResidueLinearCombinationPart005

/-! Common spectral data for the C3 residue argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Matrix MeasureTheory
open ArtinPrimitiveRoots.A1.Spec
open Classical
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

theorem c3_spectral_setup {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (hfree : FreeAction F Γ)
    (s₁ : ℝ) (h₀ : 0 < s₁) (h₁ : s₁ ≤ 1 / 2) :
    Nonempty (C3SpectralSetup F Γ s₁) := by
  classical
  obtain ⟨d_siegel⟩ := exists_siegelData Γ hfree
  let D := fundamentalDomainCandidate F Γ (SiegelData.unionSet F d_siegel)
  have hD : IsFundamentalDomain Γ D (volX F) := (R12_fund_domain Γ hfree d_siegel).2.1
  obtain ⟨A₁, hA₁_ge, hsep_d⟩ := (R10_cusp_separation Γ).2.1 d_siegel
  let A := max A₁ (1 + 1 / (8 * s₁ ^ 2))
  have hA : 0 < A := by
    have hA₁pos : 0 < A₁ := lt_of_lt_of_le one_pos hA₁_ge
    dsimp [A]
    positivity
  have hA₁_le_A : A₁ ≤ A := le_max_left _ _
  have hA_ge_one : 1 ≤ A := hA₁_ge.trans hA₁_le_A
  have hA_threshold : 1 / (8 * s₁ ^ 2) < A := by
    have hlt : 1 / (8 * s₁ ^ 2) < 1 + 1 / (8 * s₁ ^ 2) := by linarith
    exact hlt.trans_le (le_max_right _ _)
  obtain ⟨k₀, hkSmooth, hkNonneg, hkSupport, hkNonzero⟩ := radialKernel_bump
  obtain ⟨toL2, gradL2, hmass_rep, hgradient_rep, _⟩ := (T2_tests Γ D hD).2
  obtain ⟨E, e, _, _, _⟩ :=
    T4_energy_space Γ D hD toL2 gradL2 hmass_rep hgradient_rep
  let A₀d : d_siegel.ι → ℝ := fun _ => A₁
  have hA₀d : ∀ i, 0 < A₀d i := by
    intro i
    dsimp [A₀d]
    exact lt_of_lt_of_le one_pos hA₁_ge
  have hA₀dsep : ∀ i j : d_siegel.ι, ∀ γ γ' : Γ, ∀ z : X F,
      A₀d i ≤ normHeight F ((d_siegel.σ i)⁻¹ • ((γ : SL(2,𝓞 F)) • z)) →
      A₀d j ≤ normHeight F ((d_siegel.σ j)⁻¹ • ((γ' : SL(2,𝓞 F)) • z)) →
      i = j ∧ γ' * γ⁻¹ ∈ cuspStab F Γ (d_siegel.σ i) := by
    intro i j γ γ' z hi hj
    exact hsep_d A₁ le_rfl i j γ γ' z hi hj
  have hA₀d_le_A : ∀ i, A₀d i ≤ A := by
    intro i
    dsimp [A₀d]
    exact hA₁_le_A
  obtain ⟨K, hK, C₀, hC₀, R, hRcompact, hRestimate, _⟩ :=
    T7_ground_state Γ D hD d_siegel A₀d hA₀d hA₀dsep E e A hA₀d_le_A
  let a : ℝ := placeCount F * (1 - 1 / (2 * A))
  have ha : 0 < a := by
    dsimp [a]
    have hplace : 0 < placeCount F := by
      unfold placeCount
      positivity
    have hAhalf : 1 / (2 * A) < 1 := by
      apply (div_lt_iff₀ (by positivity : 0 < 2 * A)).2
      nlinarith [hA_ge_one]
    exact mul_pos hplace (by linarith)
  let c : ℝ := a⁻¹
  let C : ℝ := C₀ / a
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 ≤ C := by dsimp [C]; exact div_nonneg hC₀ ha.le
  have hestimate : ∀ x : E.V,
      ‖E.M x‖ ^ 2 ≤ c * ‖E.Gr x‖ ^ 2 + C * ‖R x‖ ^ 2 := by
    intro x
    have heq : c * ‖E.Gr x‖ ^ 2 + C * ‖R x‖ ^ 2 =
        (‖E.Gr x‖ ^ 2 + C₀ * ‖R x‖ ^ 2) / a := by
      dsimp [c, C]
      field_simp [ha.ne']
    calc
      ‖E.M x‖ ^ 2 ≤
          (‖E.Gr x‖ ^ 2 + C₀ * ‖R x‖ ^ 2) / a :=
        (le_div_iff₀ ha).2 (by simpa [a, mul_comm] using hRestimate x)
      _ = c * ‖E.Gr x‖ ^ 2 + C * ‖R x‖ ^ 2 := heq.symm
  have hbelow : placeCount F * (1 - 4 * s₁ ^ 2) < 1 / c := by
    have hproduct : 1 < 8 * s₁ ^ 2 * A := by
      have := (div_lt_iff₀ (by positivity : 0 < 8 * s₁ ^ 2)).mp hA_threshold
      nlinarith
    have hratio : 1 / (2 * A) < 4 * s₁ ^ 2 := by
      apply (div_lt_iff₀ (by positivity : 0 < 2 * A)).2
      nlinarith
    have hplace : 0 < placeCount F := by
      unfold placeCount
      positivity
    have hcoef : 1 - 4 * s₁ ^ 2 < 1 - 1 / (2 * A) := by linarith
    have hlt : placeCount F * (1 - 4 * s₁ ^ 2) < a := by
      dsimp [a]
      exact mul_lt_mul_of_pos_left hcoef hplace
    have hcinv : 1 / c = a := by dsimp [c]; field_simp
    rw [hcinv]
    exact hlt
  let gap : SpectralGapData E s₁ := {
    K := R
    compact := hRcompact
    c := c
    C := C
    c_pos := hc
    C_nonneg := hC
    estimate := hestimate
    below := hbelow }
  let lam : ℝ := placeCount F * (1 - 4 * s₁ ^ 2)
  have hLam : lam = placeCount F * (1 - 4 * s₁ ^ 2) := rfl
  have hlam_nonneg : 0 ≤ lam := by
    dsimp [lam]
    have hplace : 0 ≤ placeCount F := by
      unfold placeCount
      positivity
    have hsquare : s₁ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [h₀, h₁]
    nlinarith
  let N : Submodule ℂ E.V := (E.A (lam : ℂ)).toLinearMap.ker
  obtain ⟨P, hPproj, hPrange, hPself, hPnorm⟩ :=
    (F2_resolvent E R hRcompact c C hc hC hestimate).2.2.2.2.2.2
      lam hlam_nonneg hbelow
  let κ : ℝ := (lam + 1) / (8 * placeCount F * s₁)
  have hκ : κ = (lam + 1) / (8 * placeCount F * s₁) := rfl
  exact ⟨{
    siegel := d_siegel
    D := D
    hD := hD
    E := E
    context := e
    gap := gap
    lam := lam
    hLam := hLam
    hlam_nonneg := hlam_nonneg
    N := N
    hN := rfl
    P := P
    hP := ⟨hPrange, hPproj, hPself⟩
    hPnorm := hPnorm
    κ := κ
    hκ := hκ }⟩



end ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

end
