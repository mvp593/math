import ArtinPrimitiveRoots.Spec.EnergyPart29

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
set_option maxHeartbeats 1000000

/-- T7 `spec:ground-state` — P-SPEC.md:234, 364–368. The ground-state transform gives the
coercivity estimate with compact error at every height cutoff above all cusp thresholds. Correction
from review lane `rev-spec`: include separation of distinct cusp representatives at the cutoff.
Correction from `sol-gate-spec`: require a calibrated energy context. -/
theorem T7_ground_state (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (d : SiegelData F Γ)
    (A₀ : d.ι → ℝ) (hA₀ : ∀ i, 0 < A₀ i)
    (hA₀sep : ∀ i j : d.ι, ∀ γ γ' : Γ, ∀ z : X F,
      A₀ i ≤ normHeight F ((d.σ i)⁻¹ • ((γ : SL(2,𝓞 F)) • z)) →
      A₀ j ≤ normHeight F ((d.σ j)⁻¹ • ((γ' : SL(2,𝓞 F)) • z)) →
      i = j ∧ γ' * γ⁻¹ ∈ cuspStab F Γ (d.σ i))
    (E : FAEnergySpace (L2Space F D) (GradientL2Space F D))
    (e : EnergyContext F Γ D E)
    (A : ℝ) (hA : ∀ i, A₀ i ≤ A) :
    ∃ K : Set (X F), IsCompact K ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ R : E.V →L[ℂ] L2Space F D,
        IsCompactOperator R ∧
        (∀ x : E.V, placeCount F * (1 - 1 / (2 * A)) * ‖E.M x‖ ^ 2 ≤
          ‖E.Gr x‖ ^ 2 + C * ‖R x‖ ^ 2) ∧
        (∀ x : E.V, ∀ᵐ z ∂(volX F), z ∈ D →
          R x z = orbitRestrictedMass F D E Γ K x z) := by
  classical
  letI : Fintype d.ι := d.fintype
  have hι : Nonempty d.ι := by
    let q : Quotient (QuotientGroup.rightRel (borelSL F)) :=
      Quotient.mk (QuotientGroup.rightRel (borelSL F)) (1 : SL(2,F))
    obtain ⟨p, _⟩ := d.reps_bijective.2 q
    exact ⟨p.1⟩
  let i₀ : d.ι := Classical.choice hι
  have hApos : 0 < A := lt_of_lt_of_le (hA₀ i₀) (hA i₀)
  have hsep : ∀ p p' : SpecGapCuspIndex Γ d, ∀ z : X F,
      A ≤ specGapAllCuspHeight Γ d p z →
      A ≤ specGapAllCuspHeight Γ d p' z → p = p' := by
    intro p p' z hp hp'
    rcases p with ⟨i, q⟩
    rcases p' with ⟨j, q'⟩
    have hs := hA₀sep i j q.out q'.out z
      ((hA i).trans hp) ((hA j).trans hp')
    rcases hs with ⟨hij, hstab⟩
    subst j
    have hrel : QuotientGroup.rightRel (cuspStab F Γ (d.σ i)) q.out q'.out :=
      QuotientGroup.rightRel_apply.mpr hstab
    have hq : q = q' := q.out_eq.symm.trans ((Quotient.sound hrel).trans q'.out_eq)
    subst q'
    rfl
  let φ : X F → ℝ := specGapGroundPhi d A
  have hφ : IsSmoothRealX F φ := specGapGroundPhi_smooth d A hApos
  have hφInv : IsGammaInvariant F Γ (fun z => (φ z : ℂ)) := by
    intro γ hγ z
    exact congrArg Complex.ofReal (specGapGroundPhi_invariant d A ⟨γ, hγ⟩ z)
  have hφpos (z : X F) : 0 < φ z := by
    have hge := specGapGroundPhi_ge_one d A A hApos le_rfl hsep hApos z
    dsimp [φ]
    linarith
  let K : Set (X F) := ⋃ i, SiegelData.compactBox F d i (2 * A)
  have hK : IsCompact K := by
    have hbox (i : d.ι) : IsCompact (SiegelData.compactBox F d i (2 * A)) :=
      (R13_compact_part Γ d).1 (2 * A) (by positivity) i
    simpa [K] using isCompact_iUnion hbox
  obtain ⟨C₀, hC₀, hRatioK⟩ :=
    sgGroundPhi_compact_ratio_bound d A A hApos le_rfl hsep hApos
  obtain ⟨R, hRcompact, hRrep⟩ := T6_rellich Γ D hD E e K hK
  let a : ℝ := placeCount F * (1 - 1 / (2 * A))
  let C : ℝ := max 0 (a + C₀)
  have hC : 0 ≤ C := le_max_left _ _
  have hCbig : a + C₀ ≤ C := le_max_right _ _
  have hRatio (z : X F) :
      a ≤ sgGroundLaplacianRatio φ z +
        C * (if z ∈ orbitSaturation F Γ K then 1 else 0) := by
    by_cases hz : z ∈ orbitSaturation F Γ K
    · rcases hz with ⟨γ, x, hxK, hγx⟩
      have hInv := sgGroundLaplacianRatio_invariant d A hApos γ x
      have hrz : sgGroundLaplacianRatio φ z = sgGroundLaplacianRatio φ x := by
        rw [← hγx]
        exact hInv
      have hlow : -C₀ ≤ sgGroundLaplacianRatio φ x := hRatioK x hxK
      have hbase : a ≤ sgGroundLaplacianRatio φ x + C := by
        linarith
      have hzS : z ∈ orbitSaturation F Γ K := ⟨γ, x, hxK, hγx⟩
      have hmain : a ≤ sgGroundLaplacianRatio φ z + C := by
        rw [hrz]
        exact hbase
      simpa [hzS] using hmain
    · have hex : ∃ p : SpecGapCuspIndex Γ d,
          2 * A < specGapAllCuspHeight Γ d p z := by
        by_contra hnone
        push_neg at hnone
        have hbound : ∀ p : SpecGapCuspIndex Γ d,
            specGapAllCuspHeight Γ d p z ≤ 2 * A := hnone
        have hmem := sgCompactLow_mem_orbit d (2 * A) (by positivity) z hbound
        change z ∈ orbitSaturation F Γ K at hmem
        exact hz hmem
      rcases hex with ⟨p, hp⟩
      have hhigh := specGapGroundPhi_ratio_high d A A hApos le_rfl hsep hApos p z hp
      simpa [a, φ, hz] using hhigh
  refine ⟨K, hK, C, hC, R, hRcompact, ?_, hRrep⟩
  let pt : testSubmodule F Γ → E.V := fun t => energyAux_sgEnergyGraphTestPoint D E e t
  have hDense : DenseRange pt := by
    rw [Metric.denseRange_iff]
    intro y ε hε
    have hy : (y : WithLp 2 (L2Space F D × GradientL2Space F D)) ∈
        closure (energyGraphMap e.toL2 e.gradL2).range := by
      change (y : WithLp 2 (L2Space F D × GradientL2Space F D)) ∈
        energyGraph e.toL2 e.gradL2
      exact e.graph_eq ▸ y.property
    obtain ⟨v, hv, hvdist⟩ := (Metric.mem_closure_iff).mp hy ε hε
    rcases hv with ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    change dist y (energyAux_sgEnergyGraphTestPoint D E e t) < ε
    change dist (y : WithLp 2 (L2Space F D × GradientL2Space F D))
      (energyGraphMap e.toL2 e.gradL2 t) < ε
    exact hvdist
  let good : Set E.V := {x | a * ‖E.M x‖ ^ 2 ≤ ‖E.Gr x‖ ^ 2 + C * ‖R x‖ ^ 2}
  have hLcont : Continuous (fun x : E.V => a * ‖E.M x‖ ^ 2) := by fun_prop
  have hRcont : Continuous (fun x : E.V => ‖E.Gr x‖ ^ 2 + C * ‖R x‖ ^ 2) := by fun_prop
  have hgoodClosed : IsClosed good := by
    dsimp [good]
    exact isClosed_le hLcont hRcont
  have hRange : Set.range pt ⊆ good := by
    rintro x ⟨t, rfl⟩
    change a * ‖E.M (pt t)‖ ^ 2 ≤ ‖E.Gr (pt t)‖ ^ 2 + C * ‖R (pt t)‖ ^ 2
    exact energyAux_sgGroundState_test_estimate D hD φ hφ hφInv hφpos K a C hRatio E e R hRrep t
  have hclosure : closure (Set.range pt) ⊆ good := closure_minimal hRange hgoodClosed
  intro x
  have hx : x ∈ closure (Set.range pt) := by
    rw [hDense.closure_range]
    simp
  simpa [good, a] using hclosure hx

end ArtinPrimitiveRoots.A1.Spec
