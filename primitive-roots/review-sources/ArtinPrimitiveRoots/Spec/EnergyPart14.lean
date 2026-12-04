import ArtinPrimitiveRoots.Spec.EnergyPart13

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
theorem energyAux_t2_invariant_energy_integrable (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (K : Set (X F)) (hK : IsCompact K) (E : X F → ℝ)
    (hEcont : Continuous E) (hEnonneg : ∀ z, 0 ≤ E z)
    (hEinv : ∀ γ ∈ Γ, ∀ z, E ((γ : SL(2,𝓞 F)) • z) = E z)
    (hEsupport : {z | E z ≠ 0} ⊆ orbitSaturation F Γ K) :
    Integrable E ((volX F).restrict D) := by
  classical
  letI : Finite (InfinitePlace F) := inferInstance
  letI : Countable (InfinitePlace F) := Finite.to_countable
  letI : TopologicalSpace (X F) := Pi.topologicalSpace
  letI : TopologicalSpace SL(2,ℂ) := Matrix.SpecialLinearGroup.instTopologicalSpace
  letI : IsTopologicalGroup SL(2,ℂ) := Matrix.SpecialLinearGroup.isTopologicalGroup
  letI : SecondCountableTopology (Fin 2 → ℝ) := inferInstance
  letI : SecondCountableTopology ℂ :=
    Complex.basisOneI.equivFun.toContinuousLinearEquiv.toHomeomorph.secondCountableTopology
  letI : SecondCountableTopology (Fin 2 → ℂ) := by infer_instance
  letI : SecondCountableTopology (Fin 2 → Fin 2 → ℂ) := by infer_instance
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) := by
    change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
    infer_instance
  letI : SecondCountableTopology SL(2,ℂ) :=
    TopologicalSpace.secondCountableTopology_induced
      (SL(2,ℂ)) (Matrix (Fin 2) (Fin 2) ℂ) Subtype.val
  have hsecH3 : SecondCountableTopology H3 :=
    TopologicalSpace.Quotient.secondCountableTopology
      QuotientGroup.isOpenQuotientMap_mk.isOpenMap
  letI : SecondCountableTopology H3 := hsecH3
  letI : BorelSpace H3 := ⟨rfl⟩
  letI : OpensMeasurableSpace H3 := BorelSpace.opensMeasurable
  letI : ∀ w : InfinitePlace F,
      SecondCountableTopology ((fun _ : InfinitePlace F => H3) w) := fun _ => hsecH3
  letI : ∀ w : InfinitePlace F, BorelSpace ((fun _ : InfinitePlace F => H3) w) :=
    fun _ => ⟨rfl⟩
  letI : ∀ w : InfinitePlace F,
      OpensMeasurableSpace ((fun _ : InfinitePlace F => H3) w) := fun _ => inferInstance
  letI : OpensMeasurableSpace (X F) := by
    exact @Pi.opensMeasurableSpace (InfinitePlace F) (fun _ => H3) Finite.to_countable
      (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => hsecH3) (fun _ => BorelSpace.opensMeasurable)
  rcases energyAux_t2_partition_of_compact Γ K hK with
    ⟨ψ, hψsmooth, hψcompact, hψnonneg, _, ⟨U, hUopen, hUsat, hpartition⟩⟩
  have hψcont : Continuous ψ := energyAux_t2_realSmooth_continuous ψ hψsmooth
  have hpartitionSat (z : X F) (hz : z ∈ orbitSaturation F Γ K) :
      ∑' γ : Γ, ψ ((γ : SL(2,𝓞 F)) • z) = 1 := hpartition z (hUsat hz)
  have hweighted := energyAux_t2_weighted_lintegral_unfold Γ D hD K ψ hψcompact hψnonneg
    hψcont hpartitionSat E hEcont hEnonneg hEinv hEsupport
  have hEm : AEStronglyMeasurable E ((volX F).restrict D) :=
    hEcont.aestronglyMeasurable
  have hEae : 0 ≤ᵐ[(volX F).restrict D] E := ae_of_all _ hEnonneg
  have hfinite :
      ∫⁻ z in D, ENNReal.ofReal (E z) ∂(volX F) ≠ ⊤ := by
    rw [hweighted.1]
    exact (lintegral_ofReal_ne_top_iff_integrable
      ((hψcont.mul hEcont).aestronglyMeasurable)
      (ae_of_all _ fun z => mul_nonneg (hψnonneg z) (hEnonneg z))).2 hweighted.2
  exact (lintegral_ofReal_ne_top_iff_integrable hEm hEae).mp hfinite

theorem energyAux_t2_continuous_aestronglyMeasurable {Y : Type*} [TopologicalSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y] (f : X F → Y) (hf : Continuous f)
    (μ : Measure (X F)) :
    AEStronglyMeasurable f μ := by
  classical
  letI : Finite (InfinitePlace F) := inferInstance
  letI : Countable (InfinitePlace F) := Finite.to_countable
  letI : TopologicalSpace (X F) := Pi.topologicalSpace
  letI : TopologicalSpace SL(2,ℂ) := Matrix.SpecialLinearGroup.instTopologicalSpace
  letI : IsTopologicalGroup SL(2,ℂ) := Matrix.SpecialLinearGroup.isTopologicalGroup
  letI : SecondCountableTopology (Fin 2 → ℝ) := inferInstance
  letI : SecondCountableTopology ℂ :=
    Complex.basisOneI.equivFun.toContinuousLinearEquiv.toHomeomorph.secondCountableTopology
  letI : SecondCountableTopology (Fin 2 → ℂ) := by infer_instance
  letI : SecondCountableTopology (Fin 2 → Fin 2 → ℂ) := by infer_instance
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) := by
    change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
    infer_instance
  letI : SecondCountableTopology SL(2,ℂ) :=
    TopologicalSpace.secondCountableTopology_induced
      (SL(2,ℂ)) (Matrix (Fin 2) (Fin 2) ℂ) Subtype.val
  letI : SecondCountableTopology H3 :=
    TopologicalSpace.Quotient.secondCountableTopology
      QuotientGroup.isOpenQuotientMap_mk.isOpenMap
  letI : ∀ w : InfinitePlace F,
      SecondCountableTopology ((fun _ : InfinitePlace F => H3) w) := fun _ => inferInstance
  letI : SecondCountableTopology (X F) :=
    TopologicalSpace.secondCountableTopology_iInf (fun w =>
      TopologicalSpace.secondCountableTopology_induced (X F) H3 fun z => z w)
  letI : BorelSpace H3 := ⟨rfl⟩
  letI : OpensMeasurableSpace H3 := BorelSpace.opensMeasurable
  letI : ∀ w : InfinitePlace F,
      SecondCountableTopology ((fun _ : InfinitePlace F => H3) w) := fun _ => inferInstance
  letI : ∀ w : InfinitePlace F,
      OpensMeasurableSpace ((fun _ : InfinitePlace F => H3) w) := fun _ => inferInstance
  letI : OpensMeasurableSpace (X F) := by
    exact @Pi.opensMeasurableSpace (InfinitePlace F) (fun _ => H3) Finite.to_countable
      (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => inferInstance) (fun _ => inferInstance)
  exact hf.aestronglyMeasurable

theorem energyAux_t2_test_mass_memLp (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (f : X F → ℂ) (hf : IsGammaTest F Γ f) :
    MemLp f 2 ((volX F).restrict D) := by
  classical
  obtain ⟨K, hK, hfsupport⟩ := hf.2.2
  let E : X F → ℝ := fun z => ‖f z‖ ^ 2
  have hfc : Continuous f := energyAux_t2_smooth_continuous f hf.2.1
  have hEcont : Continuous E := by
    convert hfc.norm.pow 2 using 1
  have hEnonneg : ∀ z, 0 ≤ E z := by
    intro z
    exact sq_nonneg _
  have hEinv : ∀ γ ∈ Γ, ∀ z, E ((γ : SL(2,𝓞 F)) • z) = E z := by
    intro γ hγ z
    simp [E, hf.1 γ hγ z]
  have hEsupport : {z | E z ≠ 0} ⊆ orbitSaturation F Γ K := by
    intro z hz
    apply hfsupport
    intro hfz
    apply hz
    simp [E, hfz]
  have hEint : Integrable E ((volX F).restrict D) :=
    energyAux_t2_invariant_energy_integrable Γ D hD K hK E hEcont hEnonneg hEinv hEsupport
  have hfaesm : AEStronglyMeasurable f ((volX F).restrict D) :=
    energyAux_t2_continuous_aestronglyMeasurable f hfc ((volX F).restrict D)
  apply (memLp_two_iff_integrable_sq_norm hfaesm).2
  simpa [E] using hEint


end ArtinPrimitiveRoots.A1.Spec
