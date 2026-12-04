import ArtinPrimitiveRoots.Spec.EnergyPart20

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
theorem energyAux_t3_integral_unfold (Γ : Subgroup SL(2,𝓞 F))
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (q : X F → ℂ) (hq : Integrable q (volX F)) :
    ∫ z in D, (∑' γ : Γ, q ((γ : SL(2,𝓞 F)) • z)) ∂(volX F) =
      ∫ z, q z ∂(volX F) := by
  classical
  rcases energyAux_t1_action_facts (F := F) Γ with ⟨hCountable, hMeasurable, hInvariant⟩
  letI : Countable Γ := hCountable
  letI : MeasurableConstSMul Γ (X F) := hMeasurable
  letI : SMulInvariantMeasure Γ (X F) (volX F) := hInvariant
  have hpres (γ : Γ) : MeasurePreserving
      (fun z : X F => (γ : SL(2,𝓞 F)) • z) (volX F) (volX F) := by
    change MeasurePreserving (fun z : X F => γ • z) (volX F) (volX F)
    exact measurePreserving_smul γ (volX F)
  have hsumNorm := ne_of_lt (hasFiniteIntegral_iff_enorm.mp hq.hasFiniteIntegral)
  rw [hD.lintegral_eq_tsum'' (fun z => ‖q z‖ₑ)] at hsumNorm
  have hmeas (γ : Γ) : AEStronglyMeasurable
      (fun z : X F => q ((γ : SL(2,𝓞 F)) • z)) ((volX F).restrict D) := by
    exact (hq.aestronglyMeasurable.comp_measurePreserving (hpres γ)).restrict
  calc
    ∫ z in D, (∑' γ : Γ, q ((γ : SL(2,𝓞 F)) • z)) ∂(volX F) =
        ∑' γ : Γ, ∫ z in D, q ((γ : SL(2,𝓞 F)) • z) ∂(volX F) :=
      integral_tsum (μ := (volX F).restrict D) hmeas hsumNorm
    _ = ∫ z, q z ∂(volX F) := (hD.integral_eq_tsum'' q hq).symm

theorem energyAux_t3_quotient_weight (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (K : Set (X F)) (ψ : X F → ℝ) (hψ : IsSmoothRealX F ψ)
    (hψcompact : HasCompactSupportX F (fun z => (ψ z : ℂ)))
    (hpartition : ∀ z ∈ orbitSaturation F Γ K,
      ∑' γ : Γ, ψ ((γ : SL(2,𝓞 F)) • z) = 1)
    (H : X F → ℂ) (hHcont : Continuous H)
    (hHinv : ∀ γ ∈ Γ, ∀ z, H ((γ : SL(2,𝓞 F)) • z) = H z)
    (hHsupport : {z | H z ≠ 0} ⊆ orbitSaturation F Γ K) :
    ∫ z in D, H z ∂(volX F) =
      ∫ z, (ψ z : ℂ) * H z ∂(volX F) := by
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
  letI : ∀ w : InfinitePlace F,
      BorelSpace ((fun _ : InfinitePlace F => H3) w) := fun _ => ⟨rfl⟩
  letI : ∀ w : InfinitePlace F,
      OpensMeasurableSpace ((fun _ : InfinitePlace F => H3) w) :=
    fun _ => BorelSpace.opensMeasurable
  letI : OpensMeasurableSpace (X F) := by
    exact @Pi.opensMeasurableSpace (InfinitePlace F) (fun _ => H3) Finite.to_countable
      (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => hsecH3) (fun _ => BorelSpace.opensMeasurable)
  letI : IsFiniteMeasureOnCompacts (volX F) :=
    ⟨fun hK => (G3_volume (F := F)).2.2.1 hK⟩
  let Q : X F → ℂ := fun z => (ψ z : ℂ) * H z
  have hψcont : Continuous (fun z => (ψ z : ℂ)) :=
    Complex.ofRealCLM.continuous.comp (energyAux_t2_realSmooth_continuous ψ hψ)
  have hQcont : Continuous Q := by
    dsimp [Q]
    exact hψcont.mul hHcont
  have hQcompact : HasCompactSupport Q := by
    rcases hψcompact with ⟨Kψ, hKψ, hψsupport⟩
    have hKψclosed := energyAux_t2_compact_isClosed hKψ
    have hsupport : Function.support Q ⊆ Kψ := by
      intro z hz
      apply hψsupport
      have hψne : (ψ z : ℂ) ≠ 0 := by
        intro hzero
        apply hz
        simp [Q, hzero]
      exact hψne
    change IsCompact (tsupport Q)
    exact hKψ.of_isClosed_subset (isClosed_tsupport _) <|
      closure_minimal hsupport hKψclosed
  have hQint : Integrable Q (volX F) := hQcont.integrable_of_hasCompactSupport hQcompact
  have hpoint (z : X F) : ∑' γ : Γ, Q ((γ : SL(2,𝓞 F)) • z) = H z := by
    by_cases hz : z ∈ orbitSaturation F Γ K
    · obtain ⟨S, hSsum, hSzero⟩ := energyAux_t2_periodize_eq_sum Γ ψ hψcompact z
      have hsumReal : (∑' γ : Γ, ψ ((γ : SL(2,𝓞 F)) • z)) =
          ∑ γ ∈ S, ψ ((γ : SL(2,𝓞 F)) • z) := by
        simpa [energyAux_t2_periodize] using hSsum
      have hpartFin : ∑ γ ∈ S, ψ ((γ : SL(2,𝓞 F)) • z) = 1 := by
        calc
          _ = ∑' γ : Γ, ψ ((γ : SL(2,𝓞 F)) • z) := hsumReal.symm
          _ = 1 := hpartition z hz
      have hSzeroC (γ : Γ) (hγ : γ ∉ S) :
          (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ) = 0 := by
        exact_mod_cast hSzero γ hγ
      have hsumC : (∑' γ : Γ, (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ)) =
          ∑ γ ∈ S, (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ) :=
        tsum_eq_sum (s := S) hSzeroC
      have hpartC : ∑ γ ∈ S, (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ) = 1 := by
        exact_mod_cast hpartFin
      have hterm (γ : Γ) : Q ((γ : SL(2,𝓞 F)) • z) =
          (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ) * H z := by
        simp [Q, hHinv γ γ.property z]
      calc
        _ = ∑' γ : Γ, (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ) * H z := tsum_congr hterm
        _ = (∑' γ : Γ, (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ)) * H z := tsum_mul_right
        _ = H z := by rw [hsumC, hpartC]; simp
    · have hHz : H z = 0 := by
        by_contra hne
        exact hz (hHsupport hne)
      have hterm (γ : Γ) : Q ((γ : SL(2,𝓞 F)) • z) = 0 := by
        simp [Q, hHinv γ γ.property z, hHz]
      have hfun : (fun γ : Γ => Q ((γ : SL(2,𝓞 F)) • z)) = 0 := by
        funext γ
        exact hterm γ
      rw [hfun, hHz]
      change (∑' γ : Γ, (0 : ℂ)) = 0
      exact tsum_zero
  calc
    ∫ z in D, H z ∂(volX F) =
        ∫ z in D, (∑' γ : Γ, Q ((γ : SL(2,𝓞 F)) • z)) ∂(volX F) := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => (hpoint z).symm
    _ = ∫ z, Q z ∂(volX F) := energyAux_t3_integral_unfold Γ D hD Q hQint


end ArtinPrimitiveRoots.A1.Spec
