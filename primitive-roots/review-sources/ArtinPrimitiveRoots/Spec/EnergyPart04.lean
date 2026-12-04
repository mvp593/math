import ArtinPrimitiveRoots.Spec.EnergyPart03

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
open scoped Pointwise in
/-- T1 `spec:l2` — P-SPEC.md:228. The invariant lift, compact-overlap bound, unfolding formula,
and independence of the chosen fundamental domain. -/
theorem T1_l2 (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F)) :
    (∀ u : L2Space F D, AEStronglyMeasurable (l2Lift F Γ D u) (volX F) ∧
      ∀ γ ∈ Γ, ∀ z, l2Lift F Γ D u ((γ : SL(2,𝓞 F)) • z) = l2Lift F Γ D u z) ∧
    (∀ K : Set (X F), IsCompact K →
      Set.Finite (overlapSet F Γ K K) ∧
      ∀ u : L2Space F D,
        ∫ z in K, ‖l2Lift F Γ D u z‖ ^ 2 ∂(volX F) ≤
          (overlapMultiplicity F Γ K : ℝ) * ‖u‖ ^ 2) ∧
    (∀ f : X F → ℂ, Integrable f (volX F) →
      ∫ z in D, (∑' γ : Γ, f ((γ : SL(2,𝓞 F)) • z)) ∂(volX F) =
        ∫ z, f z ∂(volX F)) ∧
    (∀ D' : Set (X F), IsFundamentalDomain Γ D' (volX F) →
      ∀ f : X F → ℂ, Integrable f (volX F) →
        (∀ γ ∈ Γ, ∀ z, f ((γ : SL(2,𝓞 F)) • z) = f z) →
        ∫ z in D, f z ∂(volX F) = ∫ z in D', f z ∂(volX F)) := by
  classical
  rcases energyAux_t1_action_facts (F := F) Γ with ⟨hCountable, hMeasurable, hInvariant⟩
  letI : Countable Γ := hCountable
  letI : MeasurableConstSMul Γ (X F) := hMeasurable
  letI : SMulInvariantMeasure Γ (X F) (volX F) := hInvariant
  have hpres (γ : Γ) : MeasurePreserving
      (fun z : X F => (γ : SL(2,𝓞 F)) • z) (volX F) (volX F) := by
    change MeasurePreserving (fun z : X F => γ • z) (volX F) (volX F)
    exact measurePreserving_smul γ (volX F)
  refine ⟨?_, ?_⟩
  · intro u
    exact energyAux_t1_l2Lift_properties (F := F) Γ D hD u
  · refine ⟨?_, ?_⟩
    · intro K hK
      let d : SiegelData F Γ := Classical.choice (energyAux_t1_siegelData_nonempty (F := F) Γ)
      have hSL : {g : SL(2,𝓞 F) | ∃ z ∈ K, g • z ∈ K}.Finite :=
        (R9_proper Γ d).1 K K hK hK
      have hOverlap : (overlapSet F Γ K K).Finite := by
        let e : Γ ↪ SL(2,𝓞 F) := ⟨Subtype.val, Subtype.val_injective⟩
        simpa [overlapSet, e] using hSL.preimage_embedding e
      refine ⟨hOverlap, ?_⟩
      · intro u
        let q : X F → ENNReal := fun z => ENNReal.ofReal (‖l2Lift F Γ D u z‖ ^ 2)
        let p : X F → ENNReal := fun z => ENNReal.ofReal (‖u z‖ ^ 2)
        have hLiftProps := energyAux_t1_l2Lift_properties (F := F) Γ D hD u
        have hLiftEq := energyAux_t1_l2Lift_eq_on_D (F := F) Γ D hD u
        have hEqD : ∀ᵐ z ∂(volX F).restrict D, l2Lift F Γ D u z = u z :=
          (ae_restrict_iff'₀ (μ := volX F) (s := D) hD.nullMeasurableSet).2 hLiftEq
        have hDecomp :
            ∫⁻ z in K, q z ∂(volX F) =
              ∑' γ : Γ, ∫⁻ z in (γ : SL(2,𝓞 F)) • K ∩ D,
                q (((γ⁻¹ : Γ) : SL(2,𝓞 F)) • z) ∂(volX F) :=
          hD.setLIntegral_eq_tsum' q K
        have hInv (γ : Γ) (z : X F) :
            l2Lift F Γ D u (((γ⁻¹ : Γ) : SL(2,𝓞 F)) • z) = l2Lift F Γ D u z :=
          hLiftProps.2 ((γ⁻¹ : Γ) : SL(2,𝓞 F)) (γ⁻¹).property z
        have hDecompU :
            ∫⁻ z in K, q z ∂(volX F) =
              ∑' γ : Γ, ∫⁻ z in (γ : SL(2,𝓞 F)) • K ∩ D, p z ∂(volX F) := by
          calc
            ∫⁻ z in K, q z ∂(volX F) =
                ∑' γ : Γ, ∫⁻ z in (γ : SL(2,𝓞 F)) • K ∩ D,
                  q (((γ⁻¹ : Γ) : SL(2,𝓞 F)) • z) ∂(volX F) := hDecomp
            _ = ∑' γ : Γ, ∫⁻ z in (γ : SL(2,𝓞 F)) • K ∩ D, p z ∂(volX F) := by
              apply tsum_congr
              intro γ
              apply lintegral_congr_ae
              have hEqInter : ∀ᵐ z ∂(volX F).restrict
                  ((γ : SL(2,𝓞 F)) • K ∩ D), l2Lift F Γ D u z = u z :=
                ae_mono (Measure.restrict_mono Set.inter_subset_right le_rfl) hEqD
              filter_upwards [hEqInter] with z hz
              change ENNReal.ofReal
                  (‖l2Lift F Γ D u (((γ⁻¹ : Γ) : SL(2,𝓞 F)) • z)‖ ^ 2) =
                ENNReal.ofReal (‖u z‖ ^ 2)
              rw [hInv γ z, hz]
        letI : TopologicalSpace SL(2,ℂ) :=
          Matrix.SpecialLinearGroup.instTopologicalSpace
        letI : IsTopologicalGroup SL(2,ℂ) := Matrix.SpecialLinearGroup.isTopologicalGroup
        letI : BorelSpace H3 := ⟨rfl⟩
        have hUnitaryClosed : IsClosed
            (Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
          have hEq : (Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
              {A | A * star A = 1} := by
            ext A
            exact Matrix.mem_unitaryGroup_iff
          rw [hEq]
          exact isClosed_eq (by fun_prop) continuous_const
        have hSU2Closed : IsClosed (SU2 : Set SL(2,ℂ)) := by
          change IsClosed ((Subtype.val : SL(2,ℂ) → Matrix (Fin 2) (Fin 2) ℂ) ⁻¹'
            (Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)))
          exact hUnitaryClosed.preimage continuous_subtype_val
        letI : IsClosed (SU2 : Set SL(2,ℂ)) := hSU2Closed
        letI : SecondCountableTopology (Fin 2 → ℝ) := inferInstance
        letI : SecondCountableTopology ℂ :=
          Complex.basisOneI.equivFun.toContinuousLinearEquiv.toHomeomorph.secondCountableTopology
        letI : SecondCountableTopology (Fin 2 → ℂ) := by infer_instance
        letI : SecondCountableTopology (Fin 2 → Fin 2 → ℂ) := by infer_instance
        letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) := by
          change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
          infer_instance
        letI : SecondCountableTopology (SL(2,ℂ)) :=
          TopologicalSpace.secondCountableTopology_induced
            (SL(2,ℂ)) (Matrix (Fin 2) (Fin 2) ℂ) Subtype.val
        letI : T2Space (H3) := inferInstance
        letI : SecondCountableTopology (H3) :=
          TopologicalSpace.Quotient.secondCountableTopology
            QuotientGroup.isOpenQuotientMap_mk.isOpenMap
        letI : T2Space (X F) := Pi.t2Space
        letI : BorelSpace (X F) := Pi.borelSpace
        letI : OpensMeasurableSpace (X F) := BorelSpace.opensMeasurable
        have hcont (γ : Γ) : Continuous (fun z : X F => (γ : SL(2,𝓞 F)) • z) := by
          change Continuous (fun z : X F =>
            actAtPlaces F (toInf F (toSLF F (γ : SL(2,𝓞 F)))) z)
          exact continuous_pi fun w =>
            (continuous_const_smul _).comp (continuous_apply w)
        have hKmeas (γ : Γ) : MeasurableSet ((γ : SL(2,𝓞 F)) • K) := by
          exact (hK.image (hcont γ)).isClosed.measurableSet
        have hu : AEStronglyMeasurable (u : X F → ℂ) ((volX F).restrict D) :=
          Lp.aestronglyMeasurable u
        have hpNorm : AEStronglyMeasurable (fun z : X F => ‖u z‖ ^ 2)
            ((volX F).restrict D) :=
          (continuous_pow 2).comp_aestronglyMeasurable hu.norm
        have hp : AEMeasurable p ((volX F).restrict D) := by
          exact ENNReal.measurable_ofReal.comp_aemeasurable hpNorm.aemeasurable
        have hIndicatorTerm (γ : Γ) :
            ∫⁻ z in (γ : SL(2,𝓞 F)) • K ∩ D, p z ∂(volX F) =
              ∫⁻ z in D, ((γ : SL(2,𝓞 F)) • K).indicator p z ∂(volX F) := by
          exact (setLIntegral_indicator (hKmeas γ) p (t := D)).symm
        have hTsumIndicator :
            ∑' γ : Γ, ∫⁻ z in (γ : SL(2,𝓞 F)) • K ∩ D, p z ∂(volX F) =
              ∫⁻ z in D, ∑' γ : Γ, ((γ : SL(2,𝓞 F)) • K).indicator p z ∂(volX F) := by
          calc
            _ = ∑' γ : Γ, ∫⁻ z in D,
                  ((γ : SL(2,𝓞 F)) • K).indicator p z ∂(volX F) := tsum_congr hIndicatorTerm
            _ = _ := (lintegral_tsum (μ := (volX F).restrict D)
              (fun γ => hp.indicator (hKmeas γ))).symm
        have hPointwise (z : X F) :
            ∑' γ : Γ, ((γ : SL(2,𝓞 F)) • K).indicator p z ≤
              (Nat.card (overlapSet F Γ K K) : ENNReal) * p z := by
          classical
          let S : Set Γ := {γ | z ∈ (γ : SL(2,𝓞 F)) • K}
          have hInfo := energyAux_t1_translate_support_card (F := F) Γ K hOverlap z
          have hOne := energyAux_t1_tsum_indicator_one S hInfo.1
          have hTerm (γ : Γ) :
              ((γ : SL(2,𝓞 F)) • K).indicator p z =
                (if γ ∈ S then (1 : ENNReal) else 0) * p z := by
            by_cases hz : z ∈ (γ : SL(2,𝓞 F)) • K <;>
              simp [Set.indicator, S, hz]
          calc
            ∑' γ : Γ, ((γ : SL(2,𝓞 F)) • K).indicator p z =
                ∑' γ : Γ, (if γ ∈ S then (1 : ENNReal) else 0) * p z :=
              tsum_congr hTerm
            _ = (Nat.card S : ENNReal) * p z := by rw [ENNReal.tsum_mul_right, hOne]
            _ ≤ (Nat.card (overlapSet F Γ K K) : ENNReal) * p z := by
              have hCard : (Nat.card S : ENNReal) ≤ Nat.card (overlapSet F Γ K K) := by
                exact_mod_cast hInfo.2
              exact mul_le_mul_of_nonneg_right hCard (by positivity)
        have hLintegralBound :
            ∫⁻ z in D, ∑' γ : Γ, ((γ : SL(2,𝓞 F)) • K).indicator p z ∂(volX F) ≤
              (Nat.card (overlapSet F Γ K K) : ENNReal) *
                ∫⁻ z in D, p z ∂(volX F) := by
          calc
            ∫⁻ z in D, ∑' γ : Γ, ((γ : SL(2,𝓞 F)) • K).indicator p z ∂(volX F) ≤
                ∫⁻ z in D, (Nat.card (overlapSet F Γ K K) : ENNReal) * p z ∂(volX F) :=
              lintegral_mono hPointwise
            _ = _ := by
              rw [lintegral_const_mul'' _ hp]
        have hDecompSum :
            ∫⁻ z in K, q z ∂(volX F) =
              ∫⁻ z in D, ∑' γ : Γ, ((γ : SL(2,𝓞 F)) • K).indicator p z ∂(volX F) := by
          calc
            ∫⁻ z in K, q z ∂(volX F) =
                ∑' γ : Γ, ∫⁻ z in (γ : SL(2,𝓞 F)) • K ∩ D, p z ∂(volX F) := hDecompU
            _ = _ := hTsumIndicator
        have hLintegralK :
            ∫⁻ z in K, q z ∂(volX F) ≤
              (Nat.card (overlapSet F Γ K K) : ENNReal) *
                ∫⁻ z in D, p z ∂(volX F) := hDecompSum.trans_le hLintegralBound
        have huSq : Integrable (fun z : X F => ‖u z‖ ^ 2) ((volX F).restrict D) :=
          (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
        have hNormSq : ‖u‖ ^ 2 = ∫ z, ‖u z‖ ^ 2 ∂((volX F).restrict D) := by
          calc
            ‖u‖ ^ 2 = RCLike.re (inner ℂ u u) := InnerProductSpace.norm_sq_eq_re_inner u
            _ = ∫ z, RCLike.re (inner ℂ (u z) (u z)) ∂((volX F).restrict D) := by
              rw [L2.inner_def]
              exact (integral_re (L2.integrable_inner u u)).symm
            _ = ∫ z, ‖u z‖ ^ 2 ∂((volX F).restrict D) := by
              apply integral_congr_ae
              filter_upwards with z
              rw [inner_self_eq_norm_sq_to_K]
              exact RCLike.re_ofReal_pow _ _
        have hpReal :
            ∫ z in D, ‖u z‖ ^ 2 ∂(volX F) =
              ENNReal.toReal (∫⁻ z in D, p z ∂(volX F)) := by
          change ∫ z, ‖u z‖ ^ 2 ∂((volX F).restrict D) =
            ENNReal.toReal (∫⁻ z, p z ∂((volX F).restrict D))
          simpa [p] using
            (integral_eq_lintegral_of_nonneg_ae
              (μ := (volX F).restrict D)
              (ae_of_all _ fun z => sq_nonneg _)
              ((continuous_pow 2).comp_aestronglyMeasurable
                (Lp.aestronglyMeasurable u).norm))
        have hpFinite : (∫⁻ z in D, p z ∂(volX F)) < (⊤ : ENNReal) := by
          change (∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2) ∂((volX F).restrict D)) <
            (⊤ : ENNReal)
          have h := hasFiniteIntegral_iff_enorm.mp huSq.hasFiniteIntegral
          have heq : (fun z : X F => ‖‖u z‖ ^ 2‖ₑ) =
              fun z => ENNReal.ofReal (‖u z‖ ^ 2) := by
            funext z
            simp [enorm, abs_of_nonneg (sq_nonneg (‖u z‖))]
          rw [heq] at h
          exact h
        have hqReal :
            ∫ z in K, ‖l2Lift F Γ D u z‖ ^ 2 ∂(volX F) =
              ENNReal.toReal (∫⁻ z in K, q z ∂(volX F)) := by
          change ∫ z, ‖l2Lift F Γ D u z‖ ^ 2 ∂((volX F).restrict K) =
            ENNReal.toReal (∫⁻ z, q z ∂((volX F).restrict K))
          simpa [q] using
            (integral_eq_lintegral_of_nonneg_ae
              (μ := (volX F).restrict K)
              (ae_of_all _ fun z => sq_nonneg _)
              ((continuous_pow 2).comp_aestronglyMeasurable
                hLiftProps.1.restrict.norm))
        have hBoundFinite :
            (Nat.card (overlapSet F Γ K K) : ENNReal) *
              ∫⁻ z in D, p z ∂(volX F) < (⊤ : ENNReal) :=
          ENNReal.mul_lt_top (by simp) hpFinite
        calc
          ∫ z in K, ‖l2Lift F Γ D u z‖ ^ 2 ∂(volX F) =
              ENNReal.toReal (∫⁻ z in K, q z ∂(volX F)) := hqReal
          _ ≤ ENNReal.toReal ((Nat.card (overlapSet F Γ K K) : ENNReal) *
                ∫⁻ z in D, p z ∂(volX F)) :=
            ENNReal.toReal_mono hBoundFinite.ne hLintegralK
          _ = (overlapMultiplicity F Γ K : ℝ) * ‖u‖ ^ 2 := by
            rw [ENNReal.toReal_mul]
            simp only [ENNReal.toReal_natCast]
            rw [hNormSq.trans hpReal]
            simp [overlapMultiplicity]
    · refine ⟨?_, ?_⟩
      · intro f hf
        have hsumNorm := ne_of_lt (hasFiniteIntegral_iff_enorm.mp hf.hasFiniteIntegral)
        rw [hD.lintegral_eq_tsum'' (fun z => ‖f z‖ₑ)] at hsumNorm
        have hmeas (γ : Γ) : AEStronglyMeasurable
            (fun z : X F => f ((γ : SL(2,𝓞 F)) • z)) ((volX F).restrict D) := by
          exact (hf.aestronglyMeasurable.comp_measurePreserving (hpres γ)).restrict
        calc
          ∫ z in D, (∑' γ : Γ, f ((γ : SL(2,𝓞 F)) • z)) ∂(volX F) =
              ∑' γ : Γ, ∫ z in D, f ((γ : SL(2,𝓞 F)) • z) ∂(volX F) := by
            exact integral_tsum (μ := (volX F).restrict D) hmeas hsumNorm
          _ = ∫ z, f z ∂(volX F) := (hD.integral_eq_tsum'' f hf).symm
      · intro D' hD' f hf hInv
        exact hD.setIntegral_eq hD' (fun γ z => hInv (γ : SL(2,𝓞 F)) γ.property z)


end ArtinPrimitiveRoots.A1.Spec
