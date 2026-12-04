import ArtinPrimitiveRoots.Spec.Proofs.SPEC_CUSP.ResidueLinearCombinationPart010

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
theorem specResidueAux_c3_ordinaryFundamentalDomain_of_extension
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (P' : Set (InfinitePlace F → ℂ))
    (hP' : IsAddFundamentalDomain (cuspTranslationExtensionComplex F Γ σ) P')
    (hP'meas : MeasurableSet P')
    (hP'bound : Bornology.IsBounded P')
    (μ₀ : F) (hμ₀ : μ₀ ∈ cuspTranslationExtension F Γ σ)
    (hcoset : ∀ μ ∈ cuspTranslationExtension F Γ σ,
      μ ∈ cuspLattice F Γ σ ∨ μ - μ₀ ∈ cuspLattice F Γ σ)
    (hμ₀not : μ₀ ∉ cuspLattice F Γ σ) :
    IsAddFundamentalDomain (cuspTranslations F Γ σ)
      (P' ∪ (-infEmb F μ₀ +ᵥ P')) ∧
      Bornology.IsBounded (P' ∪ (-infEmb F μ₀ +ᵥ P')) ∧
      MeasurableSet (P' ∪ (-infEmb F μ₀ +ᵥ P')) := by
  classical
  let G := cuspTranslationExtensionComplex F Γ σ
  let H := cuspTranslations F Γ σ
  let v₀ := infEmb F μ₀
  let v₀G : G := ⟨v₀, AddSubgroup.mem_map.mpr ⟨μ₀, hμ₀, rfl⟩⟩
  let Q : Set (InfinitePlace F → ℂ) := P' ∪ (-v₀ +ᵥ P')
  have hOrdExt : H ≤ G := by
    intro x hx
    rcases AddSubgroup.mem_map.mp hx with ⟨μ, hμ, rfl⟩
    exact AddSubgroup.mem_map.mpr ⟨μ,
      (R1_cusp_lattice Γ σ).2.2.2.1.2.1 hμ, rfl⟩
  have hshiftMeas : MeasurableSet (-v₀ +ᵥ P') := by
    have heq : (-v₀ +ᵥ P') = (fun x => v₀ + x) ⁻¹' P' := by
      ext x
      simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm, add_left_comm]
    rw [heq]
    exact hP'meas.preimage (continuous_const.add continuous_id).measurable
  have hQmeas : MeasurableSet Q := by
    dsimp [Q]
    exact hP'meas.union hshiftMeas
  have hcover : ∀ᵐ x : InfinitePlace F → ℂ ∂volume, ∃ h : H, h +ᵥ x ∈ Q := by
    filter_upwards [hP'.ae_covers] with x hx
    rcases hx with ⟨t, ht⟩
    rcases AddSubgroup.mem_map.mp t.property with ⟨μ, hμ, htEq⟩
    have htP : infEmb F μ + x ∈ P' := by
      have heq : t = infEmb F μ := by simpa using htEq.symm
      change (t : InfinitePlace F → ℂ) + x ∈ P' at ht
      rw [heq] at ht
      exact ht
    rcases hcoset μ hμ with hμOrd | hμDiff
    · let h : H := ⟨infEmb F μ, AddSubgroup.mem_map.mpr ⟨μ, hμOrd, rfl⟩⟩
      refine ⟨h, ?_⟩
      change infEmb F μ + x ∈ Q
      exact Or.inl htP
    · let ν := μ - μ₀
      have hνOrd : ν ∈ cuspLattice F Γ σ := hμDiff
      let h : H := ⟨infEmb F ν, AddSubgroup.mem_map.mpr ⟨ν, hνOrd, rfl⟩⟩
      refine ⟨h, ?_⟩
      change infEmb F ν + x ∈ Q
      right
      apply Set.mem_vadd_set_iff_neg_vadd_mem.mpr
      simp only [neg_neg, vadd_eq_add]
      have hsum : v₀ + infEmb F ν = infEmb F μ := by
        simp [v₀, ν, map_sub]
      rw [← add_assoc, hsum]
      exact htP
  have hQdisjoint : ∀ h : H, h ≠ 0 → AEDisjoint volume (h +ᵥ Q) Q := by
    intro h hh
    let hG : G := ⟨(h : InfinitePlace F → ℂ), hOrdExt h.property⟩
    have hGne : hG ≠ 0 := by
      intro hz
      apply hh
      have hval : (h : InfinitePlace F → ℂ) = 0 := by
        simpa [hG] using congrArg Subtype.val hz
      exact Subtype.ext hval
    have hv₀notOrd : v₀ ∉ H := by
      intro hv
      rcases AddSubgroup.mem_map.mp hv with ⟨μ, hμ, hEq⟩
      have hμeq : μ₀ = μ := by
        apply (infEmb F).injective
        simpa [v₀] using hEq.symm
      exact hμ₀not (by rw [hμeq]; exact hμ)
    have hv₀Gne : v₀G ≠ 0 := by
      intro hz
      have hval : v₀ = 0 := by simpa [v₀G] using congrArg Subtype.val hz
      have hμ₀zero : μ₀ = 0 := by
        apply (infEmb F).injective
        simpa [v₀] using hval
      exact hμ₀not (by rw [hμ₀zero]; exact (cuspLattice F Γ σ).zero_mem)
    have hGneV₀ : hG ≠ v₀G := by
      intro hz
      have hval : (h : InfinitePlace F → ℂ) = v₀ := by
        simpa [hG, v₀G] using congrArg Subtype.val hz
      exact hv₀notOrd (by rw [← hval]; exact h.property)
    have hdiffne : hG - v₀G ≠ 0 := by
      intro hz
      exact hGneV₀ (sub_eq_zero.mp hz)
    have h00 : AEDisjoint volume (hG +ᵥ P') P' := by
      have htmp := hP'.aedisjoint (i := hG) (j := 0) hGne
      change AEDisjoint volume (hG +ᵥ P') ((0 : G) +ᵥ P') at htmp
      simpa using htmp
    have h01 : AEDisjoint volume (hG +ᵥ P') ((-v₀G) +ᵥ P') := by
      apply hP'.aedisjoint (i := hG) (j := -v₀G)
      intro heq
      have hval : (h : InfinitePlace F → ℂ) = -v₀ := by
        simpa [hG, v₀G] using congrArg Subtype.val heq
      have hneg : -(h : InfinitePlace F → ℂ) = v₀ := by
        rw [hval]
        simp
      exact hv₀notOrd (by rw [← hneg]; exact H.neg_mem h.property)
    have h10 : AEDisjoint volume ((hG - v₀G) +ᵥ P') P' := by
      have htmp := hP'.aedisjoint (i := hG - v₀G) (j := 0) hdiffne
      change AEDisjoint volume ((hG - v₀G) +ᵥ P') ((0 : G) +ᵥ P') at htmp
      simpa using htmp
    have h11 : AEDisjoint volume ((hG - v₀G) +ᵥ P') ((-v₀G) +ᵥ P') := by
      apply hP'.aedisjoint (i := hG - v₀G) (j := -v₀G)
      intro heq
      have hzero : hG = 0 := by
        have := congrArg (fun t : G => t + v₀G) heq
        simpa [sub_add_cancel] using this
      exact hGne hzero
    have hleft₁ := h00.union_right h01
    have hleft₂ := h10.union_right h11
    have hleft := hleft₁.union_left hleft₂
    have hsets :
        h +ᵥ Q =
          (((hG : InfinitePlace F → ℂ) +ᵥ P') ∪
            (((hG - v₀G : G) : InfinitePlace F → ℂ) +ᵥ P')) := by
      ext x
      simp [Q, hG, v₀, v₀G, Set.mem_vadd_set_iff_neg_vadd_mem,
        vadd_eq_add, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
      have hfirst : -h +ᵥ x = x + -(h : InfinitePlace F → ℂ) := by
        change -(h : InfinitePlace F → ℂ) + x =
          x + -(h : InfinitePlace F → ℂ)
        abel
      have hsecond : (-h +ᵥ x) + (infEmb F μ₀) =
          x + (-h + (infEmb F μ₀)) := by
        change (-(h : InfinitePlace F → ℂ) + x) + infEmb F μ₀ =
          x + (-(h : InfinitePlace F → ℂ) + infEmb F μ₀)
        abel
      constructor
      · rintro (h₁ | h₂)
        · rw [hfirst] at h₁
          exact Or.inl h₁
        · rw [hsecond] at h₂
          exact Or.inr h₂
      · rintro (h₁ | h₂)
        · rw [← hfirst] at h₁
          exact Or.inl h₁
        · rw [← hsecond] at h₂
          exact Or.inr h₂
    rw [hsets]
    exact hleft
  have hqmp (h : H) :
      MeasureTheory.Measure.QuasiMeasurePreserving
        ((h +ᵥ ·) : (InfinitePlace F → ℂ) → _) volume volume :=
    (measurePreserving_add_left volume (h : InfinitePlace F → ℂ)).quasiMeasurePreserving
  have hfd := IsAddFundamentalDomain.mk'' hQmeas.nullMeasurableSet hcover hQdisjoint hqmp
  have hshiftBound : Bornology.IsBounded (-v₀ +ᵥ P') := by
    have heq : -v₀ +ᵥ P' = ({-v₀} : Set (InfinitePlace F → ℂ)) + P' := by
      ext x
      simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]
    rw [heq]
    exact Bornology.IsBounded.add Bornology.isBounded_singleton hP'bound
  have hQbound : Bornology.IsBounded Q := hP'bound.union hshiftBound
  refine ⟨?_, hQbound, hQmeas⟩
  simpa [Q, v₀] using hfd

theorem specResidueAux_c3_countable_addSubgroup_image
    {F : Type} [Field F] [NumberField F] (A : AddSubgroup F) :
    Countable (A.map (infEmb F).toAddMonoidHom) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := F)
  have hcount : (Set.range (infEmb F)).Countable := Set.countable_range _
  have hsub : (A.map (infEmb F).toAddMonoidHom : Set (InfinitePlace F → ℂ)) ⊆
      Set.range (infEmb F) := by
    intro x hx
    rcases AddSubgroup.mem_map.mp hx with ⟨μ, hμ, rfl⟩
    exact ⟨μ, rfl⟩
  exact (hcount.mono hsub).to_subtype



end ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

end
