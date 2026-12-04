import ArtinPrimitiveRoots.Spec.Proofs.SPEC_CUSP.ResidueLinearCombinationPart009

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
def specResidueAux_cuspUnitLogGroup {F : Type} [Field F] [NumberField F]
    (E : Subgroup ((𝓞 F)ˣ)) : AddSubgroup (NumberField.Units.dirichletUnitTheorem.logSpace F) :=
  E.toAddSubgroup.map (NumberField.Units.logEmbedding F)

theorem specResidueAux_c3_unitLog_fullZLattice {F : Type} [Field F] [NumberField F]
    (E : Subgroup ((𝓞 F)ˣ)) [E.FiniteIndex] :
    IsFullZLattice
      (E := NumberField.Units.dirichletUnitTheorem.logSpace F)
      (specResidueAux_cuspUnitLogGroup E).toIntSubmodule := by
  classical
  let V := NumberField.Units.dirichletUnitTheorem.logSpace F
  let U := NumberField.Units.unitLattice F
  letI : DiscreteTopology U := NumberField.Units.instDiscrete_unitLattice F
  letI : IsZLattice ℝ U := NumberField.Units.instZLattice_unitLattice F
  let bZ := NumberField.Units.basisUnitLattice F
  let b := bZ.ofZLatticeBasis ℝ U
  let L : Submodule ℤ V := (specResidueAux_cuspUnitLogGroup E).toIntSubmodule
  let n : ℕ := E.index
  have hn0 : n ≠ 0 := by
    dsimp [n]
    exact Subgroup.FiniteIndex.index_ne_zero
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hsubset : L ≤ U := by
    change (specResidueAux_cuspUnitLogGroup E : Set V) ⊆ U
    intro x hx
    rcases AddSubgroup.mem_map.mp hx with ⟨u, hu, rfl⟩
    exact Submodule.mem_map.mpr ⟨u, trivial, rfl⟩
  have hdisc : DiscreteTopology L := DiscreteTopology.of_subset ‹DiscreteTopology U› hsubset
  letI : DiscreteTopology L := hdisc
  have hmul (i : Fin (NumberField.Units.rank F)) :
      (n : ℝ) • b i ∈ L := by
    have hbi : b i ∈ U := by
      rw [← bZ.ofZLatticeBasis_span ℝ U]
      exact Submodule.subset_span ⟨i, rfl⟩
    change b i ∈ Submodule.map (NumberField.Units.logEmbedding F).toIntLinearMap ⊤ at hbi
    obtain ⟨u, -, hu⟩ := Submodule.mem_map.mp hbi
    have hE : (u.toMul ^ n) ∈ E := by
      dsimp [n]
      exact E.pow_index_mem u.toMul
    have hpow : Additive.ofMul (u.toMul ^ n) ∈ E.toAddSubgroup := hE
    have hpowAdd : Additive.ofMul (u.toMul ^ n) = n • u := by simp
    have hlogNat : NumberField.Units.logEmbedding F (Additive.ofMul (u.toMul ^ n)) =
        n • b i := by
      rw [hpowAdd, map_nsmul]
      change NumberField.Units.logEmbedding F u = b i at hu
      rw [hu]
    have hlog : NumberField.Units.logEmbedding F (Additive.ofMul (u.toMul ^ n)) =
        (n : ℝ) • b i := by
      simpa only [Nat.cast_smul_eq_nsmul] using hlogNat
    change (n : ℝ) • b i ∈ specResidueAux_cuspUnitLogGroup E
    exact AddSubgroup.mem_map.mpr ⟨Additive.ofMul (u.toMul ^ n), hpow, hlog⟩
  have hspan : Submodule.span ℝ (L : Set V) = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hreal := Submodule.subset_span (R := ℝ) (hmul i)
    have hs := (Submodule.span ℝ (L : Set V)).smul_mem (n : ℝ)⁻¹ hreal
    have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    simpa [smul_smul, hnreal] using hs
  exact ⟨hdisc, ⟨hspan⟩⟩

theorem specResidueAux_c3_unitLog_fundamentalDomain {F : Type} [Field F] [NumberField F]
    (E : Subgroup ((𝓞 F)ˣ)) [E.FiniteIndex] :
    ∃ P : Set (NumberField.Units.dirichletUnitTheorem.logSpace F),
      IsAddFundamentalDomain (specResidueAux_cuspUnitLogGroup E) P ∧ MeasurableSet P ∧
        (∀ x, ∃ t ∈ specResidueAux_cuspUnitLogGroup E, t + x ∈ P) ∧
        (∀ x t t', t ∈ specResidueAux_cuspUnitLogGroup E → t' ∈ specResidueAux_cuspUnitLogGroup E →
          t + x ∈ P → t' + x ∈ P → t = t') := by
  classical
  let H := specResidueAux_cuspUnitLogGroup E
  let L := H.toIntSubmodule
  rcases specResidueAux_c3_unitLog_fullZLattice E with ⟨hdisc, hZ⟩
  letI : DiscreteTopology L := hdisc
  letI : IsZLattice ℝ L := hZ
  letI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  letI : Module.Free ℤ L := ZLattice.module_free ℝ L
  let bZ := Module.Free.chooseBasis ℤ L
  letI : Fintype (Module.Free.ChooseBasisIndex ℤ L) :=
    Module.Free.ChooseBasisIndex.fintype ℤ L
  let b := bZ.ofZLatticeBasis ℝ
  let P := ZSpan.fundamentalDomain b
  have hspan : Submodule.span ℤ (Set.range b) = L := bZ.ofZLatticeBasis_span ℝ
  have hL : L = H.toIntSubmodule := rfl
  have hLadd : L.toAddSubgroup = H := by
    change (H.toIntSubmodule).toAddSubgroup = H
    exact AddSubgroup.toIntSubmodule_toAddSubgroup H
  have hspanAdd : (Submodule.span ℤ (Set.range b)).toAddSubgroup = L.toAddSubgroup :=
    congrArg Submodule.toAddSubgroup hspan
  have hfdL : IsAddFundamentalDomain
      (Submodule.span ℤ (Set.range b)).toAddSubgroup P
      (volume : Measure (NumberField.Units.dirichletUnitTheorem.logSpace F)) := by
    simpa [P] using
      (ZSpan.isAddFundamentalDomain' b
        (volume : Measure (NumberField.Units.dirichletUnitTheorem.logSpace F)))
  have hfd : IsAddFundamentalDomain H P := by
    rw [← hLadd, ← hspanAdd]
    exact hfdL
  have hcover : ∀ x, ∃ t ∈ H, t + x ∈ P := by
    intro x
    obtain ⟨t, ht, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
    have htH : (t : NumberField.Units.dirichletUnitTheorem.logSpace F) ∈ H := by
      have htL : (t : NumberField.Units.dirichletUnitTheorem.logSpace F) ∈ L :=
        (congrArg (fun S : Submodule ℤ
          (NumberField.Units.dirichletUnitTheorem.logSpace F) =>
          (t : NumberField.Units.dirichletUnitTheorem.logSpace F) ∈ S) hspan).mp t.property
      have ht' : (t : NumberField.Units.dirichletUnitTheorem.logSpace F) ∈ L.toAddSubgroup := htL
      simpa [hLadd] using ht'
    refine ⟨t, htH, ?_⟩
    change (t : NumberField.Units.dirichletUnitTheorem.logSpace F) + x ∈ P
    rw [← vadd_eq_add]
    exact ht
  have hunique : ∀ x t t', t ∈ H → t' ∈ H →
      t + x ∈ P → t' + x ∈ P → t = t' := by
    intro x t t' ht ht' htx ht'x
    have htL : t ∈ L := by change t ∈ H.toIntSubmodule; exact ht
    have ht'L : t' ∈ L := by change t' ∈ H.toIntSubmodule; exact ht'
    have htSpan : (t : NumberField.Units.dirichletUnitTheorem.logSpace F) ∈
        Submodule.span ℤ (Set.range b) := by rw [hspan]; exact htL
    have ht'Span : (t' : NumberField.Units.dirichletUnitTheorem.logSpace F) ∈
        Submodule.span ℤ (Set.range b) := by rw [hspan]; exact ht'L
    let u : ↥(Submodule.span ℤ (Set.range b)) := ⟨t, htSpan⟩
    let u' : ↥(Submodule.span ℤ (Set.range b)) := ⟨t', ht'Span⟩
    have huP : u +ᵥ x ∈ P := by change (t : _) + x ∈ P; exact htx
    have hu'P : u' +ᵥ x ∈ P := by change (t' : _) + x ∈ P; exact ht'x
    exact congrArg Subtype.val
      ((ZSpan.exist_unique_vadd_mem_fundamentalDomain b x).unique huP hu'P)
  exact ⟨P, hfd, ZSpan.fundamentalDomain_measurableSet b, hcover, hunique⟩

def specResidueAux_c3HeightLog {F : Type} [Field F] [NumberField F]
    (y : InfinitePlace F → ℝ) :
    NumberField.Units.dirichletUnitTheorem.logSpace F :=
  fun w => Real.log (y w.1)

theorem specResidueAux_c3_unitHeight_section {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (hfree : FreeAction F Γ) (σ : SL(2,F)) :
    ∃ Y : Set (InfinitePlace F → ℝ),
      MeasurableSet Y ∧
      (∀ y ∈ Y, ∀ w, 0 < y w) ∧
      (∀ y, (∀ w, 0 < y w) →
        ∃ ε : (𝓞 F)ˣ, ε ∈ cuspUnits F Γ σ ∧
          unitHeightAction F ε y ∈ Y ∧
          ∀ ε' : (𝓞 F)ˣ, ε' ∈ cuspUnits F Γ σ →
            unitHeightAction F ε' y ∈ Y → ε' = ε ∨ ε' = -ε) := by
  classical
  let E : Subgroup ((𝓞 F)ˣ) := cuspUnits F Γ σ
  letI : E.FiniteIndex := (R2_cusp_units Γ hfree σ).1
  obtain ⟨P, hP, hPmeas, hPcover, hPunique⟩ := specResidueAux_c3_unitLog_fundamentalDomain E
  let Y : Set (InfinitePlace F → ℝ) :=
    {y | (∀ w, 0 < y w) ∧ specResidueAux_c3HeightLog y ∈ P}
  have hposMeas : MeasurableSet {y : InfinitePlace F → ℝ | ∀ w, 0 < y w} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun w =>
      (isOpen_Ioi.measurableSet).preimage (measurable_pi_apply w)
  have hlogMeas : Measurable (specResidueAux_c3HeightLog (F := F)) := by
    apply measurable_pi_iff.mpr
    intro w
    exact Real.measurable_log.comp (measurable_pi_apply w.1)
  have hYmeas : MeasurableSet Y := by
    dsimp [Y]
    rw [Set.setOf_and]
    exact hposMeas.inter (hPmeas.preimage hlogMeas)
  have hEmbed (ε : (𝓞 F)ˣ) (w : InfinitePlace F) :
      w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F)) ≠ 0 := by
    intro h
    apply ε.ne_zero
    apply FaithfulSMul.algebraMap_injective (𝓞 F) F
    apply w.embedding.injective
    simpa using h
  have hlogAct (ε : (𝓞 F)ˣ) (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w)
      (w : {w : InfinitePlace F // w ≠ NumberField.Units.dirichletUnitTheorem.w₀}) :
      Real.log (unitHeightAction F ε y w.1) =
        Real.log (y w.1) +
          NumberField.Units.logEmbedding F (Additive.ofMul ε) w := by
    let a : ℝ := ‖w.1.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))‖
    have ha : 0 < a := norm_pos_iff.mpr (hEmbed ε w.1)
    have hyw : 0 < y w.1 := hy w.1
    have hnormSq : Complex.normSq
        (w.1.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) = a ^ 2 := by
      simp [a, Complex.normSq_eq_norm_sq]
    have hlogEmb :
        NumberField.Units.logEmbedding F (Additive.ofMul ε) w = 2 * Real.log a := by
      rw [NumberField.Units.dirichletUnitTheorem.logEmbedding_component]
      simp [a, IsTotallyComplex.mult_eq, InfinitePlace.norm_embedding_eq]
    calc
      Real.log (unitHeightAction F ε y w.1) =
          Real.log (a ^ 2 * y w.1) := by
            change Real.log (Complex.normSq
              (w.1.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) * y w.1) = _
            rw [hnormSq]
      _ = Real.log (a ^ 2) + Real.log (y w.1) :=
        Real.log_mul (pow_ne_zero 2 ha.ne') hyw.ne'
      _ = Real.log (y w.1) + 2 * Real.log a := by rw [Real.log_pow]; norm_num; ring
      _ = _ := by rw [hlogEmb]
  have hlogActVec (ε : (𝓞 F)ˣ) (y : InfinitePlace F → ℝ)
      (hy : ∀ w, 0 < y w) :
      specResidueAux_c3HeightLog (unitHeightAction F ε y) =
        specResidueAux_c3HeightLog y + NumberField.Units.logEmbedding F (Additive.ofMul ε) := by
    funext w
    exact hlogAct ε y hy w
  refine ⟨Y, hYmeas, ?_, ?_⟩
  · intro y hy
    exact hy.1
  · intro y hy
    let x := specResidueAux_c3HeightLog y
    obtain ⟨t, ht, htP⟩ := hPcover x
    rcases AddSubgroup.mem_map.mp ht with ⟨u, hu, hlogu⟩
    let ε : (𝓞 F)ˣ := u.toMul
    have hε : ε ∈ E := hu
    have hlogε : NumberField.Units.logEmbedding F (Additive.ofMul ε) = t := by
      simpa [ε] using hlogu
    have hYε : unitHeightAction F ε y ∈ Y := by
      change (∀ w, 0 < unitHeightAction F ε y w) ∧
        specResidueAux_c3HeightLog (unitHeightAction F ε y) ∈ P
      refine ⟨?_, ?_⟩
      · intro w
        unfold unitHeightAction
        exact mul_pos (Complex.normSq_pos.mpr (hEmbed ε w)) (hy w)
      · rw [hlogActVec ε y hy, hlogε]
        simpa [x, add_comm] using htP
    refine ⟨ε, hε, hYε, ?_⟩
    intro ε' hε' hYε'
    have hlogε' : NumberField.Units.logEmbedding F (Additive.ofMul ε') ∈ E.toAddSubgroup.map
        (NumberField.Units.logEmbedding F) := by
      exact AddSubgroup.mem_map.mpr ⟨Additive.ofMul ε', hε', rfl⟩
    have hlogεmem : NumberField.Units.logEmbedding F (Additive.ofMul ε) ∈ E.toAddSubgroup.map
        (NumberField.Units.logEmbedding F) := by
      exact AddSubgroup.mem_map.mpr ⟨Additive.ofMul ε, hε, rfl⟩
    have hlog0P : specResidueAux_c3HeightLog y + NumberField.Units.logEmbedding F
        (Additive.ofMul ε) ∈ P := by
      simpa [hlogActVec ε y hy] using hYε.2
    have hlog1P : specResidueAux_c3HeightLog y + NumberField.Units.logEmbedding F
        (Additive.ofMul ε') ∈ P := by
      simpa [hlogActVec ε' y hy] using hYε'.2
    have hEq :
        NumberField.Units.logEmbedding F (Additive.ofMul ε) =
          NumberField.Units.logEmbedding F (Additive.ofMul ε') :=
      hPunique (specResidueAux_c3HeightLog y)
        (NumberField.Units.logEmbedding F (Additive.ofMul ε))
        (NumberField.Units.logEmbedding F (Additive.ofMul ε'))
        hlogεmem hlogε' (by simpa [add_comm] using hlog0P)
        (by simpa [add_comm] using hlog1P)
    let η : (𝓞 F)ˣ := ε' * ε⁻¹
    have hlogη : NumberField.Units.logEmbedding F (Additive.ofMul η) = 0 := by
      have hprod : Additive.ofMul (ε' * ε⁻¹) =
          Additive.ofMul ε' - Additive.ofMul ε := by
        ext
        simp [div_eq_mul_inv]
      rw [show η = ε' * ε⁻¹ by rfl, hprod, map_sub, hEq]
      simp
    have hηtors : η ∈ NumberField.Units.torsion F :=
      (NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff).mp hlogη
    have hηfinite : IsOfFinOrder η := by
      change η ∈ CommGroup.torsion ((𝓞 F)ˣ) at hηtors
      exact (CommGroup.mem_torsion η).mp hηtors
    have hηE : η ∈ E := by
      dsimp [η, E]
      exact mul_mem hε' (inv_mem hε)
    obtain ⟨_, _, ⟨_, _, _, hsign, _⟩⟩ := R2_cusp_units Γ hfree σ
    have hηsign := hsign η hηE hηfinite
    rcases hηsign with hηone | hηneg
    · left
      dsimp [η] at hηone
      calc
        ε' = (ε' * ε⁻¹) * ε := by group
        _ = ε := by rw [hηone]; simp
    · right
      dsimp [η] at hηneg
      calc
        ε' = (ε' * ε⁻¹) * ε := by group
        _ = (-1) * ε := by rw [hηneg]
        _ = -ε := by simp



end ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

end
