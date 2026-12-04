import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part016

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

open ArtinPrimitiveRoots.A1.Spec
open Submodule
theorem seedAux_coordinateLap_sumAt {ι : Type*} (T : Finset ι)
    (u : ι → Coord F → ℂ) (p : Coord F)
    (hu : ∀ i ∈ T, ContDiffAt ℝ ∞ (u i) p) (w : InfinitePlace F) :
    seedAux_coordinateLap (fun p => ∑ i ∈ T, u i p) p w =
      ∑ i ∈ T, seedAux_coordinateLap (u i) p w := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [seedAux_coordinateLap]
  | @insert i T hi ih =>
      have hsum : ContDiffAt ℝ ∞ (fun p => ∑ j ∈ T, u j p) p := by
        apply ContDiffAt.sum
        intro j hj
        exact hu j (Finset.mem_insert_of_mem hj)
      have hsumEq : (fun p => ∑ j ∈ insert i T, u j p) =
          u i + (fun p => ∑ j ∈ T, u j p) := by
        funext p
        simp [Finset.sum_insert, hi]
      rw [hsumEq, seedAux_coordinateLap_addAt (u i) _ p (hu i (Finset.mem_insert_self i T))
        hsum w, ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))]
      simp [Finset.sum_insert, hi]

theorem seedAux_partialLap_finite_local_sum
    {ι : Type*} (T : Finset ι) (f : X F → ℂ) (g : ι → X F → ℂ)
    (p : Coord F) (hp : p ∈ posSet F) (z : X F) (hz : ptX F p = z)
    (U : Set (Coord F)) (hU : IsOpen U) (hpU : p ∈ U)
    (hlocal : ∀ p' ∈ U, f (ptX F p') = ∑ i ∈ T, g i (ptX F p'))
    (hsm : ∀ i ∈ T, IsSmoothX F (g i)) (w : InfinitePlace F) :
    partialLap F w f z = ∑ i ∈ T, partialLap F w (g i) z := by
  have hEq : (fun p' => f (ptX F p')) =ᶠ[𝓝 p]
      (fun p' => ∑ i ∈ T, g i (ptX F p')) := by
    filter_upwards [hU.mem_nhds hpU] with p' hp'
    exact hlocal p' hp'
  let us : Coord F → ℂ := fun p' => ∑ i ∈ T, g i (ptX F p')
  have hu (i : ι) (hi : i ∈ T) :
      ContDiffAt ℝ ∞ (fun p' => g i (ptX F p')) p := by
    have hgi := hsm i hi
    change ContDiffOn ℝ ∞ (fun p' => g i (ptX F p')) (posSet F) at hgi
    exact (hgi p hp).contDiffAt (seedAux_posSet_isOpen.mem_nhds hp)
  have hsumLap := seedAux_partialLap_from_chart f us p hp w hEq
  have hcoordSum := seedAux_coordinateLap_sumAt T (fun i p' => g i (ptX F p')) p hu w
  calc
    partialLap F w f z = partialLap F w f (ptX F p) := by rw [hz]
    _ = seedAux_coordinateLap us p w := hsumLap
    _ = ∑ i ∈ T, seedAux_coordinateLap (fun p' => g i (ptX F p')) p w := hcoordSum
    _ = ∑ i ∈ T, partialLap F w (g i) z := by
      apply Finset.sum_congr rfl
      intro i hi
      have hterm := seedAux_partialLap_from_chart (g i) (fun p' => g i (ptX F p')) p hp w
        (Filter.Eventually.of_forall fun _ => rfl)
      rw [← hz]
      exact hterm.symm

theorem seedAux_eisSeedDefect_local_sum
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (A : ℝ) (hA : 0 < A) (τ : ℝ → ℝ)
    (hτ : IsCuspCutoff A τ) (s : ℂ)
    (p : Coord F) (hp : p ∈ posSet F) :
    ∃ T : Finset (CuspCosets F Γ σ),
      ∃ U : Set (Coord F), IsOpen U ∧ p ∈ U ∧
        U ⊆ posSet F ∧
        (∀ q, A ≤ normHeight F
          (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ptX F p)) → q ∈ T) ∧
        ∀ p' ∈ U,
          eisSeedDefect F Γ σ τ s (ptX F p') =
            ∑ q ∈ T,
              (totalLap F (fun x => seedTerm F Γ σ τ s x q) (ptX F p') -
                spectralParameter F s * seedTerm F Γ σ τ s (ptX F p') q) := by
  classical
  obtain ⟨T, hT⟩ := seedAux_eisSeed_local_sum Γ σ A τ hτ hA s p hp
  obtain ⟨U, hconj⟩ := hT
  rcases hconj with ⟨hU, hconj⟩
  rcases hconj with ⟨hpU, hconj⟩
  rcases hconj with ⟨hUpos, hconj⟩
  rcases hconj with ⟨hTcenter, hlocal⟩
  refine ⟨T, U, hU, hpU, hUpos, hTcenter, ?_⟩
  intro p' hp'
  have hterm (q : CuspCosets F Γ σ) : IsSmoothX F (fun x =>
      seedTerm F Γ σ τ s x q) := by
    simpa only [one_smul] using seedAux_seedTerm_smooth_action Γ σ 1 τ hτ.1 s q
  have htotal : totalLap F (eisSeed F Γ σ τ s) (ptX F p') =
      ∑ q ∈ T, totalLap F (fun x => seedTerm F Γ σ τ s x q) (ptX F p') := by
    unfold totalLap
    calc
      (∑ w : InfinitePlace F, partialLap F w (eisSeed F Γ σ τ s) (ptX F p')) =
          ∑ w : InfinitePlace F, ∑ q ∈ T,
            partialLap F w (fun x => seedTerm F Γ σ τ s x q) (ptX F p') := by
        apply Finset.sum_congr rfl
        intro w hw
        exact seedAux_partialLap_finite_local_sum T
          (fun z => eisSeed F Γ σ τ s z)
          (fun q z => seedTerm F Γ σ τ s z q)
          p' (hUpos hp') (ptX F p') rfl U hU hp'
          (fun x hx => hlocal x hx) (fun q hq => hterm q) w
      _ = ∑ q ∈ T, totalLap F (fun x => seedTerm F Γ σ τ s x q) (ptX F p') := by
        simp only [totalLap]
        rw [Finset.sum_comm]
  have hval := hlocal p' hp'
  unfold eisSeedDefect
  rw [htotal, hval, Finset.mul_sum, ← Finset.sum_sub_distrib]

theorem seedAux_seedCuspTranslationDomain (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (hfull : IsFullZLattice (cuspTranslationsZ F Γ σ)) :
    ∃ P : Set (InfinitePlace F → ℂ),
      IsAddFundamentalDomain (cuspTranslations F Γ σ) P ∧
      Bornology.IsBounded P ∧ MeasurableSet P ∧
      ∀ x, ∃ μ ∈ cuspTranslations F Γ σ, μ + x ∈ P := by
  classical
  let L : Submodule ℤ (InfinitePlace F → ℂ) := cuspTranslationsZ F Γ σ
  rcases hfull with ⟨hdisc, hZ⟩
  letI : DiscreteTopology L := hdisc
  letI : IsZLattice ℝ L := hZ
  letI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let bZ := Module.Free.chooseBasis ℤ L
  letI : Fintype (Module.Free.ChooseBasisIndex ℤ L) :=
    Module.Free.ChooseBasisIndex.fintype ℤ L
  let b := bZ.ofZLatticeBasis ℝ
  let P := ZSpan.fundamentalDomain b
  have hspan : span ℤ (Set.range b) = L := bZ.ofZLatticeBasis_span ℝ
  have hL : L = (cuspTranslations F Γ σ).toIntSubmodule := by
    apply le_antisymm
    · exact Submodule.span_le.2 (by intro x hx; exact hx)
    · intro x hx
      exact Submodule.subset_span hx
  have hLadd : L.toAddSubgroup = cuspTranslations F Γ σ := by
    simpa using congrArg Submodule.toAddSubgroup hL
  have hspanAdd : (span ℤ (Set.range b)).toAddSubgroup = L.toAddSubgroup :=
    congrArg Submodule.toAddSubgroup hspan
  have hfdL : IsAddFundamentalDomain
      (span ℤ (Set.range b)).toAddSubgroup P (volume : Measure (InfinitePlace F → ℂ)) := by
    simpa [P] using
      (ZSpan.isAddFundamentalDomain' b (volume : Measure (InfinitePlace F → ℂ)))
  have hfd : IsAddFundamentalDomain (cuspTranslations F Γ σ) P := by
    rw [← hLadd, ← hspanAdd]
    exact hfdL
  have hbounded : Bornology.IsBounded P := ZSpan.fundamentalDomain_isBounded b
  have hmeas : MeasurableSet P := ZSpan.fundamentalDomain_measurableSet b
  have hcover : ∀ x, ∃ μ ∈ cuspTranslations F Γ σ, μ + x ∈ P := by
    intro x
    obtain ⟨μ, hμ, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
    have hμL : (μ : InfinitePlace F → ℂ) ∈ L :=
      (congrArg (fun S : Submodule ℤ (InfinitePlace F → ℂ) =>
        (μ : InfinitePlace F → ℂ) ∈ S) hspan).mp μ.property
    have hμtrans : (μ : InfinitePlace F → ℂ) ∈ cuspTranslations F Γ σ := by
      have : (μ : InfinitePlace F → ℂ) ∈ L.toAddSubgroup := hμL
      simpa [hLadd] using this
    refine ⟨(μ : InfinitePlace F → ℂ), hμtrans, ?_⟩
    change (μ : InfinitePlace F → ℂ) + x ∈ P
    rw [← vadd_eq_add]
    exact hμ
  exact ⟨P, hfd, hbounded, hmeas, hcover⟩

theorem seedAux_seedUnitHeightAction_product (ε : (𝓞 F)ˣ) (y : InfinitePlace F → ℝ) :
    (∏ w : InfinitePlace F, unitHeightAction F ε y w) = ∏ w : InfinitePlace F, y w := by
  have hnorm : absUnitNorm F ε = 1 := by
    simpa [absUnitNorm, absFieldNorm_eq_abs_norm] using (NumberField.Units.norm F ε)
  unfold unitHeightAction
  rw [Finset.prod_mul_distrib]
  have hp : (∏ w : InfinitePlace F,
      Complex.normSq (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F)))) = 1 := by
    simpa [absUnitNorm, absFieldNorm, Complex.normSq_eq_norm_sq] using hnorm
  rw [hp, one_mul]

theorem seedAux_seedUnitAction_balanced (ε : (𝓞 F)ˣ) (y : InfinitePlace F → ℝ)
    (hy : ∀ w, 0 < y w) (B : ℝ)
    (hB : ∀ w, |Real.log (‖w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))‖ *
        Real.sqrt (y w)) - (placeCount F)⁻¹ *
          ∑ w' : InfinitePlace F, Real.log (Real.sqrt (y w'))| ≤ B) :
    IsBalancedHeights F (2 * B) (unitHeightAction F ε y) := by
  let t : InfinitePlace F → ℝ := fun w => Real.sqrt (y w)
  have ht : ∀ w, 0 < t w := fun w => Real.sqrt_pos.mpr (hy w)
  have hFunit : algebraMap (𝓞 F) F (ε : 𝓞 F) ≠ 0 := by
    intro h
    apply ε.ne_zero
    exact FaithfulSMul.algebraMap_injective (𝓞 F) F h
  have hEmbed (w : InfinitePlace F) :
      w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F)) ≠ 0 := by
    intro h
    apply hFunit
    apply w.embedding.injective
    simpa using h
  have hnormpos (w : InfinitePlace F) :
      0 < ‖w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))‖ := norm_pos_iff.mpr (hEmbed w)
  have hargpos (w : InfinitePlace F) :
      0 < ‖w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))‖ * t w := mul_pos (hnormpos w) (ht w)
  have hlog (w : InfinitePlace F) :
      Real.log (unitHeightAction F ε y w) =
        2 * Real.log (‖w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))‖ * t w) := by
    have hsq : unitHeightAction F ε y w =
        (‖w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))‖ * t w) ^ 2 := by
      change Complex.normSq (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) * y w = _
      rw [Complex.normSq_eq_norm_sq]
      have ht2 : t w ^ 2 = y w := by dsimp [t]; exact Real.sq_sqrt (hy w).le
      rw [← ht2]
      ring
    rw [hsq, Real.log_pow]
    norm_num
  have hfieldnorm : absFieldNorm F (algebraMap (𝓞 F) F (ε : 𝓞 F)) = 1 := by
    simpa [absFieldNorm_eq_abs_norm] using (NumberField.Units.norm F ε)
  have hprodSq : (∏ w : InfinitePlace F,
      ‖w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))‖) ^ 2 = 1 := by
    calc
      _ = ∏ w : InfinitePlace F,
          ‖w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))‖ ^ 2 := by rw [Finset.prod_pow]
      _ = absFieldNorm F (algebraMap (𝓞 F) F (ε : 𝓞 F)) := by simp [absFieldNorm]
      _ = 1 := hfieldnorm
  have hprodPos : 0 < ∏ w : InfinitePlace F,
      ‖w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))‖ := by
    apply Finset.prod_pos
    intro w hw
    exact hnormpos w
  have hprodOne : ∏ w : InfinitePlace F,
      ‖w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))‖ = 1 := by nlinarith [hprodSq]
  have hsumNorm : ∑ w : InfinitePlace F,
      Real.log ‖w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))‖ = 0 := by
    calc
      _ = Real.log (∏ w : InfinitePlace F,
          ‖w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))‖) := by
        symm
        apply Real.log_prod
        intro w hw
        exact (hnormpos w).ne'
      _ = 0 := by rw [hprodOne]; simp
  have hsum :
      (∑ w : InfinitePlace F, Real.log (unitHeightAction F ε y w)) =
        2 * ∑ w : InfinitePlace F, Real.log (t w) := by
    calc
      _ = ∑ w : InfinitePlace F,
          2 * Real.log (‖w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))‖ * t w) := by
        apply Finset.sum_congr rfl
        intro w hw
        exact hlog w
      _ = 2 * ∑ w : InfinitePlace F,
          Real.log (‖w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))‖ * t w) := by rw [← Finset.mul_sum]
      _ = 2 * (∑ w : InfinitePlace F,
          Real.log ‖w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))‖ +
            ∑ w : InfinitePlace F, Real.log (t w)) := by
        congr 1
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro w hw
        exact Real.log_mul (hnormpos w).ne' (ht w).ne'
      _ = 2 * ∑ w : InfinitePlace F, Real.log (t w) := by rw [hsumNorm, zero_add]
  constructor
  · intro w
    unfold unitHeightAction
    exact mul_pos (Complex.normSq_pos.mpr (hEmbed w)) (hy w)
  · intro w
    change |Real.log (unitHeightAction F ε y w) -
      (placeCount F)⁻¹ * ∑ w' : InfinitePlace F,
        Real.log (unitHeightAction F ε y w')| ≤ 2 * B
    have hrewrite :
        Real.log (unitHeightAction F ε y w) -
            (placeCount F)⁻¹ * ∑ w' : InfinitePlace F,
              Real.log (unitHeightAction F ε y w') =
          2 * (Real.log (‖w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))‖ * t w) -
            (placeCount F)⁻¹ * ∑ w' : InfinitePlace F, Real.log (t w')) := by
      rw [hlog w, hsum]
      ring
    rw [hrewrite]
    simpa only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using
      (mul_le_mul_of_nonneg_left (hB w) (by norm_num : 0 ≤ (2:ℝ)))



end ArtinPrimitiveRoots.Proofs.spec_seed_p
