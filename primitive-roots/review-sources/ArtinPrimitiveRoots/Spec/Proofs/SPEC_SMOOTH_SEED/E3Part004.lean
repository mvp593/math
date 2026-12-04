import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part003

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem seedAux_localPsi_contDiff (p : seedAux_PosCoord (F := F)) :
    ContDiff ℝ ∞ (seedAux_localPsi p) := by
  exact Complex.ofRealCLM.contDiff.comp (seedAux_localCutoff p).bump.contDiff

theorem seedAux_localPsi_hasCompactSupport (p : seedAux_PosCoord (F := F)) :
    HasCompactSupport (seedAux_localPsi p) := by
  have hsupp : Function.support (seedAux_localPsi p) = Function.support (seedAux_localCutoff p).bump := by
    ext x
    simp [seedAux_localPsi, Function.mem_support]
  change IsCompact (closure (Function.support (seedAux_localPsi p)))
  rw [hsupp]
  exact (seedAux_localCutoff p).bump.hasCompactSupport

theorem seedAux_localPsi_eq_one_eventually (p : seedAux_PosCoord (F := F))
    {x : ArtinPrimitiveRoots.A1.Spec.Coord F}
    (hx : x ∈ Metric.ball p.1 (seedAux_localCutoff p).bump.rIn) :
    seedAux_localPsi p =ᶠ[𝓝 x] 1 := by
  filter_upwards [(seedAux_localCutoff p).bump.eventuallyEq_one_of_mem_ball hx] with y hy
  simp [seedAux_localPsi, hy]

def seedAux_localizedSeries (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) (s : ℂ)
    (p : seedAux_PosCoord (F := F)) : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ :=
  fun x => ∑' q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ,
    seedAux_rowScalar Γ σ s q * seedAux_cutoffFamily s (seedAux_localHeightFloor p) (seedAux_localPsi p)
      (seedAux_normalizedRows Γ σ q) x

theorem seedAux_localized_family_data
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F)) (s : ℂ)
    (p : seedAux_PosCoord (F := F)) :
    (∀ u ∈ seedAux_rowUnitSet (F := F), ∀ x,
      ContDiffAt ℝ ∞ (Function.uncurry
        (seedAux_cutoffFamily s (seedAux_localHeightFloor p) (seedAux_localPsi p))) (u,x)) ∧
    (∀ u ∈ seedAux_rowUnitSet (F := F),
      tsupport (seedAux_cutoffFamily s (seedAux_localHeightFloor p) (seedAux_localPsi p) u) ⊆
        tsupport (seedAux_localPsi p)) := by
  constructor
  · intro u hu x
    exact seedAux_cutoffFamily_contDiffAt s (seedAux_localHeightFloor p) (seedAux_localHeightFloor_pos p)
      (seedAux_localPsi p) (seedAux_localPsi_contDiff p) u hu x
  · intro u hu
    change tsupport (fun x => seedAux_localPsi p x * seedAux_regularizedKernel s (seedAux_localHeightFloor p) u x) ⊆
      tsupport (seedAux_localPsi p)
    exact tsupport_mul_subset_left

theorem seedAux_localizedSeries_contDiff
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F)) (s : ℂ)
    (hs : 1 / 2 < s.re) (p : seedAux_PosCoord (F := F)) :
    ContDiff ℝ ∞ (seedAux_localizedSeries Γ σ s p) := by
  classical
  rcases seedAux_localized_family_data Γ σ s p with ⟨hF, hsupp⟩
  exact OAI.CubicEisenstein.compact_smooth_family_tsum
    (seedAux_cutoffFamily s (seedAux_localHeightFloor p) (seedAux_localPsi p))
    (seedAux_rowUnitSet (F := F)) (tsupport (seedAux_localPsi p))
    seedAux_rowUnitSet_compact (seedAux_localPsi_hasCompactSupport p) hF hsupp
    (seedAux_normalizedRows Γ σ) (fun q => seedAux_normalizedRows_mem Γ σ q)
    (seedAux_rowScalar Γ σ s) (seedAux_rowScalar_summable Γ σ s hs)

theorem seedAux_localizedDerivativeConstant
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F)) (s : ℂ)
    (hs : 1 / 2 < s.re) (p : seedAux_PosCoord (F := F)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ,
      ∀ x : ArtinPrimitiveRoots.A1.Spec.Coord F,
        ‖iteratedFDeriv ℝ n
          (fun y => seedAux_rowScalar Γ σ s q * seedAux_cutoffFamily s (seedAux_localHeightFloor p)
            (seedAux_localPsi p) (seedAux_normalizedRows Γ σ q) y) x‖ ≤ C * ‖seedAux_rowScalar Γ σ s q‖ := by
  classical
  rcases seedAux_localized_family_data Γ σ s p with ⟨hF, hsupp⟩
  obtain ⟨C, hC, hbound⟩ :=
    OAI.CubicEisenstein.compact_family_derivative_bound
      (seedAux_cutoffFamily s (seedAux_localHeightFloor p) (seedAux_localPsi p))
      (seedAux_rowUnitSet (F := F)) (tsupport (seedAux_localPsi p))
      seedAux_rowUnitSet_compact (seedAux_localPsi_hasCompactSupport p) hF hsupp n
  refine ⟨C, hC, ?_⟩
  intro q x
  let u := seedAux_normalizedRows Γ σ q
  have hu : u ∈ seedAux_rowUnitSet (F := F) := seedAux_normalizedRows_mem Γ σ q
  have hFAt : ContDiffAt ℝ ∞
      (fun y => seedAux_cutoffFamily s (seedAux_localHeightFloor p) (seedAux_localPsi p) u y) x := by
    have hpair : ContDiffAt ℝ ∞
        (fun y : ArtinPrimitiveRoots.A1.Spec.Coord F => (u,y)) x :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (hF u hu x).comp x hpair
  have hFn : ContDiffAt ℝ n
      (fun y => seedAux_cutoffFamily s (seedAux_localHeightFloor p) (seedAux_localPsi p) u y) x :=
    hFAt.of_le (by simp)
  have hderiv :
      iteratedFDeriv ℝ n
        (fun y => seedAux_rowScalar Γ σ s q * seedAux_cutoffFamily s (seedAux_localHeightFloor p)
          (seedAux_localPsi p) u y) x =
        seedAux_rowScalar Γ σ s q • iteratedFDeriv ℝ n
          (fun y => seedAux_cutoffFamily s (seedAux_localHeightFloor p) (seedAux_localPsi p) u y) x := by
    simpa only [smul_eq_mul] using
      (iteratedFDeriv_const_smul_apply' (a := seedAux_rowScalar Γ σ s q) (i := n) (x := x) hFn)
  calc
    ‖iteratedFDeriv ℝ n
        (fun y => seedAux_rowScalar Γ σ s q * seedAux_cutoffFamily s (seedAux_localHeightFloor p)
          (seedAux_localPsi p) u y) x‖ =
        ‖seedAux_rowScalar Γ σ s q‖ *
          ‖iteratedFDeriv ℝ n
            (fun y => seedAux_cutoffFamily s (seedAux_localHeightFloor p) (seedAux_localPsi p) u y) x‖ := by
      rw [hderiv, norm_smul]
    _ ≤ ‖seedAux_rowScalar Γ σ s q‖ * C :=
      mul_le_mul_of_nonneg_left (hbound u hu x) (norm_nonneg _)
    _ = C * ‖seedAux_rowScalar Γ σ s q‖ := by ring

theorem seedAux_localPsi_height_at_one (p : seedAux_PosCoord (F := F))
    (x : ArtinPrimitiveRoots.A1.Spec.Coord F) (hx : seedAux_localPsi p x = 1)
    (w : InfinitePlace F) : seedAux_localHeightFloor p < (x w).2 := by
  have hreal : (seedAux_localCutoff p).bump x = 1 := by
    apply Complex.ofReal_injective
    simpa [seedAux_localPsi] using hx
  have hmem : x ∈ Function.support (seedAux_localCutoff p).bump := by
    simp [Function.mem_support, hreal]
  exact seedAux_localCutoff_supportAbove p x (subset_closure hmem) w

theorem seedAux_localTerm_eq_weighted
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F)) (s : ℂ)
    (p : seedAux_PosCoord (F := F)) (x : ArtinPrimitiveRoots.A1.Spec.Coord F)
    (hψ : seedAux_localPsi p x = 1) (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) :
    ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s (ArtinPrimitiveRoots.A1.Spec.ptX F x) q =
      seedAux_rowScalar Γ σ s q * seedAux_cutoffFamily s (seedAux_localHeightFloor p) (seedAux_localPsi p)
        (seedAux_normalizedRows Γ σ q) x := by
  have hpos : x ∈ ArtinPrimitiveRoots.A1.Spec.posSet F := by
    intro w
    exact lt_trans (seedAux_localHeightFloor_pos p) (seedAux_localPsi_height_at_one p x hψ w)
  have hdelta : ∀ w, seedAux_localHeightFloor p ≤ (x w).2 := fun w =>
    (seedAux_localPsi_height_at_one p x hψ w).le
  rw [seedAux_term_eq_rowScalar_regularized Γ σ s q x hpos
    (seedAux_localHeightFloor p) (seedAux_localHeightFloor_pos p) hdelta]
  simp [seedAux_cutoffFamily, hψ]

theorem seedAux_localTerm_eventually_eq_weighted
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F)) (s : ℂ)
    (p : seedAux_PosCoord (F := F)) (x : ArtinPrimitiveRoots.A1.Spec.Coord F)
    (hx : x ∈ Metric.ball p.1 (seedAux_localCutoff p).bump.rIn)
    (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) :
    (fun y => ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s
      (ArtinPrimitiveRoots.A1.Spec.ptX F y) q) =ᶠ[𝓝 x]
      (fun y => seedAux_rowScalar Γ σ s q * seedAux_cutoffFamily s (seedAux_localHeightFloor p) (seedAux_localPsi p)
        (seedAux_normalizedRows Γ σ q) y) := by
  filter_upwards [seedAux_localPsi_eq_one_eventually p hx] with y hψ
  exact seedAux_localTerm_eq_weighted Γ σ s p y hψ q

theorem seedAux_eisSeries_local_eventually_eq
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F)) (s : ℂ)
    (p : seedAux_PosCoord (F := F)) :
    (fun x => ArtinPrimitiveRoots.A1.Spec.eisSeries F Γ σ s
      (ArtinPrimitiveRoots.A1.Spec.ptX F x)) =ᶠ[𝓝 p.1] seedAux_localizedSeries Γ σ s p := by
  have hx : p.1 ∈ Metric.ball p.1 (seedAux_localCutoff p).bump.rIn :=
    Metric.mem_ball_self (seedAux_localCutoff p).bump.rIn_pos
  filter_upwards [seedAux_localPsi_eq_one_eventually p hx] with x hψ
  have hpos : x ∈ ArtinPrimitiveRoots.A1.Spec.posSet F := by
    intro w
    exact lt_trans (seedAux_localHeightFloor_pos p) (seedAux_localPsi_height_at_one p x hψ w)
  have hdelta : ∀ w, seedAux_localHeightFloor p ≤ (x w).2 := fun w =>
    (seedAux_localPsi_height_at_one p x hψ w).le
  change (∑' q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ,
      ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s
        (ArtinPrimitiveRoots.A1.Spec.ptX F x) q) =
    (∑' q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ,
      seedAux_rowScalar Γ σ s q * seedAux_cutoffFamily s (seedAux_localHeightFloor p) (seedAux_localPsi p)
        (seedAux_normalizedRows Γ σ q) x)
  apply tsum_congr
  intro q
  exact seedAux_localTerm_eq_weighted Γ σ s p x hψ q

theorem seedAux_eisSeries_contDiffAt
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F)) (s : ℂ)
    (hs : 1 / 2 < s.re) (p : seedAux_PosCoord (F := F)) :
    ContDiffAt ℝ ∞
      (fun x => ArtinPrimitiveRoots.A1.Spec.eisSeries F Γ σ s
        (ArtinPrimitiveRoots.A1.Spec.ptX F x)) p.1 := by
  exact (seedAux_localizedSeries_contDiff Γ σ s hs p).contDiffAt.congr_of_eventuallyEq
    (seedAux_eisSeries_local_eventually_eq Γ σ s p)



end ArtinPrimitiveRoots.Proofs.spec_seed_p
