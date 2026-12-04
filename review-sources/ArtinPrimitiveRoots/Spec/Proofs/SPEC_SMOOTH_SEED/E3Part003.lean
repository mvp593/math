import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part002

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem seedAux_term_eq_rowScalar_regularized
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F)) (s : ℂ)
    (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ)
    (p : ArtinPrimitiveRoots.A1.Spec.Coord F) (hp : p ∈ ArtinPrimitiveRoots.A1.Spec.posSet F)
    (δ : ℝ) (hδ : 0 < δ) (hδy : ∀ w, δ ≤ (p w).2) :
    ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s (ArtinPrimitiveRoots.A1.Spec.ptX F p) q =
      seedAux_rowScalar Γ σ s q * seedAux_regularizedKernel s δ (seedAux_normalizedRows Γ σ q) p := by
  let g := σ⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F ((q.out : Γ) : SL(2,𝓞 F))
  let x : InfinitePlace F → ℂ := fun w => (p w).1
  let y : InfinitePlace F → ℝ := fun w => (p w).2
  have hy : ∀ w, 0 < y w := fun w => hp w
  have hpt : ArtinPrimitiveRoots.A1.Spec.ptX' F x y =
      ArtinPrimitiveRoots.A1.Spec.ptX F p := by
    funext w
    rfl
  have haction : ArtinPrimitiveRoots.A1.Spec.normHeight F
      (g • ArtinPrimitiveRoots.A1.Spec.ptX F p) =
      ∏ w : InfinitePlace F, y w / seedAux_localDenominator Γ σ q p w := by
    have hG := (ArtinPrimitiveRoots.A1.Spec.G2_x_action (F := F)).1 g x y hy
    calc
      ArtinPrimitiveRoots.A1.Spec.normHeight F (g • ArtinPrimitiveRoots.A1.Spec.ptX F p) =
          ArtinPrimitiveRoots.A1.Spec.normHeight F (g • ArtinPrimitiveRoots.A1.Spec.ptX' F x y) := by
            rw [hpt]
      _ = ∏ w : InfinitePlace F, y w /
          (Complex.normSq (w.embedding (g 1 0) * x w + w.embedding (g 1 1)) +
            Complex.normSq (w.embedding (g 1 0)) * y w ^ 2) := hG
      _ = ∏ w : InfinitePlace F, y w / seedAux_localDenominator Γ σ q p w := by
            apply Finset.prod_congr rfl
            intro w hw
            simp [g, x, y, seedAux_localDenominator, seedAux_botRow,
              ArtinPrimitiveRoots.A1.Spec.bottomRow]
  have hact : σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ArtinPrimitiveRoots.A1.Spec.ptX F p) =
      g • ArtinPrimitiveRoots.A1.Spec.ptX F p := by
    change σ⁻¹ • ((ArtinPrimitiveRoots.A1.Spec.toSLF F
      ((q.out : Γ) : SL(2,𝓞 F))) • ArtinPrimitiveRoots.A1.Spec.ptX F p) = _
    simpa [g] using
      smul_smul σ⁻¹ (ArtinPrimitiveRoots.A1.Spec.toSLF F
        ((q.out : Γ) : SL(2,𝓞 F))) (ArtinPrimitiveRoots.A1.Spec.ptX F p)
  have hpos (w : InfinitePlace F) : 0 < y w / seedAux_localDenominator Γ σ q p w :=
    div_pos (hy w) (seedAux_localDenominator_pos Γ σ q p hp w)
  have hcpow := seedAux_ofReal_cpow_finset_prod (Finset.univ : Finset (InfinitePlace F))
    (fun w => y w / seedAux_localDenominator Γ σ q p w) (1 + 2 * s)
    (fun w hw => (hpos w).le)
  have hrpos (w : InfinitePlace F) :
      0 < ArtinPrimitiveRoots.A1.Spec.rowNorm F (seedAux_botRow Γ σ q) w :=
    seedAux_rowNorm_pos _ (seedAux_botRow_ne_zero Γ σ q) w
  have hrowProdPower :
      (∏ w : InfinitePlace F,
        ((ArtinPrimitiveRoots.A1.Spec.rowNorm F (seedAux_botRow Γ σ q) w) ^ 2)⁻¹) =
        ((seedAux_rowProduct Γ σ q) ^ 2)⁻¹ := by
    rw [Finset.prod_inv_distrib, Finset.prod_pow]
    rfl
  have hscalarProd :
      (∏ w : InfinitePlace F,
        ((((ArtinPrimitiveRoots.A1.Spec.rowNorm F (seedAux_botRow Γ σ q) w) ^ 2)⁻¹ : ℝ) : ℂ) ^
          (1 + 2 * s)) = seedAux_rowScalar Γ σ s q := by
    calc
      _ = (((∏ w : InfinitePlace F,
            ((ArtinPrimitiveRoots.A1.Spec.rowNorm F (seedAux_botRow Γ σ q) w) ^ 2)⁻¹ : ℝ) : ℂ) ^
              (1 + 2 * s)) := by
        symm
        exact seedAux_ofReal_cpow_finset_prod (Finset.univ : Finset (InfinitePlace F))
          (fun w => ((ArtinPrimitiveRoots.A1.Spec.rowNorm F (seedAux_botRow Γ σ q) w) ^ 2)⁻¹)
          (1 + 2 * s) (fun w hw => inv_nonneg.mpr (sq_nonneg _))
      _ = seedAux_rowScalar Γ σ s q := by rw [hrowProdPower]; rfl
  unfold ArtinPrimitiveRoots.A1.Spec.eisTerm
  rw [hact, haction, Complex.ofReal_prod]
  calc
    (∏ w : InfinitePlace F, ((y w / seedAux_localDenominator Γ σ q p w : ℝ) : ℂ)) ^
        (1 + 2 * s) =
      ∏ w : InfinitePlace F,
        ((y w / seedAux_localDenominator Γ σ q p w : ℝ) : ℂ) ^ (1 + 2 * s) := by
      simpa using hcpow
    _ = ∏ w : InfinitePlace F,
        ((((ArtinPrimitiveRoots.A1.Spec.rowNorm F (seedAux_botRow Γ σ q) w) ^ 2)⁻¹ : ℝ) : ℂ) ^
            (1 + 2 * s) *
          OAI.CubicEisenstein.regularRowKernel (1 + 2 * s) δ
            (seedAux_normalizedRows Γ σ q w) (seedAux_spatialOfCoord (p w)) := by
      apply Finset.prod_congr rfl
      intro w hw
      exact seedAux_rowFactor_eq_regularizedKernel Γ σ s q p hp w δ hδ (hδy w)
    _ = (∏ w : InfinitePlace F,
          ((((ArtinPrimitiveRoots.A1.Spec.rowNorm F (seedAux_botRow Γ σ q) w) ^ 2)⁻¹ : ℝ) : ℂ) ^
            (1 + 2 * s)) *
        seedAux_regularizedKernel s δ (seedAux_normalizedRows Γ σ q) p := by
      rw [Finset.prod_mul_distrib]
      rfl
    _ = seedAux_rowScalar Γ σ s q * seedAux_regularizedKernel s δ (seedAux_normalizedRows Γ σ q) p := by
      rw [← hscalarProd]

abbrev seedAux_PosCoord := {p : ArtinPrimitiveRoots.A1.Spec.Coord F //
  p ∈ ArtinPrimitiveRoots.A1.Spec.posSet F}

def seedAux_localHeightFloor (p : seedAux_PosCoord (F := F)) : ℝ :=
  (2 * ∑ w : InfinitePlace F, ((p.1 w).2)⁻¹)⁻¹

theorem seedAux_localHeightFloor_pos (p : seedAux_PosCoord (F := F)) :
    0 < seedAux_localHeightFloor p := by
  classical
  have hsum : 0 < ∑ w : InfinitePlace F, ((p.1 w).2)⁻¹ := by
    apply Finset.sum_pos
    · intro w hw
      exact inv_pos.mpr (p.2 w)
    · exact Finset.univ_nonempty
  exact inv_pos.mpr (mul_pos (by norm_num) hsum)

theorem seedAux_localHeightFloor_lt (p : seedAux_PosCoord (F := F)) (w : InfinitePlace F) :
    seedAux_localHeightFloor p < (p.1 w).2 := by
  classical
  let S : ℝ := ∑ v : InfinitePlace F, ((p.1 v).2)⁻¹
  have hS : 0 < S := by
    dsimp [S]
    apply Finset.sum_pos
    · intro v hv
      exact inv_pos.mpr (p.2 v)
    · exact Finset.univ_nonempty
  have hsingle : ((p.1 w).2)⁻¹ ≤ S := by
    dsimp [S]
    exact Finset.single_le_sum
      (fun v hv => inv_nonneg.mpr (le_of_lt (p.2 v))) (Finset.mem_univ w)
  have hmul : 1 ≤ S * (p.1 w).2 := by
    have h := mul_le_mul_of_nonneg_left hsingle (le_of_lt (p.2 w))
    have hcancel : (p.1 w).2 * ((p.1 w).2)⁻¹ = 1 := by
      field_simp [ne_of_gt (p.2 w)]
    calc
      1 = (p.1 w).2 * ((p.1 w).2)⁻¹ := hcancel.symm
      _ ≤ (p.1 w).2 * S := h
      _ = S * (p.1 w).2 := by ring
  have hSinv : S⁻¹ ≤ (p.1 w).2 :=
    (inv_le_iff_one_le_mul₀' hS).2 hmul
  have hstrict : (2 * S)⁻¹ < S⁻¹ := by
    have htwice : S < 2 * S := by nlinarith
    simpa [one_div] using one_div_lt_one_div_of_lt hS htwice
  exact lt_of_lt_of_le (by simpa [seedAux_localHeightFloor, S] using hstrict) hSinv

def seedAux_localHeightAbove (δ : ℝ) : Set (ArtinPrimitiveRoots.A1.Spec.Coord F) :=
  {p | ∀ w : InfinitePlace F, δ < (p w).2}

theorem seedAux_localHeightAbove_open (δ : ℝ) : IsOpen (seedAux_localHeightAbove (F := F) δ) := by
  rw [seedAux_localHeightAbove, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun w => by
    have hc : Continuous (fun p : ArtinPrimitiveRoots.A1.Spec.Coord F => (p w).2) :=
      continuous_snd.comp (continuous_apply w)
    exact isOpen_lt continuous_const hc

structure seedAux_LocalCutoff (p : seedAux_PosCoord (F := F)) where
  bump : ContDiffBump p.1
  supportAbove : ∀ x ∈ tsupport bump, ∀ w : InfinitePlace F,
    seedAux_localHeightFloor p < (x w).2

theorem seedAux_localCutoff_exists (p : seedAux_PosCoord (F := F)) : Nonempty (seedAux_LocalCutoff p) := by
  classical
  let δ := seedAux_localHeightFloor p
  obtain ⟨ε, hε, hball⟩ := (Metric.isOpen_iff.mp (seedAux_localHeightAbove_open (F := F) δ))
    p.1 (fun w => seedAux_localHeightFloor_lt p w)
  let χ : ContDiffBump p.1 := ⟨ε / 2, 3 * ε / 4, by positivity, by nlinarith⟩
  have hrOut : χ.rOut < ε := by dsimp [χ]; nlinarith
  refine ⟨⟨χ, ?_⟩⟩
  intro x hx w
  have hxClosed : x ∈ Metric.closedBall p.1 χ.rOut := by
    simpa [χ.tsupport_eq] using hx
  have hdist : dist x p.1 ≤ χ.rOut := Metric.mem_closedBall.mp hxClosed
  have hxBall : x ∈ Metric.ball p.1 ε :=
    Metric.mem_ball.mpr (lt_of_le_of_lt hdist hrOut)
  exact hball hxBall w

noncomputable def seedAux_localCutoff (p : seedAux_PosCoord (F := F)) : seedAux_LocalCutoff p :=
  Classical.choice (seedAux_localCutoff_exists p)

theorem seedAux_localCutoff_supportAbove (p : seedAux_PosCoord (F := F))
    (x : ArtinPrimitiveRoots.A1.Spec.Coord F) (hx : x ∈ tsupport (seedAux_localCutoff p).bump)
    (w : InfinitePlace F) : seedAux_localHeightFloor p < (x w).2 :=
  (seedAux_localCutoff p).supportAbove x hx w

def seedAux_localPsi (p : seedAux_PosCoord (F := F))
    (x : ArtinPrimitiveRoots.A1.Spec.Coord F) : ℂ :=
  ((seedAux_localCutoff p).bump x : ℝ)



end ArtinPrimitiveRoots.Proofs.spec_seed_p
