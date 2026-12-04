import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part001

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem seedAux_cutoffFamily_contDiffAt
    (s : ℂ) (δ : ℝ) (hδ : 0 < δ) (ψ : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ)
    (hψ : ContDiff ℝ ∞ ψ) (u : seedAux_RowFamily (F := F)) (hu : u ∈ seedAux_rowUnitSet (F := F))
    (p : ArtinPrimitiveRoots.A1.Spec.Coord F) :
    ContDiffAt ℝ ∞ (Function.uncurry (seedAux_cutoffFamily s δ ψ)) (u,p) := by
  classical
  have hrow (w : InfinitePlace F) : u w ≠ 0 := by
    intro h
    have hu' : OAI.CubicEisenstein.rowEnergy (u w) = 1 := hu w (Set.mem_univ w)
    simp [h, OAI.CubicEisenstein.rowEnergy] at hu'
  have hrowSmooth (w : InfinitePlace F) :
      ContDiffAt ℝ ∞
        (fun z : seedAux_RowFamily (F := F) × ArtinPrimitiveRoots.A1.Spec.Coord F =>
          OAI.CubicEisenstein.regularRowKernel (1 + 2 * s) δ (z.1 w)
            (seedAux_spatialOfCoord (z.2 w))) (u,p) := by
    have huEval : ContDiff ℝ ∞
        (fun z : seedAux_RowFamily (F := F) × ArtinPrimitiveRoots.A1.Spec.Coord F => z.1 w) := by
      exact (contDiff_apply ℝ (Fin 2 → ℂ) w).comp contDiff_fst
    have hpEval : ContDiff ℝ ∞
        (fun z : seedAux_RowFamily (F := F) × ArtinPrimitiveRoots.A1.Spec.Coord F =>
          seedAux_spatialOfCoord (z.2 w)) := by
      exact seedAux_spatialOfCoord_contDiff.comp
        ((contDiff_apply ℝ (ℂ × ℝ) w).comp contDiff_snd)
    have huAt := huEval.contDiffAt (x := (u,p))
    have hpAt := hpEval.contDiffAt (x := (u,p))
    have hinput : ContDiffAt ℝ ∞
        (fun z : seedAux_RowFamily (F := F) × ArtinPrimitiveRoots.A1.Spec.Coord F =>
          (z.1 w, seedAux_spatialOfCoord (z.2 w))) (u,p) :=
      huAt.prodMk hpAt
    have hkernel : ContDiffAt ℝ ∞
        (Function.uncurry (OAI.CubicEisenstein.regularRowKernel (1 + 2 * s) δ))
        (u w, seedAux_spatialOfCoord (p w)) :=
      OAI.CubicEisenstein.regularRowKernel_contDiffAt (1 + 2 * s) δ hδ
        (u w) (hrow w) (seedAux_spatialOfCoord (p w))
    convert hkernel.comp (u,p) hinput using 1 <;> rfl
  have hprod : ContDiffAt ℝ ∞ (fun z : seedAux_RowFamily (F := F) ×
      ArtinPrimitiveRoots.A1.Spec.Coord F =>
      ∏ w : InfinitePlace F, OAI.CubicEisenstein.regularRowKernel (1 + 2 * s) δ
          (z.1 w) (seedAux_spatialOfCoord (z.2 w))) (u,p) := by
    simpa only [Finset.prod_apply] using
      contDiffAt_prod (t := Finset.univ) (fun w hw => hrowSmooth w)
  have hψ' : ContDiffAt ℝ ∞ (fun z : seedAux_RowFamily (F := F) ×
      ArtinPrimitiveRoots.A1.Spec.Coord F => ψ z.2) (u,p) :=
    hψ.contDiffAt.comp (u,p) contDiffAt_snd
  exact hψ'.mul hprod

theorem seedAux_ofReal_cpow_finset_prod {ι : Type*} (t : Finset ι) (f : ι → ℝ)
    (a : ℂ) (hf : ∀ i ∈ t, 0 ≤ f i) :
    (((∏ i ∈ t, f i : ℝ) : ℂ) ^ a) =
      ∏ i ∈ t, ((f i : ℝ) : ℂ) ^ a := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
      have hft : ∀ j ∈ t, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hfi : 0 ≤ f i := hf i (Finset.mem_insert_self _ _)
      rw [Finset.prod_insert hi, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hfi
          (Finset.prod_nonneg fun j hj => hft j hj) a,
        ih hft]
      simp [Finset.prod_insert, hi]

theorem seedAux_embeddedRow_energy (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) (w : InfinitePlace F) :
    OAI.CubicEisenstein.rowEnergy (seedAux_embeddedRow Γ σ q w) =
      (ArtinPrimitiveRoots.A1.Spec.rowNorm F (seedAux_botRow Γ σ q) w) ^ 2 := by
  unfold ArtinPrimitiveRoots.A1.Spec.rowNorm
  rw [Real.sq_sqrt]
  · simp [OAI.CubicEisenstein.rowEnergy, seedAux_embeddedRow, Complex.normSq_eq_norm_sq]
  · exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

def seedAux_localDenominator (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ)
    (p : ArtinPrimitiveRoots.A1.Spec.Coord F) (w : InfinitePlace F) : ℝ :=
  Complex.normSq (w.embedding (seedAux_botRow Γ σ q).1 * (p w).1 +
      w.embedding (seedAux_botRow Γ σ q).2) +
    Complex.normSq (w.embedding (seedAux_botRow Γ σ q).1) * (p w).2 ^ 2

theorem seedAux_localDenominator_pos (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ)
    (p : ArtinPrimitiveRoots.A1.Spec.Coord F) (hp : p ∈ ArtinPrimitiveRoots.A1.Spec.posSet F)
    (w : InfinitePlace F) : 0 < seedAux_localDenominator Γ σ q p w := by
  have hv : seedAux_botRow Γ σ q ≠ (0, 0) := by
    exact seedAux_botRow_ne_zero Γ σ q
  have he : w.embedding (seedAux_botRow Γ σ q).1 ≠ 0 ∨
      w.embedding (seedAux_botRow Γ σ q).2 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (Prod.ext (w.embedding.injective (by simpa using h.1))
      (w.embedding.injective (by simpa using h.2)))
  rcases he with hc | hd
  · exact lt_of_lt_of_le
      (mul_pos (Complex.normSq_pos.mpr hc) (sq_pos_of_pos (hp w)))
      (le_add_of_nonneg_left (Complex.normSq_nonneg _))
  · by_cases hc0 : w.embedding (seedAux_botRow Γ σ q).1 = 0
    · have hfirst : 0 < Complex.normSq
          (w.embedding (seedAux_botRow Γ σ q).1 * (p w).1 + w.embedding (seedAux_botRow Γ σ q).2) := by
        rw [hc0, zero_mul, zero_add]
        exact Complex.normSq_pos.mpr hd
      exact lt_of_lt_of_le hfirst
        (le_add_of_nonneg_right
          (mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)))
    · exact lt_of_lt_of_le
        (mul_pos (Complex.normSq_pos.mpr hc0) (sq_pos_of_pos (hp w)))
        (le_add_of_nonneg_left (Complex.normSq_nonneg _))

theorem seedAux_rowFactor_eq_regularizedKernel
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F)) (s : ℂ)
    (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ)
    (p : ArtinPrimitiveRoots.A1.Spec.Coord F) (hp : p ∈ ArtinPrimitiveRoots.A1.Spec.posSet F)
    (w : InfinitePlace F) (δ : ℝ) (hδ : 0 < δ) (hδy : δ ≤ (p w).2) :
    (((((p w).2 / seedAux_localDenominator Γ σ q p w : ℝ) : ℂ) ^ (1 + 2 * s)) =
      ((((ArtinPrimitiveRoots.A1.Spec.rowNorm F (seedAux_botRow Γ σ q) w) ^ 2)⁻¹ : ℝ) : ℂ) ^
          (1 + 2 * s) *
        OAI.CubicEisenstein.regularRowKernel (1 + 2 * s) δ
          (seedAux_normalizedRows Γ σ q w) (seedAux_spatialOfCoord (p w))) := by
  let u := seedAux_embeddedRow Γ σ q w
  let ur := seedAux_normalizedRows Γ σ q w
  let r := ArtinPrimitiveRoots.A1.Spec.rowNorm F (seedAux_botRow Γ σ q) w
  let y := (p w).2
  let x := (p w).1
  have hu : u ≠ 0 := by
    intro h
    have hv : seedAux_botRow Γ σ q = (0, 0) := by
      apply Prod.ext
      · apply w.embedding.injective
        simpa [u, seedAux_embeddedRow] using congrFun h 0
      · apply w.embedding.injective
        simpa [u, seedAux_embeddedRow] using congrFun h 1
    exact seedAux_botRow_ne_zero Γ σ q hv
  have hr : 0 < r := seedAux_rowNorm_pos _ (seedAux_botRow_ne_zero Γ σ q) w
  have hyr : 0 < y := hp w
  have hQ : 0 < seedAux_localDenominator Γ σ q p w := seedAux_localDenominator_pos Γ σ q p hp w
  have hQn : 0 < OAI.CubicEisenstein.heightDenominator x y ur := by
    exact OAI.CubicEisenstein.heightDenominator_pos
      x y hyr ur
      (OAI.CubicEisenstein.rowEnergy_unit_ne_zero ur
        (seedAux_normalizedRows_mem Γ σ q w (Set.mem_univ w)))
  have henergy : OAI.CubicEisenstein.rowEnergy u = r ^ 2 := by
    simpa [u, r] using seedAux_embeddedRow_energy Γ σ q w
  have hQorig : OAI.CubicEisenstein.heightDenominator x y u =
      seedAux_localDenominator Γ σ q p w := by
    simp [OAI.CubicEisenstein.heightDenominator, seedAux_localDenominator,
      x, y, u, seedAux_embeddedRow, ← Complex.normSq_eq_norm_sq]
  have hQscale : OAI.CubicEisenstein.heightDenominator x y ur =
      seedAux_localDenominator Γ σ q p w / r ^ 2 := by
    calc
      OAI.CubicEisenstein.heightDenominator x y ur =
          OAI.CubicEisenstein.heightDenominator x y u /
            OAI.CubicEisenstein.rowEnergy u := by
        simpa [ur, seedAux_normalizedRows] using
          OAI.CubicEisenstein.heightDenominator_normalized x y u
      _ = seedAux_localDenominator Γ σ q p w / r ^ 2 := by rw [hQorig, henergy]
  have hratio : y / seedAux_localDenominator Γ σ q p w = ((r ^ 2)⁻¹) *
      (y / OAI.CubicEisenstein.heightDenominator x y ur) := by
    rw [hQscale]
    field_simp [ne_of_gt hr, ne_of_gt hQ, ne_of_gt hQn]
  let ratioNorm : ℝ := (r ^ 2)⁻¹ *
    (y / OAI.CubicEisenstein.heightDenominator x y ur)
  have hcast : ((y / seedAux_localDenominator Γ σ q p w : ℝ) : ℂ) =
      (ratioNorm : ℂ) := by
    simpa [ratioNorm] using congrArg Complex.ofReal hratio
  have hpow : (((y / seedAux_localDenominator Γ σ q p w : ℝ) : ℂ) ^ (1 + 2 * s)) =
      ((((r ^ 2)⁻¹ : ℝ) : ℂ) ^ (1 + 2 * s)) *
        (((y / OAI.CubicEisenstein.heightDenominator x y ur : ℝ) : ℂ) ^ (1 + 2 * s)) := by
    calc
      (((y / seedAux_localDenominator Γ σ q p w : ℝ) : ℂ) ^ (1 + 2 * s)) =
          (ratioNorm : ℂ) ^ (1 + 2 * s) :=
          congrArg (fun z : ℂ => z ^ (1 + 2 * s)) hcast
      _ = ((((r ^ 2)⁻¹ : ℝ) : ℂ) ^ (1 + 2 * s)) *
          (((y / OAI.CubicEisenstein.heightDenominator x y ur : ℝ) : ℂ) ^ (1 + 2 * s)) := by
          simpa [ratioNorm, Complex.ofReal_mul] using
            (Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr (sq_nonneg r))
              (div_nonneg hyr.le hQn.le) (1 + 2 * s))
  have hreg : OAI.CubicEisenstein.regularRowKernel (1 + 2 * s) δ ur
      (seedAux_spatialOfCoord (p w)) =
      (((y / OAI.CubicEisenstein.heightDenominator x y ur : ℝ) : ℂ) ^ (1 + 2 * s)) := by
    have hhor : OAI.CubicEisenstein.spatialHorizontal (seedAux_spatialOfCoord (p w)) = x := by
      apply Complex.ext <;> simp [OAI.CubicEisenstein.spatialHorizontal, seedAux_spatialOfCoord, x]
    unfold OAI.CubicEisenstein.regularRowKernel
    rw [OAI.CubicEisenstein.regularSpatialHeight_eq δ hδ (seedAux_spatialOfCoord (p w))]
    · rw [hhor]
      exact OAI.CubicEisenstein.logRatioPower_eq_cpow (1 + 2 * s) hyr hQn
    · simpa [seedAux_spatialOfCoord, y] using hδy
  simpa [r, y, ur, seedAux_normalizedRows] using (calc
    (((y / seedAux_localDenominator Γ σ q p w : ℝ) : ℂ) ^ (1 + 2 * s)) =
        ((((r ^ 2)⁻¹ : ℝ) : ℂ) ^ (1 + 2 * s)) *
          (((y / OAI.CubicEisenstein.heightDenominator x y ur : ℝ) : ℂ) ^ (1 + 2 * s)) := hpow
    _ = ((((r ^ 2)⁻¹ : ℝ) : ℂ) ^ (1 + 2 * s)) *
          OAI.CubicEisenstein.regularRowKernel (1 + 2 * s) δ ur
            (seedAux_spatialOfCoord (p w)) := by rw [hreg])



end ArtinPrimitiveRoots.Proofs.spec_seed_p
