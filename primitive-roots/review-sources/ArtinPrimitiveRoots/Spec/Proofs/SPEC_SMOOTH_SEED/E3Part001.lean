import ArtinPrimitiveRoots.Spec.EnergyPart17
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Complex.CauchyIntegral
import OAI.NumberTheory.DirichletL.Eisenstein.SeedHeight
import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E5

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

lemma seedAux_rowNorm_pos (v : F × F) (hv : v ≠ (0, 0)) (w : InfinitePlace F) :
    0 < ArtinPrimitiveRoots.A1.Spec.rowNorm F v w := by
  have hentry : w.embedding v.1 ≠ 0 ∨ w.embedding v.2 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (Prod.ext (w.embedding.injective (by simpa using h.1))
      (w.embedding.injective (by simpa using h.2)))
  unfold ArtinPrimitiveRoots.A1.Spec.rowNorm
  rw [Real.sqrt_pos]
  rcases hentry with hc | hd
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hc) (Complex.normSq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr hd)

lemma seedAux_rowPower_summable (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) (α : ℝ) (hα : 4 < α) :
    Summable (fun q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ =>
      (∏ w : InfinitePlace F, ArtinPrimitiveRoots.A1.Spec.rowNorm F
        (ArtinPrimitiveRoots.A1.Spec.bottomRow F
          (σ⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F
            ((q.out : Γ) : SL(2,𝓞 F)))) w) ^ (-α)) := by
  let v : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ → F × F := fun q =>
    ArtinPrimitiveRoots.A1.Spec.bottomRow F
      (σ⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F ((q.out : Γ) : SL(2,𝓞 F)))
  let P : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ → ℝ := fun q =>
    ∏ w : InfinitePlace F, ArtinPrimitiveRoots.A1.Spec.rowNorm F (v q) w
  obtain ⟨D, hD, hrows⟩ := ArtinPrimitiveRoots.A1.Spec.E1_eis_def.2 Γ σ (1 : SL(2,F))
  rcases hrows with ⟨hprop, huniq⟩
  have hprops (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) :
      v q ≠ (0, 0) ∧
        ArtinPrimitiveRoots.A1.Spec.HasDenominatorBound F D (v q).1 ∧
        ArtinPrimitiveRoots.A1.Spec.HasDenominatorBound F D (v q).2 := by
    simpa [v] using hprop q
  have huniqV : ∀ q q', (∃ ε : (𝓞 F)ˣ,
      v q = ((algebraMap (𝓞 F) F (ε : 𝓞 F)) * (v q').1,
        (algebraMap (𝓞 F) F (ε : 𝓞 F)) * (v q').2)) → q = q' := by
    intro q q' h
    apply huniq q q'
    simpa [v, ArtinPrimitiveRoots.A1.Spec.unitAssociatedRows] using h
  have hsum := ArtinPrimitiveRoots.A1.Spec.R5_lattice_sums D hD α hα v
    (fun q => ⟨(hprops q).2.1, (hprops q).2.2⟩)
    (fun q => (hprops q).1) huniqV
  have hrowpos (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) (w : InfinitePlace F) :
      0 < ArtinPrimitiveRoots.A1.Spec.rowNorm F (v q) w := seedAux_rowNorm_pos (v q) (hprops q).1 w
  have hprod (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) :
      (P q) ^ (-α) = ∏ w : InfinitePlace F,
        (ArtinPrimitiveRoots.A1.Spec.rowNorm F (v q) w) ^ (-α) := by
    dsimp [P]
    rw [Real.finsetProd_rpow Finset.univ
      (fun w : InfinitePlace F => ArtinPrimitiveRoots.A1.Spec.rowNorm F (v q) w)
      (fun w hw => (hrowpos q w).le) (-α)]
  have hsumP : Summable (fun q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ => (P q) ^ (-α)) := by
    exact hsum.congr fun q => (hprod q).symm
  simpa [P, v] using hsumP

abbrev seedAux_RowFamily := InfinitePlace F → Fin 2 → ℂ

def seedAux_rowUnitSet : Set (seedAux_RowFamily (F := F)) :=
  Set.pi Set.univ (fun _ : InfinitePlace F =>
    {u : Fin 2 → ℂ | OAI.CubicEisenstein.rowEnergy u = 1})

theorem seedAux_rowUnitSet_compact : IsCompact (seedAux_rowUnitSet (F := F)) := by
  exact isCompact_univ_pi
    (fun _ : InfinitePlace F => OAI.CubicEisenstein.rowEnergy_unit_isCompact)

def seedAux_botRow (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) : F × F :=
  ArtinPrimitiveRoots.A1.Spec.bottomRow F
    (σ⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F ((q.out : Γ) : SL(2,𝓞 F)))

theorem seedAux_botRow_ne_zero (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) :
    seedAux_botRow Γ σ q ≠ (0, 0) := by
  intro h
  have hg : (σ⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F
      ((q.out : Γ) : SL(2,𝓞 F))) 1 0 = 0 := congrArg Prod.fst h
  have hg' : (σ⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F
      ((q.out : Γ) : SL(2,𝓞 F))) 1 1 = 0 := congrArg Prod.snd h
  have hdet := (σ⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F
    ((q.out : Γ) : SL(2,𝓞 F))).property
  rw [Matrix.det_fin_two] at hdet
  simp [hg, hg'] at hdet

def seedAux_embeddedRow (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) (w : InfinitePlace F) : Fin 2 → ℂ :=
  ![w.embedding (seedAux_botRow Γ σ q).1, w.embedding (seedAux_botRow Γ σ q).2]

def seedAux_normalizedRows (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) : seedAux_RowFamily (F := F) :=
  fun w => OAI.CubicEisenstein.normalizedComplexRow (seedAux_embeddedRow Γ σ q w)

theorem seedAux_normalizedRows_mem (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) :
    seedAux_normalizedRows Γ σ q ∈ seedAux_rowUnitSet (F := F) := by
  intro w hw
  apply OAI.CubicEisenstein.normalizedComplexRow_energy
  intro h
  have hv : seedAux_botRow Γ σ q = (0, 0) := by
    apply Prod.ext
    · apply w.embedding.injective
      simpa [seedAux_embeddedRow] using congrFun h 0
    · apply w.embedding.injective
      simpa [seedAux_embeddedRow] using congrFun h 1
  have hg : (σ⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F ((q.out : Γ) : SL(2,𝓞 F))) 1 0 = 0 :=
    congrArg Prod.fst hv
  have hg' : (σ⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F ((q.out : Γ) : SL(2,𝓞 F))) 1 1 = 0 :=
    congrArg Prod.snd hv
  have hdet := (σ⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F
    ((q.out : Γ) : SL(2,𝓞 F))).property
  rw [Matrix.det_fin_two] at hdet
  simp [hg, hg'] at hdet

def seedAux_rowProduct (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) : ℝ :=
  ∏ w : InfinitePlace F,
    ArtinPrimitiveRoots.A1.Spec.rowNorm F (seedAux_botRow Γ σ q) w

theorem seedAux_rowProduct_pos (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) :
    0 < seedAux_rowProduct Γ σ q := by
  apply Finset.prod_pos
  intro w hw
  exact seedAux_rowNorm_pos _ (seedAux_botRow_ne_zero Γ σ q) w

def seedAux_rowScalar (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) (s : ℂ)
    (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) : ℂ :=
  ((((seedAux_rowProduct Γ σ q) ^ 2)⁻¹ : ℝ) : ℂ) ^ (1 + 2 * s)

theorem seedAux_rowScalar_norm (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) (s : ℂ) (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) :
    ‖seedAux_rowScalar Γ σ s q‖ = (seedAux_rowProduct Γ σ q) ^ (-2 * (1 + 2 * s.re)) := by
  have hP : 0 < seedAux_rowProduct Γ σ q := seedAux_rowProduct_pos Γ σ q
  have hbase : 0 < ((seedAux_rowProduct Γ σ q) ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hP)
  unfold seedAux_rowScalar
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hbase]
  have hre : (1 + 2 * s).re = 1 + 2 * s.re := by simp
  rw [hre]
  calc
    (((seedAux_rowProduct Γ σ q) ^ 2)⁻¹) ^ (1 + 2 * s.re) =
        ((seedAux_rowProduct Γ σ q) ^ 2) ^ (-(1 + 2 * s.re)) := by
          rw [← Real.rpow_neg_eq_inv_rpow]
    _ = ((seedAux_rowProduct Γ σ q) ^ (2 : ℝ)) ^ (-(1 + 2 * s.re)) := by
          rw [← Real.rpow_two]
    _ = (seedAux_rowProduct Γ σ q) ^ (2 * (-(1 + 2 * s.re))) := by
          rw [Real.rpow_mul hP.le]
    _ = (seedAux_rowProduct Γ σ q) ^ (-2 * (1 + 2 * s.re)) := by ring_nf

theorem seedAux_rowScalar_summable (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) (s : ℂ) (hs : 1 / 2 < s.re) :
    Summable (fun q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ =>
      ‖seedAux_rowScalar Γ σ s q‖) := by
  let α : ℝ := 2 * (1 + 2 * s.re)
  have hα : 4 < α := by dsimp [α]; linarith
  have hsum := seedAux_rowPower_summable Γ σ α hα
  have hsum' : Summable (fun q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ =>
      (seedAux_rowProduct Γ σ q) ^ (-2 * (1 + 2 * s.re))) := by
    refine hsum.congr ?_
    intro q
    congr 1
    dsimp [α]
    ring
  exact hsum'.congr fun q => (seedAux_rowScalar_norm Γ σ s q).symm

def seedAux_spatialOfCoord (c : ℂ × ℝ) : OAI.CubicEisenstein.SpatialCoordinates :=
  ![c.1.re, c.1.im, c.2]

def seedAux_regularizedKernel (s : ℂ) (δ : ℝ) (u : seedAux_RowFamily (F := F))
    (p : ArtinPrimitiveRoots.A1.Spec.Coord F) : ℂ :=
  ∏ w : InfinitePlace F,
    OAI.CubicEisenstein.regularRowKernel (1 + 2 * s) δ (u w) (seedAux_spatialOfCoord (p w))

def seedAux_cutoffFamily (s : ℂ) (δ : ℝ) (ψ : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ)
    (u : seedAux_RowFamily (F := F)) (p : ArtinPrimitiveRoots.A1.Spec.Coord F) : ℂ :=
  ψ p * seedAux_regularizedKernel s δ u p

theorem seedAux_spatialOfCoord_contDiff :
    ContDiff ℝ ∞ seedAux_spatialOfCoord := by
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp (contDiff_fst)
  · exact Complex.imCLM.contDiff.comp (contDiff_fst)
  · exact contDiff_snd



end ArtinPrimitiveRoots.Proofs.spec_seed_p
