/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRoundedHornerPrecision
import AdaptiveWalshFreeRectangleExecution
import AdaptiveWalshScheduledNumeratorBound
import AdaptiveWalshPredictorScale
import AdaptiveWalshScheduledDescriptorFilm
import AdaptiveWalshWidthBudget
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace AdaptiveTape.SharedExecution

open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code PhysicalWalsh WalshGeneratedPhysical
open OAI.LinearAlgebra.FiniteFourier Matrix
open scoped BigOperators Matrix.Norms.L2Operator Classical
open private sh N Bank Width Slice halfCount numeratorCoeff scaledBank slotScale from
  AdaptiveWalshScheduledDescriptorFilm
open private freeVector endFold endFold_row from AdaptiveWalshFreeRectangleExecution
open private beta from AdaptiveWalshSharedPencil
open private scheduledFreeSlot_injective from AdaptiveWalshFreeRectangleExecution
open private free_slot_surj from AdaptiveWalshMixedPrecision
open private bankRows chargedQuery from AdaptiveWalshScheduledDescriptorFilm
open private chargedExactStep visitCommon exactFold exactFold_row slot ChargedAt endpoints gatherEntries scatterEntries from AdaptiveWalshChargedRectangleExecution
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
open private p axes_eq queryWeight queries_eq from AdaptiveWalshSharedPencil
open private scheduledMiddleTerm_slot roleAddr predAxes scheduledRoleEmbedding from AdaptiveWalshFreeRectangleExecution

noncomputable section
set_option maxHeartbeats 20000000
variable {k : ℕ} {I : Type}
variable (mask : Finset (Fin k)) (j : Fin (agenda mask).length)

/-- The Walsh matrix over `ℚ` is symmetric, hence its complex cast is
Hermitian. -/
theorem walshComplex_conjTranspose (A h : ℕ) :
    ((Plan.walshMatrix A h).map (algebraMap ℚ ℂ))ᴴ =
      (Plan.walshMatrix A h).map (algebraMap ℚ ℂ) := by
  ext y x
  simp only [conjTranspose_apply, Matrix.map_apply]
  rw [show Plan.walshMatrix A h x y = Plan.walshMatrix A h y x from by
    have h := walshMatrix_transpose A h
    have hh := congrFun (congrFun h x) y
    simpa [Matrix.transpose_apply] using hh.symm]
  simp

/-- The complex Walsh matrix is unitary. -/
theorem walshComplex_unitary (A h : ℕ) :
    ((Plan.walshMatrix A h).map (algebraMap ℚ ℂ))ᴴ *
      ((Plan.walshMatrix A h).map (algebraMap ℚ ℂ)) = 1 := by
  rw [walshComplex_conjTranspose, ← Matrix.map_mul, Plan.walshMatrix_mul_self,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- A unitary matrix preserves Euclidean norms.  Via Mathlib's star-algebra
equivalence `Matrix.toEuclideanCLM` and
`ContinuousLinearMap.norm_map_of_mem_unitary`. -/
theorem norm_matrix_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : Mᴴ * M = 1) (x : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin (𝕜 := ℂ) M x‖ = ‖x‖ := by
  have hmem : M ∈ unitary (Matrix ι ι ℂ) := by
    rw [Unitary.mem_iff]
    constructor
    · rw [Matrix.star_eq_conjTranspose]; exact hM
    · rw [Matrix.star_eq_conjTranspose]; exact mul_eq_one_comm.mp hM
  have hmem2 : Matrix.toEuclideanCLM (𝕜 := ℂ) M ∈
      unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := by
    rw [Unitary.mem_iff] at hmem ⊢
    obtain ⟨h1, h2⟩ := hmem
    constructor
    · rw [← map_star, ← map_mul, h1, map_one]
    · rw [← map_star, ← map_mul, h2, map_one]
  exact ContinuousLinearMap.norm_map_of_mem_unitary hmem2 x

/-- Diagonal frequency multipliers for one shift row. -/
def hornerDiag (b : Fin (walshShiftCount k))
    (a : Addr (WalshGeneratedAxes k) (Width mask j)) : ℂ :=
  ((shiftedCount (walshGeneratedNodeSign a) (beta k b) : ℚ) : ℂ)

/-- One shift-frequency row: Walsh conjugation of the diagonal
`shiftedCount` multiplier.  This is the complexification of one row of
`walshSharedShiftedCount`. -/
def hornerRowLin (b : Fin (walshShiftCount k)) :
    EuclideanSpace ℂ (Addr (WalshGeneratedAxes k) (Width mask j)) →ₗ[ℂ]
      EuclideanSpace ℂ (Addr (WalshGeneratedAxes k) (Width mask j)) :=
  (Matrix.toEuclideanLin (𝕜 := ℂ) ((Plan.walshMatrix _ _).map (algebraMap ℚ ℂ))).comp
    ((Matrix.toEuclideanLin (𝕜 := ℂ)
      (Matrix.diagonal (hornerDiag mask j b))).comp
        (Matrix.toEuclideanLin (𝕜 := ℂ) ((Plan.walshMatrix _ _).map (algebraMap ℚ ℂ))))

theorem hornerRowLin_norm_le (b : Fin (walshShiftCount k))
    (v : EuclideanSpace ℂ (Addr (WalshGeneratedAxes k) (Width mask j))) :
    ‖hornerRowLin mask j b v‖ ≤ (walshQueryCount k : ℝ) * ‖v‖ := by
  have hW : ∀ w, ‖Matrix.toEuclideanLin (𝕜 := ℂ)
      ((Plan.walshMatrix (WalshGeneratedAxes k) (Width mask j)).map (algebraMap ℚ ℂ)) w‖
      = ‖w‖ :=
    fun w => norm_matrix_unitary _ (walshComplex_unitary _ _) w
  have hQ : (0 : ℝ) ≤ (walshQueryCount k : ℝ) := by positivity
  have hbound : ∀ i : Addr (WalshGeneratedAxes k) (Width mask j),
      ‖hornerDiag mask j b i‖ ≤ (walshQueryCount k : ℝ) := by
    intro i
    unfold hornerDiag
    have hle : shiftedCount (walshGeneratedNodeSign i) (beta k b) ≤ walshQueryCount k :=
      AdaptiveTape.shiftedCount_le_queryCount k _ _
    have hcast : ((shiftedCount (walshGeneratedNodeSign i) (beta k b) : ℚ) : ℝ) ≤
        (walshQueryCount k : ℝ) := by exact_mod_cast hle
    have hnorm : ‖(((shiftedCount (walshGeneratedNodeSign i) (beta k b) : ℚ) : ℂ))‖ =
        ((shiftedCount (walshGeneratedNodeSign i) (beta k b) : ℚ) : ℝ) := by
      rw [show (((shiftedCount (walshGeneratedNodeSign i) (beta k b) : ℚ) : ℂ)) =
          (((shiftedCount (walshGeneratedNodeSign i) (beta k b) : ℚ) : ℝ) : ℂ) from by
        push_cast; ring]
      simp [Complex.norm_real, abs_of_nonneg]
    rw [hnorm]
    exact hcast
  have hdiag : ‖Matrix.toEuclideanLin (𝕜 := ℂ)
        (Matrix.diagonal (hornerDiag mask j b))
        (Matrix.toEuclideanLin (𝕜 := ℂ)
          ((Plan.walshMatrix (WalshGeneratedAxes k) (Width mask j)).map (algebraMap ℚ ℂ)) v)‖
      ≤ (walshQueryCount k : ℝ) * ‖v‖ := by
    have hnorm : ‖Matrix.diagonal (hornerDiag mask j b)‖ ≤ (walshQueryCount k : ℝ) := by
      rw [Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg hQ).mpr hbound
    have h := (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal (hornerDiag mask j b))).le_opNorm
        (Matrix.toEuclideanLin (𝕜 := ℂ)
          ((Plan.walshMatrix (WalshGeneratedAxes k) (Width mask j)).map (algebraMap ℚ ℂ)) v)
    rw [show ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal (hornerDiag mask j b))‖ =
        ‖Matrix.diagonal (hornerDiag mask j b)‖ from
      (Matrix.l2_opNorm_toEuclideanCLM _).symm] at h
    refine h.trans ?_
    rw [hW]
    exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)
  unfold hornerRowLin
  simp only [LinearMap.comp_apply]
  rw [hW]
  exact hdiag

/-- Reindexing Euclidean space along an equiv is a linear isometry. -/
def reindexIso {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ :=
  LinearIsometryEquiv.piLpCongrLeft (p := 2) (𝕜 := ℂ) (ι := ι) (ι' := κ) ℂ e

theorem reindexIso_apply {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (x : EuclideanSpace ℂ ι) (i : κ) :
    (reindexIso e x).ofLp i = x.ofLp (e.symm i) := by
  simp [reindexIso, LinearIsometryEquiv.piLpCongrLeft]

/-- The physical slice decomposition, as an equiv.  The forward map is
`scheduledFreeSlot`; bijectivity is injectivity plus the existing
surjectivity lemma. -/
def slotEquiv (hs : (sh mask j).level = 1) :
    (Slice mask j × Coord k (Width mask j)) ≃ Fin (N mask j) where
  toFun p := scheduledFreeSlot mask j hs p.1 p.2
  invFun n := (Classical.choose (free_slot_surj mask j hs n),
    (Classical.choose (Classical.choose_spec (free_slot_surj mask j hs n)),
     Classical.choose (Classical.choose_spec (Classical.choose_spec (free_slot_surj mask j hs n))),
     Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (free_slot_surj mask j hs n))))))
  left_inv p := by
    have hinj := scheduledFreeSlot_injective mask j hs
    have hspec : scheduledFreeSlot mask j hs
        (Classical.choose (free_slot_surj mask j hs (scheduledFreeSlot mask j hs p.1 p.2)))
        ((Classical.choose (Classical.choose_spec (free_slot_surj mask j hs (scheduledFreeSlot mask j hs p.1 p.2)))),
         (Classical.choose (Classical.choose_spec (Classical.choose_spec (free_slot_surj mask j hs (scheduledFreeSlot mask j hs p.1 p.2))))),
         (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (free_slot_surj mask j hs (scheduledFreeSlot mask j hs p.1 p.2)))))))
      = scheduledFreeSlot mask j hs p.1 p.2 :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (free_slot_surj mask j hs (scheduledFreeSlot mask j hs p.1 p.2)))))
    exact hinj hspec
  right_inv n :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (free_slot_surj mask j hs n))))

@[simp] theorem slotEquiv_apply (hs : (sh mask j).level = 1)
    (p : Slice mask j × Coord k (Width mask j)) :
    slotEquiv mask j hs p = scheduledFreeSlot mask j hs p.1 p.2 := rfl

/-- Transport of Euclidean vectors along the slot equiv. -/
def slotTransport (hs : (sh mask j).level = 1) :
    EuclideanSpace ℂ (Fin (N mask j)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Slice mask j × Coord k (Width mask j)) :=
  reindexIso (slotEquiv mask j hs).symm

theorem slotTransport_apply (hs : (sh mask j).level = 1)
    (v : EuclideanSpace ℂ (Fin (N mask j))) (p : Slice mask j × Coord k (Width mask j)) :
    (slotTransport mask j hs v).ofLp p = v.ofLp (scheduledFreeSlot mask j hs p.1 p.2) := by
  rw [slotTransport, reindexIso_apply]
  simp


/-- Extract the `i`-fibre of a flat product Euclidean vector, as a linear map. -/
def fibreToLp {ι κ : Type*} (i : ι) :
    EuclideanSpace ℂ (ι × κ) →ₗ[ℂ] EuclideanSpace ℂ κ :=
  ((WithLp.linearEquiv 2 ℂ (κ → ℂ)).symm.toLinearMap).comp
    (((LinearMap.funLeft ℂ ℂ (fun j : κ => (i, j)))).comp
      ((WithLp.linearEquiv 2 ℂ ((ι × κ) → ℂ)).toLinearMap))

theorem fibreToLp_apply {ι κ : Type*} (i : ι) (v : EuclideanSpace ℂ (ι × κ)) :
    fibreToLp i v = WithLp.toLp 2 (fun j => v.ofLp (i, j)) := rfl

/-- Coordinate evaluation as a linear map. -/
def coordOf {κ : Type*} (j : κ) : EuclideanSpace ℂ κ →ₗ[ℂ] ℂ :=
  ((LinearMap.proj (φ := fun _ : κ => ℂ) j)).comp
    ((WithLp.linearEquiv 2 ℂ (κ → ℂ)).toLinearMap)

/-- Block-diagonal operator on a flat product space: `L i` on each fibre.
Built from `LinearMap.pi`/`funLeft` compositions, so linearity and the
coordinate formula are definitional. -/
def blockDiag {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : ι → (EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ κ)) :
    EuclideanSpace ℂ (ι × κ) →ₗ[ℂ] EuclideanSpace ℂ (ι × κ) :=
  ((WithLp.linearEquiv 2 ℂ ((ι × κ) → ℂ)).symm.toLinearMap).comp
    ((LinearMap.pi fun p : ι × κ =>
      ((coordOf p.2).comp (L p.1)).comp (fibreToLp p.1)))

theorem blockDiag_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : ι → (EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ κ))
    (v : EuclideanSpace ℂ (ι × κ)) (p : ι × κ) :
    (blockDiag L v).ofLp p =
      (L p.1 (WithLp.toLp 2 (fun j => v.ofLp (p.1, j)))).ofLp p.2 := by
  simp [blockDiag, coordOf, fibreToLp_apply]

theorem blockDiag_norm_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : ι → (EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ κ)) (Q : ℝ) (hQ : 0 ≤ Q)
    (hL : ∀ i x, ‖L i x‖ ≤ Q * ‖x‖) (v : EuclideanSpace ℂ (ι × κ)) :
    ‖blockDiag L v‖ ≤ Q * ‖v‖ := by
  have hnn : (0 : ℝ) ≤ Q * ‖v‖ := mul_nonneg hQ (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) hnn).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2 _ (blockDiag L v), PiLp.norm_sq_eq_of_L2 _ v,
    Finset.mul_sum,
    Fintype.sum_prod_type (fun p : ι × κ => ‖(blockDiag L v).ofLp p‖ ^ 2),
    Fintype.sum_prod_type (fun p : ι × κ => Q ^ 2 * ‖v.ofLp p‖ ^ 2)]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum]
  have hrow := pow_le_pow_left₀ (norm_nonneg (L i (fibreToLp i v)))
    (hL i (fibreToLp i v)) 2
  rw [mul_pow] at hrow
  have hconv : ‖L i (fibreToLp i v)‖ ^ 2 =
      ∑ j, ‖(blockDiag L v).ofLp (i, j)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro j _
    rw [blockDiag_apply, fibreToLp_apply]
  rw [hconv] at hrow
  refine hrow.trans_eq ?_
  rw [fibreToLp_apply, PiLp.norm_sq_eq_of_L2]

/-- The global film operator: `hornerRowLin` on each shift block of each
slice, transported through the slot equiv.  A composition of linear maps,
so additivity/smul are definitional. -/
def hornerFilmLin (hs : (sh mask j).level = 1) :
    EuclideanSpace ℂ (Fin (N mask j)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (N mask j)) :=
  ((slotTransport mask j hs).symm.toLinearMap).comp
    (((blockDiag (ι := Slice mask j) (κ := Coord k (Width mask j))
      (fun _a : Slice mask j =>
        (blockDiag (ι := WalshFilmLabel k)
          (κ := Fin (walshShiftCount k) × Addr (WalshGeneratedAxes k) (Width mask j))
          (fun _w : WalshFilmLabel k =>
            blockDiag (ι := Fin (walshShiftCount k))
              (κ := Addr (WalshGeneratedAxes k) (Width mask j))
              (fun b : Fin (walshShiftCount k) => hornerRowLin mask j b)))))).comp
      (slotTransport mask j hs).toLinearMap)

theorem hornerFilmLin_coord (hs : (sh mask j).level = 1)
    (v : EuclideanSpace ℂ (Fin (N mask j))) (a : Slice mask j)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (z : Addr (WalshGeneratedPhysical.A k) (Width mask j)) :
    (hornerFilmLin mask j hs v).ofLp (scheduledFreeSlot mask j hs a (w, b, z)) =
      (hornerRowLin mask j b
        (WithLp.toLp 2
          (fun z' => v.ofLp (scheduledFreeSlot mask j hs a (w, b, z'))))).ofLp z := by
  have key : ∀ (u : EuclideanSpace ℂ (Slice mask j × Coord k (Width mask j)))
      (p : Slice mask j × Coord k (Width mask j)),
      ((slotTransport mask j hs).symm u).ofLp (scheduledFreeSlot mask j hs p.1 p.2) =
        u.ofLp p := by
    intro u p
    have hsymm : (slotTransport mask j hs).symm =
        reindexIso (slotEquiv mask j hs) := by
      show (reindexIso (slotEquiv mask j hs).symm).symm = reindexIso (slotEquiv mask j hs)
      simp only [reindexIso, LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm]
    rw [hsymm, reindexIso_apply]
    have harg : (slotEquiv mask j hs).symm (scheduledFreeSlot mask j hs p.1 p.2) = p := by
      have hp : scheduledFreeSlot mask j hs p.1 p.2 = (slotEquiv mask j hs) p := rfl
      rw [hp]
      exact Equiv.symm_apply_apply (slotEquiv mask j hs) p
    rw [harg]
  unfold hornerFilmLin
  simp only [LinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearEquiv.coe_coe]
  rw [key _ (a, (w, b, z))]
  rw [blockDiag_apply, blockDiag_apply, blockDiag_apply]
  have hfib : ∀ (z'' : Addr (WalshGeneratedAxes k) (Width mask j)),
      (((slotTransport mask j hs) v).ofLp (a, (w, b, z''))) =
        v.ofLp (scheduledFreeSlot mask j hs a (w, b, z'')) := by
    intro z''
    rw [slotTransport_apply]
  simp only [hfib]

theorem hornerFilmLin_norm_le (hs : (sh mask j).level = 1)
    (v : EuclideanSpace ℂ (Fin (N mask j))) :
    ‖hornerFilmLin mask j hs v‖ ≤ (walshQueryCount k : ℝ) * ‖v‖ := by
  have hQ : (0 : ℝ) ≤ (walshQueryCount k : ℝ) := by positivity
  have hinner_inner : ∀ (x : EuclideanSpace ℂ (Coord k (Width mask j))),
      ‖(blockDiag (ι := WalshFilmLabel k)
          (κ := Fin (walshShiftCount k) × Addr (WalshGeneratedAxes k) (Width mask j))
          (fun _w : WalshFilmLabel k =>
            blockDiag (ι := Fin (walshShiftCount k))
              (κ := Addr (WalshGeneratedAxes k) (Width mask j))
              (fun b : Fin (walshShiftCount k) => hornerRowLin mask j b))) x‖
        ≤ (walshQueryCount k : ℝ) * ‖x‖ :=
    fun x => blockDiag_norm_le _ _ hQ (fun _w y =>
      blockDiag_norm_le _ _ hQ (fun b z => hornerRowLin_norm_le mask j b z) y) x
  have houter : ‖(blockDiag (ι := Slice mask j) (κ := Coord k (Width mask j))
      (fun _a : Slice mask j =>
        (blockDiag (ι := WalshFilmLabel k)
          (κ := Fin (walshShiftCount k) × Addr (WalshGeneratedAxes k) (Width mask j))
          (fun _w : WalshFilmLabel k =>
            blockDiag (ι := Fin (walshShiftCount k))
              (κ := Addr (WalshGeneratedAxes k) (Width mask j))
              (fun b : Fin (walshShiftCount k) => hornerRowLin mask j b)))))
      (slotTransport mask j hs v)‖ ≤ (walshQueryCount k : ℝ) * ‖slotTransport mask j hs v‖ :=
    blockDiag_norm_le _ _ hQ (fun _a x => hinner_inner x) _
  unfold hornerFilmLin
  simp only [LinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearEquiv.coe_coe]
  rw [LinearIsometryEquiv.norm_map]
  refine (houter.trans_eq ?_).trans_eq' ?_ 
  · rw [LinearIsometryEquiv.norm_map]
  · rfl
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
