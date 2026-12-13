/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPlanRealizesProd
import AdaptiveWalshEmissionError

/-! Full-interval contraction on the actual production inner segment, with
both lane and extent transports. The schedule and per-stage bounds are separate. -/

namespace AdaptiveTape

open Filter Matrix
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalshNode

open AdaptiveTape.WalshGeneratedPhysical
open AdaptiveTape.ContractAgenda
open AdaptiveTape.NodeInputConstruction
open AdaptiveTape.NodeInputAssemble
open AdaptiveTape.LevelRecursion
open AdaptiveTape.EmissionError

/-! ## §0 Notation: production segments at level `l` -/

/-- The production recursive segment builder at level `l`:
`segOfLevel` with `base := Assemble.baseSeg`, `step := Assemble.stepSeg`,
`A := contractArity k`, `W := walshBatchWidth k`. -/
noncomputable def segOfLevelProd {k : ℕ} (l : ℕ) (σ : Shape) (h : σ.level = l)
    (hd : (walshBatchWidth k) ^ l ∣ σ.pref) :
    WalshTrajectorySegment (count (contractArity k) σ) :=
  segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l σ h hd

/-! ## P1 — transport preserves operator norms -/

/-- The pull-back of a vector along `e`: coordinates at `Fin m` read off
the vector at `Fin n` along `e`. -/
noncomputable def pullVec {m n : ℕ} (e : Fin m ≃ Fin n)
    (v : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 (fun j => v (e j))

theorem pullVec_norm {m n : ℕ} (e : Fin m ≃ Fin n) (v : EuclideanSpace ℂ (Fin n)) :
    ‖pullVec e v‖ = ‖WithLp.toLp 2 (fun j => v (e j))‖ := rfl

theorem norm_eq_of_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by
  calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
    _ = Real.sqrt (b ^ 2) := by rw [h]
    _ = b := Real.sqrt_sq hb

/-- Transport along an equiv preserves the norm of every vector:
`‖pullVec e v‖^2 = ∑_j ‖v (e j)‖^2 = ‖v‖^2` by `Equiv.sum_comp`. -/
theorem pullVec_norm_sq {m n : ℕ} (e : Fin m ≃ Fin n) (v : EuclideanSpace ℂ (Fin n)) :
    ‖pullVec e v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp e (fun x => ‖v x‖ ^ 2)

theorem pullVec_norm_eq {m n : ℕ} (e : Fin m ≃ Fin n) (v : EuclideanSpace ℂ (Fin n)) :
    ‖pullVec e v‖ = ‖v‖ := by
  have h := pullVec_norm_sq e v
  have h1 : (0 : ℝ) ≤ ‖pullVec e v‖ := norm_nonneg _
  have h2 : (0 : ℝ) ≤ ‖v‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖pullVec e v‖ - ‖v‖)]

/-- Push-forward along `e` is the inverse pull-back along `e.symm`; used
to exhibit, for every `u` on `Fin m`, a `v` on `Fin n` with
`pullVec e v = u` and `‖v‖ = ‖u‖`. -/
theorem exists_pushVec {m n : ℕ} (e : Fin m ≃ Fin n) (u : EuclideanSpace ℂ (Fin m)) :
    ∃ v : EuclideanSpace ℂ (Fin n), pullVec e v = u ∧ ‖v‖ = ‖u‖ := by
  refine ⟨WithLp.toLp 2 (fun j => u (e.symm j)), ?_, ?_⟩
  · ext j; simp [pullVec]
  · have h : ‖WithLp.toLp 2 (fun j : Fin n => u (e.symm j))‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e.symm (fun x => ‖u x‖ ^ 2)
    exact norm_eq_of_sq_eq (norm_nonneg _) (norm_nonneg _) h

/-- P1 (interval form): transporting a segment along an equiv preserves
the operator norm of its full exact interval. Pointwise transport is
`PlanRealizesProd.exactInterval_transportSeg_apply`; the norm equality
is `opNorm_le_bound` both ways. -/
theorem exactInterval_transportSeg_opNorm {m n : ℕ} (e : Fin m ≃ Fin n)
    (seg : WalshTrajectorySegment m) :
    ‖exactInterval (fun t => walshArrayOperator ((Assemble.transportSeg e seg).2 t)) 0 seg.1‖
      = ‖exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    have hcoord : ∀ a : Fin m,
        exactInterval (fun t => walshArrayOperator ((Assemble.transportSeg e seg).2 t)) 0
            seg.1 v (e a) =
          exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1
            (pullVec e v) a :=
      fun a => PlanRealizesProd.exactInterval_transportSeg_apply e seg v a
    have hsq : ‖exactInterval (fun t => walshArrayOperator
          ((Assemble.transportSeg e seg).2 t)) 0 seg.1 v‖ ^ 2 =
        ‖exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1
          (pullVec e v)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Equiv.sum_comp e (fun j => ‖exactInterval (fun t => walshArrayOperator
          ((Assemble.transportSeg e seg).2 t)) 0 seg.1 v j‖ ^ 2)]
      exact Finset.sum_congr rfl (fun a _ => by rw [hcoord a])
    have hle : ‖exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1
        (pullVec e v)‖ ≤
        ‖exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1‖ * ‖v‖ := by
      have hh := (exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1).le_opNorm
        (pullVec e v)
      rwa [pullVec_norm_eq] at hh
    apply le_of_sq_le_sq _ (by positivity)
    rw [hsq]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    obtain ⟨v, hv, hnormv⟩ := exists_pushVec e u
    have hcoord : ∀ a : Fin m,
        exactInterval (fun t => walshArrayOperator ((Assemble.transportSeg e seg).2 t)) 0
            seg.1 v (e a) =
          exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1 u a := by
      intro a
      rw [← hv]
      exact PlanRealizesProd.exactInterval_transportSeg_apply e seg v a
    have hsq : ‖exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1 u‖ ^ 2 =
        ‖exactInterval (fun t => walshArrayOperator
          ((Assemble.transportSeg e seg).2 t)) 0 seg.1 v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Equiv.sum_comp e (fun j => ‖exactInterval (fun t => walshArrayOperator
          ((Assemble.transportSeg e seg).2 t)) 0 seg.1 v j‖ ^ 2)]
      exact Finset.sum_congr rfl (fun a _ => by rw [hcoord a])
    apply le_of_sq_le_sq _ (by positivity)
    rw [hsq, ← hnormv]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((exactInterval (fun t => walshArrayOperator
        ((Assemble.transportSeg e seg).2 t)) 0 seg.1).le_opNorm v) 2

/-- P1 (single-step form): transporting one stage's entries along an
equiv preserves its operator norm. This is the interval form at
length `1` (a one-stage segment), read off directly. -/
theorem walshArrayOperator_transportEntry_opNorm {m n : ℕ} (e : Fin m ≃ Fin n)
    (entries : Fin m → WalshArrayEntry (Fin m)) :
    ‖walshArrayOperator (fun j => match entries (e.symm j) with
        | .copy a => .copy (e a) | .mulAdd q a b => .mulAdd q (e a) (e b))‖
      = ‖walshArrayOperator entries‖ := by
  have h := exactInterval_transportSeg_opNorm e ⟨1, fun _ => entries⟩
  simp only [exactInterval, ContinuousLinearMap.comp_id] at h
  exact h

/-! ## P2 — base contraction glue -/

/-- The exact interval of the general terminal segment is, by definition
of `Pass.action`, the action of `terminalLane`; the isometry of
`terminalSegGeneral_isometry` therefore bounds the interval norm by `1`. -/
theorem contractTerminalSegGeneral_contracting {a k : ℕ}
    (σ : Shape) (h : σ.level = 0) (x : Fin (count a σ) → Record k) :
    ‖exactInterval (fun t => walshArrayOperator
        ((contractTerminalSegGeneral σ h x).2 t)) 0
        (contractTerminalSegGeneral σ h x).1‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  have hiso := terminalSegGeneral_isometry
    (finCongr (count_level_zero σ h).symm).toEmbedding x v
  have hdef : exactInterval (fun t => walshArrayOperator
        ((contractTerminalSegGeneral σ h x).2 t)) 0
        (contractTerminalSegGeneral σ h x).1 =
      (SharedExecution.terminalLane (I := Unit) (precision := k)
        (finCongr (count_level_zero σ h).symm).toEmbedding (fun _ => x)).action () := by
    rw [SharedExecution.Pass.action]
    rfl
  rw [hdef]
  exact le_of_eq hiso

/-! ## P3 — production base segment contracts -/

theorem baseSeg_contracting_prod {k : ℕ} (σ : Shape) (h : σ.level = 0) :
    ‖exactInterval (fun t => walshArrayOperator ((Assemble.baseSeg (k := k) σ h).2 t))
      0 (Assemble.baseSeg (k := k) σ h).1‖ ≤ 1 := by
  unfold Assemble.baseSeg
  have hnorm := exactInterval_transportSeg_opNorm
    ((Assemble.laneEquivOf (a := contractArity k) σ h).symm.trans
      (Assemble.stridedChartEquiv (a := contractArity k) σ h))
    (contractTerminalSegGeneral (k := k) σ h (fun _ => 0))
  exact hnorm.le.trans (contractTerminalSegGeneral_contracting σ h (fun _ => 0))

/-! ## P4 — production step concatenation contracts -/

theorem stepSeg_contracting_prod {k l : ℕ} (σ : Shape) (h : σ.level = l + 1)
    (hd : (walshBatchWidth k) ^ (l + 1) ∣ σ.pref)
    (cs : Fin (contractArity k) → Fin (walshBatchWidth k) →
      WalshTrajectorySegment (count (contractArity k) σ))
    (hcs : ∀ axis role, ‖exactInterval (fun t => walshArrayOperator ((cs axis role).2 t))
        0 (cs axis role).1‖ ≤ 1) :
    ‖exactInterval (fun t => walshArrayOperator
        ((Assemble.stepSeg l σ h hd cs).2 t)) 0 (Assemble.stepSeg l σ h hd cs).1‖ ≤ 1 := by
  show ‖exactInterval (fun t => walshArrayOperator (concatSegmentsPlan (childLift cs) t)) 0
      (concatSegmentsLen (childLift cs))‖ ≤ 1
  apply exactInterval_concatSegments_le_one
  intro seg hseg
  simp only [childLift, List.mem_flatMap, List.mem_finRange, List.mem_map] at hseg
  obtain ⟨axis, -, role, -, rfl⟩ := hseg
  exact hcs axis role

/-! ## P5 — every production segment contracts -/

theorem segOfLevel_contracting_prod {k : ℕ} :
    ∀ (l : ℕ) (σ : Shape) (h : σ.level = l) (hd : (walshBatchWidth k) ^ l ∣ σ.pref),
      ‖exactInterval (fun t => walshArrayOperator
          ((segOfLevelProd l σ h hd).2 t)) 0 (segOfLevelProd l σ h hd).1‖ ≤ 1 := by
  intro l
  exact segOfLevel_contracting (walshBatchWidth_pos k)
    (fun σ h => Assemble.baseSeg (k := k) σ h)
    (fun l σ h hd cs => Assemble.stepSeg l σ h hd cs)
    (fun σ h => baseSeg_contracting_prod (k := k) σ h)
    (fun l σ h hd cs hcs => stepSeg_contracting_prod σ h hd cs hcs)
    l

theorem segAt_contracting_prod {k : ℕ} (bits : Finset (Fin k)) (σ : Shape)
    (hσ : σ ∈ Assemble.agendaL bits) :
    ‖exactInterval (fun t => walshArrayOperator ((Assemble.segAt bits σ hσ).2 t))
      0 (Assemble.segAt bits σ hσ).1‖ ≤ 1 :=
  segOfLevel_contracting_prod σ.level σ rfl (Assemble.pref_dvd_agenda bits σ hσ)

theorem innerSeg_contracting_prod {k : ℕ} (bits : Finset (Fin k))
    (j : Fin (Assemble.agendaL bits).length) :
    ‖exactInterval (fun t => walshArrayOperator ((Assemble.innerSeg bits j).2 t))
      0 (Assemble.innerSeg bits j).1‖ ≤ 1 := by
  have hnorm := exactInterval_transportSeg_opNorm
    (finCongr (Assemble.count_eq_extent bits ((Assemble.agendaL bits).get j)
      (List.get_mem _ j)))
    (Assemble.segAt bits ((Assemble.agendaL bits).get j) (List.get_mem _ j))
  unfold Assemble.innerSeg
  exact hnorm.le.trans (segAt_contracting_prod bits _ _)

#print axioms innerSeg_contracting_prod

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
