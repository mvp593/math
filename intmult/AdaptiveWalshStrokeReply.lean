/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeChain
import AdaptiveWalshAstraWeightedAxis

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape LevelRecursion Matrix
open private axis_geom pos from AdaptiveWalshAstraWeightedAxis
open private arity_pos from AdaptiveWalshGeneratedPhysicalProjection
open scoped Classical
noncomputable section
set_option maxHeartbeats 690000
set_option synthInstance.maxSize 1024
variable {P : Parent} (v : View P) (i : Fin (A P.k))

def samples (x : ChartBank P) := fun z => value P.k (x (v.g,z,v.t))

theorem axis_parts (x : ChartBank P) (z : AstraWeighted.Address P) :
    (axisQ i (slice v x) z : ℝ) =
      let y := (complexPlan (H P.k P.s) (.child i) *ᵥ samples v x) z
      if v.part then y.im else y.re := by
  let u (b : Bool) : Line P.k (H P.k P.s) := fun t => component b (x (v.g,t,v.t))
  have e : samples v x = up (u false) + Complex.I • up (u true) := by
    funext t; exact value_eq_components _
  have f (b : Bool) : complexPlan (H P.k P.s) (.child i) *ᵥ up (u b) = up (axisQ i (u b)) := by
    funext t
    exact (congrArg (fun a => a.ofLp t) (axis_vec i (u b))).symm
  rw [e,mulVec_add,mulVec_smul,f,f]
  dsimp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,up]
  change (axisQ i (u v.part) z : ℝ) = _
  cases v.part <;> simp

variable (prog : P.Programs) (j : CoreVisit P.k) (x : ChartBank P)

def childInput : Fin (P.site j).N → Record P.k := fun n => x ((visitChart P.hl j.2.1).symm n)

def childOutput : Fin (P.site j).N → Record P.k :=
  (prog j).run (childInput j x)

/-- Bound every active subrow, without paying for inactive spectators again
at each recursion depth. The child input and ideal action remain full-sized. -/
def SliceBound (α : Type) [Fintype α] {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) (ε : ℝ) :=
  ∀ e : α ↪ Fin n, ‖WithLp.toLp 2 (fun i => v (e i))‖ ≤ ε

theorem SliceBound.of_norm (α : Type) [Fintype α] {n : ℕ} {v : EuclideanSpace ℂ (Fin n)}
    {ε : ℝ} (h : ‖v‖ ≤ ε) : SliceBound α v ε := fun e => (norm_comp_embedding_le e v).trans h

theorem SliceBound.of_point (α : Type) [Fintype α] {n : ℕ} {v : EuclideanSpace ℂ (Fin n)}
    {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ i, ‖v i‖ ≤ δ) : SliceBound α v (Real.sqrt (Fintype.card α) * δ) := by
  intro e
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
  exact sum_norm_sq_le_of_bound (fun i => v (e i)) δ hd (fun i => h _)

def Reply (ε : ℝ) := ∃ y : ℕ → ℂ,
  (∀ n : Fin (P.site j).N, y n.val = value P.k (childInput j x n)) ∧
  SliceBound (AstraWeighted.Address P) (recordArray (childOutput prog j x) - WithLp.toLp 2 (fun n =>
    FlatWalshNode.idealRow (A P.k) (visitShape P.s j) y n.val)) ε

theorem reply_gap {ε : ℝ} (h : Reply prog j x ε) :
    ‖lineVec (slice v (chartStep P prog j x)) - lineVec (axisQ j.2.1 (slice v x))‖ ≤ ε := by
  obtain ⟨y,hy,err⟩ := h
  let e : AstraWeighted.Address P ↪ Fin (P.site j).N :=
    ⟨fun z => visitChart P.hl j.2.1 (v.g,z,v.t),fun a b eq =>
      (Prod.mk.inj (Prod.mk.inj ((visitChart P.hl j.2.1).injective eq)).2).1⟩
  have readY (z : AstraWeighted.Address P) : y (pos (arity_pos P.k) P.s v.g.val v.t z) = samples v x z := by
    rw [← AstraWeighted.visit_index (p := P) j.2.1 v.g v.t z]
    refine (hy (e z)).trans ?_
    exact congrArg (fun u => value P.k (x u)) ((visitChart P.hl j.2.1).symm_apply_apply (v.g,z,v.t))
  refine le_trans ?_ (err e)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro z _
  apply pow_le_pow_left₀ (norm_nonneg _)
  have geom : FlatWalshNode.idealRow (A P.k) (visitShape P.s j) y (e z).val =
      (complexPlan (H P.k P.s) (.child j.2.1) *ᵥ samples v x) z := by
    refine (congrArg (FlatWalshNode.idealRow (A P.k) (visitShape P.s j) y)
      (AstraWeighted.visit_index (p := P) j.2.1 v.g v.t z)).trans ?_
    exact (axis_geom (arity_pos P.k) P.s (W P.k) j.2.1 v.g.val v.t z y).trans
      (congrArg (fun f => (complexPlan (H P.k P.s) (.child j.2.1) *ᵥ f) z) (funext readY))
  change _ ≤ ‖value P.k (childOutput prog j x (e z)) - FlatWalshNode.idealRow (A P.k) (visitShape P.s j) y (e z).val‖
  rw [geom]
  exact part_le v.part (childOutput prog j x (e z)) _ _ (axis_parts v j.2.1 x z)

variable (src : CoreSource) (r : Lane P.k) (axes : List (Fin (A P.k)))

def Replies (ε : ℝ) := ∀ p i s, axes = p ++ i :: s →
  Reply prog (src,i,role r.1 r.2) (advance prog src p r x) ε

theorem chain_of_replies {ε : ℝ} (h : Replies prog x src r axes ε) :
    Chain v prog src r x axes ε := fun p i s e => reply_gap v prog _ _ (h p i s e)

#print axioms SliceBound.of_norm
#print axioms SliceBound.of_point
#print axioms reply_gap
#print axioms chain_of_replies
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
