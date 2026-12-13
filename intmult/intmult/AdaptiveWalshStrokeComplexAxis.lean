/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeReply

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection LevelRecursion Matrix
open AstraPredict.Pencil.Film
open private axis_geom pos from AdaptiveWalshAstraWeightedAxis
open private arity_pos from AdaptiveWalshGeneratedPhysicalProjection
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
variable {p : Parent} (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff)

abbrev Row (p : Parent) := EuclideanSpace ℂ (Address p)

def row (x : ChartBank p) : Row p := WithLp.toLp 2 (fun z => value p.k (x (g,z,t)))

def axis (i : Fin (A p.k)) (u : Row p) : Row p :=
  Matrix.toEuclideanLin (𝕜 := ℂ) (complexPlan (H p.k p.s) (.child i)) u

theorem axis_dist (i : Fin (A p.k)) (u v : Row p) : ‖axis i u - axis i v‖ = ‖u-v‖ := by
  unfold axis; rw [← map_sub]
  exact norm_matrix_unitary _ (axis_unitary i) _

theorem complex_reply (prog : p.Programs) (j : CoreVisit p.k) (x : ChartBank p) {ε : ℝ}
    (h : AstraPredict.Pencil.Film.Reply prog j x ε) :
    ‖row g t (chartStep p prog j x) - axis j.2.1 (row g t x)‖ ≤ ε := by
  obtain ⟨y,hy,err⟩ := h
  let e : Address p ↪ Fin (p.site j).N :=
    ⟨fun z => visitChart p.hl j.2.1 (g,z,t),fun a b eq =>
      (Prod.mk.inj (Prod.mk.inj ((visitChart p.hl j.2.1).injective eq)).2).1⟩
  have readY (z : Address p) : y (pos (arity_pos p.k) p.s g.val t z) = row g t x z := by
    rw [← visit_index (p := p) j.2.1 g t z]
    refine (hy (e z)).trans ?_
    exact congrArg (fun u => value p.k (x u)) ((visitChart p.hl j.2.1).symm_apply_apply (g,z,t))
  refine le_trans ?_ (err e)
  apply le_of_eq; congr 1
  ext1 z
  have geom : FlatWalshNode.idealRow (A p.k) (visitShape p.s j) y (e z).val = axis j.2.1 (row g t x) z := by
    refine (congrArg (FlatWalshNode.idealRow (A p.k) (visitShape p.s j) y)
      (visit_index (p := p) j.2.1 g t z)).trans ?_
    exact (axis_geom (arity_pos p.k) p.s (W p.k) j.2.1 g.val t z y).trans
      (congrArg (fun f => (complexPlan (H p.k p.s) (.child j.2.1) *ᵥ f) z) (funext readY))
  exact congrArg (fun b => value p.k (childOutput prog j x (e z)) - b) geom.symm

#print axioms complex_reply
#print axioms axis_dist
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
