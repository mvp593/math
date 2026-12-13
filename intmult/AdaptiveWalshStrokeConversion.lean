/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeComplexChain
import AdaptiveWalshAstraWeightedAction

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection VisitCheckProjection Matrix
open AstraPredict.Pencil.Film
open private degree axes_order_independent from AdaptiveWalshScheduledChecks
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
variable {p : Parent}

def SerialReplies (prog : p.Programs) (src : CoreSource) (x : p.Bank) (ε : ℝ) :=
  ∀ (w : WalshFilmLabel p.k) (l : Check p.k), Replies prog (selectedChart p x w (degree l)) src
    (w,degree l) (List.finRange (A p.k)) ε

def laneCost (p : Parent) (ε δ : ℝ) := (A p.k : ℝ) * ε + Real.sqrt (Fintype.card (Address p)) * δ

theorem converted_gap (prog : p.Programs) (src : CoreSource) (x : p.Bank) (a : Place p) (l : Check p.k)
    {ε δ : ℝ} (h : SerialReplies prog src x ε) (u : Address p → ℂ)
    (hu : ∀ z, ‖value p.k (x (checkSlot (a.1,z,a.2.2) l)) - u z‖ ≤ δ) :
    ‖value p.k (converted prog src x (checkSlot a l)) - (spectrum p *ᵥ u) a.2.1‖ ≤ laneCost p ε δ := by
  let y := selectedChart p x a.1.2 (degree l)
  let v : Row p := WithLp.toLp 2 u
  have hd := (norm_nonneg _).trans (hu a.2.1)
  have init : ‖row a.1.1 a.2.2 y - v‖ ≤ Real.sqrt (Fintype.card (Address p)) * δ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
    exact sum_norm_sq_le_of_bound (row a.1.1 a.2.2 y - v).ofLp δ hd hu
  have z := complex_chain a.1.1 a.2.2 prog src (a.1.2,degree l) y (List.finRange (A p.k))
    (h a.1.2 l) v
  rw [List.length_finRange] at z
  have out : selectedChart p (converted prog src x) a.1.2 (degree l) =
      AstraPredict.Pencil.Film.advance prog src (List.finRange (A p.k)) (a.1.2,degree l) y :=
    serialChecks_selectedChart prog src x
  have eq : product (List.finRange (A p.k)) v = WithLp.toLp 2 (spectrum p *ᵥ u) := by
    unfold product AstraPredict.Pencil.spine
    rw [axes_order_independent]; rfl
  rw [← out,eq] at z
  exact (PiLp.norm_apply_le _ a.2.1).trans (z.trans (add_le_add le_rfl init))

#print axioms converted_gap
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
