/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedTarget
import OAI.Computability.NearSquareRoot.PrecisionFlatWalshUnlane

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Matrix
open private pos activeRank from AdaptiveWalshAstraWeightedAxis
open private arity_pos inner_eq from AdaptiveWalshGeneratedPhysicalProjection
noncomputable section
set_option maxHeartbeats 430000

private theorem geometry {a : ℕ} (ha : 0 < a) (s : Shape) (hl : 0 < s.level)
    (y : ℕ → ℂ) (g : ℕ) (t : Fin s.suff) (z : Addr a (a^(s.level-1))) :
    FlatWalshNode.idealRow a s y (pos ha s g t z) =
      ∑ u, (Plan.walshMatrix a (a^(s.level-1)) z u : ℂ) * y (pos ha s g t u) := by
  cases a with
  | zero => omega
  | succ a =>
    refine (FlatWalshNode.idealRow_rowPos a s hl y g t z).trans ?_
    apply Finset.sum_congr rfl
    intro u _
    exact congrArg (fun v : ℂ => v * y (pos ha s g t u)) (FlatWalshKernel.packed_entry z u).symm

variable {p : Parent} (a : Place p) (b : Shift p.k)

private theorem position (z : Address p) :
    (slot (p := p) (a.1,z,a.2.2) b).val =
      pos (arity_pos p.k) p.s (a.1.1.val * W p.k + (role a.1.2 b).val) a.2.2 z := by
  change ordinal p.hl a.1.1 a.2.2 a.1.2 b z = _
  have he : (active p.k p.s z).val = activeRank (arity_pos p.k) z := rfl
  rw [ordinal,cell_val,inner_eq p.k p.s p.hl,he]
  unfold pos H; ring

theorem ideal_slot (x : p.Bank) (y : ℕ → ℂ) (hy : ∀ i : Fin (extent p), y i.val = value p.k (x i)) (part : Bool) :
    component part (FlatWalshNode.idealRow (A p.k) p.s y (slot a b).val) =
      (walshCheckSample (spatial part x a) b a.2.1 : ℝ) := by
  have e : (slot a b).val = _ := position a b a.2.1
  rw [e,geometry _ _ p.hl,component_sum,walshCheckSample_eq_sum,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [component_rat,← position a b u,hy,Rat.cast_mul,spatial,rational_cast]

#print axioms ideal_slot
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
