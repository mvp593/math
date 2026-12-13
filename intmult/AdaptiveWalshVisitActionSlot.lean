/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitProjection
import AdaptiveWalshVisitAction

namespace AdaptiveTape.SharedExecution.VisitProjection
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical LevelRecursion KernelPass OAI.LinearAlgebra.FiniteFourier VisitSplice
open private role_inj from AdaptiveWalshGeneratedPhysicalProjection
noncomputable section
variable {p : Site} {w : WalshFilmLabel p.k} {b : Fin (walshShiftCount p.k)}
    (hρ : p.visit.2.2 = role w b) (a : ChildAction p.k p.N) (x : Fin p.M → Record p.k)
include hρ

theorem action_slot (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff) (z : Addr (A p.k) (H p.k p.s)) :
    a.run (x ∘ p.emb) (visitChart p.hl p.visit.2.1 (g,z,t)) =
      a.lift p.emb x (projectionSlot p.hl p.hd g t w b z) := by
  rw [← visitChart_read p.hl p.hd p.visit.2.1 g t w b z,← hρ]
  exact (congrFun (a.lanes p.emb x).1 _).symm

theorem action_off (w' : WalshFilmLabel p.k) (b' : Fin (walshShiftCount p.k))
    (hne : (w', b') ≠ (w, b)) (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff)
    (z : Addr (A p.k) (H p.k p.s)) :
    a.lift p.emb x (projectionSlot p.hl p.hd g t w' b' z) = x (projectionSlot p.hl p.hd g t w' b' z) := by
  refine (a.lanes p.emb x).2 _ ?_
  rintro ⟨j,hj⟩
  rw [← visitChart_read p.hl p.hd p.visit.2.1 g t w' b' z,Site.emb,hρ] at hj
  have eq := (IdealDecomp.lane_ranges_partition p.hl p.hd p.visit.2.1).1
    (role w' b') (role w b) (visitChart p.hl p.visit.2.1 (g,z,t)) j hj.symm
  exact hne (Prod.ext (role_inj eq).1 (role_inj eq).2)

#print axioms action_slot
#print axioms action_off
end
end AdaptiveTape.SharedExecution.VisitProjection
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
