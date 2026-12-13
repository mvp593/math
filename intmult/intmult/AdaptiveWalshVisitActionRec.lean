/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitTie

namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitBase VisitStrideIndex StateEqL0
noncomputable section
set_option maxHeartbeats 330000

/-- A branch computes on its own physical bank and has access only to
strictly lower-level transformations through the visit interfaces. -/
abbrev BranchRule := (p : Parent) → p.Programs → p.Bank → p.Bank

namespace BranchRule
variable (f : BranchRule)

def compute (k : ℕ) (s : Shape) (hd : W k ^ s.level ∣ s.pref)
    (x : Fin (count (A k) s) → Record k) : Fin (count (A k) s) → Record k :=
  if h : 0 < s.level then
    f ⟨k,s,h,hd⟩ (fun v => .bank (fun y => compute k (visitShape s v)
      (VisitDescent.visitShape_dvd h hd v) y)) x
  else finished (stridedEquiv (A k) s (Nat.eq_zero_of_not_pos h)) x
termination_by s.level
decreasing_by rw [VisitDescent.visitShape_level]; omega

def children (p : Parent) : p.Programs := fun v => .bank (compute f p.k (visitShape p.s v)
  (VisitDescent.visitShape_dvd p.hl p.hd v))

def Realized (n : Node) := n.y = compute f n.k n.s n.hd n.x

theorem leaf {n : Node} (h : Realized f n) (hz : n.s.level = 0) :
    n.y = finished (stridedEquiv (A n.k) n.s hz) n.x := by
  rw [h,compute,dif_neg (by omega : ¬ 0 < n.s.level)]

theorem branch {n : Node} (h : Realized f n) (hl : 0 < n.s.level) :
    n.y = f (n.parent hl) (children f (n.parent hl)) n.x := by
  rw [h,compute,dif_pos hl]; rfl

theorem child (p : Parent) (v : CoreVisit p.k) (x : p.Bank) :
    Realized f (p.job (children f p) v x).node := rfl

theorem all_children (p : Parent) (vs : List (CoreVisit p.k)) (x : p.Bank) :
    ∀ j ∈ p.jobs (children f p) vs x, Realized f j.node := by
  induction vs generalizing x with
  | nil => simp [Parent.jobs]
  | cons v vs ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact child _ _ _ _
    · exact ih _ j hj

#print axioms leaf
#print axioms branch
#print axioms all_children
end BranchRule
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
