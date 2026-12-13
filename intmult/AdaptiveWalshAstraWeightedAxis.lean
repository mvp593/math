/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedLayout
import AdaptiveWalshAxisOrdinal

/-! The ideal action needed from a child is the ordinary strided Walsh action
at its descended shape. This implies the matrix action on a *parent* axis,
including the chart's group and suffix spectators, at every level. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.NearSquareRoot PhysicalWalshNode KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion
open VisitSplice VisitProjection Matrix
open private arity_pos inner_eq from AdaptiveWalshGeneratedPhysicalProjection
open private degree from AdaptiveWalshScheduledChecks
noncomputable section
set_option maxHeartbeats 1600000

/-- Mixed-radix active rank with the arity predecessor hidden by `hA`. -/
private def activeRank {a h : ℕ} (hA : 0 < a) (z : Addr a h) : ℕ :=
  let e : a-1+1 = a := Nat.sub_add_cancel hA
  (KernelScaleLayout.rank ((Equiv.cast (congrArg (fun b => Addr b h) e.symm)) z)).val

private def pos {a : ℕ} (hA : 0 < a) (s : Shape) (g : ℕ) (t : Fin s.suff)
    (z : Addr a (a^(s.level-1))) : ℕ :=
  (g * 2^(a*(2*(a^(s.level-1)))) + activeRank hA z) * s.suff + t.val

private theorem axis_geom {a : ℕ} (hA : 0 < a) (s : Shape) (w : ℕ) (i : Fin a)
    (g : ℕ) (t : Fin s.suff) (z : Addr a (a^(s.level-1))) (x : ℕ → ℂ) :
    FlatWalshNode.idealRow a (descend a w i s) x (pos hA s g t z) =
      (complexPlan (a^(s.level-1)) (.child i) *ᵥ (fun u => x (pos hA s g t u))) z := by
  cases a with
  | zero => omega
  | succ a => exact idealRow_axis (W := w) s i g t z x

variable {p : Parent}

abbrev Address (p : Parent) := Addr (A p.k) (H p.k p.s)
abbrev Vector (p : Parent) := EuclideanSpace ℂ (Fin (extent p))

theorem visit_index (i : Fin (A p.k)) (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff)
    (z : Address p) :
    (visitChart p.hl i (g,z,t)).val = pos (arity_pos p.k) p.s g.val t z := by
  change (cell p.k p.s p.hl (z,t)).val + PhysicalWalshNode.inner (A p.k) p.s * g.val = _
  have he : (active p.k p.s z).val = activeRank (arity_pos p.k) z := rfl
  rw [cell_val, inner_eq p.k p.s p.hl,he]
  unfold pos H
  ring

/-- This is a condition on the *exact complete child operator*, not its
rounded reply, a guard, or an assumption that the child uses the old `run`. -/
def ChildAction (p : Parent) (prog : p.Plans) (v : CoreVisit p.k) : Prop :=
  ∀ (x : EuclideanSpace ℂ (Fin (p.site v).N)) (y : ℕ → ℂ),
    (∀ j : Fin (p.site v).N, y j.val = x j) →
    ∀ j : Fin (p.site v).N, op (prog v) x j =
      FlatWalshNode.idealRow (A p.k) (visitShape p.s v) y j.val

def step (prog : p.Plans) (x : Vector p) (v : CoreVisit p.k) : Vector p :=
  op (p.liftedVisitSegment prog v) x

def slice (x : Vector p) (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff)
    (r : CheckLane p.k) (z : Address p) : ℂ :=
  x (projectionSlot p.hl p.hd g t r.1 (degree r.2) z)

def visit (p : Parent) (src : CoreSource) (r : CheckLane p.k) (i : Fin (A p.k)) : CoreVisit p.k :=
  (src,i,role r.1 (degree r.2))

theorem step_on (prog : p.Plans) (x : Vector p) (g : Fin (groups (W p.k) p.s))
    (t : Fin p.s.suff) (src : CoreSource) (r : CheckLane p.k) (i : Fin (A p.k))
    (hc : ChildAction p prog (visit p src r i)) :
    slice (step prog x (visit p src r i)) g t r =
      complexPlan (H p.k p.s) (.child i) *ᵥ slice x g t r := by
  let v := visit p src r i
  let E := (p.site v).emb
  let u : EuclideanSpace ℂ (Fin (p.site v).N) := WithLp.toLp 2 (fun j => x (E j))
  let y : ℕ → ℂ := fun n => if h : n < (p.site v).N then u ⟨n,h⟩ else 0
  have hy (j : Fin (p.site v).N) : y j.val = u j := by simp [y,j.isLt]
  have hread (z : Address p) : y (pos (arity_pos p.k) p.s g.val t z) = slice x g t r z := by
    rw [← visit_index (p := p) i g t z]
    refine (hy (visitChart p.hl i (g,z,t))).trans ?_
    change x (childLaneEmb p.s p.hl p.hd i (role r.1 (degree r.2)) (visitChart p.hl i (g,z,t))) = _
    rw [visitChart_read]; rfl
  funext z
  have hon := slot_operator_on p.hl p.hd i (prog v).2 x (prog v).1 r.1 (degree r.2) g t z
  refine hon.trans ((hc u y hy (visitChart p.hl i (g,z,t))).trans ?_)
  rw [visit_index (p := p) i g t z]
  exact (axis_geom (arity_pos p.k) p.s (W p.k) i g.val t z y).trans
    (congrArg (fun f => (complexPlan (H p.k p.s) (.child i) *ᵥ f) z) (funext hread))

theorem step_off (prog : p.Plans) (x : Vector p) (g : Fin (groups (W p.k) p.s))
    (t : Fin p.s.suff) (src : CoreSource) {q r : CheckLane p.k} (i : Fin (A p.k))
    (hne : r ≠ q) :
    slice (step prog x (visit p src q i)) g t r = slice x g t r := by
  have hpair : (r.1, degree r.2) ≠ (q.1,degree q.2) := by
    intro h
    exact hne (Prod.ext (Prod.mk.inj h).1
      (Fin.ext (congrArg (@Fin.val (walshShiftCount p.k)) (Prod.mk.inj h).2)))
  funext z
  let v := visit p src q i
  exact slot_operator_off p.hl p.hd i (prog v).2 x (prog v).1 q.1 (degree q.2) r.1 (degree r.2)
    hpair g t z

#print axioms visit_index
#print axioms step_on
#print axioms step_off
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
