/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPortNetwork
import AdaptiveWalshFlexCutsReady

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Film
open scoped Classical
noncomputable section
set_option maxHeartbeats 470000
set_option synthInstance.maxSize 1024
variable {X : Type} {r : Regime X} {P : X → Parent} {f : (i : X) → Rect (P i).k}

theorem middle_signed (supply : Film.Port.CutSupply) (b : Environment r P)
    (frame : r.Has (fun i => Tests.fixedFrame (f i))) (z : (i : X) → Cross (P i).k)
    (tag : r.Has (fun i => Cross.code (z i))) :
    SignedAt r (n:=fun i => A (P i).k) (fun i => bridgePort (P i).k (f i) (z i)) := by
  have key := tag.ez (show Easy (fun t : Cross.Code4 => t.2.1) by fun_prop)
  have dst := tag.ez (show Easy (fun t : Cross.Code4 => t.2.2.1) by fun_prop)
  have j := tag.ez Easy.fst
  let ok i := (z i).src ∈ bitSources (f i).val ∧ (z i).dst ∈ bitTargets (f i).val
  have test : r.Has (fun i => decide (ok i)) := by
    have a := select_at (f:=f) b frame (fun i => (z i).src) key true
    have t := select_at (f:=f) b frame (fun i => (z i).dst) dst false
    have eq (p q : Prop) [Decidable p] [Decidable q] : decide (p ∧ q) = (decide p && decide q) := by
      apply Bool.eq_iff_iff.mpr; simp
    simpa only [ok,eq,Bool.false_eq_true,ite_true,ite_false] using
      (a.pair t).ez (Easy.finite (fun y : Bool × Bool => y.1 && y.2))
  refine SignedAt.gate (p:=ok) test _ ?_ (fun i h => dif_neg h)
  let l := restrict_access r ok
  have a := EndReady.bridge (r:=restrictTo r ok)
    (u:=fun i : Subtype ok => Film.Port.sourceEnd (f i.val) i.property.1 (z i.val).1)
    (v:=fun i : Subtype ok => Film.Port.targetEnd (f i.val) i.property.2 (z i.val).1)
    (fun l' g' => Film.Port.source_ready (f:=fun i : Subtype ok => f i.val) supply (l.env b)
      (l.get frame) (fun i => (z i.val).src) (fun i => (z i.val).1) (l.get key) (l.get j)
      (fun i => i.property.1) l' g')
    (fun l' g' => Film.Port.target_ready (f:=fun i : Subtype ok => f i.val) supply (l.env b)
      (l.get frame) (fun i => (z i.val).dst) (fun i => (z i.val).1) (l.get dst) (l.get j)
      (fun i => i.property.2) l' g')
  have e (i : Subtype ok) : bridgePort (P i.val).k (f i.val) (z i.val) =
      FreeEnd.bridge (Film.Port.targetEnd (f i.val) i.property.2 (z i.val).1)
        (Film.Port.sourceEnd (f i.val) i.property.1 (z i.val).1) := dif_pos i.property
  simp only [e]; exact a

theorem middle_generated (supply : Film.Port.CutSupply) (b : Environment r P)
    (frame : r.Has (fun i => Tests.fixedFrame (f i))) (z : (i : X) → Cross (P i).k)
    (tag : r.Has (fun i => Cross.code (z i))) :
    Generated r (k:=fun i => (P i).k) (fun i _ => bridgePort (P i).k (f i) (z i)) := by
  apply generateBy b
  intro I s j g _ _
  exact middle_signed (f:=fun i => f (j i)) supply (g.env b) (g.get frame) (fun i => z (j i)) (g.get tag)

#print axioms middle_generated
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
