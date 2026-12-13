/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPortNetwork
import AdaptiveWalshFlexCutsReady

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Film
open scoped Classical
noncomputable section
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 1024
variable {X : Type} {r : Regime X} {P : X → Parent} {f : (i : X) → Rect (P i).k}
    (supply : Film.Port.CutSupply) (b : Environment r P) (frame : r.Has (fun i => Tests.fixedFrame (f i)))
include supply b frame

theorem first_generated : Generated r (k:=fun i => (P i).k) (fun i => firstPort (P i).k (f i)) := by
  apply generateBy b
  intro I s j g v key
  let ok i := v i ∈ bitSources (f (j i)).val
  have test : s.Has (fun i => decide (ok i)) := by
    simpa only [ite_true] using select_at (f:=fun i => f (j i)) (g.env b) (g.get frame) v key true
  refine SignedAt.gate (p:=ok) test _ ?_ (fun i h => dif_neg h)
  let l := restrict_access s ok
  have a := EndReady.front (r:=restrictTo s ok)
    (u:=fun i : Subtype ok => Film.Port.sourceEnd (f (j i.val)) i.property 0)
    (fun l' g' => Film.Port.source_ready (f:=fun i : Subtype ok => f (j i.val)) supply (l.env (g.env b))
    (l.get (g.get frame)) (fun i => v i.val) (fun _ => 0) (l.get key) (Regime.fixed (tally 0))
    (fun i => i.property) l' g')
  have e (i : Subtype ok) : firstPort (P (j i.val)).k (f (j i.val)) (v i.val) =
      (Film.Port.sourceEnd (f (j i.val)) i.property 0).front := dif_pos i.property
  simp only [e]; exact a

theorem last_generated : Generated r (k:=fun i => (P i).k) (fun i => lastPort (P i).k (f i)) := by
  apply generateBy b
  intro I s j g v key
  let ok i := v i ∈ bitTargets (f (j i)).val
  have test : s.Has (fun i => decide (ok i)) := by
    simpa only [Bool.false_eq_true,ite_false] using select_at (f:=fun i => f (j i)) (g.env b) (g.get frame) v key false
  refine SignedAt.gate (p:=ok) test _ ?_ (fun i h => dif_neg h)
  let l := restrict_access s ok
  have a := EndReady.back (r:=restrictTo s ok)
    (u:=fun i : Subtype ok => Film.Port.targetEnd (f (j i.val)) i.property 0)
    (fun l' g' => Film.Port.target_ready (f:=fun i : Subtype ok => f (j i.val)) supply (l.env (g.env b))
    (l.get (g.get frame)) (fun i => v i.val) (fun _ => 0) (l.get key) (Regime.fixed (tally 0))
    (fun i => i.property) l' g')
  have e (i : Subtype ok) : lastPort (P (j i.val)).k (f (j i.val)) (v i.val) =
      (Film.Port.targetEnd (f (j i.val)) i.property 0).back := dif_pos i.property
  simp only [e]; exact a

#print axioms first_generated
#print axioms last_generated
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
