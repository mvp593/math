/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPortReady
import AdaptiveWalshFlexSelectAt

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
open private p from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 500000
variable {X : Type} {r : Regime X} {P : X → Parent} {f : (i : X) → Rect (P i).k}

structure CutsAt (r : Regime X) {P : X → Parent} (f : (i : X) → Rect (P i).k) : Prop where
  left : r.Has (fun i => tally (spanSize (f i)))
  right : r.Has (fun i => tally (cuts (f i)).c)
  primal : CutAt r (d:=fun i => extentD (P i).k) (h:=fun i => spanSize (f i)) (c:=fun i => (cuts (f i)).c)
    (fun i => (cuts (f i)).primal)
  dual : CutAt r (d:=fun i => extentD (P i).k) (h:=fun i => spanSize (f i)) (c:=fun i => (cuts (f i)).c)
    (fun i => (cuts (f i)).dual)

def CutSupply := ∀ {X : Type} {r : Regime X} {P : X → Parent} (f : (i : X) → Rect (P i).k),
  Environment r P → r.Has (fun i => Tests.fixedFrame (f i)) → CutsAt r (P:=P) f

variable (supply : CutSupply) (b : Environment r P) (frame : r.Has (fun i => Tests.fixedFrame (f i)))
    (v : (i : X) → WalshFilmLabel (P i).k) (j : (i : X) → Fin (p (P i).k+1))
    (hv : r.Has (fun i => Gather.key (v i))) (hj : r.Has (fun i => tally (j i).val))
include supply b frame hv hj

theorem source_ready (ok : ∀ i, v i ∈ bitSources (f i).val) :
    EndReady r (n:=fun i => A (P i).k) (h:=fun i => spanSize (f i)+spanSize (f i))
      (c:=fun i => (cuts (f i)).c+(cuts (f i)).c) (s:=fun i => p (P i).k+p (P i).k)
      (fun i => sourceEnd (f i) (ok i) (j i)) := by
  intro I t l g
  have a := supply (fun i => f (l i)) (g.env b) (g.get frame)
  exact port_at (h:=fun i => spanSize (f (l i))) (c:=fun i => (cuts (f (l i))).c)
    (g.env b) false (fun i => (cuts (f (l i))).primal) (fun i => (cuts (f (l i))).dim_eq)
    (fun i => v (l i)) (fun i x hx => (geo (P (l i)).k).targetSpan_le_sourceKer _
      (f (l i)).property (ok (l i)) (((cuts (f (l i))).mem_primal x).mpr hx))
    (fun i => j (l i)) a.left a.right (g.get hv) (g.get hj) a.primal

theorem target_ready (ok : ∀ i, v i ∈ bitTargets (f i).val) :
    EndReady r (n:=fun i => A (P i).k) (c:=fun i => spanSize (f i)+spanSize (f i))
      (h:=fun i => (cuts (f i)).c+(cuts (f i)).c) (s:=fun i => p (P i).k+p (P i).k)
      (fun i => targetEnd (f i) (ok i) (j i)) := by
  intro I t l g
  have a := supply (fun i => f (l i)) (g.env b) (g.get frame)
  refine port_at (h:=fun i => (cuts (f (l i))).c) (c:=fun i => spanSize (f (l i)))
    (g.env b) true (fun i => (cuts (f (l i))).dual.trans (LinearEquiv.prodComm _ _ _))
    (fun i => (Nat.add_comm _ _).trans (cuts (f (l i))).dim_eq) (fun i => v (l i))
    (fun i x hx => (geo (P (l i)).k).orthogonal_targetSpan_le_targetKer _
      (ok (l i)) (((cuts (f (l i))).mem_dual x).mpr hx))
    (fun i => j (l i)) a.right a.left (g.get hv) (g.get hj) ?_
  intro x
  exact (a.dual x).trans and_comm

#print axioms source_ready
#print axioms target_ready
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
