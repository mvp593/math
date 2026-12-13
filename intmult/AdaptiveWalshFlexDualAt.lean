/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexRefAt

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 430000
variable {X : Type} {r : Regime X} {P : X → Parent} {f : (i : X) → Rect (P i).k}
    (a : Environment r P) (frame : r.Has (fun i => Tests.fixedFrame (f i)))
include a frame

theorem dual_run (x : (i : X) → Bits (1+widthTail (P i).k)) (hx : VectorAt r x) :
    VectorAt r (n:=fun i => 1+widthTail (P i).k) (fun i => walshFreeDualCoordinates (f i).val (x i)) := by
  have one : r.Has (fun _ => tally 1) := Regime.fixed _
  have len : r.Has (fun i => tally (widthTail (P i).k)) := a.atWidth (Mint.labelLength.times Mint.letters)
  obtain ⟨l,t⟩ := hx.parts (n:=fun _ => 1) (m:=fun i => widthTail (P i).k) one len
  rw [parts_iff (n:=fun _ => 1) (m:=fun i => widthTail (P i).k) _ one len]
  constructor
  · apply vectorBy one
    intro I s j g k hk
    simp only [dual_head]
    exact ((l.pull g).get (k:=k) hk).add
      (((ref_all (f:=f) a frame).pull g).dot (t.pull g))
  · apply vectorBy len
    intro I s j g k hk
    simp only [dual_tail]
    exact ((t.pull g).get (k:=k) hk).add
      ((ref_row (f:=fun i => f (j i)) (g.env a) (g.get frame) k hk).dot (t.pull g))

theorem dual_iff (x : (i : X) → Bits (1+widthTail (P i).k)) : VectorAt r x ↔
    VectorAt r (n:=fun i => 1+widthTail (P i).k) (fun i => walshFreeDualCoordinates (f i).val (x i)) := by
  refine ⟨dual_run (f:=f) a frame x,fun h => ?_⟩
  have e (i : X) : walshFreeDualCoordinates (f i).val (walshFreeDualCoordinates (f i).val (x i)) = x i :=
    (walshFreeDualCoordinates (f i).val).symm_apply_apply _
  have t := dual_run (f:=f) a frame _ h
  simp only [e] at t; exact t

theorem primal_iff (x : (i : X) → Bits (1+widthTail (P i).k)) : VectorAt r x ↔
    VectorAt r (n:=fun i => 1+widthTail (P i).k) (fun i => walshFreePrimalCoordinates (f i).val (x i)) := by
  have len : r.Has (fun i => tally (widthTail (P i).k)) := a.atWidth (Mint.labelLength.times Mint.letters)
  exact transposeBy (d:=fun i => 1+widthTail (P i).k) (fun i => walshFreePrimalCoordinates (f i).val)
    (fun i => walshFreeDualCoordinates (f i).val) (tallySum (a:=fun _ => 1) (Regime.fixed _) len)
    (fun i => walshFreeCoordinates_pair (f i).val)
    (fun j g => dual_iff (f:=fun i => f (j i)) (g.env a) (g.get frame)) x

#print axioms primal_iff
#print axioms dual_iff
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
