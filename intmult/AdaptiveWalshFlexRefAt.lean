/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexReferenceDot

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 450000
variable {X : Type} {r : Regime X} {P : X → Parent} {f : (i : X) → Rect (P i).k}

private theorem flag (b : Bool) : (((if b then 1 else 0 : ZMod 2) == 1)) = b := by decide +revert

variable (a : Environment r P) (frame : r.Has (fun i => Tests.fixedFrame (f i)))
include a frame

theorem ref_all : VectorAt r (n:=fun i => widthTail (P i).k)
    (fun i => refVector (f i) (fun _ => true)) := by
  have len : r.Has (fun i => tally (widthTail (P i).k)) := a.atWidth (Mint.labelLength.times Mint.letters)
  apply vectorBy len
  intro I s j g z hz
  have t := inspect_at (f:=fun i => f (j i)) (g.env a) (g.get frame) z hz
  simp only [BitAt,refVector,Bool.true_and,flag]
  exact t.ez (Easy.snd.compose Easy.fst)

theorem ref_row (k : (i : X) → Fin (widthTail (P i).k)) (hk : r.Has (fun i => tally (k i).val)) :
    VectorAt r (n:=fun i => widthTail (P i).k) (fun i => refVector (f i) (rowSelect (f i) (k i))) := by
  have t := inspect_at (f:=f) a frame k hk
  have len : r.Has (fun i => tally (widthTail (P i).k)) := a.atWidth (Mint.labelLength.times Mint.letters)
  apply vectorBy len
  intro I s j g z hz
  have m := inspect_at (f:=fun i => f (j i)) (g.env a) (g.get frame) z hz
  have eq := ((m.ez (Easy.snd.compose Easy.snd)).pair ((g.get t).ez (Easy.snd.compose Easy.snd))).thenDo Gauss.eqb_poly
  have both := (((g.get t).ez Easy.fst).pair (eq.pair (m.ez (Easy.snd.compose Easy.fst)))).ez
    (Easy.finite (fun x : Bool × Bool × Bool => (x.1 && x.2.1) && x.2.2))
  simpa only [BitAt,refVector,rowSelect,flag,Gauss.eqb,tally_length,Fin.ext_iff] using both

#print axioms ref_all
#print axioms ref_row
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
