/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPivotBits

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
open private walshFeatureIndex from AdaptiveWalshRectangleSystem
open private walshFreeConstraintSet walshFreeSplitCoordinates_pair from AdaptiveWalshFreeCharts
noncomputable section
set_option maxHeartbeats 440000
variable {X : Type} {r : Regime X} {P : X → Parent} {f : (i : X) → Rect (P i).k}

abbrev mask {k : ℕ} (g : Rect k) := walshFreeConstraintSet g.val

theorem head_feature {L b : ℕ} (g : FreeBitRectangle 2 L b) (t : Fin 1) :
    walshFreeConstraintCoordinate g.val (Fin.castAdd (L*2^b) t) = true := by
  rw [walshFreeConstraintCoordinate,walshFeatureIndex,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd]; rfl

theorem pivot_mask (a : Environment r P) (frame : r.Has (fun i => Tests.fixedFrame (f i))) :
    MaskAt r (d:=fun i => 1+widthTail (P i).k) (fun i => mask (f i)) := by
  have len : r.Has (fun i => tally (widthTail (P i).k)) := a.atWidth (Mint.labelLength.times Mint.letters)
  have tail : r.Has (fun i => List.ofFn (isPivot (f i))) := by
    apply tableBy len
    intro I s j g t ht
    exact (inspect_at (f:=fun i => f (j i)) (g.env a) (g.get frame) t ht).ez Easy.fst
  have e {k : ℕ} (g : Rect k) : (List.ofFn fun t => decide (t ∈ mask g)) =
      [true] ++ List.ofFn (isPivot g) := by
    rw [List.ofFn_add]
    simp [mask,walshFreeConstraintSet]
    exact ⟨head_feature g 0,rfl⟩
  unfold MaskAt; simp only [e]
  exact ((Regime.fixed [true]).pair tail).ez Easy.append

theorem pivot_split (a : Environment r P) (w : MaskAt r (d:=fun i => 1+widthTail (P i).k)
    (fun i => mask (f i))) :
    CutAt r (d:=fun i => 1+widthTail (P i).k) (h:=fun i => (mask (f i)).card)
      (c:=fun i => ((mask (f i))ᶜ).card) (fun i => walshFreeSplitCoordinates (f i).val) := by
  have hd : r.Has (fun i => tally (1+widthTail (P i).k)) :=
    tallySum (a:=fun _ => 1) (b:=fun i => widthTail (P i).k) (Regime.fixed _)
      (a.atWidth (Mint.labelLength.times Mint.letters))
  refine splitBy _ hd (fun i => walshFreeSplitCoordinates_pair (f i).val) ?_
  intro I s j g x hx
  have b : MaskAt s (d:=fun i => 1+widthTail (P (j i)).k) (fun i => mask (f (j i))) :=
    g.get (f:=fun i => List.ofFn fun t => decide (t ∈ mask (f i))) w
  exact ⟨b.select (g.get hd) hx,b.compl.select (g.get hd) hx⟩

#print axioms pivot_mask
#print axioms pivot_split
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
