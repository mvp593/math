/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinPairTurn

namespace AdaptiveTape.NativeFourier.ThinRun.Spatial
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec NativeSite.AstraMint
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

private theorem paired {I X Y Z : Type} [Codec X] [Codec Y] [Codec Z] [Inhabited Z]
    {R N n : I → ℕ} {head : I → X} {x y : I → Y} (u v : (i : I) → Fin (n i) → Z)
    (a : Fast R N (fun i => (head i,x i)) (fun i => List.ofFn (u i)))
    (b : Fast R N (fun i => (head i,y i)) (fun i => List.ofFn (v i))) :
    Fast R N (fun i => (head i,x i,y i)) (fun i => List.ofFn fun j => (u i j,v i j)) := by
  have h := (a.start.easy Easy.fst).pair
    ((a.start.easy Easy.snd).pair (b.start.easy Easy.snd))
  have p := (Fast.easy h (Easy.fst.pair (Easy.snd.compose Easy.fst))).thenDo a
  have q := (Fast.easy h (Easy.fst.pair (Easy.snd.compose Easy.snd))).thenDo b
  have r := p.pair q
  refine (r.thenDo (Fast.easy r.finish align_easy)).eq ?_
  intro i
  exact align_eq (N := n) (fun j => u j.1 j.2) (fun j => v j.1 j.2) i

theorem pairIn (hr : Axes) (x y : Family) :
    Fast Case.R Case.N (fun v => (Mask.ctx v,flat x v,flat y v)) (together x y) :=
  paired (n := Case.count) (line x) (line y) (turn hr x).1 (turn hr y).1

theorem input (hr : Axes) : Fast Case.R Case.N Case.source spatialInputs := by
  have h : (fun v => (Mask.ctx v,flat px v,flat xx v)) = Case.source := by
    funext v
    simp only [Case.source,Stock.pair,Plan.stored,Values.stored,metaStock,Mask.ctx,flat,px,xx]
  rw [← h]
  exact pairIn hr px xx

theorem output (hr : Axes) (x y : Family)
    (r : Fast Case.R Case.N (fun v => v.endLoop true) (fun v => (Mask.ctx v,together x y v))) :
    Fast Case.R Case.N (fun v => v.endLoop true) (fun v => (flat x v,flat y v)) := by
  have u := r.thenDo (Fast.easy r.finish (Easy.fst.pair (Easy.snd.compose (Easy.mapping Easy.fst))))
  have w := r.thenDo (Fast.easy r.finish (Easy.fst.pair (Easy.snd.compose (Easy.mapping Easy.snd))))
  have a : Fast Case.R Case.N (fun v => v.endLoop true) (fun v => (Mask.ctx v,linesOf x v)) := by
    refine u.eq (fun v => ?_)
    simp only [together,List.map_ofFn,Function.comp_def,linesOf]
  have b : Fast Case.R Case.N (fun v => v.endLoop true) (fun v => (Mask.ctx v,linesOf y v)) := by
    refine w.eq (fun v => ?_)
    simp only [together,List.map_ofFn,Function.comp_def,linesOf]
  exact (a.thenDo (turn hr x).2).pair (b.thenDo (turn hr y).2)

#print axioms input
#print axioms output
end
end AdaptiveTape.NativeFourier.ThinRun.Spatial
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
