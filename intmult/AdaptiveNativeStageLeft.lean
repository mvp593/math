/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairClose

/-!
`FrameStage.onLeft`: run a stage on the left component of a root fork while
parking the right component untouched, adapting `FrameStage.onLeftTask`'s
actual callback (split root, run on left over the parked pile, pack).
The recursive calls are retained definitionally.
-/

namespace AdaptiveTape.InterchangeFrameExec

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space

noncomputable section

namespace FrameStage

/-- Run `s` on the left child of a root fork, leaving the right child
`z` parked untouched: `.fork (x i) (z i) ↦ .fork (y i) (z i)`. -/
def onLeft {I : Type*} {x y : I → Tree} (s : FrameStage I x y) (z : I → Tree) :
    FrameStage I (fun i => .fork (x i) (z i)) (fun i => .fork (y i) (z i)) where
  cmd := onLeftCmd s.cmd
  calls := s.calls
  work := fun i => s.work i + 7
  cells := fun i => (x i).count + (y i).count + (z i).count + s.cells i + 2
  stack := fun i => s.stack i + 1
  run := fun i parent env time data depth ih deck base room => by
    let cap := base + (((x i).count + (y i).count + (z i).count + s.cells i + 2) +
      InterchangeSpace.childPeak data (s.calls i))
    let ret := (s.stack i + 1) + InterchangeSpace.childPeak depth (s.calls i)
    have parked : DeckCap (base + (z i).count) (pile 0 (z i) deck) :=
      room.pile 0 (z i)
    have inner := s.run i parent env time data depth ih (pile 0 (z i) deck)
      (base + (z i).count) parked
    have innerMono := inner.mono le_rfl
      (show base + (z i).count +
          (s.cells i + InterchangeSpace.childPeak data (s.calls i)) ≤ cap by
        dsimp only [cap]; omega)
      le_rfl
    have hOutCap : DeckCap cap (pile 0 (.fork (y i) (z i)) deck) :=
      (room.pile 0 (.fork (y i) (z i))).mono (by
        change base + ((y i).count + (z i).count + 1) ≤ cap
        dsimp only [cap]
        omega)
    have hInCap : DeckCap cap (pile 0 (.fork (x i) (z i)) deck) :=
      (room.pile 0 (.fork (x i) (z i))).mono (by
        change base + ((x i).count + (z i).count + 1) ≤ cap
        dsimp only [cap]
        omega)
    have packStep : BoundedFits (parent :: env) (pack 0)
        (pile 0 (y i) (pile 0 (z i) deck)) (pile 0 (.fork (y i) (z i)) deck)
        1 cap ret :=
      BoundedFits.pack (y i) (z i) deck 0 (parent :: env) hOutCap
    have bodyStep := innerMono.join packStep
      (show (s.stack i + InterchangeSpace.childPeak depth (s.calls i)) + 1 ≤ ret by
        dsimp only [ret]; omega)
    have fullStep := BoundedFits.pair (c := fun _ => .pass) bodyStep hInCap
      (show 1 ≤ ret by dsimp only [ret]; omega)
    exact fullStep.mono
      (show s.work i + ((s.calls i).map time).sum + 1 + 2 + 4 ≤
        s.work i + 7 + ((s.calls i).map time).sum by omega)
      le_rfl le_rfl

/-- `onLeft` retains the original stage's recursive calls definitionally. -/
theorem onLeft_calls {I : Type*} {x y : I → Tree} (s : FrameStage I x y) (z : I → Tree) :
    (onLeft s z).calls = s.calls := rfl

/-- Local cost of `onLeft`: the original local cost plus the parked
component and both fork components, plus a constant overhead. -/
theorem onLeft_localCost {I : Type*} {x y : I → Tree} (s : FrameStage I x y) (z : I → Tree)
    (i : I) :
    (onLeft s z).localCost i ≤
      s.localCost i + (z i).count + (x i).count + (y i).count + 100 := by
  unfold onLeft localCost
  simp only [max_le_iff]
  omega

#print axioms onLeft_calls
#print axioms onLeft_localCost

end FrameStage

end

end AdaptiveTape.InterchangeFrameExec
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
