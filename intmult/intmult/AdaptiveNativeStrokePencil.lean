/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePad
import AdaptiveNativeAstraBookTick

namespace AdaptiveTape.NativeSite.AstraMint.Score.Stroke
open NativeFourier NativeFourier.Axis AstraPivot NativeLarge NativeCycle NativePairLoop.Path
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec AdaptiveNativeDigitOrdinal
open AstraPivot.Recipe
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

private theorem padOrdinal {P d b w S : ℕ} (e : w*b = d) (eq : P*w*b*S = P*d*S)
    (u : Fin P) (s : Fin w) (c : Fin b) (z : Fin S) :
    cat (cat u (Pad.split e (s,c))) z = Fin.cast eq (idx (cat u s) c z) := by
  apply Fin.ext
  rw [cat_val,cat_val,Fin.val_cast,idx_val,cat_val]
  change (u.val*d+(cat s c).val)*S+z.val = _
  rw [cat_val,← e]
  ring

variable {I : Type} {A : Score I} (t : Stroke A) (r : Fin t.B.R)

abbrev pads := padSpectator t.B.m (AstraPivot.Clock.B (t.piece r))

theorem splitClock : t.pads r * AstraPivot.Clock.B (t.piece r) = t.B.C :=
  (capacity_split (t.piece r).arity (t.piece r).β (t.piece r).start
    (phaseRadixAt_spec (t.piece r).prime)).2

def fullRow (x : t.Data) (u : Fin t.B.P) (z : Fin t.B.S) : AstraPivot.Vec (A.p t.i) t.B.C := fun c =>
  t.B.pull (A.size t.i) x r (cat (cat u c) z)

theorem take_fullRow (x : t.Data) (u : Fin t.B.P) (z : Fin t.B.S) (s : Fin (t.pads r)) :
    Pad.take (t.splitClock r) s (t.fullRow r x u z) =
      AstraPivot.Clock.row (t.piece r) (cat u s) z (t.B.pull (A.size t.i) x r) := by
  funext c
  exact congrArg (t.B.pull (A.size t.i) x r) (padOrdinal (t.splitClock r) (t.piece r).layout.count u s c z)

def fullBias := Pad.lift (t.splitClock r) (AstraPivot.Clock.bias (t.piece r) t.s.val)
def fullMove (j : Fin t.B.m) := Pad.lift (t.splitClock r) (AstraPivot.Clock.moved (t.piece r) t.s.val j)

theorem fullClock {k : ℕ} (M : Grouping t.B (A.p t.i) k) (hp : 2 < A.p t.i)
    (prefixes : Lbl (A.p t.i) k → Fin t.B.P) (v : Lbl (A.p t.i) k) (z : Fin t.B.S) :
    Recipe.merged M.W.count hp (t.fullBias r) (t.fullMove r)
      (fun w => t.fullRow r t.x (prefixes w)) v z = t.fullRow r t.result (prefixes v) z := by
  apply Pad.ext (t.splitClock r)
  intro s
  refine (Pad.merged (t.splitClock r) M.W.count hp
    (AstraPivot.Clock.bias (t.piece r) t.s.val)
    (fun j => AstraPivot.Clock.moved (t.piece r) t.s.val j)
    (fun w => t.fullRow r t.x (prefixes w)) v z s).trans ?_
  simp only [take_fullRow]
  exact t.atClock M hp r (fun w => cat (prefixes w) s) v z

#print axioms splitClock
#print axioms take_fullRow
#print axioms fullClock
end
end AdaptiveTape.NativeSite.AstraMint.Score.Stroke
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
