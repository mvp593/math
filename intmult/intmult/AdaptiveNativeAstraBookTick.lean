/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotReplay
import AdaptiveNativeAstraPivotLot
import AdaptiveNativeAstraMintAcc
import AdaptiveNativeAstraMintTicks
import AdaptiveNativeAstraMintBeat

/-! One reached clock tick as the shared five-layer arithmetic interpreter. -/
namespace AdaptiveTape.NativeSite.AstraMint.Score.Stroke
open NativeFourier AstraPivot NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512
variable {I : Type} {A : Score I} (u : Stroke A) {k : ℕ}
    (M : Grouping (A.b u.i) (A.p u.i) k) (hp : 2 < A.p u.i)

abbrev B := A.b u.i
abbrev piece (r : Fin u.B.R) := u.B.pencil (A.p u.i) r

def fromBook : u.Data := u.B.push (A.size u.i) (fun r => Recipe.tick (u.piece r) M.W hp
    (Grouping.extend M.head) (u.B.pull (A.size u.i) u.x r) u.s.val)

theorem fromBook_eq : u.fromBook M hp = u.result := by
  refine Eq.trans ?_ (tick_pivot M hp (A.size u.i) u.s u.x)
  refine congrArg (u.B.push (A.size u.i) (K := ZMod (A.p u.i))) (funext fun r => ?_)
  exact Recipe.tick_eq (u.piece r) M.W hp (Grouping.extend M.head) _
    (u.s.isLt.trans_eq (u.B.stages_eq (A.p u.i) r)) _

theorem atClock (r : Fin u.B.R) (prefixes : Lbl (A.p u.i) k → Fin (u.piece r).layout.pre)
    (v : Lbl (A.p u.i) k) (z : Fin u.B.S) :
    Recipe.merged M.W.count hp (AstraPivot.Clock.bias (u.piece r) u.s.val)
      (AstraPivot.Clock.moved (u.piece r) u.s.val)
      (fun w y => AstraPivot.Clock.row (u.piece r) (prefixes w) y (u.B.pull (A.size u.i) u.x r)) v z =
    AstraPivot.Clock.row (u.piece r) (prefixes v) z (u.B.pull (A.size u.i) u.result r) := by
  unfold result
  erw [Batch.pull_tick]
  exact Recipe.shared_eq (u.piece r) M.W hp _ (u.s.isLt.trans_eq (u.B.stages_eq (A.p u.i) r)) _ _ _ _

variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)

theorem physicalTick (t : Stroke (ReadyMint.score H)) :
    t.fromBook (Physical.grouping H t.i) (modulus_spec parameter t.i).2 = t.result :=
  t.fromBook_eq _ _
end
#print axioms fromBook_eq
#print axioms atClock
#print axioms physicalTick
end AdaptiveTape.NativeSite.AstraMint.Score.Stroke
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
