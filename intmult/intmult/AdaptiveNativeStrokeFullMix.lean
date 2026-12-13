/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePencil
import AdaptiveNativeAstraBookMix

namespace AdaptiveTape.NativeSite.AstraMint.Score.Stroke
open NativeFourier NativeFourier.Axis AstraPivot.Recipe
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
variable {I : Type} {A : Score I} (t : Stroke A)

def combine (x : t.Data) (ys : Fin t.B.m → t.Data) : Mix A := ⟨{t with x},ys⟩

private theorem takeTotal {p d b w m : ℕ} (e : w*b = d) (s : Fin w)
    (a : AstraPivot.Vec p b →+ AstraPivot.Vec p b)
    (f : Fin m → AstraPivot.Vec p b →+ AstraPivot.Vec p b)
    (x : AstraPivot.Vec p d) (y : Fin m → AstraPivot.Vec p d) :
    Pad.take e s (Pad.lift e a x + ∑ j, Pad.lift e (f j) (y j)) =
      a (Pad.take e s x) + ∑ j, f j (Pad.take e s (y j)) := by
  rw [map_add,map_sum]
  simp only [Pad.take_lift]

theorem fullMix (w : Mix A) (r : Fin w.u.B.R) (u : Fin w.u.B.P) (z : Fin w.u.B.S) :
    w.u.fullRow r w.output u z = w.u.fullBias r (w.u.fullRow r w.u.x u z) +
      ∑ j, w.u.fullMove r j (w.u.fullRow r (w.feed j) u z) := by
  apply Pad.ext (w.u.splitClock r)
  intro s
  refine Eq.trans ?_ (takeTotal (w.u.splitClock r) s (AstraPivot.Clock.bias (w.u.piece r) w.u.s.val)
    (AstraPivot.Clock.moved (w.u.piece r) w.u.s.val) (w.u.fullRow r w.u.x u z)
    (fun j => w.u.fullRow r (w.feed j) u z)).symm
  refine (w.u.take_fullRow r w.output u z s).trans ?_
  refine (w.read_output r (cat u s) z).trans ?_
  apply congrArg₂ (· + ·)
  · exact congrArg (AstraPivot.Clock.bias (w.u.piece r) w.u.s.val) (w.u.take_fullRow r w.u.x u z s).symm
  · apply Finset.sum_congr rfl
    intro j _
    exact congrArg (AstraPivot.Clock.moved (w.u.piece r) w.u.s.val j)
      (w.u.take_fullRow r (w.feed j) u z s).symm

#print axioms fullMix
end
end AdaptiveTape.NativeSite.AstraMint.Score.Stroke
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
