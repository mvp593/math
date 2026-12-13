/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFullMix

namespace AdaptiveTape.NativeSite.AstraMint.Score.Stroke
noncomputable section
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 512
variable {I : Type} {A : Score I} (t : Stroke A)

theorem combineSum (x : t.Data) (ys : Fin t.B.m → t.Data) (r : Fin t.B.R)
    (u : Fin t.B.P) (z : Fin t.B.S) :
    t.fullRow r (t.combine x ys).output u z = t.fullBias r (t.fullRow r x u z) +
      ∑ j, t.fullMove r j (t.fullRow r (ys j) u z) :=
  fullMix (t.combine x ys) r u z

#print axioms combineSum
end
end AdaptiveTape.NativeSite.AstraMint.Score.Stroke
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
