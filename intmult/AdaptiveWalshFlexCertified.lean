/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexChargedLaw
import AdaptiveWalshFlexFreeLaw
import AdaptiveWalshFlexSweepReduce

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open VisitSplice

theorem ports_sound (q : Parent) : Sound (Board.ports.operations q) :=
  sound_of_rectangles (charged_law q) (free_law q)

#print axioms ports_sound
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
