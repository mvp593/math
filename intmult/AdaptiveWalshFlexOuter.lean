/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexShuffle
import AdaptiveWalshStrokeOuterBank

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open WalshGeneratedPhysical VisitSplice AstraPredict.Pencil
noncomputable section
variable {P : Parent}

theorem before_bank (x : P.Bank) :
    enterCore x = Film.routeBank (fun _ => preChart P.k) x := rfl

theorem after_bank (x : P.Bank) :
    route (postChart P.k) x = Film.routeBank (fun _ => postChart P.k) x := rfl

#print axioms before_bank
#print axioms after_bank
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
