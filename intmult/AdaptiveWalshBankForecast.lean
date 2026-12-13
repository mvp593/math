/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankCost
import AdaptiveWalshBankHorner
import AdaptiveWalshStrokeForecastGap

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
open AstraWeighted.Recenter
noncomputable section

theorem forecast_errors {p : Parent} {z : ℝ} (e : At p z (1 / (2:ℝ)^(70*p.k)) 0 0) :
    At p z (forecastNoise p (span p * z)) 3 14 :=
  e.plus (horner e.space (e.space.plus (film_cost e))).twice

#print axioms forecast_errors
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
