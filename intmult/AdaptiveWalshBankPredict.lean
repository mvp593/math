/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankPrefix
import AdaptiveWalshStrokeJobsCore

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint
open WalshGeneratedPhysical VisitSplice AstraPredict AstraPredict.Pencil
noncomputable section
set_option maxHeartbeats 370000
variable {p : Parent} {S C D ε F : ℝ}

theorem predict_checked (f : Film.Fence p S C ε F) (a : Film.Enclosed p (2*F) D ε)
    (c : Calls p) (src : CoreSource) (x : p.Bank) (hs : Ready x S)
    (h : Pending D ε (Route.jobs p (Film.script c x) src x)) :
    Cleared D ε (Route.jobs p (Film.script c x) src x) ∧
      PredictsAt x (Lookup.evaluate p (driver (Film.ops p) c) src x) (forecastNoise p ε) := by
  have clear := Film.clear_predictor c src x f a hs h
  refine ⟨clear,?_⟩
  rw [Film.eval_actual]
  apply forecast_gap c src f x hs
  intro l n r eq
  have main := Film.main_paid c src x clear.close
  rw [eq,List.flatMap_append,List.flatMap_cons] at main
  have tail := main.split.2
  rw [Film.prefix_actual] at tail
  rw [← Film.stage_read]
  exact Film.one_paid c src x (l.foldl (update c src x (Film.ops p)) (Forecast.seed p x)) n tail.split.1

#print axioms predict_checked
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
