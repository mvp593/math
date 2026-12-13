/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankForecast
import AdaptiveWalshBankRepair
import AdaptiveWalshStrokeCoreError

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
open AstraWeighted Recenter Lift
noncomputable section
set_option maxHeartbeats 370000
variable {p : Parent} {z x : ℝ} {l r : ℕ}

theorem Major.moment (a : Rel p z x r l) : Rel p z (momentGain p.k * x) r (l+2) := by
  rw [momentGain,mul_assoc]
  exact a.lifted.batch (Nat.cast_nonneg _) (shift_reserve p.k)

theorem Major.predict (a : Rel p z x r l) : Rel p z (predGain p * x) (r+1) (l+1) := by
  rw [predGain,mul_assoc]
  exact a.space.batch (by positivity) (predict_reserve p.k)

theorem node_errors (a : Rel p z (spike (60*p.k)) 0 0) :
    Rel p z (2 * totalNoise p (forecastNoise p (widthGain p * z)) (widthGain p * z)) 6 26 := by
  have e := a.finer (show 60*p.k ≤ 70*p.k by omega)
  have f : Rel p z (forecastNoise p (widthGain p * z)) 3 14 := forecast_errors e
  have i : Rel p z (imageNoise p (forecastNoise p (widthGain p * z))) 5 20 :=
    (Major.moment (p := p) f).space.response.space.moment
  have g := (repair_errors a).2.2.plus i
  have b := f.plus (Major.predict (p := p) (f.plus (Major.predict (p := p) f)))
  have c := f.plus (Major.predict (p := p) g)
  have four : Rel p z (4 * spike (70*p.k)) 0 2 := by
    rw [show (4:ℝ) = 2 * 2 by norm_num,mul_assoc]
    exact e.twice.twice
  exact ((((four.plus f.twice).plus b).plus c).plus g).twice

#print axioms node_errors
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
