/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankStages

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
open OAI.Computability.NearSquareRoot WalshGeneratedPhysical
open AstraWeighted Recenter Lift AstraPredict.Pencil.Film
noncomputable section
set_option maxHeartbeats 330000

structure Streams (p : Parent) (M N ε D : ℝ) : Prop where
  first : amplitude p (1+M) (A p.k) ε ≤ D
  second : amplitude p (1+N) (A p.k) ε ≤ D
  third : amplitude p (inputAt p ε M N) (A p.k) ε ≤ D
  nn : 0 ≤ inputAt p ε M N

variable {p : Parent} {B z D T : ℝ}

theorem Room.streams (a : Room p.k (widthGain p) B z D T) :
    Streams p (turn p (widthGain p * z) B) B (widthGain p * z) D := by
  have e : Rel p z (spike (60*p.k)) 0 0 := a.seed
  have f : Rel p z (forecastNoise p (widthGain p * z)) 3 14 :=
    forecast_errors (e.finer (show 60*p.k ≤ 70*p.k by omega))
  have h := a.reset f (by decide) (by decide)
  have px := (h.plus (Major.predict (p := p) a.saved)).twice
  have u := px.space.batch (by positivity) (scale_reserve p.k)
  have v := a.saved.space.batch (by positivity) (scale_reserve p.k)
  have r := (u.plus v).response
  have si := a.reset (repair_errors e).1 (by decide) (by decide)
  have input := (a.one.plus si.twice).plus r.twice
  have ep := a.reset (Major.start p.k a.spatial e.base le_rfl).space (by decide) (by decide)
  have ar := ep.batch (Nat.cast_nonneg _) (arity_reserve p.k)
  exact ⟨a.cap (ar.plus (a.one.plus px).space).twice (by decide) (by decide),
    a.cap (ar.plus (a.one.plus a.saved).space).twice (by decide) (by decide),
    a.cap (ar.plus input.space).twice (by decide) (by decide),input.nn⟩

#print axioms Room.streams
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
