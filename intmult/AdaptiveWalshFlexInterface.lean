/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexRelabel
import AdaptiveWalshBankCore

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot FixedPoint
open WalshGeneratedPhysical VisitSplice AstraWeighted Recenter
noncomputable section
set_option maxHeartbeats 410000
variable {P : Parent} {S C D ε F : ℝ}

abbrev tasks (o : Ops P) (c : Calls P) (src : CoreSource) (x : P.Bank) :=
  Route.jobs P (Forecast.wrap P x (driver o c)) src x

/-- The only numerical obligation at the predictor boundary. There is no
hypothesis on child results until their respective inputs are in range. -/
def Sound (o : Ops P) := ∀ {S C D ε F : ℝ}, Film.Fence P S C ε F → Film.Enclosed P (2*F) D ε →
  ∀ (c : Calls P) (src : CoreSource) (x : P.Bank) {B : ℝ}, Peak x B → widthGain P * B ≤ S →
    Pending D ε (tasks o c src x) → Cleared D ε (tasks o c src x) ∧
      PredictsAt x (Lookup.evaluate P (driver o c) src x) (forecastNoise P ε)

/-- A sufficient simulation criterion: auxiliary coordinates can be changed
on entry and exit. Only the reference trace is used in the error proof. -/
def Simulates (o : Ops P) := ∀ (c : Calls P) (src : CoreSource) (x : P.Bank),
  ∃ r : Calls P,
    Lookup.evaluate P (driver o c) src x = Gauge.pull (Lookup.evaluate P (driver (Film.ops P) r) src (Gauge.push x)) ∧
    ∀ D ε, Pending D ε (tasks o c src x) → Pending D ε (tasks (Film.ops P) r src (Gauge.push x)) ∧
      (Cleared D ε (tasks (Film.ops P) r src (Gauge.push x)) → Cleared D ε (tasks o c src x))

theorem Simulates.sound {o : Ops P} (sim : Simulates o) : Sound o := by
  intro S C D ε F fence enc c src x B hx fit h
  obtain ⟨r,e,t⟩ := sim c src x
  obtain ⟨hr,back⟩ := t D ε h
  obtain ⟨ok,estimate⟩ := predict_checked fence enc r src (Gauge.push x) ((Gauge.push_peak hx).strong fit) hr
  refine ⟨back ok,?_⟩
  rw [e]
  have q := Gauge.pull_predicts estimate
  rw [Gauge.pull_push] at q
  exact q

#print axioms Simulates.sound
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
