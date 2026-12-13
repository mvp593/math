/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeJobsPass
import AdaptiveWalshStrokeCoreError

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot FixedPoint
open WalshGeneratedPhysical VisitSplice AstraPredict AstraPredict.Pencil
open private split from AdaptiveWalshStrokeMiddleError
noncomputable section
set_option maxHeartbeats 390000
variable {p : Parent} {op : Cmd} {L : ℕ} {S C ε F : ℝ}
variable (u : Uniform (Film.ops p) op L) (f : Film.Fence p S C ε F)

abbrev Ready (x : p.Bank) (S : ℝ) := Film.Strong (Film.read x) S

include u f in
theorem paid_prediction (c : Calls p) (src : CoreSource) (x : p.Bank)
    (h : Job.Close ε (Route.jobs p (Film.script c x) src x)) (hs : Ready x S) :
    PredictsAt x (Lookup.evaluate p (driver (Film.ops p) c) src x) (forecastNoise p ε) := by
  rw [u.eval c src x]
  exact forecast_gap c src f x hs (Film.predictor_paid c src x u h)

structure Forecasts (c : Lookup.Circuit p) (x : p.Bank) (S ε : ℝ) : Prop where
  first : Ready x S → PredictsAt x (c.px x) (forecastNoise p ε)
  second : Ready (c.px x) S → PredictsAt (c.px x) (c.ppx x) (forecastNoise p ε)
  third : Ready (c.ppx x) S → PredictsAt (c.ppx x) (c.pppx x) (forecastNoise p ε)
  fourth : Ready c.z S → PredictsAt c.z c.pz (forecastNoise p ε)
  middle : Job.Close ε c.middle

abbrev wired (a : Casts p) := Pencil.wire (Film.ops p) a

include u f in
theorem ordered_forecasts (a : Casts p) (x : p.Bank)
    (h : Job.Close ε ((circuit (wired a) x).ordered x)) : Forecasts (circuit (wired a) x) x S ε := by
  let c := circuit (wired a) x
  unfold Lookup.Circuit.ordered at h
  obtain ⟨h,h4⟩ := split h
  obtain ⟨h,h3⟩ := split h
  obtain ⟨h,h2⟩ := split h
  obtain ⟨h1,hm⟩ := split h
  exact ⟨paid_prediction u f a.input .input x h1,paid_prediction u f a.px .px (c.px x) h2,
    paid_prediction u f a.ppx .ppx (c.ppx x) h3,paid_prediction u f a.z .z c.z h4,hm⟩

#print axioms ordered_forecasts
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
