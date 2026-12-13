/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeLegPeak

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint
open VisitSplice AstraPredict.Pencil Lift
noncomputable section
set_option maxHeartbeats 320000
variable {p : Parent} {B S M ε : ℝ}

def nextPeak (p : Parent) (ε B : ℝ) := 2 * (forecastNoise p ε + predGain p * B)

structure ScalarCore (p : Parent) (B S M ε : ℝ) : Prop where
  noise : 0 ≤ forecastNoise p ε
  saved : B ≤ (2:ℝ)^(16*p.k)
  check : nextPeak p ε B ≤ (2:ℝ)^(16*p.k)
  first : widthGain p * B ≤ S
  second : widthGain p * nextPeak p ε B ≤ S
  third : widthGain p * nextPeak p ε (nextPeak p ε B) ≤ S
  fourth : widthGain p * legPeak p ε ≤ S
  px : nextPeak p ε B ≤ M
  cube : nextPeak p ε (nextPeak p ε (nextPeak p ε B)) ≤ M
  pz : nextPeak p ε (legPeak p ε) ≤ M
  fz : legPeak p ε ≤ M
  room : 5*M + 3*spike (70*p.k) ≤ (2:ℝ)^(24*p.k)

theorem Peak.mono {x : p.Bank} (h : Peak x B) (e : B ≤ M) : Peak x M := fun i => (h i).trans e

theorem Peak.strong {x : p.Bank} (h : Peak x B) (e : widthGain p * B ≤ S) : Ready x S := by
  intro v
  have hm := (norm_nonneg _).trans (h (slot (p := p) ((v.g,v.w),Classical.arbitrary (Address p),v.t) v.b))
  exact h.ready hm e v

theorem scalar_core (w : Wiring p) (x : p.Bank) (f : RepairCaps p ε) (q : ScalarCore p B S M ε)
    (h : Forecasts (circuit w x) x S ε) (hx : Peak x B) :
    CoreBounds (circuit w x) x M (forecastNoise p ε) := by
  have one := h.first (hx.strong q.first)
  have px := one.peak hx
  have two := h.second (px.strong q.second)
  have ppx := two.peak px
  have three := h.third (ppx.strong q.third)
  have hs := hx.mono q.saved
  have hc := px.mono q.check
  obtain ⟨z,fz⟩ := middle_peaks f w x hc hs h.middle
  have four := h.fourth (z.strong q.fourth)
  exact ⟨hs,hc,one,two,three,four,px.mono q.px,(three.peak ppx).mono q.cube,
    (four.peak z).mono q.pz,fz.mono q.fz,q.room⟩

#print axioms scalar_core
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
