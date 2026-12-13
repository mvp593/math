/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankNoise
import AdaptiveWalshBankRoom
import AdaptiveWalshBankLeg

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
open AstraWeighted Recenter Lift
noncomputable section
set_option maxHeartbeats 390000

def turn (p : Parent) (ε B : ℝ) := 2 * (forecastNoise p ε + predGain p * B)

structure Stages (p : Parent) (B S ε D : ℝ) : Prop where
  base : 0 ≤ B
  noise : 0 ≤ forecastNoise p ε
  px : 0 ≤ turn p ε B
  small : D ≤ (2:ℝ)^(16*p.k)
  xFits : 1 + B ≤ D
  pxFits : 1 + turn p ε B ≤ D
  raised : inputAt p ε (turn p ε B) B ≤ D
  first : widthGain p * B ≤ S
  second : widthGain p * turn p ε B ≤ S
  third : widthGain p * turn p ε (turn p ε B) ≤ S
  fourth : widthGain p * legAt p ε (turn p ε B) B ≤ S
  cube : turn p ε (turn p ε (turn p ε B)) ≤ D
  fz : legAt p ε (turn p ε B) B ≤ D
  pz : turn p ε (legAt p ε (turn p ε B) B) ≤ D
  room : 5*D + 3*spike (70*p.k) ≤ (2:ℝ)^(24*p.k)

variable {p : Parent} {B z D T : ℝ}

theorem Room.tail (a : Room p.k (widthGain p) B z D T) (hk : 1 ≤ p.k) :
    5*D + 3*spike (70*p.k) ≤ (2:ℝ)^(24*p.k) := by
  have hx := a.small
  have hs := (spike_le (70*p.k)).trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 16*p.k))
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 16*p.k+3 ≤ 24*p.k by omega))
  rw [pow_add]; linarith only [hx,hs]

theorem Room.stages (a : Room p.k (widthGain p) B z D T) (hk : 1 ≤ p.k) :
    Stages p B (ceilingAt p.k (widthGain p) B 4 30) (widthGain p * z) D := by
  have e : Rel p z (spike (60*p.k)) 0 0 := a.seed
  have f : Rel p z (forecastNoise p (widthGain p * z)) 3 14 :=
    forecast_errors (e.finer (show 60*p.k ≤ 70*p.k by omega))
  have h := a.reset f (by decide) (by decide)
  have px := (h.plus (Major.predict (p := p) a.saved)).twice
  have ppx := (h.plus (Major.predict (p := p) px)).twice
  have cube := (h.plus (Major.predict (p := p) ppx)).twice
  have u := px.space.batch (by positivity) (scale_reserve p.k)
  have v := a.saved.space.batch (by positivity) (scale_reserve p.k)
  have r := (u.plus v).response
  obtain ⟨sol,_,rep⟩ := repair_errors e
  have si := a.reset sol (by decide) (by decide)
  have input := (a.one.plus si.twice).plus r.twice
  have leg := (a.reset rep (by decide) (by decide)).plus
    (r.twice.space.lifted.batch (Nat.cast_nonneg _) (check_reserve p.k))
  have pz := (h.plus (Major.predict (p := p) leg)).twice
  refine ⟨a.saved.nn,f.nn,px.nn,a.small,a.cap (a.one.plus a.saved) (by decide) (by decide),
    a.cap (a.one.plus px) (by decide) (by decide),a.cap input (by decide) (by decide),
    ?_,?_,?_,?_,a.cap cube (by decide) (by decide),a.cap leg (by decide) (by decide),
    a.cap pz (by decide) (by decide),a.tail hk⟩
  · exact (a.saved.space.grow (s := 4) (m := 30) (by decide) (by decide)).le
  · exact (px.space.grow (s := 4) (m := 30) (by decide) (by decide)).le
  · exact (ppx.space.grow (s := 4) (m := 30) (by decide) (by decide)).le
  · exact (leg.space.grow (s := 4) (m := 30) (by decide) (by decide)).le

#print axioms Room.stages
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
