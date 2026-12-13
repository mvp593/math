/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeCoreStage

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint
open VisitSplice Lift AstraPredict.Lookup
noncomputable section
set_option maxHeartbeats 250000
variable {p : Parent} {M δ ε : ℝ}

def core (c : Circuit p) (x : p.Bank) : p.Bank := correctedTail ⟨p,c.pppx x,c.px x,c.fz,c.pz⟩

structure CoreBounds (c : Circuit p) (x : p.Bank) (M δ : ℝ) : Prop where
  saved : Small x
  check : Small (c.px x)
  first : PredictsAt x (c.px x) δ
  second : PredictsAt (c.px x) (c.ppx x) δ
  third : PredictsAt (c.ppx x) (c.pppx x) δ
  fourth : PredictsAt c.z c.pz δ
  px : Peak (c.px x) M
  cube : Peak (c.pppx x) M
  pz : Peak c.pz M
  fz : Peak c.fz M
  room : 5*M + 3*spike (70*p.k) ≤ (2:ℝ)^(24*p.k)

def totalNoise (p : Parent) (δ ε : ℝ) := coreNoise p δ (repairNoise p ε + imageNoise p δ)

theorem core_error (w : Wiring p) (x : p.Bank) (f : RepairCaps p ε) (hd : 0 ≤ δ)
    (h : CoreBounds (circuit w x) x M δ) (jobs : Job.Close ε (circuit w x).middle)
    (a : Place p) (part : Bool) :
    Accurate (core (circuit w x) x) (walshGeneratedRepairedCore (spatial part x a)) a part
      (totalNoise p δ ε) := by
  have legs (r : Bool) := repaired_image f w x h.check h.saved jobs a part r hd (h.first a part)
  exact core_stage x _ _ _ _ _ _ h.first h.second h.third h.fourth h.px h.cube h.pz h.fz h.room
    a part (legs false) (legs true)

#print axioms core_error
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
