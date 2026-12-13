/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeSampleGap
import AdaptiveWalshStrokeSolved
import AdaptiveWalshStrokeLeg

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Matrix Lift
noncomputable section
set_option maxHeartbeats 400000
variable {p : Parent}

abbrev Checks (p : Parent) := Place p → Bool → Check p.k → ℚ

def checks (x : p.Bank) : Checks p := fun a part => exactCheck part x a

def correctionCell (x y : Checks p) (r : Bool) (a : Place p) (l : Check p.k) : ℂ :=
  ⟨(aim a r l (x a) (y a) true : ℝ), (aim a r l (x a) (y a) false : ℝ)⟩

def inverseCell (x y : Checks p) (r : Bool) (a : Place p) (l : Check p.k) :=
  (spectrum p *ᵥ fun z => correctionCell x y r (a.1,z,a.2.2) l) a.2.1

def correctionLeg (x y : Checks p) (r : Bool) (a : Place p) (b : Shift p.k) :=
  ∑ l : Check p.k, (b.val:ℂ)^l.val * inverseCell x y r a l

def residual (k : ℕ) (d e : ℝ) := StrokeKernel.responseGain k * (d+e)

def inverseCost (p : Parent) (ε d e : ℝ) := laneCost p ε (spike (60*p.k) + 2 * residual p.k d e)

def solverFits (x y : Checks p) (r : Bool) (d e : ℝ) := ∀ a l part,
  residual p.k d e + |(aim a r l (x a) (y a) part : ℝ)| ≤ (2:ℝ)^(23*p.k)

def within (u : p.Bank) (x : Checks p) (d : ℝ) := ∀ a part l,
  ‖(hermiteFractionValue (sample part u a l) : ℝ) - x a part l‖ ≤ d

def input (u v : p.Bank) (r : Bool) := raised (inverseInput p (results u v) r)

theorem checked_within (hlog : 4076863488 ≤ Nat.clog 2 (2+p.k)) (prog : p.Programs) (src : CoreSource)
    (x : p.Bank) (hx : Small x) {ε : ℝ} (h : SerialReplies prog src (formed x) ε) :
    within (checked prog src x) (checks x) (sampleCost p ε) := sample_gap hlog prog src x hx h

variable (u v : p.Bank) (x y : Checks p) (r : Bool) (prog : p.Programs) (src : CoreSource)
    {ε d e : ℝ}

theorem inverse_gap (hk : 2 ≤ p.k) (width : p.s.w = componentBits p.k)
    (hu : within u x d) (hv : within v y e) (fit : solverFits x y r d e)
    (reply : SerialReplies prog src (input u v r) ε) (a : Place p) (l : Check p.k) :
    ‖value p.k (converted prog src (input u v r) (checkSlot a l)) - inverseCell x y r a l‖ ≤
      inverseCost p ε d e := by
  unfold inverseCell inverseCost
  refine converted_gap prog src (input u v r) a l reply (fun z => correctionCell x y r (a.1,z,a.2.2) l) ?_
  intro z
  exact solved_gap hk width u v (a.1,z,a.2.2) r l _ _ (hu _) (hv _) (fit _ l)

def legCost (p : Parent) (b : Shift p.k) (ε d e : ℝ) :=
  spike (70*p.k) + cost p.k b.val (walshRepairChecks p.k) (inverseCost p ε d e)

theorem correction_gap (hk : 2 ≤ p.k) (width : p.s.w = componentBits p.k)
    (hu : within u x d) (hv : within v y e) (fit : solverFits x y r d e)
    (reply : SerialReplies prog src (input u v r) ε) (a : Place p) (b : Shift p.k)
    {U : ℝ} (mag : ∀ l, inverseCost p ε d e + ‖inverseCell x y r a l‖ ≤ U)
    (room : cost p.k b.val (walshRepairChecks p.k) U ≤ (2:ℝ)^(24*p.k))
    (hu0 : 0 ≤ U) (he : 0 ≤ inverseCost p ε d e) :
    ‖value p.k (leg (lowered (converted prog src (input u v r))) (slot a b)) - correctionLeg x y r a b‖ ≤
      legCost p b ε d e := by
  have err := inverse_gap u v x y r prog src hk width hu hv fit reply a
  refine leg_gap _ a b (inverseCell x y r a) hu0 he ?_ err room
  intro l
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add (err l) le_rfl).trans (mag l))

#print axioms checked_within
#print axioms correction_gap
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
