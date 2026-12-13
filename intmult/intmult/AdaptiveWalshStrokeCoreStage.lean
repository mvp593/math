/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeForecastGap
import AdaptiveWalshStrokeTailCell

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint
open VisitSplice Lift
noncomputable section
set_option maxHeartbeats 360000
variable {p : Parent} {M δ η : ℝ}

def Peak (x : p.Bank) (M : ℝ) := ∀ i, ‖value p.k (x i)‖ ≤ M

theorem Accurate.cell {x : p.Bank} {u : Image p} {a : Place p} {part : Bool}
    (h : Accurate x u a part δ) (hx : Peak x M) (b : Shift p.k) (z : Address p) :
    Cell part (x (slot (p := p) (a.1,z,a.2.2) b)) (u b z) M δ := ⟨hx _,h b z⟩

def coreNoise (p : Parent) (δ η : ℝ) := tailNoise p.k δ
  (δ + predGain p * (δ + predGain p * δ)) (δ + predGain p * η) η

def legImage (r : Bool) (x : Image p) : Image p :=
  walshGeneratedInverseLegWithImage r x (walshGeneratedPredictor x)

theorem core_stage (x px ppx cube l fz pl : p.Bank)
    (one : PredictsAt x px δ) (two : PredictsAt px ppx δ) (three : PredictsAt ppx cube δ)
    (four : PredictsAt l pl δ)
    (mp : Peak px M) (mc : Peak cube M) (ml : Peak pl M) (mf : Peak fz M)
    (room : 5*M + 3*spike (70*p.k) ≤ (2:ℝ)^(24*p.k))
    (a : Place p) (part : Bool)
    (hl : Accurate l (legImage (p := p) false (spatial part x a)) a part η)
    (hf : Accurate fz (legImage (p := p) true (spatial part x a)) a part η) :
    Accurate (correctedTail ⟨p,cube,px,fz,pl⟩) (walshGeneratedRepairedCore (spatial part x a))
      a part (coreNoise p δ η) := by
  intro b z
  have h := one a part
  exact tail_gap (h.cell mp b z) ((three.push (two.push h)).cell mc b z)
    ((four.push hl).cell ml b z) (hf.cell mf b z) room

#print axioms core_stage
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
