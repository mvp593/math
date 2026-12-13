/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokePredictorGap
import AdaptiveWalshStrokeFenced

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice AstraPredict.Pencil
noncomputable section
set_option maxHeartbeats 420000
variable {p : Parent} {S C ε F : ℝ}

def forecastNoise (p : Parent) (ε : ℝ) := Film.radius p (Film.errorPer p ε)

theorem read_part (x : p.Bank) (a : Place p) (part : Bool) (b : Shift p.k) (z : Address p) :
    Film.idealAt (Film.read x) a.1.1 a.2.2 a.1.2 b z (!part) =
    walshGeneratedPredictor (spatial part x a) b z := by
  rw [Film.idealAt,walshFilmPredictor_eq]
  cases part <;> rfl

theorem forecast_gap (c : Calls p) (src : CoreSource) (f : Film.Fence p S C ε F) (x : p.Bank)
    (hs : Film.Strong (Film.read x) S) (rep : Film.PredictorReplies c src (Film.read x) ε)
    (a : Place p) (part : Bool) :
    Accurate (predict c src x (Film.ops p)) (walshGeneratedPredictor (spatial part x a)) a part
      (forecastNoise p ε) := by
  intro b z
  have e := Film.fenced_error c src f x hs rep a.1.1 a.2.2 a.1.2 b z
  rw [← read_part,← cast_gap]
  have sel (y : p.Bank) : spatial part y a b z = WalshGeneratedPhysical.component (!part)
      (Film.read y a.1.1 a.2.2 a.1.2 b z) := by cases part <;> rfl
  rw [sel]
  refine (Film.part_le _ _ _ _ ?_).trans e
  cases part <;> simp

def PredictsAt (x y : p.Bank) (d : ℝ) := ∀ a part,
  Accurate y (walshGeneratedPredictor (spatial part x a)) a part d

theorem PredictsAt.push {x y : p.Bank} {d δ : ℝ} (h : PredictsAt x y d)
    {u : Image p} {a : Place p} {part : Bool} (hx : Accurate x u a part δ) :
    Accurate y (walshGeneratedPredictor u) a part (d + predGain p * δ) := by
  intro b z
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h a part b z) (Near.predictor hx b z))

#print axioms forecast_gap
#print axioms PredictsAt.push
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
