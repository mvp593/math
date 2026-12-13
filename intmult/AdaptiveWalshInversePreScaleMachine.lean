/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshInverseSolverRows
import AdaptiveWalshInversePreScale

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

/-- The live, concrete solver pick at one repair degree is made into the
actual pre-scaled integer record row. This is the production encoding path,
not a model of the fraction encoder. -/
noncomputable def walshInversePreScaleMachineRow {k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (second : Bool) (i : Fin (walshRepairChecks k))
    (out : List HermiteFraction × List HermiteFraction) : Data s :=
  walshInverseEncodeRow width (fun _ =>
    walshInverseScaledFraction k (walshInverseSolverPick second i out))

theorem walshInversePreScaleMachine_valid {k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (second : Bool) (i : Fin (walshRepairChecks k))
    (out : List HermiteFraction × List HermiteFraction)
    (h₁ : ∀ q ∈ out.1, hermiteFractionValid q)
    (h₂ : ∀ q ∈ out.2, hermiteFractionValid q) :
    hermiteFractionValid (walshInverseScaledFraction k (walshInverseSolverPick second i out)) := by
  exact walshPreScaleDen_pos _ _ (walshInverseSolverPick_valid second i out h₁ h₂)

theorem walshInversePreScaleMachine_value {k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (second : Bool) (i : Fin (walshRepairChecks k))
    (out : List HermiteFraction × List HermiteFraction) :
    hermiteFractionValue (walshInverseScaledFraction k (walshInverseSolverPick second i out)) =
      hermiteFractionValue (walshInverseSolverPick second i out) / (2:ℚ)^(9*k) := by
  exact walshInverseScaledFraction_value k _

#print axioms walshInversePreScaleMachine_valid
#print axioms walshInversePreScaleMachine_value
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
