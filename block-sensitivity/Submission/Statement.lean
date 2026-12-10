/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Submission.OAI.Combinatorics.Sensitivity.Model

namespace BlockSensitivity

open OAI.Paper320

/-- Target statement form (ComparatorChallenges `SensitivitySeparation`, namespace
`OAI.Paper320`, definitions from `OAI.Combinatorics.Sensitivity.Model`, which are
definitionally identical to the Comparator definitions). A proof of
`quantitative_separation` (from `Submission.OAI.Combinatorics.Sensitivity.Separation`)
also gives the fixed-power statement `fixed_power_separation` with exponent
`alpha = log B / log A` for the depth-nine seed (`A = 22 * M^10`,
`B = M^2 * (2 * M^2 + 1)^9`, `M = 9^10`, `alpha ≈ 2.00025240714`).

The target exponent for this problem is `2.144`: there should be a family with
`(sensitivity f : ℝ) ^ (2.144 : ℝ) ≤ blockSensitivityAt f (fun _ => false)`
(and unbounded block sensitivity), improving the upstream exponent above. -/
def Bound (alpha : ℚ) : Prop :=
  ∃ (n : ℕ → ℕ) (F : ∀ m : ℕ, (Fin (n m) → Bool) → Bool),
    (∀ m : ℕ, 1 ≤ m →
      0 < n m ∧ F m (fun _ => false) = false ∧
      (∃ x y : Fin (n m) → Bool, F m x ≠ F m y) ∧
      (sensitivity (F m) : ℝ) ^ (alpha : ℝ) ≤
        (blockSensitivityAt (F m) (fun _ => false) : ℝ)) ∧
    Filter.Tendsto
      (fun m : ℕ => (blockSensitivityAt (F m) (fun _ => false) : ℝ))
      Filter.atTop Filter.atTop

end BlockSensitivity
