/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Statement
import Submission.OAI.Combinatorics.Sensitivity.Separation
import Submission.SharpSeed
import Submission.SharpSeed2
import Submission.SharpSeed3
import Submission.Campaign.Achieves
import Submission.Campaign2144.Reach2144

open OAI.Paper320

/-- Upstream OAI baseline: the depth-nine seed gives a fixed exponent
`alpha = log B / log A > 2` (numerically `≈ 2.00025240714`), not yet `2.144`.
This re-exports the upstream theorem; improving the exponent to `2.144`
is the open target of the `block-sensitivity` problem. -/
theorem BlockSensitivity.baseline_alpha_gt_two :
    ∃ α : ℝ, 2 < α ∧
      ∃ (n : ℕ → ℕ) (F : ∀ m : ℕ, (Fin (n m) → Bool) → Bool),
        (∀ m : ℕ, 1 ≤ m →
          0 < n m ∧ F m (fun _ => false) = false ∧
          (∃ x y : Fin (n m) → Bool, F m x ≠ F m y) ∧
          (sensitivity (F m) : ℝ) ^ α ≤
            (blockSensitivityAt (F m) (fun _ => false) : ℝ)) ∧
        Filter.Tendsto
          (fun m : ℕ => (blockSensitivityAt (F m) (fun _ => false) : ℝ))
          Filter.atTop Filter.atTop :=
  OAI.Paper320.fixed_power_separation

#print axioms BlockSensitivity.baseline_alpha_gt_two
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
