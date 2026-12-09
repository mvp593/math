/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Record.OneNinthSharedDescriptors
import Submission.Record.OneNinthSharpBalance

namespace OAI.QuantitativeVanDerWaerden

/-- The uniform van der Waerden lower bound at coefficient `47431/400000`.
The threshold is independent of the number of colors. -/
theorem uniform_lower_bound_47431_over_400000 :
    ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,
      (k : ℝ) ^ ((47431 / 400000 : ℝ) * k * (Nat.log 2 r : ℝ)) < (W r k : ℝ) :=
  uniformTarget_fortySevenOverFourHundred_of_sharp_outer eventually_oneNinth_sharp_outer

end OAI.QuantitativeVanDerWaerden
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
