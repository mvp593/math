import Submission.Record.OneNinthSharedDescriptors
import Submission.Record.OneNinthSharpBalance

namespace OAI.QuantitativeVanDerWaerden

/-- Uniform quantitative van der Waerden lower bound at coefficient `1/9`,
with one threshold for every number of colors `r ≥ 2`. -/
theorem uniform_lower_bound_one_ninth :
    ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,
      (k : ℝ) ^ ((1 / 9 : ℝ) * k * (Nat.log 2 r : ℝ)) < (W r k : ℝ) :=
  uniformTarget_oneNinth_of_sharp_outer eventually_oneNinth_sharp_outer

end OAI.QuantitativeVanDerWaerden
