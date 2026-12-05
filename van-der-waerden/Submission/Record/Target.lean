import Submission.OAI.Combinatorics.ProgressionColoring.Model

namespace OAI.QuantitativeVanDerWaerden

/-- Fixed frozen Ramsey model; only the exponent coefficient is a parameter. -/
def UniformTarget (c : ℝ) : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,
    (k : ℝ) ^ (c * k * (Nat.log 2 r : ℝ)) < (W r k : ℝ)

end OAI.QuantitativeVanDerWaerden
