/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Combinatorics.ProgressionColoring.Model

namespace OAI.QuantitativeVanDerWaerden

/-- Fixed frozen Ramsey model; only the exponent coefficient is a parameter. -/
def UniformTarget (c : ℝ) : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,
    (k : ℝ) ^ (c * k * (Nat.log 2 r : ℝ)) < (W r k : ℝ)

end OAI.QuantitativeVanDerWaerden
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
