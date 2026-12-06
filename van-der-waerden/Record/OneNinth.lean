/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Record.FortySevenOverFourHundred

namespace OAI.QuantitativeVanDerWaerden

/-- Uniform quantitative van der Waerden lower bound at coefficient `1/9`,
with one threshold for every number of colors `r ≥ 2`. -/
theorem uniform_lower_bound_one_ninth :
    ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,
      (k : ℝ) ^ ((1 / 9 : ℝ) * k * (Nat.log 2 r : ℝ)) < (W r k : ℝ) :=
  uniformTarget_mono (by norm_num) uniform_lower_bound_forty_seven_over_four_hundred

end OAI.QuantitativeVanDerWaerden
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
