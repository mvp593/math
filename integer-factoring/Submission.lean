/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import UpstreamDriverWithGRH

open Filter

/-- The claimed two-thirds bound, with the machine model and binary encoding
spelled out directly for review against the integer-factoring problem. -/
theorem factoring_bound :
    ∃ M : Turing.TM2ComputableInTime Computability.encodeNat Computability.encodeNat Nat.minFac,
      (∀ k, Finite (M.tm.Γ k)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in Filter.atTop,
          (M.time b : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) ^ ((2 : ℝ) / 3 + ε)) :=
  IntegerFactoring.factoring_twoThirds

#print axioms factoring_bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
