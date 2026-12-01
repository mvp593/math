import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Order.Filter.AtTopBot.Basic

namespace BigOSpeedrun.Catalan

/-- Catalan's constant, as the literal series. -/
noncomputable def constant : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2

/-- A strict, eventual approximation inequality at exponent `s`. The threshold on `b`
does not depend on `a`. Fractions need not be reduced. -/
def Endpoint (x s : ℝ) : Prop :=
  ∀ᶠ b : ℕ in Filter.atTop, ∀ a : ℤ,
    (b : ℝ) ^ (-s) < |x - (a : ℝ) / (b : ℝ)|

/-- `x` has irrationality exponent at most `r`: `Endpoint x s` for every `s > r`. -/
def UpperBoundFor (x r : ℝ) : Prop :=
  ∀ s : ℝ, r < s → Endpoint x s

/-- Race target. A smaller nonnegative rational bound is better. -/
def Bound (r : ℚ) : Prop :=
  0 ≤ r ∧ UpperBoundFor constant (r : ℝ)

end BigOSpeedrun.Catalan
