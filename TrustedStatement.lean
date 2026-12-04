import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Interval.Finset.Nat

namespace BigOSpeedrun.PrimitiveRoots

open scoped Classical

noncomputable section

def Good (b : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ ¬ (p : ℤ) ∣ b ∧ orderOf (b : ZMod p) = p - 1

def openPrimes (b : ℤ) (x : ℝ) : Finset ℕ :=
  (Finset.Ioo ⌊x⌋₊ ⌈2 * x⌉₊).filter (Good b)

def Bound (a : ℚ) : Prop :=
  ∀ b : ℤ, b ≠ -1 → ¬ IsSquare b →
    ∃ c X : ℝ, 0 < c ∧ 2 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      c * x / Real.log x ^ (a : ℝ) ≤ ((openPrimes b x).card : ℝ)

end

end BigOSpeedrun.PrimitiveRoots
