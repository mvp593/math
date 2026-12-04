module

public import Artin.CandidateBridge
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.PrimeCounting

@[expose] public section

namespace Artin

open Filter
open scoped Topology

/-- The actual primes in the dyadic interval `(x, 2*x]`. -/
noncomputable def ambientPrimes (x : ℝ) : Finset ℕ := by
  classical
  exact (Nat.primesLE ⌊2 * x⌋₊).filter (fun p => x < (p : ℝ))

/-- The concrete, unweighted candidate count. The earlier sieve construction
may impose extra conditions, so its candidate set can be smaller than this
one. The closing arithmetic deduction needs only this displayed structure. -/
noncomputable def structuredCandidateCount (a : ℤ) (ε Y x : ℝ) : ℝ :=
  (filteredCard (ambientPrimes x)
    (StructuredCandidate a ⌊Y⌋₊ ⌊x ^ ε⌋₊) : ℝ)

/-- Intermediate bridge 1: the uniform candidate lower bound.

The constants `A`, `Y₀`, and `ε₀` precede the choices of `ε` and `Y`. The
vanishing error and eventual threshold may depend on those choices. This
definition states a proof obligation; it supplies no proof or axiom. -/
def CandidateEstimate (a : ℤ) (A Y₀ ε₀ : ℝ) : Prop :=
  ∀ ε Y : ℝ, 0 < ε → ε < ε₀ → Y₀ ≤ Y → 1 < Y →
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ x : ℝ in atTop,
        (A * ε / Real.log Y + e x) * (x / Real.log x) ≤
          structuredCandidateCount a ε Y x

end Artin
