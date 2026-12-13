/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRowNext
import AdaptiveNativeRowBound
import AdaptiveNativeRowRead

namespace AdaptiveTape.NativePoly
open NativeMatrix NativePrice Polynomial
open OAI.Computability.IntegerMultiplication Code
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def remT := loopStep (step := nextRow)

theorem remT_poly : Poly remT :=
  loopStep_poly nextRow_poly nextRow_length nextRow_bound

theorem remT_enc {n : ℕ} (k : ℕ) {g f : (ZMod p)[X]}
    (hg : g.natDegree < n) (hf : f.natDegree < n) :
    remT (tally k,tally p,enc n g,enc n f) = enc n (iterateLeadingTerm g k f) := by
  simp only [remT,loopStep,tally_length]
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, iterateLeadingTerm]
    rw [nextRow_enc hg hf]
    exact ih (natDegree_leadingTermStep_le.trans_lt hf)

#print axioms remT_poly
#print axioms remT_enc
end
end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
