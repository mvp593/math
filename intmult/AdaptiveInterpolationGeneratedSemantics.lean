/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationGeneratedWeights

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits

theorem interpolationPolynomialOfCoefficients_coeff (coefficients : List ℤ) :
    ∀ n, (interpolationPolynomialOfCoefficients coefficients).coeff n =
      (coefficients[n]?.getD 0 : ℤ) := by
  induction coefficients with
  | nil => intro n; simp [interpolationPolynomialOfCoefficients]
  | cons a rest ih =>
      intro n
      cases n with
      | zero => simp [interpolationPolynomialOfCoefficients]
      | succ n =>
          change (Polynomial.C a + Polynomial.X *
            interpolationPolynomialOfCoefficients rest).coeff (n + 1) =
            ((a :: rest)[n + 1]?.getD 0 : ℤ)
          rw [Polynomial.coeff_add, Polynomial.coeff_C_succ,
            Polynomial.coeff_X_mul]
          simpa using ih n

private theorem signedBankWeightFold_width (bank : List Word)
    (nodes : List (Tally × (Bool × Word))) (initial : Tally × (Bool × Word)) :
    (signedBankWeightFold nodes bank initial).1 = initial.1 := by
  induction nodes generalizing initial with
  | nil => rfl
  | cons node rest ih =>
      change (rest.foldl (fun state node =>
        signedBankWeightUpdate bank node state)
          (signedBankWeightUpdate bank node initial)).1 = initial.1
      calc
        _ = (signedBankWeightUpdate bank node initial).1 :=
          ih (signedBankWeightUpdate bank node initial)
        _ = initial.1 := rfl

/-- Arithmetic contract for the runtime-width bounded fold. The bounded task
uses a single command with width in the parked state; this theorem transfers
any explicit per-step no-overflow invariant to its exact signed sum. -/
theorem runtimeSignedIndexedWeightFold_value_of_stepInvariant
    (bank : List Word) (nodes : List RuntimeSignedIndexedTerm) (width : Tally)
    (P : Tally × RuntimeSignedAccumulator → Prop)
    (hinitial : P (width, (false, [])))
    (hstep : ∀ state node, P state →
      P (signedBankWeightUpdate bank node state) ∧
        signedMagnitudeValue (signedBankWeightUpdate bank node state).2 =
          signedMagnitudeValue state.2 + signedBankWeightTerm bank node) :
    P (width, runtimeSignedIndexedWeightFold nodes bank width) ∧
      signedMagnitudeValue (runtimeSignedIndexedWeightFold nodes bank width) =
        (nodes.map (signedBankWeightTerm bank)).sum := by
  have h := signedBankWeightFold_value_of_stepInvariant bank nodes
    (width, (false, [])) P hinitial hstep
  rcases h with ⟨hp, hv⟩
  let final := signedBankWeightFold nodes bank (width, (false, []))
  have hwidth : final.1 = width := signedBankWeightFold_width bank nodes _
  have hpair : final = (width, final.2) := by
    apply Prod.ext
    · exact hwidth
    · rfl
  constructor
  · rw [runtimeSignedIndexedWeightFold_eq_signedBankWeightFold]
    change P (width, final.2)
    rw [← hpair]
    exact hp
  · rw [runtimeSignedIndexedWeightFold_eq_signedBankWeightFold]
    simpa [final, signedMagnitudeValue] using hv

#print axioms runtimeSignedIndexedWeightFold_value_of_stepInvariant

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
