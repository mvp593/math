/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.PolynomialValues
import IntegerFactoring.SmoothDivision
import Mathlib.Data.Nat.Bits

namespace IntegerFactoring

/-- Factor the absolute value and keep the incidence row only when the norm
is smooth, squarefree over the supplied base, and coprime to the derivative. -/
def simpleSmoothMark (v derivative : Nat) (bases : List Nat) (ticks : List Bool) :
    Option (List (Nat × Nat)) :=
  let row := smoothDivision ticks bases v
  if v ≠ 0 ∧ row.1 = 1 ∧ row.2.all (fun e => decide (e.2 ≤ 1)) = true ∧
      v.gcd derivative = 1 then some row.2 else none

theorem simpleSmoothMark_sound {v derivative : Nat} {bases : List Nat} {ticks : List Bool}
    {row : List (Nat × Nat)} (h : simpleSmoothMark v derivative bases ticks = some row) :
    v ≠ 0 ∧ row.map Prod.fst = bases ∧ factorProduct row = v ∧
      row.all (fun e => decide (e.2 ≤ 1)) = true ∧ v.gcd derivative = 1 := by
  unfold simpleSmoothMark at h
  dsimp only at h
  split at h
  · rename_i hc
    have he : (smoothDivision ticks bases v).2 = row := Option.some.inj h
    subst row
    have hprod := smoothDivision_product ticks bases v
    change factorProduct (smoothDivision ticks bases v).2 * (smoothDivision ticks bases v).1 = v at hprod
    rw [hc.2.1, Nat.mul_one] at hprod
    exact ⟨hc.1, smoothDivision_bases ticks bases v, hprod, hc.2.2.1, hc.2.2.2⟩
  · cases h

abbrev PairedRows := List (Nat × Nat) × List (Nat × Nat)

/-- Norms from the two fields must also be coprime to one another. The bit
slots for the two values are supplied separately. -/
def pairedSmoothMark (left right : Int × Int) (leftBase rightBase : List Nat)
    (leftTicks rightTicks : List Bool) : Option PairedRows :=
  if left.1.natAbs.gcd right.1.natAbs = 1 then
    (simpleSmoothMark left.1.natAbs left.2.natAbs leftBase leftTicks).elim none
      (fun l => (simpleSmoothMark right.1.natAbs right.2.natAbs rightBase rightTicks).elim
        none (fun r => some (l, r)))
  else none

theorem pairedSmoothMark_spec {left right : Int × Int} {leftBase rightBase : List Nat}
    {leftTicks rightTicks : List Bool} {l r : List (Nat × Nat)} :
    pairedSmoothMark left right leftBase rightBase leftTicks rightTicks = some (l, r) ↔
      left.1.natAbs.gcd right.1.natAbs = 1 ∧
      simpleSmoothMark left.1.natAbs left.2.natAbs leftBase leftTicks = some l ∧
      simpleSmoothMark right.1.natAbs right.2.natAbs rightBase rightTicks = some r := by
  unfold pairedSmoothMark
  by_cases h : left.1.natAbs.gcd right.1.natAbs = 1
  · rw [if_pos h]
    cases simpleSmoothMark left.1.natAbs left.2.natAbs leftBase leftTicks <;>
      cases simpleSmoothMark right.1.natAbs right.2.natAbs rightBase rightTicks <;> simp [h]
  · simp [h]

/-- Evaluate the two integer polynomials and apply the three GCD checks
and the squarefree smoothness checks to the exact values. -/
def evaluateMark (x : Int) (left right : List Int) (leftBase rightBase : List Nat)
    (leftTicks rightTicks : List Bool) : Option PairedRows :=
  pairedSmoothMark (polynomialValueDerivative x left) (polynomialValueDerivative x right)
    leftBase rightBase leftTicks rightTicks

theorem evaluateMark_spec {x : Int} {left right : List Int} {leftBase rightBase : List Nat}
    {leftTicks rightTicks : List Bool} {l r : List (Nat × Nat)} :
    evaluateMark x left right leftBase rightBase leftTicks rightTicks = some (l, r) ↔
      (polynomialValue x left).natAbs.gcd (polynomialValue x right).natAbs = 1 ∧
      simpleSmoothMark (polynomialValue x left).natAbs
        (polynomialValue x (derivativeCoefficients left)).natAbs leftBase leftTicks = some l ∧
      simpleSmoothMark (polynomialValue x right).natAbs
        (polynomialValue x (derivativeCoefficients right)).natAbs rightBase rightTicks = some r := by
  rw [evaluateMark, pairedSmoothMark_spec]
  simp only [polynomialValueDerivative_value, polynomialValueDerivative_derivative]

/-- Evaluate a pair at one marking point and allot division slots from the
actual lengths of both absolute values. -/
def evaluateBinaryMark (x : Int) (left right : List Int) (leftBase rightBase : List Nat) : Option PairedRows :=
  let l := polynomialValueDerivative x left
  let r := polynomialValueDerivative x right
  pairedSmoothMark l r leftBase rightBase l.1.natAbs.bits r.1.natAbs.bits

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
