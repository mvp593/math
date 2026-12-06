/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.PolynomialValuesMachine
import IntegerFactoring.MarkEvaluation
import IntegerFactoring.ModularArithmeticMachine
import IntegerFactoring.SmoothDivisionMachine
import ToTuring.Lib.Int
import ToTuring.Lib.List1

namespace IntegerFactoring

open Groundwork

private abbrev SmoothRow := Nat × List (Nat × Nat)
private abbrev SmoothCheckInput := Nat × Nat × SmoothRow

private def simpleSmoothMarkFromRow (p : SmoothCheckInput) : Option (List (Nat × Nat)) :=
  if p.1 ≠ 0 ∧ p.2.2.1 = 1 ∧
      p.2.2.2.all (fun e => decide (e.2 ≤ 1)) = true ∧ p.1.gcd p.2.1 = 1 then
    some p.2.2.2
  else none

private theorem simpleSmoothMarkFromRow_polyT : PolyT simpleSmoothMarkFromRow := by
  let P := SmoothCheckInput
  have input := PolyT.id' (α := P)
  have number := PolyT.fst input
  have derivative := PolyT.fst (PolyT.snd input)
  have row := PolyT.snd (PolyT.snd input)
  have hrow := PolyT.snd row
  have hgcd : PolyT (fun p : P => p.1.gcd p.2.1) :=
    PolyT.comp gcd_polyT (PolyT.prodMk number derivative)
  have entry := PolyT.snd (PolyT.id' (α := P × (Nat × Nat)))
  have hentry : PolyT (fun q : P × (Nat × Nat) => decide (q.2.2 ≤ 1)) :=
    PolyT.decide_le (PolyT.snd entry) (PolyT.const 1)
  have hsmall : PolyT (fun p : P => p.2.2.2.all (fun e => decide (e.2 ≤ 1))) :=
    PolyT.all (f := fun (_ : P) e => decide (e.2 ≤ 1)) hentry hrow
  have hclean := PolyT.decide_and (PolyT.decide_ne number (PolyT.const 0))
    (PolyT.decide_and (PolyT.decide_eq (PolyT.fst row) (PolyT.const 1))
      (PolyT.decide_and (PolyT.decide_eq_true hsmall) (PolyT.decide_eq hgcd (PolyT.const 1))))
  exact (PolyT.ite' hclean (PolyT.some' hrow) (PolyT.const none)).congr (fun _ => rfl)

attribute [local irreducible] smoothDivision

set_option maxHeartbeats 8000000 in
theorem simpleSmoothMark_polyT :
    PolyT (fun p : ℕ × ℕ × List ℕ × List Bool => simpleSmoothMark p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := ℕ × ℕ × List ℕ × List Bool
  have input := PolyT.id' (α := P)
  have number := PolyT.fst input
  have derivative := PolyT.fst (PolyT.snd input)
  have bases := PolyT.fst (PolyT.snd (PolyT.snd input))
  have ticks := PolyT.snd (PolyT.snd (PolyT.snd input))
  have rowArgs : PolyT (fun p : P => (p.2.2.2, p.2.2.1, p.1)) :=
    PolyT.prodMk ticks (PolyT.prodMk bases number)
  have hrow : PolyT (fun p : P => smoothDivision p.2.2.2 p.2.2.1 p.1) :=
    PolyT.comp (f := fun p : List Bool × List Nat × Nat => smoothDivision p.1 p.2.1 p.2.2)
      smoothDivision_polyT rowArgs
  have args : PolyT (fun p : P => (p.1, p.2.1, smoothDivision p.2.2.2 p.2.2.1 p.1)) :=
    PolyT.prodMk number (PolyT.prodMk derivative hrow)
  exact (PolyT.comp (f := simpleSmoothMarkFromRow) simpleSmoothMarkFromRow_polyT args).congr (fun _ => rfl)

attribute [local irreducible] simpleSmoothMark

private abbrev MarkValues := (ℤ × ℤ) × (ℤ × ℤ) × List ℕ × List ℕ × List Bool × List Bool

set_option maxHeartbeats 1000000 in
theorem pairedSmoothMark_polyT :
    PolyT (fun p : MarkValues =>
      pairedSmoothMark p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  let P := MarkValues
  let Row := List (Nat × Nat)
  have input := PolyT.id' (α := P)
  have left := PolyT.fst input
  have tail := PolyT.snd input
  have right := PolyT.fst tail
  have bases := PolyT.snd tail
  have lvalue := PolyT.natAbs (PolyT.fst left)
  have lderivative := PolyT.natAbs (PolyT.snd left)
  have rvalue := PolyT.natAbs (PolyT.fst right)
  have rderivative := PolyT.natAbs (PolyT.snd right)
  have leftArgs : PolyT (fun p : P => (p.1.1.natAbs, p.1.2.natAbs, p.2.2.1, p.2.2.2.2.1)) :=
    PolyT.prodMk lvalue (PolyT.prodMk lderivative
      (PolyT.prodMk (PolyT.fst bases) (PolyT.fst (PolyT.snd (PolyT.snd bases)))))
  have rightArgs : PolyT (fun p : P => (p.2.1.1.natAbs, p.2.1.2.natAbs, p.2.2.2.1, p.2.2.2.2.2)) :=
    PolyT.prodMk rvalue (PolyT.prodMk rderivative
      (PolyT.prodMk (PolyT.fst (PolyT.snd bases)) (PolyT.snd (PolyT.snd (PolyT.snd bases)))))
  have hgcd : PolyT (fun p : P => p.1.1.natAbs.gcd p.2.1.1.natAbs) :=
    PolyT.comp gcd_polyT (PolyT.prodMk lvalue rvalue)
  have hleft : PolyT (fun p : MarkValues =>
      simpleSmoothMark p.1.1.natAbs p.1.2.natAbs p.2.2.1 p.2.2.2.2.1) :=
    PolyT.comp simpleSmoothMark_polyT leftArgs
  have hright : PolyT (fun p : MarkValues =>
      simpleSmoothMark p.2.1.1.natAbs p.2.1.2.natAbs p.2.2.2.1 p.2.2.2.2.2) :=
    PolyT.comp simpleSmoothMark_polyT rightArgs
  let Q := P × Row
  let R := Q × Row
  have hpair : PolyT (fun r : R => (some (r.1.2, r.2) : Option PairedRows)) :=
    PolyT.some' (PolyT.prodMk (PolyT.snd (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id'))
  have hright' : PolyT (fun q : Q =>
      simpleSmoothMark q.1.2.1.1.natAbs q.1.2.1.2.natAbs q.1.2.2.2.1 q.1.2.2.2.2.2) :=
    PolyT.comp hright (PolyT.fst PolyT.id')
  have hsecond := PolyT.optionElim
    (f := fun (q : Q) r => some (q.2, r)) hright' (PolyT.const none) hpair
  have hboth := PolyT.optionElim
    (f := fun (p : P) l => (simpleSmoothMark p.2.1.1.natAbs p.2.1.2.natAbs
      p.2.2.2.1 p.2.2.2.2.2).elim none (fun r => some (l, r)))
    hleft (PolyT.const none) hsecond
  exact (PolyT.ite' (PolyT.decide_eq hgcd (PolyT.const 1)) hboth (PolyT.const none)).congr (fun _ => rfl)

attribute [local irreducible] pairedSmoothMark polynomialValueDerivative

private abbrev EvaluateMarkInput := ℤ × List ℤ × List ℤ × List ℕ × List ℕ × List Bool × List Bool

set_option maxHeartbeats 8000000 in
private theorem evaluatedMarkFields_polyT :
    PolyT (fun p : EvaluateMarkInput =>
      (polynomialValueDerivative p.1 p.2.1, polynomialValueDerivative p.1 p.2.2.1, p.2.2.2)) := by
  let P := EvaluateMarkInput
  have input := PolyT.id' (α := P)
  have point := PolyT.fst input
  have tail := PolyT.snd input
  have leftArgs : PolyT (fun p : P => (p.1, p.2.1)) := PolyT.prodMk point (PolyT.fst tail)
  have rightArgs : PolyT (fun p : P => (p.1, p.2.2.1)) :=
    PolyT.prodMk point (PolyT.fst (PolyT.snd tail))
  have left : PolyT (fun p : P => polynomialValueDerivative p.1 p.2.1) :=
    PolyT.comp (f := fun p : Int × List Int => polynomialValueDerivative p.1 p.2)
      (g := fun p : P => (p.1, p.2.1))
      polynomialValueDerivative_polyT leftArgs
  have right : PolyT (fun p : P => polynomialValueDerivative p.1 p.2.2.1) :=
    PolyT.comp (f := fun p : Int × List Int => polynomialValueDerivative p.1 p.2)
      (g := fun p : P => (p.1, p.2.2.1))
      polynomialValueDerivative_polyT rightArgs
  exact PolyT.prodMk left (PolyT.prodMk right (PolyT.snd (PolyT.snd tail)))

set_option maxHeartbeats 8000000 in
theorem evaluateMark_polyT :
    PolyT (fun p : EvaluateMarkInput =>
      evaluateMark p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) := by
  exact (PolyT.comp (f := fun p : MarkValues =>
    pairedSmoothMark p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    pairedSmoothMark_polyT evaluatedMarkFields_polyT).congr (fun _ => rfl)

private abbrev EvaluateBinaryInput := ℤ × List ℤ × List ℤ × List ℕ × List ℕ
private abbrev BinaryMarkFields := (ℤ × ℤ) × (ℤ × ℤ) × List ℕ × List ℕ

set_option maxHeartbeats 8000000 in
private theorem evaluatedBinaryFields_polyT : PolyT (fun p : EvaluateBinaryInput =>
    (polynomialValueDerivative p.1 p.2.1, polynomialValueDerivative p.1 p.2.2.1, p.2.2.2)) := by
  let P := EvaluateBinaryInput
  have input := PolyT.id' (α := P)
  have point := PolyT.fst input
  have tail := PolyT.snd input
  have leftArgs : PolyT (fun p : P => (p.1, p.2.1)) := PolyT.prodMk point (PolyT.fst tail)
  have rightArgs : PolyT (fun p : P => (p.1, p.2.2.1)) :=
    PolyT.prodMk point (PolyT.fst (PolyT.snd tail))
  have left : PolyT (fun p : P => polynomialValueDerivative p.1 p.2.1) :=
    PolyT.comp (f := fun p : Int × List Int => polynomialValueDerivative p.1 p.2)
      (g := fun p : P => (p.1, p.2.1))
      polynomialValueDerivative_polyT leftArgs
  have right : PolyT (fun p : P => polynomialValueDerivative p.1 p.2.2.1) :=
    PolyT.comp (f := fun p : Int × List Int => polynomialValueDerivative p.1 p.2)
      (g := fun p : P => (p.1, p.2.2.1))
      polynomialValueDerivative_polyT rightArgs
  exact PolyT.prodMk left (PolyT.prodMk right (PolyT.snd (PolyT.snd tail)))

set_option maxHeartbeats 4000000 in
private theorem binaryMarkBits_polyT : PolyT (fun p : BinaryMarkFields =>
    (p.1, p.2.1, p.2.2.1, p.2.2.2, p.1.1.natAbs.bits, p.2.1.1.natAbs.bits)) := by
  fun_prop

set_option maxHeartbeats 8000000 in
theorem evaluateBinaryMark_polyT :
    PolyT (fun p : EvaluateBinaryInput =>
      evaluateBinaryMark p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  exact PolyT.comp (f := fun p : MarkValues =>
    pairedSmoothMark p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    pairedSmoothMark_polyT (PolyT.comp binaryMarkBits_polyT evaluatedBinaryFields_polyT)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
