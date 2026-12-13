/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ChartControl

/-! Polynomial-time reduction of odd-denominator coefficients modulo a slot. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry

private def lowBit (w : Word) : Bool := w.headD false
private def halfWord (w : Word) : Word := (cutLists ([()], w)).2

private theorem halfWord_easy : Easy halfWord := by
  exact (easy_cut (show Easy (fun w : Word => ([()], w)) from by fun_prop)).compose Easy.snd

private def liftOddBit (p : Word × (Word × Word) × Unit) : Word × Word :=
  let bit := lowBit p.2.1.1
  (halfWord (add (p.2.1.1, bif bit then p.1 else [])), p.2.1.2 ++ [bit])

private theorem liftOddBit_poly : Poly liftOddBit := by
  have low : Poly lowBit := (Iter.leader false).poly
  have half : Poly halfWord := halfWord_easy.poly
  unfold liftOddBit
  fun_prop

private theorem liftOddBit_size (b : Word) (state : Word × Word) (tick : Unit) :
    size (liftOddBit (b, state, tick)) ≤ size state + 4 * (size b + size tick) := by
  rcases state with ⟨r, out⟩
  change size (halfWord (add (r, bif lowBit r then b else [])), out ++ [lowBit r]) ≤ _
  cases bit : lowBit r <;>
    simp only [Bool.cond_true, Bool.cond_false, size_prod, size_word, List.length_append,
      halfWord, cutLists, List.length_drop, List.length_cons,
      List.length_nil, add_length]
  all_goals
    have h : size tick = 1 := by cases tick; rfl
    omega

private def lifted (p : Tally × Word) : Word × Word :=
  trek liftOddBit (p.1, p.2, (sub0 (p.2, [true]), []))

private theorem lifted_poly : Poly lifted := by
  have start : Poly (fun p : Tally × Word => (p.1, p.2, (sub0 (p.2, [true]), ([] : Word)))) := by
    fun_prop
  exact start.compose (polyTrek liftOddBit liftOddBit_poly 4 liftOddBit_size)

/-- Invert an odd word modulo the power of two specified by the unary width. -/
def chartUnitInverse (p : Tally × Word) : Word :=
  resize (p.1, add ((lifted p).2, [true]))

theorem chartUnitInverse_poly : Poly chartUnitInverse := by
  have lift := lifted_poly
  have args : Poly (fun p : Tally × Word => (p.1, add ((lifted p).2, [true]))) := by fun_prop
  exact args.compose (easy_resize Easy.identity).poly

private theorem lowBit_value (r : Word) : digit (lowBit r) = value r % 2 := by
  cases r with
  | nil => rfl
  | cons head tail => cases head <;> simp [lowBit, digit]

private theorem halfWord_value (r : Word) : value (halfWord r) = value r / 2 := by
  cases r with
  | nil => rfl
  | cons head tail => cases head <;> simp [halfWord, cutLists, digit]; omega

private theorem liftOddBit_step (b r out : Word) (tick : Unit) (odd : value b % 2 = 1) :
    let step := liftOddBit (b, (r, out), tick)
    step.2.length = out.length + 1 ∧
      value r + value b * digit (lowBit r) = 2 * value step.1 ∧
      value step.2 = value out + 2 ^ out.length * digit (lowBit r) := by
  dsimp only [liftOddBit]
  refine ⟨by simp, ?_, ?_⟩
  · rw [halfWord_value, add_val]
    have low := lowBit_value r
    cases bit : lowBit r <;> simp [bit, digit] at low ⊢
    · omega
    · omega
  · rw [value_append]
    simp

private theorem lifted_invariant (b : Word) (odd : value b % 2 = 1)
    (ticks : Tally) (r out : Word)
    (inv : value b - 1 + value b * value out = 2 ^ out.length * value r) :
    let result := trek liftOddBit (ticks, b, (r, out))
    result.2.length = out.length + ticks.length ∧
      value b - 1 + value b * value result.2 = 2 ^ result.2.length * value result.1 := by
  induction ticks generalizing r out with
  | nil => exact ⟨by simp [trek], inv⟩
  | cons tick ticks ih =>
    let step := liftOddBit (b, (r, out), tick)
    obtain ⟨len, even, bits⟩ := liftOddBit_step b r out tick odd
    change step.2.length = out.length + 1 at len
    change value r + value b * digit (lowBit r) = 2 * value step.1 at even
    change value step.2 = value out + 2 ^ out.length * digit (lowBit r) at bits
    have invariant : value b - 1 + value b * value step.2 =
        2 ^ step.2.length * value step.1 := by
      rw [len, pow_succ, bits, Nat.mul_add, ← Nat.add_assoc, inv]
      calc
        _ = 2 ^ out.length * (value r + value b * digit (lowBit r)) := by ring
        _ = _ := by rw [even]; ring
    obtain ⟨width, eq⟩ := ih step.1 step.2 invariant
    refine ⟨?_, eq⟩
    change (trek liftOddBit (ticks, b, (step.1, step.2))).2.length = _
    rw [width, len, List.length_cons]
    omega

private theorem resize_tally (w : Tally) (a : Word) : resize (w, a) = sized w.length a := by
  unfold sized
  have tallyEq : tally w.length = w := by
    induction w with
    | nil => rfl
    | cons u w ih => cases u; simp [ih]
  rw [tallyEq]

theorem chartUnitInverse_spec (w : Tally) (b : Word) (odd : value b % 2 = 1) :
    (chartUnitInverse (w, b)).length = w.length ∧
      value b * value (chartUnitInverse (w, b)) % 2 ^ w.length = 1 % 2 ^ w.length := by
  have init : value b - 1 + value b * value ([] : Word) =
      2 ^ ([] : Word).length * value (sub0 (b, [true])) := by simp [digit]
  obtain ⟨width, eq⟩ := lifted_invariant b odd w _ _ init
  let p := lifted (w, b)
  change p.2.length = 0 + w.length at width
  change value b - 1 + value b * value p.2 = 2 ^ p.2.length * value p.1 at eq
  have shape : chartUnitInverse (w, b) = sized w.length (add (p.2, [true])) :=
    resize_tally w _
  refine ⟨shape ▸ sized_length .., ?_⟩
  rw [shape, sized_low, add_val]
  have one : value ([true] : Word) = 1 := rfl
  rw [one]
  have positive : 0 < value b := by omega
  have prod : value b * (value p.2 + 1) = 1 + 2 ^ w.length * value p.1 := by
    rw [width, Nat.zero_add] at eq
    rw [Nat.mul_succ]
    omega
  calc
    _ = value b * (value p.2 + 1) % 2 ^ w.length := by
      rw [Nat.mul_mod_mod]
    _ = _ := by rw [prod, Nat.add_mul_mod_self_left]

/-- Numerator magnitude and odd denominator, with a separate sign bit. -/
abbrev ChartFraction := Bool × Word × Word

private def fractionMagnitude (p : Tally × ChartFraction) : Word :=
  resize (p.1, times0 (p.2.2.1, chartUnitInverse (p.1, p.2.2.2)))

private theorem fractionMagnitude_poly : Poly fractionMagnitude := by
  have inverse := chartUnitInverse_poly
  have args : Poly (fun p : Tally × ChartFraction =>
      (p.1, times0 (p.2.2.1, chartUnitInverse (p.1, p.2.2.2)))) := by fun_prop
  exact args.compose (easy_resize Easy.identity).poly

private def slotModulus (w : Tally) : Word := fill false w ++ [true]

private theorem slotModulus_value (w : Tally) : value (slotModulus w) = 2 ^ w.length := by
  simp [slotModulus, fill_eq, value_append, digit]

/-- Reduce a signed rational coefficient modulo the slot modulus. -/
def chartFractionResidue (p : Tally × ChartFraction) : Word :=
  resize (p.1, bif p.2.1 then sub0 (slotModulus p.1, fractionMagnitude p)
    else fractionMagnitude p)

theorem chartFractionResidue_poly : Poly chartFractionResidue := by
  have magnitude := fractionMagnitude_poly
  have modulus : Poly slotModulus :=
    (show Easy slotModulus from by unfold slotModulus; fun_prop).poly
  have args : Poly (fun p : Tally × ChartFraction =>
      (p.1, bif p.2.1 then sub0 (slotModulus p.1, fractionMagnitude p)
        else fractionMagnitude p)) := by fun_prop
  exact args.compose (easy_resize Easy.identity).poly

/-- The residue is a width-bit word. For a positive sign, multiplying it by
the denominator recovers the numerator modulo the slot. For a negative
sign, adding the numerator to that product gives zero modulo the slot. -/
theorem chartFractionResidue_spec (w : Tally) (negative : Bool) (a b : Word)
    (odd : value b % 2 = 1) :
    let c := chartFractionResidue (w, negative, a, b)
    let M := 2 ^ w.length
    c.length = w.length ∧
      (if negative then (value b * value c + value a) % M = 0
        else value b * value c % M = value a % M) := by
  let M := 2 ^ w.length
  let inv := chartUnitInverse (w, b)
  let mag := fractionMagnitude (w, negative, a, b)
  have unit : value b * value inv % M = 1 % M := (chartUnitInverse_spec w b odd).2
  have magValue : value mag = value a * value inv % M := by
    change value (resize (w, times0 (a, inv))) = _
    rw [resize_tally, sized_low, tm_value]
  have magSmall : value mag < M := by
    rw [magValue]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have recover : value b * value mag % M = value a % M := by
    rw [magValue, Nat.mul_mod_mod, show value b * (value a * value inv) =
      value a * (value b * value inv) by ac_rfl, ← Nat.mul_mod_mod, unit,
      Nat.mul_mod_mod, Nat.mul_one]
  have length : (chartFractionResidue (w, negative, a, b)).length = w.length := by
    unfold chartFractionResidue
    rw [resize_tally, sized_length]
  refine ⟨length, ?_⟩
  cases negative
  · change value b * value (resize (w, mag)) % M = _
    rw [resize_tally, sized_low, Nat.mod_eq_of_lt magSmall]
    exact recover
  · change (value b * value (resize (w, sub0 (slotModulus w, mag))) + value a) % M = 0
    rw [resize_tally, sized_low, sub0_v, slotModulus_value]
    change (value b * ((M - value mag) % M) + value a) % M = 0
    have dropMod : (value b * ((M - value mag) % M) + value a) % M =
        (value b * (M - value mag) + value a) % M := by
      calc
        _ = (value b * ((M - value mag) % M) % M + value a) % M :=
          (Nat.mod_add_mod ..).symm
        _ = _ := by rw [Nat.mul_mod_mod, Nat.mod_add_mod]
    rw [dropMod, Nat.mul_sub_left_distrib]
    have le : value b * value mag ≤ value b * M := Nat.mul_le_mul_left _ magSmall.le
    have div := Nat.div_add_mod (value b * value mag) M
    have divA := Nat.div_add_mod (value a) M
    rw [recover] at div
    have total : value b * M - value b * value mag + value a + M * (value b * value mag / M) =
        value b * M + M * (value a / M) := by omega
    have modEq := congrArg (fun n => n % M) total
    change (_ + M * (value b * value mag / M)) % M =
      (value b * M + M * (value a / M)) % M at modEq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mul_mod_left] at modEq
    exact modEq

private def reduceControl (p : Tally × (ChartFraction × Word)) : Word × Word :=
  (chartFractionResidue (p.1, p.2.1), p.2.2)

private theorem reduceControl_poly : Poly reduceControl := by
  have residue := chartFractionResidue_poly
  unfold reduceControl
  fun_prop

/-- Compute a chart shift from signed rational coefficients and slot controls. -/
def chartRationalShift (p : Tally × List (ChartFraction × Word)) : Word :=
  chartShift (p.1, polyPush reduceControl p)

theorem chartRationalShift_poly : Poly chartRationalShift := by
  have controls := Poly.push ([] : Tally) ((false, [], [true]), []) reduceControl_poly
  exact (Easy.fst.poly.pair controls).compose chartShift_poly

theorem chartRationalShift_spec (w : Tally) (entries : List (ChartFraction × Word)) :
    (chartRationalShift (w, entries)).length = w.length ∧
      value (chartRationalShift (w, entries)) =
        (entries.map (fun entry =>
          value (chartFractionResidue (w, entry.1)) * value entry.2)).sum % 2 ^ w.length := by
  simpa [chartRationalShift, polyPush, List.map_map, reduceControl, Function.comp_def] using
    chartShift_spec w (polyPush reduceControl (w, entries))

/-- A single bounded command takes signed rational controls and a complete
row, computes the truncated shift, and rotates the row. -/
theorem rationalControlledTranslation_bounded {A : Type*} [Codec A] :
    ∃ d : ℕ, OAI.Computability.NearSquareRoot.Space.BoundedTask
      (fun p : { p : (Tally × List (ChartFraction × Word)) × List A //
          2 ^ p.1.1.length ≤ p.2.length } =>
        (size p.val.1 + 1) ^ d + size p.val.2)
      (fun p => (size p.val.1 + 1) ^ d + size p.val.2)
      (fun p => send p.val) (fun p => send (translateSlot (chartRationalShift p.val.1, p.val.2))) :=
  computedTranslation_bounded chartRationalShift chartRationalShift_poly
    (fun p => (chartRationalShift_spec p.1 p.2).1)

/-- Extract a width-limited control digit from the little-endian row ordinal. -/
def chartOrdinalDigit (p : Tally × Word × Tally) : Word :=
  resize (p.1, (cutLists (p.2.2, p.2.1)).2)

theorem chartOrdinalDigit_poly : Poly chartOrdinalDigit := by
  have args : Easy (fun p : Tally × Word × Tally => (p.2.2, p.2.1)) := by fun_prop
  have rest := (easy_cut args).compose Easy.snd
  exact ((Easy.fst).pair rest).compose (easy_resize Easy.identity) |>.poly

theorem chartOrdinalDigit_value (w offset : Tally) (ordinal : Word) :
    value (chartOrdinalDigit (w, ordinal, offset)) =
      value ordinal / 2 ^ offset.length % 2 ^ w.length := by
  have drop_value (n : ℕ) (x : Word) : value (x.drop n) = value x / 2 ^ n := by
    induction n generalizing x with
    | zero => simp
    | succ k ih =>
      cases x with
      | nil => simp
      | cons a l =>
        rw [List.drop_succ_cons, ih, pow_succ', ← Nat.div_div_eq_div_mul, value_half]
  change value (resize (w, ordinal.drop offset.length)) = _
  rw [resize_tally, sized_low, drop_value]

private def ordinalControl
    (p : (Tally × Word) × (ChartFraction × Tally)) : ChartFraction × Word :=
  (p.2.1, chartOrdinalDigit (p.1.1, p.1.2, p.2.2))

private theorem ordinalControl_poly : Poly ordinalControl := by
  have digit := chartOrdinalDigit_poly
  unfold ordinalControl
  fun_prop

/-- Each entry gives a coefficient and the starting bit offset of its source
slot. The control words are extracted from the row ordinal on tape. -/
def chartOrdinalShift (p : Tally × Word × List (ChartFraction × Tally)) : Word :=
  chartRationalShift (p.1, polyPush ordinalControl ((p.1, p.2.1), p.2.2))

theorem chartOrdinalShift_poly : Poly chartOrdinalShift := by
  have args : Easy (fun p : Tally × Word × List (ChartFraction × Tally) =>
      ((p.1, p.2.1), p.2.2)) := by fun_prop
  have digits := Poly.push (([], []) : Tally × Word) (((false, [], [true]), []) :
    ChartFraction × Tally) ordinalControl_poly
  exact (Easy.fst.poly.pair (args.poly.compose digits)).compose chartRationalShift_poly

theorem chartOrdinalShift_value (w : Tally) (ordinal : Word)
    (entries : List (ChartFraction × Tally)) :
    value (chartOrdinalShift (w, ordinal, entries)) =
      (entries.map (fun (coefficient, offset) =>
        value (chartFractionResidue (w, coefficient)) *
          (value ordinal / 2 ^ offset.length % 2 ^ w.length))).sum % 2 ^ w.length := by
  simpa [chartOrdinalShift, polyPush, List.map_map, Function.comp_def, ordinalControl,
    chartOrdinalDigit_value] using
      (chartRationalShift_spec w (polyPush ordinalControl ((w, ordinal), entries))).2

theorem chartOrdinalShift_bounded {A : Type*} [Codec A] :
    ∃ d : ℕ, OAI.Computability.NearSquareRoot.Space.BoundedTask
      (fun p : { p : (Tally × Word × List (ChartFraction × Tally)) × List A //
          2 ^ p.1.1.length ≤ p.2.length } =>
        (size p.val.1 + 1) ^ d + size p.val.2)
      (fun p => (size p.val.1 + 1) ^ d + size p.val.2)
      (fun p => send p.val) (fun p => send (translateSlot (chartOrdinalShift p.val.1, p.val.2))) :=
  computedTranslation_bounded chartOrdinalShift chartOrdinalShift_poly
    (fun p => (chartRationalShift_spec p.1 _).1)

#print axioms chartOrdinalShift_bounded
#print axioms chartOrdinalShift_value

#print axioms rationalControlledTranslation_bounded
#print axioms chartRationalShift_poly
#print axioms chartRationalShift_spec
#print axioms chartFractionResidue_poly
#print axioms chartFractionResidue_spec
#print axioms chartUnitInverse_poly
#print axioms chartUnitInverse_spec

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
