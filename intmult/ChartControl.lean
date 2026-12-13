/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ChartTranslation
import OAI.Computability.IntegerMultiplication.Carry.Accum

/-! Binary arithmetic for the control slots of a triangular chart. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.NearSquareRoot.Space

private def dotStep (p : Tally × Word × (Word × Word)) : Word :=
  resize (p.1, add (p.2.1, times0 p.2.2))

private theorem dotStep_poly : Poly dotStep := by
  have args : Poly (fun p : Tally × Word × (Word × Word) =>
      (p.1, add (p.2.1, times0 p.2.2))) := by fun_prop
  exact args.compose (easy_resize Easy.identity).poly

private theorem dotStep_sized (w : Tally) (acc : Word) (pair : Word × Word) :
    dotStep (w, acc, pair) = sized w.length (add (acc, times0 pair)) := by
  unfold dotStep sized
  have h : tally w.length = w := by
    induction w with
    | nil => rfl
    | cons u w ih => cases u; simp [ih]
  rw [h]

private theorem dotStep_size (w : Tally) (acc : Word) (pair : Word × Word) :
    size (dotStep (w, acc, pair)) ≤ size acc + 2 * (size w + size pair) := by
  rw [dotStep_sized, size_word, sized_length, size_tally]
  omega

/-- Compute a width-truncated dot product. Each pair contains a coefficient
already represented modulo the slot modulus and the corresponding control. -/
def chartShift (p : Tally × List (Word × Word)) : Word :=
  trek dotStep (p.2, p.1, fill false p.1)

theorem chartShift_poly : Poly chartShift := by
  have prepare : Easy (fun p : Tally × List (Word × Word) => (p.2, p.1, fill false p.1)) := by
    fun_prop
  exact prepare.poly.compose (polyTrek dotStep dotStep_poly 2 dotStep_size)

private theorem dotStep_length (w : Tally) (acc : Word) (pair : Word × Word) :
    (dotStep (w, acc, pair)).length = w.length := by
  rw [dotStep_sized, sized_length]

private theorem dotStep_value (w : Tally) (acc : Word) (pair : Word × Word) :
    value (dotStep (w, acc, pair)) =
      (value acc + value pair.1 * value pair.2) % 2 ^ w.length := by
  rw [dotStep_sized, sized_low, add_val, tm_value]

private theorem trek_dot (w : Tally) (pairs : List (Word × Word)) (acc : Word)
    (length : acc.length = w.length) :
    (trek dotStep (pairs, w, acc)).length = w.length ∧
      value (trek dotStep (pairs, w, acc)) =
        (value acc + (pairs.map (fun pair => value pair.1 * value pair.2)).sum) % 2 ^ w.length := by
  induction pairs generalizing acc with
  | nil =>
    have small := value_lt acc
    rw [length] at small
    exact ⟨length, by simp [trek, Nat.mod_eq_of_lt small]⟩
  | cons pair pairs ih =>
    change (trek dotStep (pairs, w, dotStep (w, acc, pair))).length = w.length ∧ _
    obtain ⟨width, val⟩ := ih (dotStep (w, acc, pair)) (dotStep_length w acc pair)
    refine ⟨width, ?_⟩
    change value (trek dotStep (pairs, w, dotStep (w, acc, pair))) = _
    rw [val, dotStep_value, List.map_cons, List.sum_cons, Nat.mod_add_mod, Nat.add_assoc]

theorem chartShift_spec (w : Tally) (pairs : List (Word × Word)) :
    (chartShift (w, pairs)).length = w.length ∧
      value (chartShift (w, pairs)) =
        (pairs.map (fun pair => value pair.1 * value pair.2)).sum % 2 ^ w.length := by
  have h := trek_dot w pairs (fill false w) (by simp [fill_eq])
  simpa [chartShift, fill_eq] using h

/-- Park a row while a polynomial-time descriptor command computes its
width-bit shift. -/
theorem computedTranslation_bounded {A D : Type*} [Codec A] [Codec D]
    (shift : Tally × D → Word) (poly : Poly shift)
    (width_spec : ∀ p, (shift p).length = p.1.length) :
    ∃ d : ℕ, BoundedTask
      (fun p : { p : (Tally × D) × List A //
          2 ^ p.1.1.length ≤ p.2.length } =>
        (size p.val.1 + 1) ^ d + size p.val.2)
      (fun p => (size p.val.1 + 1) ^ d + size p.val.2)
      (fun p => send p.val) (fun p => send (translateSlot (shift p.val.1, p.val.2))) := by
  obtain ⟨cost, ⟨degree, C, charge⟩, arithmetic⟩ := poly
  let I := { p : (Tally × D) × List A // 2 ^ p.1.1.length ≤ p.2.length }
  let width (p : I) := (size p.val.1 + 1) ^ (degree + 1)
  let budget (p : I) := width p + size p.val.2
  let shifted (p : I) := (shift p.val.1, p.val.2)
  refine ⟨degree + 1, ?_⟩
  have header (p : I) : size p.val.1 + 1 ≤ width p := by
    dsimp only [width]
    rw [Nat.pow_succ]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))
  have clock (p : I) : cost p.val.1 ≤ C * width p := by
    refine (charge _).trans (Nat.mul_le_mul_left C ?_)
    dsimp only [width]
    rw [Nat.pow_succ]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have compute : BoundedTask budget budget (fun p : I => send p.val) (fun p => send (shifted p)) := by
    refine (BoundedTask.of_time ((arithmetic.on (fun p : I => p.val.1)).left
      (fun p => send p.val.2))).bound (C + 1) (C + 2) ?_ ?_
    · intro p
      have h := clock p
      change cost p.val.1 + 1 ≤ (C + 1) * (budget p + 1)
      simp only [budget, Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
    · intro p
      have h := clock p
      have hs := header p
      change size p.val + cost p.val.1 + 1 ≤ (C + 2) * (budget p + 1)
      rw [size_prod, Nat.add_mul, Nat.mul_add C]
      dsimp only [budget]
      rw [Nat.mul_add C, Nat.mul_one]
      omega
  have rotate : BoundedTask budget budget (fun p : I => send (shifted p))
      (fun p => send (translateSlot (shifted p))) := by
    have fits (p : I) : value (shifted p).1 ≤ (shifted p).2.length := by
      have h := value_lt (shift p.val.1)
      have shape := width_spec p.val.1
      exact (h.le.trans (shape ▸ p.property))
    refine (translateSlot_bounded.on (fun p : I => ⟨shifted p, fits p⟩)).bound 1 1 ?_ ?_
    all_goals
      intro p
      have h := header p
      change size (shifted p) + 1 ≤ 1 * (budget p + 1)
      have short : size (shift p.val.1) ≤ size p.val.1 := by
        have eq := width_spec p.val.1
        rw [size_word, eq, size_prod]
        have s := size_tally p.val.1.1
        omega
      change size (shift p.val.1, p.val.2) + 1 ≤ 1 * (width p + size p.val.2 + 1)
      simp only [size_prod, Nat.one_mul]
      omega
  refine (compute.compose rotate).bound 2 1 ?_ ?_
  · intro p
    change budget p + budget p + 1 ≤ 2 * (budget p + 1)
    omega
  · intro p
    change max (budget p) (budget p) + 1 ≤ 1 * (budget p + 1)
    simp

/-- A control word and its live row can be processed together. Arithmetic
is charged only to the control descriptor, and the row is parked while the
shift is computed. -/
theorem controlledTranslation_bounded {A : Type*} [Codec A] :
    ∃ d : ℕ, BoundedTask
      (fun p : { p : (Tally × List (Word × Word)) × List A //
          2 ^ p.1.1.length ≤ p.2.length } =>
        (size p.val.1 + 1) ^ d + size p.val.2)
      (fun p => (size p.val.1 + 1) ^ d + size p.val.2)
      (fun p => send p.val) (fun p => send (translateSlot (chartShift p.val.1, p.val.2))) :=
  computedTranslation_bounded chartShift chartShift_poly (fun p => (chartShift_spec p.1 p.2).1)

/-- On a complete slot the translated address is the original address plus
the integer dot product, reduced modulo the slot width. -/
theorem controlledTranslation_address {A : Type*} [Inhabited A] (w : Tally)
    (pairs : List (Word × Word)) (records : Fin (2 ^ w.length) → A)
    (j : Fin (2 ^ w.length)) :
    (translateSlot (chartShift (w, pairs), (List.finRange (2 ^ w.length)).map records))[j.val]! =
      records ⟨(j.val + (pairs.map (fun pair => value pair.1 * value pair.2)).sum) %
        2 ^ w.length, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
  obtain ⟨width, shift⟩ := chartShift_spec w pairs
  have valid := value_lt (chartShift (w, pairs))
  rw [width] at valid
  rw [translateSlot_address records _ valid.le j]
  apply congrArg records
  apply Fin.ext
  change (j.val + value (chartShift (w, pairs))) % 2 ^ w.length = _
  rw [shift, Nat.add_mod_mod]

#print axioms controlledTranslation_bounded
#print axioms chartShift_poly
#print axioms chartShift_spec

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
