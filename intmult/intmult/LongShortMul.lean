/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import BoundedStages
import OAI.Computability.IntegerMultiplication.Bits.Small
import OAI.Computability.IntegerMultiplication.Code.Iter

/-! A fixed-width binary multiply scan for interpolation. The multiplier is read
most significant bit first; the multiplicand and accumulator are little endian. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Code.Iter
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

abbrev LongShortState := Tally × Word × Word

private def gateWord (p : Bool × Word) : Word :=
  pick [] ([p.2], if p.1 then [] else [()])

@[fun_prop] private theorem gateWord_easy : Easy gateWord := by
  have flag : Easy (fun b : Bool => if b then ([] : Tally) else [()]) := Easy.finite _
  unfold gateWord
  exact (Easy.pair (by fun_prop) (Easy.fst.compose flag)).compose (facile [])

@[simp] private theorem gateWord_apply (b : Bool) (x : Word) :
    gateWord (b, x) = if b then x else [] := by
  cases b <;> rfl

def longShortStep (b : Bool) (s : LongShortState) : LongShortState :=
  (s.1, s.2.1, Bits.resize (s.1, Bits.add (false :: s.2.2, gateWord (b, s.2.1))))

private theorem longShortStep_easy : Easy (fun p : Bool × LongShortState => longShortStep p.1 p.2) := by
  unfold longShortStep
  fun_prop

private theorem resize_sized (w : Tally) (x : Word) :
    Bits.resize (w, x) = Bits.sized w.length x := by
  simp [Bits.resize, Bits.sized, cutLists, fill]

def longShortFits (_ : Bool) (s : LongShortState) : Prop := s.2.2.length = s.1.length

@[simp] theorem longShortStep_width (b : Bool) (s : LongShortState) :
    (longShortStep b s).2.2.length = s.1.length := by
  simp [longShortStep, resize_sized]

private theorem longShortWordSize (x : Word) : size x = 2 * x.length + 1 := by
  induction x with
  | nil => simp
  | cons a x ih => simp only [size_cons, size_bit, List.length_cons, ih]; omega

theorem longShort_valid (bits : Word) (s : LongShortState) (h : longShortFits false s) :
    ValidStages longShortFits longShortStep bits s := by
  induction bits generalizing s with
  | nil => trivial
  | cons b bits ih =>
    exact ⟨h, ih _ (longShortStep_width b s)⟩

/-- The scan runs on a fixed tape program, with linear workspace and linear
work per multiplier bit, given an exact-width initial accumulator. -/
theorem longShortScan_bounded :
    BoundedTask
      (fun p : {p : Word × LongShortState // longShortFits false p.2} =>
        (size p.val.2 + 1) * p.val.1.length + size p.val.1)
      (fun p => size p.val.2 + size p.val.1) (fun p => send p.val)
      (fun p => send (runStages longShortStep p.val.1 p.val.2)) := by
  have one : BoundedTask (fun p : {p : Bool × LongShortState // longShortFits p.1 p.2} => size p.val)
      (fun p => size p.val) (fun p => send p.val)
      (fun p => send (longShortStep p.val.1 p.val.2)) := by
    have call : Task (fun p : Bool × LongShortState => size p)
        send (fun p => send (longShortStep p.1 p.2)) := longShortStep_easy
    refine (BoundedTask.of_time (call.on Subtype.val)).bound 1 2 ?_ ?_
    · intro p; simp
    · intro p
      change size p.val + size p.val + 1 ≤ 2 * (size p.val + 1)
      omega
  have stepSize (b : Bool) (s : LongShortState) (h : longShortFits b s) :
      size (longShortStep b s) ≤ size s := by
    rcases s with ⟨w, x, a⟩
    change a.length = w.length at h
    simp only [size_prod]
    change size w + (size x + size (longShortStep b (w, x, a)).2.2 + 1) + 1 ≤
      size w + (size x + size a + 1) + 1
    rw [longShortWordSize (longShortStep b (w, x, a)).2.2, longShortWordSize a,
      longShortStep_width, h]
  exact (runStages_bounded longShortFits longShortStep one stepSize).on
    (fun p : {p : Word × LongShortState // longShortFits false p.2} =>
      ⟨p.val, longShort_valid p.val.1 p.val.2 p.property⟩)

private theorem longShortStep_value (b : Bool) (s : LongShortState) :
    value (longShortStep b s).2.2 = (2 * value s.2.2 + value s.2.1 * digit b) % 2 ^ s.1.length := by
  cases b <;> simp [longShortStep, resize_sized, sized_low, add_val, digit]

/-- The scan computes the low bits of `acc * 2^b + x * multiplier`.
The accumulator can therefore also be used to start a fused Horner step. -/
theorem longShortScan_value (bits : Word) (s : LongShortState) (h : longShortFits false s) :
    value (runStages longShortStep bits s).2.2 =
      (2 ^ bits.length * value s.2.2 + value s.2.1 * backvalue bits) % 2 ^ s.1.length := by
  induction bits generalizing s with
  | nil =>
    change s.2.2.length = s.1.length at h
    simpa [runStages, backvalue] using (Nat.mod_eq_of_lt (h ▸ value_lt s.2.2)).symm
  | cons b bits ih =>
    rw [runStages, ih _ (longShortStep_width b s), longShortStep_value]
    change (2 ^ bits.length * ((2 * value s.2.2 + value s.2.1 * digit b) % 2 ^ s.1.length) +
      value s.2.1 * backvalue bits) % 2 ^ s.1.length = _
    have back : backvalue (b :: bits) = backvalue bits + 2 ^ bits.length * digit b := by
      simp [backvalue, value_append]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, back,
      List.length_cons, pow_succ]
    congr 1
    ring

/-- No truncation occurs at the sum of the two operand widths. -/
theorem longShortScan_product (bits : Word) (s : LongShortState)
    (h : longShortFits false s) (zero : value s.2.2 = 0)
    (width : s.2.1.length + bits.length ≤ s.1.length) :
    value (runStages longShortStep bits s).2.2 = value s.2.1 * backvalue bits := by
  rw [longShortScan_value bits s h, zero, Nat.mul_zero, Nat.zero_add]
  apply Nat.mod_eq_of_lt
  have hb : backvalue bits < 2 ^ bits.length := by simpa [backvalue] using value_lt bits.reverse
  calc
    _ < 2 ^ s.2.1.length * 2 ^ bits.length :=
      Nat.mul_lt_mul_of_lt_of_lt (value_lt _) hb
    _ = 2 ^ (s.2.1.length + bits.length) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) width

theorem longShortScan_length (bits : Word) (s : LongShortState)
    (h : longShortFits false s) : (runStages longShortStep bits s).2.2.length = s.1.length := by
  induction bits generalizing s with
  | nil => exact h
  | cons b bits ih => exact ih (longShortStep b s) (longShortStep_width b s)

/-- Exact product with its full zero-padded output width. -/
theorem longShortScan_product_word (bits : Word) (s : LongShortState)
    (h : longShortFits false s) (zero : value s.2.2 = 0)
    (width : s.2.1.length + bits.length ≤ s.1.length) :
    let out := (runStages longShortStep bits s).2.2
    out.length = s.1.length ∧ value out = value s.2.1 * backvalue bits :=
  ⟨longShortScan_length bits s h, longShortScan_product bits s h zero width⟩

abbrev LongShortInput := Tally × Word × Word

private def longShortPrepare (p : LongShortInput) : Word × LongShortState :=
  (p.2.2.reverse, p.1, p.2.1, fill false p.1)

private theorem longShortPrepare_fits (p : LongShortInput) :
    longShortFits false (longShortPrepare p).2 := by
  simp [longShortFits, longShortPrepare, fill]

/-- Both operands use ordinary little-endian words. The output width is supplied
as a unary field; no preallocated accumulator or reversed operand is required. -/
def longShortWordMul (p : LongShortInput) : Word :=
  (runStages longShortStep (longShortPrepare p).1 (longShortPrepare p).2).2.2

private theorem value_fill_false (w : Tally) : value (fill false w) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change value (false :: fill false w) = 0
    simp [digit, ih]

theorem longShortWordMul_low (p : LongShortInput) :
    (longShortWordMul p).length = p.1.length ∧
    value (longShortWordMul p) = (value p.2.1 * value p.2.2) % 2 ^ p.1.length := by
  refine ⟨longShortScan_length (longShortPrepare p).1 _ (longShortPrepare_fits p), ?_⟩
  have hv := longShortScan_value (longShortPrepare p).1 _ (longShortPrepare_fits p)
  simpa [longShortWordMul, longShortPrepare, backvalue, value_fill_false] using hv

theorem longShortWordMul_correct (p : LongShortInput)
    (h : p.2.1.length + p.2.2.length ≤ p.1.length) :
    (longShortWordMul p).length = p.1.length ∧
    value (longShortWordMul p) = value p.2.1 * value p.2.2 := by
  simpa [longShortWordMul, longShortPrepare, backvalue] using
    (longShortScan_product_word (longShortPrepare p).1 (longShortPrepare p).2
      (longShortPrepare_fits p) (value_fill_false p.1) (by simpa [longShortPrepare] using h))

private def longShortResultState (p : LongShortInput) : LongShortState :=
  runStages longShortStep (longShortPrepare p).1 (longShortPrepare p).2

/-- Includes reversal, creation of the zero accumulator and extraction of the
output in the machine budget. -/
theorem longShortWordMul_bounded : BoundedTask
    (fun p : LongShortInput => 8 * (size p + 1) * (p.2.2.length + 1))
    (fun p => 8 * (size p + 1)) send (fun p => send (longShortWordMul p)) := by
  have prep : Easy longShortPrepare := by
    have z : Easy (fun p : LongShortInput => fill false p.1) := easy_fill false Easy.fst
    unfold longShortPrepare
    fun_prop
  have prepTask : Task (fun p : LongShortInput => size p) send
      (fun p => send (longShortPrepare p)) := prep
  have finish : Easy (fun s : LongShortState => s.2.2) := by fun_prop
  have finishTask : Task (fun s : LongShortState => size s) send
      (fun s => send s.2.2) := finish
  have sizeState (p : LongShortInput) : size (longShortResultState p) = size (longShortPrepare p).2 := by
    have fields (bits : Word) (s : LongShortState) :
        (runStages longShortStep bits s).1 = s.1 ∧ (runStages longShortStep bits s).2.1 = s.2.1 := by
      induction bits generalizing s with
      | nil => exact ⟨rfl, rfl⟩
      | cons b bits ih => exact ih (longShortStep b s)
    have hf := fields (longShortPrepare p).1 (longShortPrepare p).2
    have hl := longShortScan_length (longShortPrepare p).1 _ (longShortPrepare_fits p)
    have hz := longShortPrepare_fits p
    change (longShortPrepare p).2.2.2.length = (longShortPrepare p).2.1.length at hz
    simp only [longShortResultState, size_prod, hf.1, hf.2, longShortWordSize, hl, hz]
  refine (((BoundedTask.of_time prepTask).compose
    (longShortScan_bounded.on (fun p : LongShortInput => ⟨longShortPrepare p, longShortPrepare_fits p⟩))).compose
    ((BoundedTask.of_time finishTask).on longShortResultState)).mono ?_ ?_
  · intro p
    change size p + ((size (longShortPrepare p).2 + 1) * (longShortPrepare p).1.length +
      size (longShortPrepare p).1) + size (longShortResultState p) ≤ _
    rw [sizeState]
    have hs : size (longShortPrepare p).2 + 1 ≤ 4 * (size p + 1) := by
      simp [longShortPrepare, size_prod, size_tally, longShortWordSize, fill]
      omega
    have hb : size (longShortPrepare p).1 + size p + size (longShortPrepare p).2 ≤ 4 * (size p + 1) := by
      simp [longShortPrepare, size_prod, size_tally, longShortWordSize, fill]
      omega
    have hm := Nat.mul_le_mul_right p.2.2.length hs
    have hlen : (longShortPrepare p).1.length = p.2.2.length := List.length_reverse
    rw [hlen]
    rw [Nat.mul_succ]
    have hg := Nat.mul_le_mul_right p.2.2.length
      (show 4 * (size p + 1) ≤ 8 * (size p + 1) by omega)
    omega
  · intro p
    change max (max (size p + size p) (size (longShortPrepare p).2 + size (longShortPrepare p).1))
      (size (longShortResultState p) + size (longShortResultState p)) ≤ _
    rw [sizeState]
    simp [longShortPrepare, size_prod, size_tally, longShortWordSize, fill] <;> omega

#print axioms longShortWordMul_bounded
#print axioms longShortWordMul_correct
#print axioms longShortScan_bounded
#print axioms longShortScan_product_word

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
