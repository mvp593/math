/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import LongShortMul
import InterpolationSamples
import OAI.Computability.NearSquareRoot.BoundedProductRight

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits

def wordHornerStep (w : Tally) (node digit acc : Word) : Word :=
  Bits.resize (w, Bits.add (digit, longShortWordMul (w, acc, node)))

@[simp] theorem wordHornerStep_length (w : Tally) (node digit acc : Word) :
    (wordHornerStep w node digit acc).length = w.length := by
  simp [wordHornerStep, Bits.resize, cutLists, fill]

private theorem wordHornerStep_value (w : Tally) (node digit acc : Word) :
    value (wordHornerStep w node digit acc) =
      (value digit + value node * value acc) % 2 ^ w.length := by
  have eq (x : Word) : Bits.resize (w, x) = Bits.sized w.length x := by
    simp [Bits.resize, Bits.sized, cutLists, fill]
  rw [wordHornerStep, eq, sized_low, add_val, (longShortWordMul_low (w, acc, node)).2]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_comm (value acc)]

/-- Consume the same short node repeatedly while traversing digits in
most-significant-first order. -/
def wordHornerScan (w : Tally) (node : Word) : List Word → Word → Word
  | [], a => a
  | d :: ds, a => wordHornerScan w node ds (wordHornerStep w node d a)

private theorem scan_eq_fold (w : Tally) (node : Word) (xs : List Word) (a : Word) :
    wordHornerScan w node xs a = xs.foldl (fun acc d => wordHornerStep w node d acc) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons d xs ih => exact ih _

def wordHorner (w : Tally) (node : Word) (xs : List Word) : Word :=
  wordHornerScan w node xs.reverse (fill false w)

theorem wordHorner_low (w : Tally) (node : Word) (xs : List Word) :
    (wordHorner w node xs).length = w.length ∧
    value (wordHorner w node xs) = littleEndianValue (value node) (xs.map value) % 2 ^ w.length := by
  induction xs with
  | nil =>
    simp [wordHorner, wordHornerScan, fill, littleEndianValue]
  | cons d xs ih =>
    have step : wordHorner w node (d :: xs) = wordHornerStep w node d (wordHorner w node xs) := by
      simp [wordHorner, List.reverse_cons, scan_eq_fold, List.foldl_append]
    rw [step, wordHornerStep_value, ih.2]
    refine ⟨wordHornerStep_length .., ?_⟩
    simp only [List.map_cons, littleEndianValue]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

/-- The draft's width suffices for all the sample nodes; this identifies the
actual bit-scan result with the exact operand provided to sample multiplication. -/
theorem wordHorner_sample (u r : ℕ) (node : Word) (xs : List Word)
    (hj : value node < 2 * r) (hlen : xs.length ≤ r)
    (fit : ∀ d ∈ xs, d.length ≤ u) :
    let w := tally (interpolationOperandWidth u r)
    (wordHorner w node xs).length = interpolationOperandWidth u r ∧
    value (wordHorner w node xs) = littleEndianValue (value node) (xs.map value) := by
  have h := wordHorner_low (tally (interpolationOperandWidth u r)) node xs
  have hd : ∀ d ∈ xs.map value, d < 2 ^ u := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    exact (value_lt x).trans_le (Nat.pow_le_pow_right (by decide) (fit x hx))
  simp only [tally_length] at h
  exact ⟨h.1, h.2.trans (Nat.mod_eq_of_lt (interpolationOperand_fits (u := u) (by simpa using hlen) hj hd))⟩

open OAI.Computability.NearSquareRoot.Space

abbrev HornerState := Tally × Word × Word

def wordHornerStage (d : Word) (s : HornerState) : HornerState :=
  (s.1, s.2.1, wordHornerStep s.1 s.2.1 d s.2.2)

private def hornerMulInput (p : Word × HornerState) : LongShortInput :=
  (p.2.1, p.2.2.2, p.2.2.1)

private def hornerSaved (p : Word × HornerState) : Word × Tally × Word :=
  (p.1, p.2.1, p.2.2.1)

private def hornerFinishInput (p : Word × HornerState) : Word × (Word × Tally × Word) :=
  (longShortWordMul (hornerMulInput p), hornerSaved p)

private def hornerStageSize (p : Word × HornerState) : ℕ :=
  size p + size (hornerMulInput p) + size (hornerFinishInput p) + size (hornerSaved p)

/-- A bounded machine stage retains the node and adds one digit to the low
product. Multiplication time is charged separately from linear workspace. -/
theorem wordHornerStage_bounded : BoundedTask
    (fun p : Word × HornerState => 10 * (hornerStageSize p + 1) * (p.2.2.1.length + 1))
    (fun p => 10 * (hornerStageSize p + 1)) send
    (fun p => send (wordHornerStage p.1 p.2)) := by
  have pre : Easy (fun p : Word × HornerState => (hornerMulInput p, hornerSaved p)) := by
    unfold hornerMulInput hornerSaved
    fun_prop
  let finish (p : Word × (Word × Tally × Word)) : HornerState :=
    (p.2.2.1, p.2.2.2, Bits.resize (p.2.2.1, Bits.add (p.2.1, p.1)))
  have post : Easy finish := by unfold finish; fun_prop
  have start : Computes (fun p : Word × HornerState => size p)
      (fun p => (hornerMulInput p, hornerSaved p)) := pre
  have stop : Computes (fun p : Word × (Word × Tally × Word) => size p) finish := post
  refine (((BoundedTask.of_time start).compose
    ((longShortWordMul_bounded.on hornerMulInput).left (fun p => send (hornerSaved p)))).compose
    ((BoundedTask.of_time stop).on hornerFinishInput)).mono ?_ ?_
  · intro p
    change size p + 8 * (size (hornerMulInput p) + 1) * (p.2.2.1.length + 1) +
      size (hornerFinishInput p) ≤ _
    have h := Nat.mul_le_mul_right (p.2.2.1.length + 1)
      (show 8 * (size (hornerMulInput p) + 1) + size p + size (hornerFinishInput p) ≤
        10 * (hornerStageSize p + 1) by unfold hornerStageSize; omega)
    simp only [Nat.add_mul] at h
    have hp : size p ≤ size p * (p.2.2.1.length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hf : size (hornerFinishInput p) ≤ size (hornerFinishInput p) * (p.2.2.1.length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · intro p
    change max (max (size p + size p) (8 * (size (hornerMulInput p) + 1) + size (hornerSaved p)))
      (size (hornerFinishInput p) + size (hornerFinishInput p)) ≤ _
    simp only [max_le_iff]
    unfold hornerStageSize
    omega

private def hornerCost (_ : Unit) (d : Word) (s : HornerState) : ℕ :=
  10 * (hornerStageSize (d, s) + 1) * (s.2.1.length + 1)

private def hornerSpace (_ : Unit) (d : Word) (s : HornerState) : ℕ :=
  10 * (hornerStageSize (d, s) + 1)

private theorem hornerSize_formula (d : Word) (s : HornerState) :
    hornerStageSize (d, s) =
      3 * size d + 4 * size s.1 + 4 * size s.2.1 + 2 * size s.2.2 +
        2 * s.1.length + 11 := by
  have hl := (longShortWordMul_low (hornerMulInput (d, s))).1
  have wordSize (x : Word) : size x = 2 * x.length + 1 := by
    induction x with
    | nil => simp
    | cons b xs ih => simp only [size_cons, size_bit, List.length_cons, ih]; omega
  unfold hornerStageSize hornerFinishInput hornerSaved
  simp only [size_prod]
  rw [wordSize (longShortWordMul (hornerMulInput (d, s))), hl]
  simp only [hornerMulInput]
  omega

/-- The complete MSB-first traversal: unread digits are parked, not copied
per stage, and the per-stage scratch is reused. -/
theorem wordHornerScan_bounded :
    let I := {p : ℕ × List Word × HornerState //
      p.2.2.2.2.length = p.2.2.1.length ∧ ∀ d ∈ p.2.1, size d ≤ p.1}
    let cap := fun p : I => 10 * (3 * p.val.1 + 4 * size p.val.2.2.1 +
      4 * size p.val.2.2.2.1 + 2 * size p.val.2.2.2.2 + 2 * p.val.2.2.1.length + 12)
    BoundedTask
      (fun p : I => (cap p * (p.val.2.2.2.1.length + 1) + 1) * p.val.2.1.length + size p.val.2.1)
      (fun p => cap p + size p.val.2.1) (fun p => send p.val.2)
      (fun p => send (p.val.2.2.1, p.val.2.2.2.1,
        wordHornerScan p.val.2.2.1 p.val.2.2.2.1 p.val.2.1 p.val.2.2.2.2)) := by
  intro I cap
  have one := wordHornerStage_bounded.on (fun p : {p : Unit × Word × HornerState // True} => p.val.2)
  have scan := runStages_bounded_separate (fun (_ : Unit) (_ : Word) (_ : HornerState) => True)
    wordHornerStage hornerCost hornerSpace one
  have invariant (k : ℕ) (ds : List Word) (w : Tally) (n a : Word)
      (ha : a.length = w.length) (hd : ∀ d ∈ ds, size d ≤ k) :
      let v := 10 * (3 * k + 4 * size w + 4 * size n + 2 * size a + 2 * w.length + 12)
      ValidStages (fun _ _ => True) wordHornerStage ds (w,n,a) ∧
        StageBudget (hornerSpace ()) v wordHornerStage ds (w,n,a) ∧
        StageBudget (hornerCost ()) (v * (n.length + 1)) wordHornerStage ds (w,n,a) := by
    intro v
    have hs : size (w,n,a) ≤ v := by simp only [size_prod]; dsimp [v]; omega
    have ht : size (w,n,a) ≤ v * (n.length + 1) :=
      hs.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    induction ds generalizing a with
    | nil => exact ⟨trivial, hs, ht⟩
    | cons d ds ih =>
      have hd₀ := hd d (by simp)
      have hl := wordHornerStep_length w n d a
      have sz (x : Word) : size x = 2 * x.length + 1 := by
        induction x with
        | nil => simp
        | cons b xs ih => simp only [size_cons, size_bit, List.length_cons, ih]; omega
      have he : size (wordHornerStep w n d a) = size a := by rw [sz, sz a, hl, ha]
      have hi := ih (wordHornerStep w n d a) hl (fun e he => hd e (List.mem_cons_of_mem d he))
      simp only [size_prod, he] at hi hs ht
      specialize hi hs ht
      have hv : hornerSpace () d (w,n,a) ≤ v := by
        unfold hornerSpace v
        rw [hornerSize_formula]
        dsimp
        omega
      have hc : hornerCost () d (w,n,a) ≤ v * (n.length + 1) := Nat.mul_le_mul_right _ hv
      exact ⟨⟨trivial, hi.1⟩, ⟨hs, by omega, hi.2.1⟩, ⟨ht, by omega, hi.2.2⟩⟩
  have out (ds : List Word) (w : Tally) (n a : Word) :
      runStages wordHornerStage ds (w,n,a) = (w,n,wordHornerScan w n ds a) := by
    induction ds generalizing a with
    | nil => rfl
    | cons d ds ih => exact ih _
  simpa only [out] using scan.on (fun p : I =>
    ⟨((), cap p * (p.val.2.2.2.1.length + 1), cap p, p.val.2),
      invariant p.val.1 p.val.2.1 _ _ _ p.property.1 p.property.2⟩)

abbrev HornerInput := List Word × Tally × Word

private def hornerPrepare (p : HornerInput) : List Word × HornerState :=
  (p.1.reverse, p.2.1, p.2.2, fill false p.2.1)

private def hornerOutput (p : HornerInput) : HornerState :=
  (p.2.1, p.2.2, wordHorner p.2.1 p.2.2 p.1)

/-- Little-endian digit evaluation including reversal, zero initialization,
and extraction. The maximum digit size is a ghost bound, not a tape field. -/
theorem wordHorner_bounded :
    let I := {p : ℕ × HornerInput // ∀ d ∈ p.2.1, size d ≤ p.1}
    let cap := fun p : I => 10 * (3 * p.val.1 + 4 * size p.val.2.2.1 +
      4 * size p.val.2.2.2 + 2 * size (fill false p.val.2.2.1) + 2 * p.val.2.2.1.length + 12)
    BoundedTask
      (fun p : I => (cap p * (p.val.2.2.2.length + 1) + 1) * p.val.2.1.length +
        size p.val.2.1 + size p.val.2 + size (hornerOutput p.val.2))
      (fun p => cap p + 3 * size p.val.2 + 2 * size (hornerOutput p.val.2))
      (fun p => send p.val.2) (fun p => send (wordHorner p.val.2.2.1 p.val.2.2.2 p.val.2.1)) := by
  intro I cap
  have prep : Easy hornerPrepare := by
    have z : Easy (fun p : HornerInput => fill false p.2.1) := easy_fill false (by fun_prop)
    unfold hornerPrepare
    fun_prop
  have start : Computes (fun p : HornerInput => size p) hornerPrepare := prep
  have finish : Easy (fun s : HornerState => s.2.2) := by fun_prop
  have stop : Computes (fun s : HornerState => size s) (fun s => s.2.2) := finish
  have mid := wordHornerScan_bounded.on (fun p : I =>
    ⟨(p.val.1, hornerPrepare p.val.2), by
      constructor
      · simp [hornerPrepare, fill]
      · intro d hd
        exact p.property d (List.mem_reverse.mp hd)⟩)
  have revSize (xs : List Word) : size xs.reverse = size xs := by
    induction xs with
    | nil => rfl
    | cons d ds ih =>
      rw [List.reverse_cons]
      have h := size_append_right ds.reverse [d]
      simp only [size_cons, ih, size_nil] at h ⊢
      omega
  refine ((((BoundedTask.of_time start).on (fun p : I => p.val.2)).compose mid).compose
    ((BoundedTask.of_time stop).on (fun p : I => hornerOutput p.val.2))).mono ?_ ?_
  · intro p
    change size p.val.2 + ((cap p * (p.val.2.2.2.length + 1) + 1) * p.val.2.1.reverse.length +
      size p.val.2.1.reverse) + size (hornerOutput p.val.2) ≤ _
    rw [List.length_reverse, revSize]
    omega
  · intro p
    change max (max (size p.val.2 + size p.val.2) (cap p + size p.val.2.1.reverse))
      (size (hornerOutput p.val.2) + size (hornerOutput p.val.2)) ≤ _
    rw [revSize]
    have h : size p.val.2.1 ≤ size p.val.2 := by simp only [size_prod]; omega
    simp only [max_le_iff]
    omega

abbrev SampleOperandInput (u r : ℕ) := {p : List Word × Word //
  p.1.length ≤ r ∧ value p.2 < 2 * r ∧ ∀ d ∈ p.1, d.length ≤ u}

/-- Exact equality of encoded words, not just equality after decoding. -/
theorem wordHorner_eq_interpolationOperand (u r : ℕ) (p : SampleOperandInput u r) :
    wordHorner (tally (interpolationOperandWidth u r)) p.val.2 p.val.1 =
      interpolationOperand u r (value p.val.2) (p.val.1.map value) := by
  have h := wordHorner_low (tally (interpolationOperandWidth u r)) p.val.2 p.val.1
  simp only [tally_length] at h
  apply word_inject
  · simpa [interpolationOperand] using h.1
  · simpa [interpolationOperand] using h.2

/-- Connect the evaluator directly to the raw multiplier's operand encoding.
The width tally is supplied on tape; the digit-size cap is only proof data. -/
theorem interpolationOperand_uniform_bounded {I : Type} (u r : I → ℕ)
    (p : (i : I) → SampleOperandInput (u i) (r i)) :
    let w i := interpolationOperandWidth (u i) (r i)
    let packed i := ((p i).val.1, tally (w i), (p i).val.2)
    let cap i := 10 * (6 * u i + 14 * w i + 8 * (p i).val.2.length + 25)
    let outSize i := 4 * w i + 2 * (p i).val.2.length + 5
    BoundedTask
      (fun i => (cap i * ((p i).val.2.length + 1) + 1) * (p i).val.1.length +
        size (p i).val.1 + size (packed i) + outSize i)
      (fun i => cap i + 3 * size (packed i) + 2 * outSize i)
      (fun i => send (packed i))
      (fun i => send (interpolationOperand (u i) (r i) (value (p i).val.2)
        ((p i).val.1.map value))) := by
  intro w packed cap outSize
  have task := wordHorner_bounded.on (fun i =>
    ⟨(2 * u i + 1, packed i), fun d hd => by
      rw [size_word]
      have h := (p i).property.2.2 d hd
      omega⟩)
  have hcap (i : I) :
      10 * (3 * (2 * u i + 1) + 4 * size (tally (w i)) + 4 * size (p i).val.2 +
        2 * size (fill false (tally (w i))) + 2 * (tally (w i)).length + 12) = cap i := by
    simp [cap, size_tally, size_word, fill]
    omega
  have hout (i : I) : size (hornerOutput (packed i)) = outSize i := by
    have h := (wordHorner_low (tally (w i)) (p i).val.2 (p i).val.1).1
    simp [hornerOutput, packed, outSize, size_prod, size_word, size_tally, h]
    omega
  simpa only [packed, ← hout, ← hcap, w, wordHorner_eq_interpolationOperand] using task

theorem interpolationOperand_bounded (u r : ℕ) :
    let w := interpolationOperandWidth u r
    let packed := fun p : SampleOperandInput u r => (p.val.1, tally w, p.val.2)
    let cap := fun p : SampleOperandInput u r => 10 * (6 * u + 14 * w + 8 * p.val.2.length + 25)
    let outSize := fun p : SampleOperandInput u r => 4 * w + 2 * p.val.2.length + 5
    BoundedTask
      (fun p => (cap p * (p.val.2.length + 1) + 1) * p.val.1.length +
        size p.val.1 + size (packed p) + outSize p)
      (fun p => cap p + 3 * size (packed p) + 2 * outSize p)
      (fun p => send (packed p))
      (fun p => send (interpolationOperand u r (value p.val.2) (p.val.1.map value))) :=
  interpolationOperand_uniform_bounded (fun _ => u) (fun _ => r)
    (fun p : SampleOperandInput u r => p)

abbrev SamplePairInput (u r : ℕ) := {p : SampleOperandInput u r × SampleOperandInput u r //
  p.1.val.2 = p.2.val.2}

def sampleOperandPacked {u r : ℕ} (p : SampleOperandInput u r) : HornerInput :=
  (p.val.1, tally (interpolationOperandWidth u r), p.val.2)

def sampleOperandWord {u r : ℕ} (p : SampleOperandInput u r) : Word :=
  interpolationOperand u r (value p.val.2) (p.val.1.map value)

def sampleOperandCap {u r : ℕ} (p : SampleOperandInput u r) : ℕ :=
  10 * (6 * u + 14 * interpolationOperandWidth u r + 8 * p.val.2.length + 25)

def sampleOperandOutSize {u r : ℕ} (p : SampleOperandInput u r) : ℕ :=
  4 * interpolationOperandWidth u r + 2 * p.val.2.length + 5

def sampleOperandTime {u r : ℕ} (p : SampleOperandInput u r) : ℕ :=
  (sampleOperandCap p * (p.val.2.length + 1) + 1) * p.val.1.length +
    size p.val.1 + size (sampleOperandPacked p) + sampleOperandOutSize p

def sampleOperandSpace {u r : ℕ} (p : SampleOperandInput u r) : ℕ :=
  sampleOperandCap p + 3 * size (sampleOperandPacked p) + 2 * sampleOperandOutSize p

/-- Evaluate both operands at the same node. The first result is retained
while evaluating the second, and its movement is explicitly charged. -/
theorem interpolationOperandPair_uniform_bounded {I : Type} (u r : I → ℕ)
    (p : (i : I) → SamplePairInput (u i) (r i)) :
    BoundedTask
      (fun i => sampleOperandTime (p i).val.1 +
        (size (sampleOperandWord (p i).val.1) + sampleOperandTime (p i).val.2))
      (fun i => max (sampleOperandSpace (p i).val.1 + size (sampleOperandPacked (p i).val.2))
        (sampleOperandSpace (p i).val.2 + size (sampleOperandWord (p i).val.1)))
      (fun i => send (sampleOperandPacked (p i).val.1, sampleOperandPacked (p i).val.2))
      (fun i => send (sampleOperandWord (p i).val.1, sampleOperandWord (p i).val.2)) := by
  have left := (interpolationOperand_uniform_bounded u r (fun i => (p i).val.1)).left
    (fun i => send (sampleOperandPacked (p i).val.2))
  have right := (interpolationOperand_uniform_bounded u r (fun i => (p i).val.2)).right
    (fun i => send (sampleOperandWord (p i).val.1))
  exact left.compose right

theorem interpolationOperandPair_bounded (u r : ℕ) :
    let I := SamplePairInput u r
    BoundedTask
      (fun p : I => sampleOperandTime p.val.1 +
        (size (sampleOperandWord p.val.1) + sampleOperandTime p.val.2))
      (fun p => max (sampleOperandSpace p.val.1 + size (sampleOperandPacked p.val.2))
        (sampleOperandSpace p.val.2 + size (sampleOperandWord p.val.1)))
      (fun p => send (sampleOperandPacked p.val.1, sampleOperandPacked p.val.2))
      (fun p => send (sampleOperandWord p.val.1, sampleOperandWord p.val.2)) :=
  interpolationOperandPair_uniform_bounded (fun _ => u) (fun _ => r)
    (fun p : SamplePairInput u r => p)

theorem sampleOperandPair_widths (u r : ℕ) (p : SamplePairInput u r) :
    (sampleOperandWord p.val.1).length = interpolationOperandWidth u r ∧
    (sampleOperandWord p.val.2).length = interpolationOperandWidth u r := by
  simp [sampleOperandWord, interpolationOperand]

/-- Compose with any certified fixed-width raw multiplication command. This is
a single sample call, not a proof of the raw multiplication command itself. -/
theorem interpolationSampleCall_bounded (u r : ℕ) (t v : ℕ)
    (raw : BoundedTask (fun _ : SamplePairInput u r => t) (fun _ => v)
      (fun p => send (sampleOperandWord p.val.1, sampleOperandWord p.val.2))
      (fun p => send (short (2 * interpolationOperandWidth u r)
        (value (sampleOperandWord p.val.1) * value (sampleOperandWord p.val.2))))) :
    BoundedTask
      (fun p : SamplePairInput u r => sampleOperandTime p.val.1 +
        (size (sampleOperandWord p.val.1) + sampleOperandTime p.val.2) + t)
      (fun p => max (max (sampleOperandSpace p.val.1 + size (sampleOperandPacked p.val.2))
        (sampleOperandSpace p.val.2 + size (sampleOperandWord p.val.1))) v)
      (fun p => send (sampleOperandPacked p.val.1, sampleOperandPacked p.val.2))
      (fun p => send (short (2 * interpolationOperandWidth u r)
        (value (sampleOperandWord p.val.1) * value (sampleOperandWord p.val.2)))) :=
  (interpolationOperandPair_bounded u r).compose raw

def sampleCallWord {u r : ℕ} (p : SamplePairInput u r) : Word :=
  short (2 * interpolationOperandWidth u r)
    (value (sampleOperandWord p.val.1) * value (sampleOperandWord p.val.2))

theorem sampleCallWord_eq (u r : ℕ) (p : SamplePairInput u r) :
    sampleCallWord p = interpolationSample u r (value p.val.1.val.2)
      (p.val.1.val.1.map value) (p.val.2.val.1.map value) := by
  have decode (q : SampleOperandInput u r) : value (sampleOperandWord q) =
      littleEndianValue (value q.val.2) (q.val.1.map value) := by
    unfold sampleOperandWord interpolationOperand
    rw [value_short, Nat.mod_eq_of_lt (interpolationOperand_fits (u := u)
      (by simpa using q.property.1) q.property.2.1 ?_)]
    intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    exact (value_lt x).trans_le (Nat.pow_le_pow_right (by decide) (q.property.2.2 x hx))
  unfold sampleCallWord interpolationSample
  rw [decode, decode, p.property]

abbrev SharedSampleInput (u r : ℕ) := {p : Word × List Word × List Word //
  value p.1 < 2 * r ∧ p.2.1.length ≤ r ∧ p.2.2.length ≤ r ∧
    (∀ d ∈ p.2.1, d.length ≤ u) ∧ (∀ d ∈ p.2.2, d.length ≤ u)}

def sharedSamplePair {u r : ℕ} (p : SharedSampleInput u r) : SamplePairInput u r :=
  ⟨(⟨(p.val.2.1, p.val.1), p.property.2.1, p.property.1, p.property.2.2.2.1⟩,
    ⟨(p.val.2.2, p.val.1), p.property.2.2.1, p.property.1, p.property.2.2.2.2⟩), rfl⟩

private def sampleSharedPack (p : Tally × Word × List Word × List Word) :
    HornerInput × HornerInput :=
  ((p.2.2.1, p.1, p.2.1), (p.2.2.2, p.1, p.2.1))

/-- The caller supplies one node and one width tally. The bounded command
constructs both evaluator inputs and returns the canonical interpolation sample. -/
theorem sharedSampleCall_uniform_bounded {I : Type} (u r t v : I → ℕ)
    (p : (i : I) → SharedSampleInput (u i) (r i))
    (raw : BoundedTask t v
      (fun i => send (sampleOperandWord (sharedSamplePair (p i)).val.1,
        sampleOperandWord (sharedSamplePair (p i)).val.2))
      (fun i => send (sampleCallWord (sharedSamplePair (p i))))) :
    let input i := (tally (interpolationOperandWidth (u i) (r i)), (p i).val)
    let args i := sharedSamplePair (p i)
    BoundedTask
      (fun i => size (input i) + (sampleOperandTime (args i).val.1 +
        (size (sampleOperandWord (args i).val.1) + sampleOperandTime (args i).val.2) + t i))
      (fun i => max (size (input i) + size (input i))
        (max (max (sampleOperandSpace (args i).val.1 + size (sampleOperandPacked (args i).val.2))
          (sampleOperandSpace (args i).val.2 + size (sampleOperandWord (args i).val.1))) (v i)))
      (fun i => send (input i))
      (fun i => send (interpolationSample (u i) (r i) (value (p i).val.1)
        ((p i).val.2.1.map value) ((p i).val.2.2.map value))) := by
  intro input args
  have prep : Easy sampleSharedPack := by unfold sampleSharedPack; fun_prop
  have task : Computes (fun p : Tally × Word × List Word × List Word => size p)
      sampleSharedPack := prep
  have composed := ((BoundedTask.of_time task).on input).compose
    ((interpolationOperandPair_uniform_bounded u r args).compose raw)
  simpa only [sampleCallWord_eq, sharedSamplePair, size] using composed

theorem sharedSampleCall_bounded (u r t v : ℕ)
    (raw : BoundedTask (fun _ : SamplePairInput u r => t) (fun _ => v)
      (fun p => send (sampleOperandWord p.val.1, sampleOperandWord p.val.2))
      (fun p => send (sampleCallWord p))) :
    let I := SharedSampleInput u r
    let input := fun p : I => (tally (interpolationOperandWidth u r), p.val)
    BoundedTask
      (fun p : I => size (input p) + (sampleOperandTime (sharedSamplePair p).val.1 +
        (size (sampleOperandWord (sharedSamplePair p).val.1) +
          sampleOperandTime (sharedSamplePair p).val.2) + t))
      (fun p => max (size (input p) + size (input p))
        (max (max (sampleOperandSpace (sharedSamplePair p).val.1 +
          size (sampleOperandPacked (sharedSamplePair p).val.2))
          (sampleOperandSpace (sharedSamplePair p).val.2 +
            size (sampleOperandWord (sharedSamplePair p).val.1))) v))
      (fun p => send (input p))
      (fun p => send (interpolationSample u r (value p.val.1)
        (p.val.2.1.map value) (p.val.2.2.map value))) :=
  sharedSampleCall_uniform_bounded (fun _ => u) (fun _ => r) (fun _ => t) (fun _ => v)
    (fun p : SharedSampleInput u r => p) (raw.on sharedSamplePair)

#print axioms sharedSampleCall_bounded
#print axioms sharedSampleCall_uniform_bounded
#print axioms interpolationSampleCall_bounded
#print axioms interpolationOperandPair_bounded
#print axioms interpolationOperandPair_uniform_bounded
#print axioms sampleOperandPair_widths
#print axioms interpolationOperand_bounded
#print axioms interpolationOperand_uniform_bounded
#print axioms wordHorner_bounded
#print axioms wordHornerScan_bounded
#print axioms wordHornerStage_bounded
#print axioms wordHorner_sample

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
