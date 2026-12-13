/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ScalingRoute
import OAI.Computability.IntegerMultiplication.Carry.Remainder
import OAI.Computability.IntegerMultiplication.Code.Dup

/-! Enumerate the binary row indices used when generating scaling routes. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.NearSquareRoot.Space

def scalingRunWords (h : ℕ) : List Word :=
  (List.range (2 ^ h)).map (phrase h)

@[simp] theorem scalingRunWords_length (h : ℕ) : (scalingRunWords h).length = 2 ^ h := by
  simp [scalingRunWords]

private def extendRunWords (words : List Word) : List Word :=
  words.map (fun w => w ++ [false]) ++ words.map (fun w => w ++ [true])

private theorem extendRunWords_easy : Easy extendRunWords := by
  unfold extendRunWords
  fun_prop

private theorem phrase_highBit {h q : ℕ} (before : q < 2 ^ h) (bit : Bool) :
    phrase (h + 1) (q + 2 ^ h * digit bit) = phrase h q ++ [bit] := by
  have fit : q + 2 ^ h * digit bit < 2 ^ (h + 1) := by
    have bd := Nat.mul_le_mul_left (2 ^ h) (digit_le bit)
    rw [Nat.pow_succ, Nat.mul_one] at *
    omega
  apply word_inject
  · simp [phrase_length]
  · simp [value_phrase fit, value_append, value_phrase before, phrase_length]

private theorem extendRunWords_spec (h : ℕ) :
    extendRunWords (scalingRunWords h) = scalingRunWords (h + 1) := by
  simp only [extendRunWords, scalingRunWords, Nat.pow_succ, Nat.mul_two,
    List.range_add, List.map_append, List.map_map, Function.comp_def]
  congr 1
  · apply List.map_congr_left
    intro q member
    have valid := List.mem_range.mp member
    simpa using (phrase_highBit valid false).symm
  · apply List.map_congr_left
    intro q member
    have valid := List.mem_range.mp member
    simpa [Nat.add_comm] using (phrase_highBit valid true).symm

private theorem uniformWordSize (h : ℕ) (words : List Word)
    (uniform : ∀ word ∈ words, word.length = h) :
    size words = (2 * h + 2) * words.length + 1 := by
  induction words with
  | nil => simp
  | cons word words ih =>
    rw [size_cons, size_word, uniform word (by simp), List.length_cons, Nat.mul_succ,
      ih (fun w hw => uniform w (List.mem_cons_of_mem _ hw))]
    omega

theorem scalingRunWords_size (h : ℕ) :
    size (scalingRunWords h) = (2 * h + 2) * 2 ^ h + 1 := by
  rw [uniformWordSize h _ (fun w hw => ?_)]
  · simp [scalingRunWords]
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw
    exact phrase_length _ _

private theorem scalingRunWords_foldCost (ticks : Tally) :
    Task.foldCost (fun (_ : Unit) rest => size ((), scalingRunWords rest.length) + 1) ticks ≤
      (2 * ticks.length + 5) * 2 ^ ticks.length := by
  induction ticks with
  | nil => decide
  | cons _ ticks ih =>
    have positive := Nat.one_le_two_pow (n := ticks.length)
    simp only [Task.foldCost, List.length_cons, Nat.pow_succ, size_prod, scalingRunWords_size,
      show size () = 1 from rfl] at ih ⊢
    nlinarith

/-- Enumerate all fixed-width binary words in numeric order on tape. Each
level appends one high bit and doubles the length of the previous level. -/
theorem scalingRunWords_task :
    Computes (fun ticks : Tally => 12 * (ticks.length + 1) * 2 ^ ticks.length)
      (fun ticks => scalingRunWords ticks.length) := by
  let seed : Unit → Tree := fun _ => send (scalingRunWords 0)
  let cost (_ : Unit) (l : Tally) (_ : Unit) := size ((), scalingRunWords l.length)
  let state (l : Tally) (_ : Unit) := send (scalingRunWords l.length)
  let item (_ u : Unit) := send u
  have initial : Task (fun _ : {y : Unit // True} => 0)
      (fun y => seed y.val) (fun y => state [] y.val) := Task.self
  have grow : Easy (fun p : Unit × List Word => extendRunWords p.2) :=
    Easy.snd.compose extendRunWords_easy
  have step : Task (fun p : {p : Unit × Tally × Unit // True} => cost p.val.1 p.val.2.1 p.val.2.2)
      (fun p => .fork (item p.val.2.2 p.val.1) (state p.val.2.1 p.val.2.2))
      (fun p => state (p.val.1 :: p.val.2.1) p.val.2.2) := by
    refine (grow.on (fun p : {p : Unit × Tally × Unit // True} =>
      (p.val.1, scalingRunWords p.val.2.1.length))).conform ?_ (fun _ => rfl) ?_
    · intro p
      cases p.val.1
      rfl
    · intro p
      exact congrArg send (extendRunWords_spec p.val.2.1.length)
  have folded := Task.foldRight (p := item) (f := state) (seed := seed)
    (D := fun _ _ => True) (b := fun _ => 0) (a := cost)
    (fun _ _ _ _ => trivial) initial step
  have run := folded.on (fun ts : Tally => (⟨(ts, ()), trivial⟩ : {p : Tally × Unit // True}))
  have setup := (Task.supply (seed ()) (send : Tally → Tree)).compose
    (Task.exchange (fun _ : Tally => seed ()) (send : Tally → Tree))
  have compute := setup.compose (run.conform (fun _ => rfl)
    (fun ts => by simp only [item, Task.forest_send]) (fun _ => rfl))
  refine compute.bound 1 (fun ticks => ?_)
  have foldBound := scalingRunWords_foldCost ticks
  have small := Nat.lt_two_pow_self (n := ticks.length)
  have positive := Nat.one_le_two_pow (n := ticks.length)
  change 0 + ((seed ()).count + size ticks) +
    (0 + Task.foldCost (fun (_ : Unit) rest => size ((), scalingRunWords rest.length) + 1) ticks) + 1 ≤ _
  rw [show (seed ()).count = 3 by decide, size_tally, Nat.one_mul]
  nlinarith

theorem reversedRowTag_phrase (h row : ℕ) :
    reversedRowTag h row = (phrase h row).reverse := by
  induction h generalizing row with
  | zero => rfl
  | succ h ih =>
    simp only [reversedRowTag, phrase, List.reverse_cons, ih]
    have bit : (row % 2 == 1) = (if row % 2 = 0 then false else true) := by
      by_cases even : row % 2 = 0
      · simp [even]
      · have odd : row % 2 = 1 := by omega
        simp [odd]
    rw [bit]

/-- Height, multiplier and the remainder of the modulus divided by the multiplier. -/
abbrev RunTagHeader := Tally × Word × Word

private def residueWord (p : RunTagHeader × Word) : Word :=
  let rem := (nat_div (times0 (p.1.2.2, p.2), p.1.2.1)).2
  bif lt_ ([], rem) then sub0 (p.1.2.1, rem) else []

private theorem residueWord_poly : Poly residueWord := by
  unfold residueWord
  fun_prop

private def destinationWord (p : RunTagHeader × Word) : Word :=
  bif lt_ (p.2, p.1.2.1) then residueWord p else p.2

private theorem destinationWord_poly : Poly destinationWord := by
  unfold destinationWord
  have residue := residueWord_poly
  fun_prop

/-- The major-first destination tag and the original little-endian row
index. Padding rows have their own index as destination. -/
def scalingRunTagWord (p : RunTagHeader × Word) : TaggedRow Word :=
  ((resize (p.1.1, destinationWord p)).reverse, p.2)

theorem scalingRunTagWord_poly : Poly scalingRunTagWord := by
  have height : Easy (fun p : RunTagHeader × Word => p.1.1) := by fun_prop
  have row : Poly (fun p : RunTagHeader × Word => p.2) := by fun_prop
  have resizeWords := (height.poly.pair destinationWord_poly).compose
    (easy_resize (show Easy (fun x : Tally × Word => x) from Easy.identity)).poly
  exact resizeWords.rev.pair row

private theorem residueWord_value {a M : ℕ} (p : RunTagHeader × Word)
    (divisor : value p.1.2.1 = a) (remainder : value p.1.2.2 = M % a) :
    value (residueWord p) = runResidue M a (value p.2) := by
  let x := value p.2
  let w := (nat_div (times0 (p.1.2.2, p.2), p.1.2.1)).2
  have hw : value w = M * x % a := by
    have calcRem := (division_rules (times0 (p.1.2.2, p.2)) p.1.2.1).2
    rw [tm_value, divisor, remainder] at calcRem
    change value w = M % a * x % a at calcRem
    rw [Nat.mul_mod (M % a) x a, Nat.mod_mod, ← Nat.mul_mod] at calcRem
    exact calcRem
  change value (bif lt_ ([], w) then sub0 (p.1.2.1, w) else []) = runResidue M a x
  by_cases zero : M * x % a = 0
  · simp [lt_r, hw, runResidue, zero]
  · have positive : 0 < M * x % a := Nat.pos_of_ne_zero zero
    simp [lt_r, hw, runResidue, zero, positive, divisor]

/-- Classify a source run by whether it is real and whether it contains a
record in the final padded column. Both tests use compact binary words. -/
def scalingRunFlags (p : RunTagHeader × Word) : Bool × Bool :=
  let live := lt_ (p.2, p.1.2.1)
  (live, bif live then lt_ (residueWord p, p.1.2.2) else false)

theorem scalingRunFlags_poly : Poly scalingRunFlags := by
  unfold scalingRunFlags
  have residue := residueWord_poly
  fun_prop

theorem scalingRunFlags_spec {M a h q : ℕ} (inRange : q < 2 ^ h)
    (aWord dWord : Word) (divisor : value aWord = a) (remainder : value dWord = M % a) :
    scalingRunFlags ((tally h, aWord, dWord), phrase h q) =
      (decide (q < a), decide (q < a ∧ runResidue M a q < M % a)) := by
  let p : RunTagHeader × Word := ((tally h, aWord, dWord), phrase h q)
  have hv : value p.2 = q := value_phrase inRange
  have residue := residueWord_value p divisor remainder
  rw [hv] at residue
  change (lt_ (p.2, aWord), bif lt_ (p.2, aWord) then lt_ (residueWord p, dWord) else false) = _
  by_cases live : q < a <;> simp [lt_r, hv, divisor, remainder, residue, live]

/-- Expand a run's two control bits using the shared unary quotient. -/
def emitForwardRun {A : Type*} (p : (Word × Bool × Bool) × Tally × A) :
    ScalingRun A :=
  let tag := p.1.1
  let live := p.1.2.1
  let last := p.1.2.2
  let q := p.2.1
  let dummy := p.2.2
  (tag, bif live then (bif last then () :: q else q) else [],
    bif live then (bif last then [] else [dummy]) else fill dummy (() :: q))

theorem emitForwardRun_spec {A : Type*} {M a q : ℕ} (tag : Word) (dummy : A) :
    emitForwardRun ((tag, decide (q < a), decide (q < a ∧ runResidue M a q < M % a)),
      tally (M / a), dummy) =
      let count := if q < a then runLength M a (runResidue M a q) else 0
      (tag, tally count, List.replicate (M / a + 1 - count) dummy) := by
  by_cases live : q < a
  · by_cases last : runResidue M a q < M % a
    · simp [emitForwardRun, runLength, live, last, tally, List.replicate_succ]
    · simp [emitForwardRun, runLength, live, last]
  · simp [emitForwardRun, live, fill, tally, List.replicate_succ]

theorem emitForwardRun_task {A : Type*} [Codec A] :
    Computes (fun p : (Word × Bool × Bool) × Tally × A =>
      size p + ((p.2.1.length + 2) * size p.2.2)) (emitForwardRun (A := A)) := by
  let Input := (Word × Bool × Bool) × Tally × A
  let copies (p : Input) := List.replicate (p.2.1.length + 1) p.2.2
  let make (p : Input) := ((() :: p.2.1, p.2.2), p)
  have prepare : Easy make := by unfold make; fun_prop
  have expand := (generate.on (fun p : Input => (make p).1)).left (fun p => send p)
  let chooseLive (p : Input) : ScalingRun A :=
    (p.1.1, bif p.1.2.2 then () :: p.2.1 else p.2.1, bif p.1.2.2 then [] else [p.2.2])
  have chooseLive_easy : Easy chooseLive := by
    let arrange (p : Input) := (p.1.2.2, p.1.1, p.2)
    have arrange_easy : Easy arrange := by unfold arrange; fun_prop
    have short : Easy (fun p : Word × Tally × A => (p.1, p.2.1, [p.2.2])) := by fun_prop
    have long : Easy (fun p : Word × Tally × A => (p.1, () :: p.2.1, ([] : List A))) := by fun_prop
    have run : Computes size (fun p => bif (arrange p).1 then
        ((arrange p).2.1, () :: (arrange p).2.2.1, ([] : List A))
        else ((arrange p).2.1, (arrange p).2.2.1, [(arrange p).2.2.2])) :=
      arrange_easy.compose (short.ifst long)
    refine Task.conform run (fun _ => rfl) (fun _ => rfl) (fun p => ?_)
    apply congrArg send
    cases flag : p.1.2.2 <;> simp [arrange, chooseLive, flag]
  let finish (p : List A × Input) : ScalingRun A :=
    bif p.2.1.2.1 then chooseLive p.2 else (p.2.1.1, [], p.1)
  have finish_easy : Easy finish := by
    have arrange : Easy (fun p : List A × Input => (p.2.1.2.1, p)) := by dsimp [Input]; fun_prop
    have empty : Easy (fun p : List A × Input => (p.2.1.1, ([] : Tally), p.1)) := by dsimp [Input]; fun_prop
    exact arrange.compose (empty.ifst (Easy.snd.compose chooseLive_easy))
  obtain ⟨C, produced⟩ := (Task.compose prepare expand).sizeBound
  refine (((Task.compose prepare expand).compose
    (finish_easy.on (fun p : Input => (copies p, p)))).conform
      (fun _ => rfl) (fun _ => rfl) (fun p => ?_)).bound (C + 2) ?_
  · apply congrArg send
    simp only [finish, chooseLive, emitForwardRun, copies, fill_eq, List.length_cons]
    cases live : p.1.2.1 <;> cases last : p.1.2.2 <;> simp_all
  · intro p
    let cost := size p + ((p.2.1.length + 2) * size p.2.2)
    have bound : size (copies p, p) ≤ size p + C * (cost + 1) := produced p
    change cost + size (copies p, p) + 1 ≤ (C + 2) * (cost + 1)
    have input : size p ≤ cost := Nat.le_add_right _ _
    rw [Nat.add_mul]
    omega

/-- Binary arithmetic on a row word gives exactly the canonical destination
tag in the stable-radix representation. -/
theorem scalingRunTagWord_spec {h a M q : ℕ} (positive : 0 < a) (fits : a ≤ 2 ^ h)
    (inRange : q < 2 ^ h) (aWord dWord : Word)
    (divisor : value aWord = a) (remainder : value dWord = M % a) :
    scalingRunTagWord ((tally h, aWord, dWord), phrase h q) =
      (reversedRowTag h (if q < a then runResidue M a q else q), phrase h q) := by
  let p : RunTagHeader × Word := ((tally h, aWord, dWord), phrase h q)
  let r := if q < a then runResidue M a q else q
  have hv : value p.2 = q := value_phrase inRange
  have actual : value (destinationWord p) = r := by
    change value (bif lt_ (p.2, p.1.2.1) then residueWord p else p.2) = r
    by_cases before : q < a
    · have dest := residueWord_value p divisor remainder
      rw [hv] at dest
      have ha : value p.1.2.1 = a := divisor
      simp [lt_r, hv, ha, before, dest, r]
    · have ha : value p.1.2.1 = a := divisor
      simp [lt_r, hv, ha, before, r]
  have target : r < 2 ^ h := by
    by_cases present : q < a
    · have rem := Nat.mod_lt (M * q) positive
      have small : runResidue M a q < a := by
        unfold runResidue
        split <;> omega
      exact (by simpa [r, present] using small.trans_le fits)
    · simpa [r, present] using inRange
  have resized : sized h (destinationWord p) = phrase h r := by
    apply word_inject
    · rw [sized_length, phrase_length]
    · rw [sized_low, actual, Nat.mod_eq_of_lt target, value_phrase target]
  change ((sized h (destinationWord p)).reverse, phrase h q) =
    (reversedRowTag h r, phrase h q)
  rw [resized, reversedRowTag_phrase]

/-- Compute the tag and the two control bits before expanding the unary
lengths or copying any payload records. -/
def forwardRunControl (p : RunTagHeader × Word) : Word × Bool × Bool :=
  ((scalingRunTagWord p).1, scalingRunFlags p)

theorem forwardRunControl_poly : Poly forwardRunControl :=
  scalingRunTagWord_poly.fstCompose.pair scalingRunFlags_poly

theorem scalingRoute_from_controls {A : Type*} {M a h : ℕ}
    (positive : 0 < a) (fits : a ≤ 2 ^ h)
    (aWord dWord : Word) (divisor : value aWord = a) (remainder : value dWord = M % a)
    (dummy : A) :
    (scalingRunWords h).map (fun w =>
      emitForwardRun (forwardRunControl ((tally h, aWord, dWord), w), tally (M / a), dummy)) =
      scalingRoute M a h dummy := by
  simp only [scalingRunWords, scalingRoute, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro q member
  have valid := List.mem_range.mp member
  unfold forwardRunControl
  rw [scalingRunTagWord_spec positive fits valid aWord dWord divisor remainder,
    scalingRunFlags_spec valid aWord dWord divisor remainder, emitForwardRun_spec]
  by_cases live : q < a <;> simp [live]

def rowInputs {P : Type*} (height : P → Tally) (p : P) : List (P × Word) :=
  (scalingRunWords (height p).length).map fun row => (p, row)

private theorem zipConstantLeft {P : Type*} (p : P) (words : List Word) :
    (List.replicate words.length p).zip words = words.map (fun w => (p, w)) := by
  induction words with
  | nil => rfl
  | cons word words ih => simp [List.replicate_succ, ih]

def rowInputBudget {P : Type*} [Codec P] (height : P → Tally) (p : P) : ℕ :=
  2 ^ (height p).length * (size p + 1)

private theorem rowInputBudget_ge {P : Type*} [Codec P] (height : P → Tally) (p : P) :
    size p + 1 ≤ rowInputBudget height p :=
  Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem rowInputs_task {P : Type*} [Codec P] (height : P → Tally)
    (extract : Easy height) (small : ∀ p, size (height p) ≤ size p) (dummy : P) :
    Computes (rowInputBudget height) (rowInputs height) := by
  let words (p : P) := scalingRunWords (height p).length
  let copies (p : P) := List.replicate (words p).length p
  let header : P → Tally × P := fun p => (height p, p)
  have takeHeight : Easy header := extract.pair Easy.identity
  have enumerate := (scalingRunWords_task.on height).left
    (send : P → Tree)
  have makeRuler : Easy (fun p : List Word × P => ((ruler p.1, p.2), p.1)) := by
    fun_prop
  have replicate := (generate.on (fun p : P => (ruler (words p), p))).left
    (fun p => send (words p))
  have emit := ((Task.compose takeHeight enumerate).compose
    (makeRuler.on (fun p => (words p, p)))).compose replicate
  have start : Task (rowInputBudget height) (send : P → Tree)
      (fun p => send (copies p, words p)) := by
    refine (emit.conform (fun _ => rfl) (fun _ => rfl) (fun p => ?_)).bound 20 (fun p => ?_)
    · change send (List.replicate (ruler (words p)).length p, words p) = send (copies p, words p)
      rw [ruler_length]
    · let v := rowInputBudget height p
      let n := 2 ^ (height p).length
      have base : size p + 1 ≤ v := rowInputBudget_ge height p
      have shorter : 2 * (height p).length + 2 ≤ size p + 1 := by
        have bound := small p
        rw [size_tally] at bound
        omega
      have costWords : size (words p) ≤ v + 1 := by
        change size (scalingRunWords (height p).length) ≤ v + 1
        rw [scalingRunWords_size, Nat.mul_comm (2 * (height p).length + 2)]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ shorter) 1
      have order : 12 * ((height p).length + 1) * n ≤ 12 * v := by
        rw [Nat.mul_assoc, Nat.mul_comm ((height p).length + 1)]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega : (height p).length + 1 ≤ size p + 1))
      have copyCost : (n + 1) * size p ≤ v + size p := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_succ _)) _
      change size p + 12 * ((height p).length + 1) * n + size (words p, p) +
        (((ruler (words p)).length + 1) * size p) + 1 ≤ 20 * (v + 1)
      rw [ruler_length, show (words p).length = n from scalingRunWords_length _, size_prod (words p, p)]
      change size p + 12 * ((height p).length + 1) * n + (size (words p) + size p + 1) +
        ((n + 1) * size p) + 1 ≤ 20 * (v + 1)
      omega
  obtain ⟨C, emits⟩ := start.sizeBound
  let finish (p : List P × List Word) :=
    (cutLists (ruler p.2, zipSafe dummy ([] : Word) p)).1
  have finish_easy : Easy finish :=
    (easy_cut ((Easy.snd.ruler).pair (Easy.zipSafe dummy ([] : Word)))).fstCompose
  have zip := finish_easy.on (fun p => (copies p, words p))
  refine ((start.compose zip).conform (fun _ => rfl) (fun _ => rfl) (fun p => ?_)).bound (C + 3) ?_
  · have len : (copies p).length = (words p).length := List.length_replicate
    have keep : ((copies p).zip (words p)).length = (words p).length := by simp [len]
    simp only [finish, cutLists, ruler_length, zipSafe]
    rw [List.zip_append len, ← keep]
    simp only [List.take_left]
    exact congrArg send (zipConstantLeft p (words p))
  · intro p
    have scan : size (copies p, words p) ≤ size p + C * (rowInputBudget height p + 1) := emits p
    have base := rowInputBudget_ge height p
    change rowInputBudget height p + size (copies p, words p) + 1 ≤ (C + 3) * (rowInputBudget height p + 1)
    rw [Nat.add_mul, Nat.mul_add 3]
    omega

private abbrev tagInputs := rowInputs (Prod.fst : RunTagHeader → Tally)

private abbrev tagInputBudget := rowInputBudget (Prod.fst : RunTagHeader → Tally)

private theorem tagInputBudget_ge (p : RunTagHeader) : size p + 1 ≤ tagInputBudget p :=
  rowInputBudget_ge Prod.fst p

private theorem tagInputs_task : Computes tagInputBudget tagInputs :=
  rowInputs_task Prod.fst Easy.fst (fun p => by rw [size_prod]; omega) ([], [], [])

/-- The pre-sort bank of (destination tag, original run index) pairs. -/
def scalingRunTagPairs (p : RunTagHeader) : List (TaggedRow Word) :=
  (tagInputs p).map scalingRunTagWord

theorem scalingRunTagPairs_spec {h a M : ℕ} (positive : 0 < a) (fits : a ≤ 2 ^ h)
    (aWord dWord : Word) (divisor : value aWord = a) (remainder : value dWord = M % a) :
    scalingRunTagPairs (tally h, aWord, dWord) =
      (List.range (2 ^ h)).map (fun q =>
        (reversedRowTag h (if q < a then runResidue M a q else q), phrase h q)) := by
  simp only [scalingRunTagPairs, tagInputs, rowInputs, tally_length, scalingRunWords, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro q member
  exact scalingRunTagWord_spec positive fits (List.mem_range.mp member) aWord dWord divisor remainder

/-- The actual parameterized tape command for the pre-sort bank uses time
linear in the row count times a fixed polynomial in the header size. -/
theorem scalingRunTagPairs_task :
    ∃ degree : ℕ, Computes (fun p : RunTagHeader => 2 ^ p.1.length * (size p + 1) ^ (degree + 1))
      scalingRunTagPairs := by
  obtain ⟨a, h, call⟩ := scalingRunTagWord_poly
  obtain ⟨degree, C, bound⟩ := h
  obtain ⟨K, inputSize⟩ := tagInputs_task.sizeBound
  refine ⟨degree, ?_⟩
  have rows := (Computes.mapping (f := scalingRunTagWord) call).on tagInputs
  refine (tagInputs_task.compose rows).bound (C * 2 ^ degree + 2 * K + 3) (fun p => ?_)
  let n := 2 ^ p.1.length
  let v := n * (size p + 1) ^ (degree + 1)
  have pos : 0 < size p + 1 := Nat.succ_pos _
  have linear : tagInputBudget p ≤ v := by
    apply Nat.mul_le_mul_left
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right pos (show 1 ≤ degree + 1 by omega)
  have before := tagInputBudget_ge p
  have packed : size (tagInputs p) ≤ size p + K * (tagInputBudget p + 1) := inputSize p
  have packedCost : size (tagInputs p) ≤ v + 2 * K * v := by
    have whole : tagInputBudget p + 1 ≤ 2 * v := by
      have pos := size_pos p
      omega
    have stage := Nat.mul_le_mul_left K whole
    rw [← Nat.mul_assoc, Nat.mul_comm K 2] at stage
    omega
  let price := (C * 2 ^ degree) * (size p + 1) ^ degree
  have charge : ∀ i ∈ tagInputs p, a i ≤ price := by
    intro i member
    obtain ⟨w, old, rfl⟩ := List.mem_map.mp member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp old
    have tallyCost : size p.1 ≤ size p := by rw [size_prod p]; omega
    have same : size (phrase p.1.length j) = size p.1 := by
      rw [size_word, phrase_length, size_tally]
    calc
      a (p, phrase p.1.length j) ≤ C * (size (p, phrase p.1.length j) + 1) ^ degree := bound _
      _ ≤ C * (2 * (size p + 1)) ^ degree := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left _ degree
        rw [size_prod]
        change size p + size (phrase p.1.length j) + 1 + 1 ≤ 2 * (size p + 1)
        rw [same]
        omega
      _ = price := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have sumBound : costSum a (tagInputs p) ≤ (C * 2 ^ degree) * v := by
    have total := costSum_le charge
    have counts : costSum (fun _ : RunTagHeader × Word => price) (tagInputs p) = n * price := by
      have constSum (xs : List (RunTagHeader × Word)) :
          costSum (fun _ => price) xs = xs.length * price := by
        induction xs with
        | nil => simp [costSum]
        | cons _ _ ih => simp [costSum, Nat.succ_mul, Nat.add_comm] at ih ⊢
      rw [constSum]
      simp [tagInputs, rowInputs, n]
    rw [counts] at total
    have stage := Nat.mul_le_mul_left (C * 2 ^ degree)
      (Nat.mul_le_mul_left n (Nat.pow_le_pow_right pos (Nat.le_succ degree)))
    have comm : n * price = (C * 2 ^ degree) * (n * (size p + 1) ^ degree) := by
      dsimp only [price]
      ac_rfl
    rw [comm] at total
    exact total.trans stage
  change tagInputBudget p + (size (tagInputs p) + costSum a (tagInputs p)) + 1 ≤
    (C * 2 ^ degree + 2 * K + 3) * (v + 1)
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
  omega

/-- Compact row parameters with a unary quotient and one dummy record. -/
abbrev ForwardRunHeader (A : Type*) := RunTagHeader × Tally × A

private def forwardHeight {A : Type*} (p : ForwardRunHeader A) : Tally := p.1.1

private def forwardRun {A : Type*} (p : ForwardRunHeader A × Word) : ScalingRun A :=
  emitForwardRun (forwardRunControl (p.1.1, p.2), p.1.2)

private def forwardRowBudget {A : Type*} [Codec A] (degree : ℕ)
    (p : ForwardRunHeader A × Word) : ℕ :=
  size p + (size (p.1.1, p.2) + 1) ^ degree +
    (p.1.2.1.length + 2) * size p.1.2.2

private theorem forwardRun_task {A : Type*} [Codec A] :
    ∃ degree, Computes (forwardRowBudget (A := A) degree) forwardRun := by
  obtain ⟨cost, ⟨degree, C, charge⟩, controls⟩ := forwardRunControl_poly
  refine ⟨degree, ?_⟩
  let arrange (p : ForwardRunHeader A × Word) := ((p.1.1, p.2), p.1.2)
  have prepare : Easy arrange := by unfold arrange; fun_prop
  let stage (p : ForwardRunHeader A × Word) := (forwardRunControl (arrange p).1, p.1.2)
  have compute := (controls.on (fun p : ForwardRunHeader A × Word => (arrange p).1)).left
    (fun p => send p.1.2)
  obtain ⟨K, packed⟩ := controls.sizeBound
  have emit := (emitForwardRun_task (A := A)).on stage
  refine ((Task.compose prepare compute).compose emit).bound ((K + 1) * C + K + 4) ?_
  intro p
  let short := (p.1.1, p.2)
  let arithmetic := (size short + 1) ^ degree
  let payload := (p.1.2.1.length + 2) * size p.1.2.2
  have arith : cost short ≤ C * arithmetic := charge short
  have after : size (forwardRunControl short) ≤ size short + K * (cost short + 1) := packed short
  have combined : size (forwardRunControl short) ≤ size short + (K * C) * arithmetic + K := by
    have help := Nat.mul_le_mul_left K arith
    rw [← Nat.mul_assoc] at help
    rw [Nat.mul_add, Nat.mul_one] at after
    omega
  have order : size short + size p.1.2 + 1 ≤ size p := by
    simp only [short, size_prod]
    omega
  change size p + cost short + (size (stage p) + payload) + 1 ≤
    ((K + 1) * C + K + 4) * (size p + arithmetic + payload + 1)
  have packet : size (stage p) = size (forwardRunControl short) + size p.1.2 + 1 := rfl
  rw [packet]
  have sum := Nat.mul_le_mul_left ((K + 1) * C) (show arithmetic ≤ size p + arithmetic + payload + 1 by omega)
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at sum ⊢
  omega

/-- Generate the canonical forward run bank in source row order. -/
def generatedForwardRoute {A : Type*} (p : ForwardRunHeader A) : List (ScalingRun A) :=
  (rowInputs forwardHeight p).map forwardRun

theorem generatedForwardRoute_spec {A : Type*} {M a h : ℕ} (positive : 0 < a) (fits : a ≤ 2 ^ h)
    (aWord dWord : Word) (divisor : value aWord = a) (remainder : value dWord = M % a)
    (dummy : A) :
    generatedForwardRoute ((tally h, aWord, dWord), tally (M / a), dummy) =
      scalingRoute M a h dummy := by
  simpa [generatedForwardRoute, rowInputs, forwardHeight, forwardRun, List.map_map, Function.comp_def]
    using scalingRoute_from_controls positive fits aWord dWord divisor remainder dummy

theorem generatedForwardRoute_task {A : Type*} [Codec A] (dummy : A) :
    ∃ degree, Computes (fun p : ForwardRunHeader A =>
      rowInputBudget forwardHeight p +
        (size (rowInputs forwardHeight p) + costSum (forwardRowBudget degree) (rowInputs forwardHeight p)))
      generatedForwardRoute := by
  obtain ⟨degree, emit⟩ := forwardRun_task (A := A)
  have height : Easy (forwardHeight (A := A)) := by unfold forwardHeight; fun_prop
  have sub (p : ForwardRunHeader A) : size (forwardHeight p) ≤ size p := by
    simp only [forwardHeight, size_prod]
    omega
  exact ⟨degree, (rowInputs_task forwardHeight height sub (([], [], []), [], dummy)).compose
    ((Computes.mapping (f := forwardRun) emit).on (rowInputs forwardHeight))⟩

/-- The route generator pays for compact arithmetic and for the padded row
volume, with one uniform constant for all row counts. -/
theorem generatedForwardRoute_bounded {A : Type*} [Codec A] (dummy : A) :
    ∃ degree, BoundedTask
      (fun p : ForwardRunHeader A => 2 ^ p.1.1.length *
        (size p + (size p.1 + 1) ^ degree + (p.2.1.length + 2) * size p.2.2))
      (fun p : ForwardRunHeader A => 2 ^ p.1.1.length *
        (size p + (size p.1 + 1) ^ degree + (p.2.1.length + 2) * size p.2.2))
      send (fun p => send (generatedForwardRoute p)) := by
  obtain ⟨degree, build⟩ := generatedForwardRoute_task dummy
  refine ⟨degree, ?_⟩
  let price (p : ForwardRunHeader A) :=
    size p + (size p.1 + 1) ^ degree + (p.2.1.length + 2) * size p.2.2
  let budget (p : ForwardRunHeader A) := 2 ^ p.1.1.length * price p
  let rows (p : ForwardRunHeader A) := rowInputs forwardHeight p
  have height : Easy (forwardHeight (A := A)) := by unfold forwardHeight; fun_prop
  have sub (p : ForwardRunHeader A) : size (forwardHeight p) ≤ size p := by
    simp only [forwardHeight, size_prod]
    omega
  obtain ⟨K, prepared⟩ :=
    (rowInputs_task forwardHeight height sub (([], [], []), [], dummy)).sizeBound
  have inputBudget (p : ForwardRunHeader A) : rowInputBudget forwardHeight p ≤ budget p := by
    apply Nat.mul_le_mul_left
    have power : 1 ≤ (size p.1 + 1) ^ degree := Nat.pow_pos (Nat.succ_pos _)
    dsimp only [price]
    omega
  have inputSize (p : ForwardRunHeader A) : size p + 1 ≤ budget p :=
    (rowInputBudget_ge forwardHeight p).trans (inputBudget p)
  have total (p : ForwardRunHeader A) :
      costSum (forwardRowBudget degree) (rows p) ≤ (2 + 2 ^ degree) * budget p := by
    let C := 2 + 2 ^ degree
    have each : ∀ row ∈ rows p, forwardRowBudget degree row ≤ C * price p := by
      intro row member
      obtain ⟨w, inWords, rfl⟩ := List.mem_map.mp member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp inWords
      let w := phrase (forwardHeight p).length i
      have wordSize : size w = size (forwardHeight p) := by
        rw [size_word, size_tally, phrase_length]
      have headerSize : size (forwardHeight p) ≤ size p.1 := by
        simp only [forwardHeight, size_prod]
        omega
      have short : size (p.1, w) + 1 ≤ 2 * (size p.1 + 1) := by
        rw [size_prod]
        change size p.1 + size w + 1 + 1 ≤ _
        omega
      have powBound := Nat.pow_le_pow_left short degree
      rw [Nat.mul_pow] at powBound
      have sizeBound : size (p, w) ≤ 2 * (size p + 1) := by
        rw [size_prod]
        change size p + size w + 1 ≤ _
        have := sub p
        omega
      have power : 1 ≤ (size p.1 + 1) ^ degree := Nat.pow_pos (Nat.succ_pos _)
      have pay := Nat.mul_le_mul_left (2 ^ degree)
        (show (size p.1 + 1) ^ degree ≤ price p by dsimp [price]; omega)
      change size (p, w) + (size (p.1, w) + 1) ^ degree +
        (p.2.1.length + 2) * size p.2.2 ≤ C * price p
      rw [show C * price p = 2 * price p + 2 ^ degree * price p by rw [Nat.add_mul]]
      dsimp only [price] at *
      omega
    have uniform (xs : List (ForwardRunHeader A × Word)) :
        costSum (fun _ => C * price p) xs = xs.length * (C * price p) := by
      induction xs with
      | nil => simp [costSum]
      | cons _ _ ih => simp [costSum, Nat.succ_mul, Nat.add_comm] at ih ⊢
    have result := costSum_le each
    rw [uniform, show (rows p).length = 2 ^ p.1.1.length by simp [rows, rowInputs, forwardHeight]] at result
    have order : 2 ^ p.1.1.length * (C * price p) = C * budget p := by
      dsimp only [budget]
      ac_rfl
    exact result.trans_eq order
  refine (BoundedTask.of_time build).bound (K + (2 + 2 ^ degree) + 3)
    (K + (2 + 2 ^ degree) + 4) ?_ ?_
  all_goals
    intro p
    have original := inputBudget p
    have start := inputSize p
    have emitted : size (rows p) ≤ size p + K * (rowInputBudget forwardHeight p + 1) := prepared p
    have pay := Nat.mul_le_mul_left K (Nat.add_le_add_right original 1)
    have spent := total p
    first
    | change rowInputBudget forwardHeight p + (size (rows p) +
        costSum (forwardRowBudget degree) (rows p)) + 1 ≤
        (K + (2 + 2 ^ degree) + 3) * (budget p + 1)
    | change size p + (rowInputBudget forwardHeight p + (size (rows p) +
        costSum (forwardRowBudget degree) (rows p))) + 1 ≤
        (K + (2 + 2 ^ degree) + 4) * (budget p + 1)
    have room : size (rows p) ≤ size p + K * (budget p + 1) := by
      exact emitted.trans (Nat.add_le_add_left pay _)
    have charge := Nat.mul_le_mul_left (2 + 2 ^ degree) (Nat.le_succ (budget p))
    change (2 + 2 ^ degree) * budget p ≤ (2 + 2 ^ degree) * (budget p + 1) at charge
    rw [Nat.add_mul, Nat.add_mul (K)]
    omega

#print axioms generatedForwardRoute_bounded
#print axioms generatedForwardRoute_task
#print axioms scalingRunWords_task
#print axioms scalingRunTagWord_spec
#print axioms scalingRunFlags_spec
#print axioms emitForwardRun_spec
#print axioms emitForwardRun_task
#print axioms scalingRoute_from_controls
#print axioms scalingRunTagPairs_task

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
