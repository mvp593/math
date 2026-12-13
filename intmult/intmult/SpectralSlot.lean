/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ChartBatch
import SpectralSwap
import OAI.Computability.IntegerMultiplication.Grid.Signs

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

/-- In the actual slot router's address layout, swapping moves an address
lower precisely when its right slot is smaller than its left slot. -/
theorem slotAddress_swap_lt_iff (w h s p l g r o : ℕ)
    (hw : 0 < w) (hs : 0 < s) :
    slotAddress w h s p r g l o < slotAddress w h s p l g r o ↔ r < l := by
  have hw' : (1 : ℤ) < 2 ^ w := one_lt_pow₀ (by decide) (Nat.ne_of_gt hw)
  have hh' : (1 : ℤ) ≤ 2 ^ h := one_le_pow₀ (by decide)
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  have hp : (1 : ℤ) < 2 ^ h * 2 ^ w :=
    hw'.trans_le (le_mul_of_one_le_left (le_of_lt (lt_trans zero_lt_one hw')) hh')
  have hplace : (s : ℤ) < 2 ^ h * 2 ^ w * s := by
    simpa using mul_lt_mul_of_pos_right hp hs'
  let other : ℤ := ((p : ℤ) * 2 ^ w * 2 ^ h + g) * 2 ^ w * s + o
  have address (x y : ℕ) :
      (slotAddress w h s p x g y o : ℤ) =
        other + (x : ℤ) * (2 ^ h * 2 ^ w * s) + (y : ℤ) * s := by
    simp only [slotAddress, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, other]
    ring
  rw [← Int.ofNat_lt, address, address, swappedAddress_lt_iff _ _ _ _ _ hplace]
  exact Int.ofNat_lt

#print axioms slotAddress_swap_lt_iff

/-- Sign tags for the right-slot sweep of one fixed prefix. Each slot value
has a full suffix block, so the sweep emits three constant runs. -/
def slotSignRuns (radix left suffix : ℕ) : List Ordering :=
  List.replicate (left * suffix) .lt ++
    List.replicate suffix .eq ++
    List.replicate ((radix - (left + 1)) * suffix) .gt

theorem slotSignRuns_length (radix left suffix : ℕ) (hl : left < radix) :
    (slotSignRuns radix left suffix).length = radix * suffix := by
  simp only [slotSignRuns, List.length_append, List.length_replicate]
  have h : left + 1 + (radix - (left + 1)) = radix := by omega
  simpa only [Nat.add_mul, Nat.one_mul] using congrArg (· * suffix) h

theorem slotSignRuns_get (radix left right suffix offset : ℕ)
    (hl : left < radix) (hr : right < radix) (ho : offset < suffix) :
    (slotSignRuns radix left suffix)[right * suffix + offset]? =
      some (if right < left then .lt else if right = left then .eq else .gt) := by
  have bound (n : ℕ) (hn : right < n) :
      right * suffix + offset < n * suffix :=
    calc
      _ < (right + 1) * suffix := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right suffix hn
  have total := bound radix hr
  rcases lt_trichotomy right left with hi | hi | hi
  · have h := bound left hi
    simp [slotSignRuns, List.getElem?_append, h, hi]
  · subst right
    simp [slotSignRuns, List.getElem?_append, ho]
  · have hge : left * suffix ≤ right * suffix + offset :=
      (Nat.mul_le_mul_right suffix hi.le).trans (Nat.le_add_right _ _)
    have hge' : left * suffix + suffix ≤ right * suffix + offset := by
      simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] using
        (Nat.mul_le_mul_right suffix hi).trans (Nat.le_add_right (right * suffix) offset)
    have hlen := slotSignRuns_length radix left suffix hl
    simp only [slotSignRuns, List.length_append, List.length_replicate] at hlen
    have ht : right * suffix + offset - (left * suffix + suffix) <
        (radix - (left + 1)) * suffix := by omega
    have hrest : suffix ≤ right * suffix + offset - left * suffix := by omega
    simp [slotSignRuns, List.getElem?_append, Nat.not_lt.mpr hge, Nat.not_lt.mpr hrest,
      Nat.sub_sub, ht, hi.not_gt, hi.ne.symm]

#print axioms slotSignRuns_get

/-- Emit a constant run of two-bit comparison tags from its unary length.
The tape program is the existing uniform duplication primitive. -/
theorem emitSlotSignRun_task :
    Computes (fun p : Tally × (Bool × Bool) => (p.1.length + 1) * size p.2)
      (fun p => List.replicate p.1.length p.2) := by
  exact (generate.on (fun p : Tally × (Bool × Bool) => p)).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

#print axioms emitSlotSignRun_task

/-- Expand the descriptors in order and concatenate their emitted runs. -/
def emitSlotSignRuns (runs : List (Tally × (Bool × Bool))) : List (Bool × Bool) :=
  (runs.map fun run => List.replicate run.1.length run.2).flatten

theorem emitSlotSignRuns_task :
    Computes size emitSlotSignRuns := by
  let Input := Tally × (Bool × Bool)
  let emit (p : Input) := List.replicate p.1.length p.2
  let budget (p : Input) := (p.1.length + 1) * size p.2
  have batch := Computes.mapping (f := emit) emitSlotSignRun_task
  have finish := (Easy.flatten (X := Bool × Bool)).on (fun runs : List Input => runs.map emit)
  obtain ⟨C, output⟩ := batch.sizeBound
  let K := size (false, false) + size (false, true) +
    size (true, false) + size (true, true)
  have charge (p : Input) : budget p ≤ K * size p := by
    have tag : size p.2 ≤ K := by
      obtain ⟨t, a, b⟩ := p
      cases a <;> cases b <;> dsimp [K] <;> omega
    have len : p.1.length + 1 ≤ size p := by
      have h := costSum_le_length_size p.1
      rw [size_prod]
      omega
    exact (Nat.mul_le_mul len tag).trans (by rw [Nat.mul_comm])
  have summed (runs : List Input) : costSum budget runs ≤ K * size runs := by
    induction runs with
    | nil => simp [costSum]
    | cons p rest ih =>
      simp only [costSum, List.map_cons, List.sum_cons] at *
      rw [size_cons, Nat.mul_add, Nat.mul_add]
      have hp := charge p
      omega
  refine (batch.compose finish).bound ((C + 2) * (K + 1)) (fun runs => ?_)
  have hn : size runs + costSum budget runs + 1 ≤ (K + 1) * (size runs + 1) := by
    have h := summed runs
    rw [Nat.mul_add, Nat.add_mul]
    omega
  have hs := output runs
  change size (runs.map emit) ≤ size runs + C * (size runs + costSum budget runs + 1) at hs
  change size runs + costSum budget runs + size (runs.map emit) + 1 ≤ _
  rw [Nat.mul_assoc]
  apply Nat.le_trans ?_ (Nat.mul_le_mul_left (C + 2) hn)
  rw [Nat.add_mul]
  omega

#print axioms emitSlotSignRuns_task

/-- Each value of the right slot contributes one whole suffix block. -/
def scaleSlotRun (p : Tally × Tally) : Tally :=
  (List.replicate p.1.length p.2).flatten

theorem scaleSlotRun_spec (p : Tally × Tally) :
    scaleSlotRun p = tally (p.1.length * p.2.length) := by
  have length (n : ℕ) : (List.replicate n p.2).flatten.length = n * p.2.length := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]
      omega
  apply List.ext_getElem
  · simp [scaleSlotRun, length]
  · intros
    exact Subsingleton.elim _ _

theorem scaleSlotRun_task :
    Computes (fun p : Tally × Tally => (p.1.length + 1) * size p.2) scaleSlotRun := by
  let blocks (p : Tally × Tally) := List.replicate p.1.length p.2
  let cost (p : Tally × Tally) := (p.1.length + 1) * size p.2
  have duplicate : Computes cost blocks :=
    (generate.on (fun p : Tally × Tally => p)).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have finish := (Easy.flatten (X := Unit)).on blocks
  refine (duplicate.compose finish).bound 3 (fun p => ?_)
  have len (n : ℕ) : size (List.replicate n p.2) = n * (size p.2 + 1) + 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, size_cons, ih, Nat.succ_mul]
      omega
  change cost p + size (blocks p) + 1 ≤ _
  have positive : 1 ≤ size p.2 := by rw [← costSum_le_length_size]; omega
  have h := Nat.mul_le_mul_left p.1.length positive
  rw [show size (blocks p) = _ from len _, Nat.mul_add, Nat.mul_one]
  simp only [cost, Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_add, Nat.mul_add]
  omega

#print axioms scaleSlotRun_spec
#print axioms scaleSlotRun_task

private abbrev SignTag := Bool × Bool
private abbrev UnscaledSignRun := (Tally × Tally) × SignTag

private def scaleTaggedSlotRun (p : UnscaledSignRun) : Tally × SignTag :=
  (scaleSlotRun p.1, p.2)

private def scaleTaggedSlotRunCost (p : UnscaledSignRun) : ℕ :=
  (p.1.1.length + 1) * size p.1.2

private theorem scaleTaggedSlotRun_task :
    Computes scaleTaggedSlotRunCost scaleTaggedSlotRun :=
  (scaleSlotRun_task.on (fun p : UnscaledSignRun => p.1)).left (fun p => send p.2)

/-- Below, equal, and above counts in right-slot values, with one shared suffix. -/
private def prefixSignDescriptors (p : (Tally × Tally) × Tally) : List UnscaledSignRun :=
  [((p.1.1, p.2), (true, false)), (([()], p.2), (false, false)),
    ((p.1.2, p.2), (false, true))]

def emitPrefixSlotSigns (p : (Tally × Tally) × Tally) : List SignTag :=
  emitSlotSignRuns ((prefixSignDescriptors p).map scaleTaggedSlotRun)

theorem emitPrefixSlotSigns_spec (radix left suffix : ℕ) :
    emitPrefixSlotSigns ((tally left, tally (radix - (left + 1))), tally suffix) =
      (slotSignRuns radix left suffix).map (fun t =>
        match t with
        | .lt => (true, false)
        | .eq => (false, false)
        | .gt => (false, true)) := by
  simp [emitPrefixSlotSigns, prefixSignDescriptors, scaleTaggedSlotRun, scaleSlotRun_spec,
    emitSlotSignRuns, slotSignRuns, List.map_replicate]

theorem emitPrefixSlotSigns_task :
    Computes (fun p : (Tally × Tally) × Tally =>
      size p + (p.1.1.length + p.1.2.length + 4) * size p.2)
      emitPrefixSlotSigns := by
  have prepare : Easy prefixSignDescriptors := by unfold prefixSignDescriptors; fun_prop
  have scale := (Computes.mapping (f := scaleTaggedSlotRun) scaleTaggedSlotRun_task).on
    prefixSignDescriptors
  have first := Task.compose prepare scale
  have finish := emitSlotSignRuns_task.on
    (fun p => (prefixSignDescriptors p).map scaleTaggedSlotRun)
  obtain ⟨C, produced⟩ := first.sizeBound
  obtain ⟨D, prepared⟩ := prepare.length
  refine (first.compose finish).bound ((C + 2) * (D + 1)) (fun p => ?_)
  let charge := (p.1.1.length + p.1.2.length + 4) * size p.2
  have sums : costSum scaleTaggedSlotRunCost (prefixSignDescriptors p) = charge := by
    simp [costSum, prefixSignDescriptors, scaleTaggedSlotRunCost, charge]
    ring
  have prep := prepared p
  have out := produced p
  change size (prefixSignDescriptors p) ≤ D * size p at prep
  change size ((prefixSignDescriptors p).map scaleTaggedSlotRun) ≤
    size p + C * (size p + (size (prefixSignDescriptors p) +
      costSum scaleTaggedSlotRunCost (prefixSignDescriptors p)) + 1) at out
  change size p + (size (prefixSignDescriptors p) +
    costSum scaleTaggedSlotRunCost (prefixSignDescriptors p)) +
    size ((prefixSignDescriptors p).map scaleTaggedSlotRun) + 1 ≤
      (C + 2) * (D + 1) * (size p + charge + 1)
  rw [sums] at out ⊢
  have budget : size p + (size (prefixSignDescriptors p) + charge) + 1 ≤
      (D + 1) * (size p + charge + 1) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  rw [Nat.mul_assoc]
  apply Nat.le_trans ?_ (Nat.mul_le_mul_left (C + 2) budget)
  rw [Nat.add_mul]
  omega

#print axioms emitPrefixSlotSigns_spec
#print axioms emitPrefixSlotSigns_task

/-- Zip the ordinal words with their reverse to obtain the two counts
without a subtraction at each slot value. -/
def slotCountWords (h : ℕ) : List (Word × Word) :=
  (scalingRunWords h).zip (scalingRunWords h).reverse

theorem slotCountWords_get (h : ℕ) (i : Fin (2 ^ h)) :
    (slotCountWords h)[i.val]? = some (phrase h i.val, phrase h (2 ^ h - 1 - i.val)) := by
  have bound : i.val < (slotCountWords h).length := by
    simp [slotCountWords]
  rw [List.getElem?_eq_getElem bound]
  simp [slotCountWords, List.getElem_zip, List.getElem_reverse, scalingRunWords,
    Nat.sub_sub, Nat.add_comm]

theorem slotCountWords_task :
    Computes (fun ts : Tally => (ts.length + 1) * 2 ^ ts.length)
      (fun ts => slotCountWords ts.length) := by
  let words (ts : Tally) := scalingRunWords ts.length
  let pair (ts : Tally) := (words ts, (words ts).reverse)
  have prepare : Easy (fun xs : List Word => (xs, xs.reverse)) := by
    have rev : Easy (List.reverse (α := Word)) := Easy.reverse
    fun_prop
  have setup := scalingRunWords_task.compose (prepare.on words)
  have zipper := zip_spec.on (fun ts : Tally =>
    (⟨pair ts, by simp [pair]⟩ :
      {p : List Word × List Word // p.1.length = p.2.length}))
  obtain ⟨C, produced⟩ := setup.sizeBound
  refine (setup.compose zipper).bound (30 * (C + 1)) (fun ts => ?_)
  let v := (ts.length + 1) * 2 ^ ts.length
  have hv : 0 < v := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  have hw : size (words ts) = 2 * v + 1 := by
    rw [scalingRunWords_size]
    dsimp [v]
    ring
  have ht : size ts ≤ 2 * v + 1 := by
    have hm : ts.length + 1 ≤ v :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    rw [size_tally]
    omega
  have out := produced ts
  change size (pair ts) ≤ size ts + C * (12 * (ts.length + 1) * 2 ^ ts.length +
    size (words ts) + 1) at out
  change 12 * (ts.length + 1) * 2 ^ ts.length + size (words ts) + size (pair ts) + 1 ≤
    30 * (C + 1) * (v + 1)
  have price : 12 * (ts.length + 1) * 2 ^ ts.length = 12 * v := Nat.mul_assoc _ _ _
  rw [price] at out ⊢
  rw [hw] at out ⊢
  nlinarith [Nat.zero_le (C * v)]

#print axioms slotCountWords_get
#print axioms slotCountWords_task

private def decodeSlotCountWords (p : (Word × Word) × Tally) :
    (Tally × Tally) × Tally :=
  ((tally (value p.1.1), tally (value p.1.2)), p.2)

private theorem decodeSlotCountWords_task :
    Computes (fun p : (Word × Word) × Tally => size p + 3 * (value p.1.1 + value p.1.2 + 1))
      decodeSlotCountWords := by
  let rice := OAI.Computability.IntegerMultiplication.Carry.rice
  let p₁ (p : Word × Word) := tally (value p.1)
  have left := (rice.on (Prod.fst : Word × Word → Word)).left (fun p => send p.2)
  have right := (rice.on (Prod.snd : Word × Word → Word)).right (fun p => send (p₁ p))
  have pair := (left.compose right).on (Prod.fst : (Word × Word) × Tally → Word × Word)
  refine (pair.left (fun p => send p.2)).mono (fun p => ?_)
  change size p.1.1 + value p.1.1 + (size (p₁ p.1) + (size p.1.2 + value p.1.2)) ≤ _
  simp only [p₁, size_tally, tally_length, size_prod]
  omega

def emitBinaryPrefixSlotSigns (p : (Word × Word) × Tally) : List SignTag :=
  emitPrefixSlotSigns (decodeSlotCountWords p)

theorem emitBinaryPrefixSlotSigns_task :
    Computes (fun p : (Word × Word) × Tally =>
      size p + (value p.1.1 + value p.1.2 + 4) * size p.2)
      emitBinaryPrefixSlotSigns := by
  refine (decodeSlotCountWords_task.compose
    (emitPrefixSlotSigns_task.on decodeSlotCountWords)).bound 6 (fun p => ?_)
  simp only [decodeSlotCountWords, size_prod, size_tally, tally_length]
  have hs := size_pos p.2
  have h := Nat.mul_le_mul_left (value p.1.1 + value p.1.2 + 4) hs
  simp only [Nat.add_mul] at h
  simp only [Nat.add_mul, Nat.mul_add]
  omega

theorem emitBinaryPrefixSlotSigns_spec (h : ℕ) (i : Fin (2 ^ h)) (suffix : Tally) :
    emitBinaryPrefixSlotSigns
      ((phrase h i.val, phrase h (2 ^ h - 1 - i.val)), suffix) =
        (slotSignRuns (2 ^ h) i.val suffix.length).map (fun t =>
          match t with
          | .lt => (true, false)
          | .eq => (false, false)
          | .gt => (false, true)) := by
  have hi := i.isLt
  have below : 2 ^ h - 1 - i.val < 2 ^ h := by omega
  have same : 2 ^ h - 1 - i.val = 2 ^ h - (i.val + 1) := by omega
  have suffix_eq : suffix = tally suffix.length := by
    apply List.ext_getElem
    · simp
    · intros
      exact Subsingleton.elim _ _
  unfold emitBinaryPrefixSlotSigns decodeSlotCountWords
  rw [value_phrase hi, value_phrase below, same]
  conv_lhs => rw [suffix_eq]
  exact emitPrefixSlotSigns_spec _ _ _

#print axioms emitBinaryPrefixSlotSigns_task
#print axioms emitBinaryPrefixSlotSigns_spec

def emitBinarySlotSignBank (rows : List ((Word × Word) × Tally)) : List SignTag :=
  (rows.map emitBinaryPrefixSlotSigns).flatten

private def binaryPrefixCost (p : (Word × Word) × Tally) : ℕ :=
  size p + (value p.1.1 + value p.1.2 + 4) * size p.2

theorem emitBinarySlotSignBank_task :
    Computes (fun rows => size rows + costSum binaryPrefixCost rows) emitBinarySlotSignBank := by
  have batch := Computes.mapping (f := emitBinaryPrefixSlotSigns) emitBinaryPrefixSlotSigns_task
  have finish := (Easy.flatten (X := SignTag)).on
    (fun rows : List ((Word × Word) × Tally) => rows.map emitBinaryPrefixSlotSigns)
  obtain ⟨C, produced⟩ := batch.sizeBound
  refine (batch.compose finish).bound (C + 2) (fun rows => ?_)
  have out := produced rows
  change size (rows.map emitBinaryPrefixSlotSigns) ≤
    size rows + C * (size rows + costSum binaryPrefixCost rows + 1) at out
  change size rows + costSum binaryPrefixCost rows +
    size (rows.map emitBinaryPrefixSlotSigns) + 1 ≤ _
  rw [Nat.add_mul]
  omega

/-- Charge the batch with a single bound on the sum of the two counts and
on the size of the suffix, independent of the number of prefix rows. -/
theorem emitBinarySlotSignBank_uniform_task (radix suffixSize : ℕ) :
    let I := {rows : List ((Word × Word) × Tally) //
      ∀ p ∈ rows, value p.1.1 + value p.1.2 + 1 = radix ∧ size p.2 ≤ suffixSize}
    Task (fun rows : I => 2 * size rows.val + rows.val.length * ((radix + 3) * suffixSize))
      (fun rows => send rows.val) (fun rows => send (emitBinarySlotSignBank rows.val)) := by
  intro I
  refine (emitBinarySlotSignBank_task.on (fun rows : I => rows.val)).mono (fun rows => ?_)
  have h (xs : List ((Word × Word) × Tally))
      (valid : ∀ p ∈ xs, value p.1.1 + value p.1.2 + 1 = radix ∧ size p.2 ≤ suffixSize) :
      costSum binaryPrefixCost xs ≤ size xs + xs.length * ((radix + 3) * suffixSize) := by
    induction xs with
    | nil => simp [costSum]
    | cons p xs ih =>
      obtain ⟨count, suffix⟩ := valid p (by simp)
      have count' : value p.1.1 + value p.1.2 + 4 = radix + 3 := by omega
      have charge := Nat.mul_le_mul_left (radix + 3) suffix
      have tail := ih (fun q mem => valid q (List.mem_cons_of_mem p mem))
      have row : binaryPrefixCost p ≤ size p + (radix + 3) * suffixSize := by
        unfold binaryPrefixCost
        rw [count']
        exact Nat.add_le_add_left charge _
      change binaryPrefixCost p + costSum binaryPrefixCost xs ≤
        size (p :: xs) + (p :: xs).length * ((radix + 3) * suffixSize)
      rw [size_cons, List.length_cons, Nat.succ_mul]
      generalize (radix + 3) * suffixSize = price at row tail ⊢
      omega
  have bound := h rows.val rows.property
  omega

#print axioms emitBinarySlotSignBank_uniform_task

/-- Supply the same suffix length to each count pair in the bank. -/
def attachSlotSignSuffix {A : Type*} (p : List A × Tally) : List (A × Tally) :=
  p.1.map fun counts => (counts, p.2)

theorem attachSlotSignSuffix_task {A : Type*} [Codec A] :
    Computes (fun p : List A × Tally =>
      size p + (p.1.length + 1) * size p.2) attachSlotSignSuffix := by
  let I := List A × Tally
  let header (p : I) := (p.1, (ruler p.1, p.2))
  let banks (p : I) := (p.1, List.replicate p.1.length p.2)
  let cost (p : I) := size p.1 + (p.1.length + 1) * size p.2
  have prepare : Easy header := by unfold header; fun_prop
  have copies : Task cost (fun p : I => send (header p)) (fun p => send (banks p)) := by
    refine ((generate.on (fun p : I => (header p).2)).right
      (fun p => send p.1)).conform ?_ (fun _ => rfl) ?_
    · intro p
      change size p.1 + ((header p).2.1.length + 1) * size p.2 = cost p
      simp [header, cost, ruler_length]
    · intro p
      simp [header, banks, ruler_length]
  have setup := Task.compose prepare copies
  have zipper := zip_spec.on (fun p : I =>
    (⟨banks p, by simp [banks]⟩ :
      {z : List A × List Tally // z.1.length = z.2.length}))
  obtain ⟨C, produced⟩ := setup.sizeBound
  refine ((setup.compose zipper).conform (fun _ => rfl) (fun _ => rfl) ?_).bound
    (2 * (C + 2)) (fun p => ?_)
  · intro p
    apply congrArg send
    change p.1.zip (List.replicate p.1.length p.2) = attachSlotSignSuffix p
    obtain ⟨ws, suffix⟩ := p
    induction ws with
    | nil => rfl
    | cons w rest ih =>
      simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons,
        attachSlotSignSuffix, List.map_cons] at *
      rw [ih]
  · have h := produced p
    change size (banks p) ≤ size p + C * (size p + cost p + 1) at h
    have prep : size p + cost p + 1 ≤ 2 * (size p + (p.1.length + 1) * size p.2 + 1) := by
      have fst : size p.1 ≤ size p := by rw [size_prod]; omega
      dsimp [cost]
      omega
    change size p + cost p + size (banks p) + 1 ≤ _
    rw [Nat.mul_comm 2 (C + 2), Nat.mul_assoc]
    apply Nat.le_trans ?_ (Nat.mul_le_mul_left (C + 2) prep)
    rw [Nat.add_mul]
    omega

#print axioms attachSlotSignSuffix_task

private def slotSignRows (p : Tally × Tally) : List ((Word × Word) × Tally) :=
  attachSlotSignSuffix (slotCountWords p.1.length, p.2)

private def slotPairSignRows (p : Tally × Tally) : List (List SignTag) :=
  (slotSignRows p).map emitBinaryPrefixSlotSigns

def emitSlotPairSignBlock (p : Tally × Tally) : List SignTag :=
  (slotPairSignRows p).flatten

private theorem slotPairSignRows_task :
    Computes (fun p : Tally × Tally => (2 ^ p.1.length)^2 * size p.2)
      slotPairSignRows := by
  let pair (p : Tally × Tally) := (slotCountWords p.1.length, p.2)
  let radix (p : Tally × Tally) := 2 ^ p.1.length
  let cost₁ (p : Tally × Tally) := (p.1.length + 1) * radix p
  let cost₂ (p : Tally × Tally) := size (pair p) + ((pair p).1.length + 1) * size p.2
  have counts := (slotCountWords_task.on (Prod.fst : Tally × Tally → Tally)).left
    (fun p => send p.2)
  have stage := counts.compose (attachSlotSignSuffix_task.on pair)
  obtain ⟨C, countsSize⟩ := counts.sizeBound
  obtain ⟨D, rowsSize⟩ := stage.sizeBound
  have emit := (Computes.mapping (f := emitBinaryPrefixSlotSigns)
    emitBinaryPrefixSlotSigns_task).on slotSignRows
  refine (stage.compose emit).bound
    (100 * (C + 1) * (D + 1)) (fun p => ?_)
  let r := radix p
  let s := size p.2
  let v := r ^ 2 * s
  have rpos : 1 ≤ r := Nat.one_le_two_pow
  have spos : 1 ≤ s := size_pos p.2
  have width : p.1.length + 1 ≤ r := Nat.lt_two_pow_self
  have rv : r ≤ v := by
    have h₁ := Nat.mul_le_mul_left r rpos
    have h₂ := Nat.mul_le_mul_left (r * r) spos
    simp only [Nat.mul_one] at h₁ h₂
    simpa [v, pow_two] using h₁.trans h₂
  have sv : s ≤ v := by
    have h := Nat.mul_le_mul_right s (Nat.one_le_pow 2 r rpos)
    simpa [v] using h
  have c₁ : cost₁ p ≤ v := by
    have h := Nat.mul_le_mul_right r width
    have h' := Nat.mul_le_mul_left (r * r) spos
    simpa [cost₁, r, v, pow_two] using h.trans (by simpa using h')
  have input : size p ≤ 6 * v := by
    simp only [size_prod, size_tally]
    have hs : 2 * p.2.length + 1 = s := by simp [s, size_tally]
    omega
  have len : (pair p).1.length = r := by simp [pair, slotCountWords, r, radix]
  have hpair := countsSize p
  change size (pair p) ≤ size p + C * (cost₁ p + 1) at hpair
  have addr : (r + 1) * s ≤ 2 * v := by
    have h := Nat.mul_le_mul_right s (show r ≤ r * r by
      simpa using Nat.mul_le_mul_left r rpos)
    simp only [Nat.add_mul, Nat.one_mul]
    dsimp [v] at sv ⊢
    rw [pow_two] at sv ⊢
    omega
  have pre : cost₁ p + cost₂ p + 1 ≤ 10 * (C + 1) * (v + 1) := by
    change cost₁ p + (size (pair p) + ((pair p).1.length + 1) * s) + 1 ≤ _
    rw [len]
    nlinarith
  have hrows := rowsSize p
  change size (slotSignRows p) ≤ size p + D * (cost₁ p + cost₂ p + 1) at hrows
  have rowsLen : (slotSignRows p).length = r := by
    simpa [slotSignRows, attachSlotSignSuffix, pair] using len
  have perRow (q : (Word × Word) × Tally) (mem : q ∈ slotSignRows p) :
      binaryPrefixCost q ≤ size q + (r + 3) * s := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mem
    obtain ⟨j, hj, eq⟩ := List.getElem_of_mem hw
    let i : Fin (2 ^ p.1.length) := ⟨j, by simpa [pair, r, radix, len] using hj⟩
    have get := slotCountWords_get p.1.length i
    rw [List.getElem?_eq_getElem hj, eq] at get
    obtain rfl := Option.some.inj get
    have hi := i.isLt
    have upper : 2 ^ p.1.length - 1 - i.val < 2 ^ p.1.length := by omega
    unfold binaryPrefixCost
    rw [value_phrase hi, value_phrase upper]
    have total : i.val + (2 ^ p.1.length - 1 - i.val) + 4 = r + 3 := by
      change i.val + (r - 1 - i.val) + 4 = r + 3
      exact by change i.val < r at hi; omega
    rw [total]
  have sum := costSum_le perRow
  have sumBound (xs : List ((Word × Word) × Tally)) :
      costSum (fun q => size q + (r + 3) * s) xs ≤ size xs + xs.length * ((r + 3) * s) := by
    generalize (r + 3) * s = k
    induction xs with
    | nil => simp [costSum]
    | cons q rest ih =>
      change size q + k + costSum (fun q => size q + k) rest ≤
        size (q :: rest) + (q :: rest).length * k
      rw [size_cons, List.length_cons, Nat.succ_mul]
      omega
  have charge : r * ((r + 3) * s) ≤ 4 * v := by
    dsimp [v]
    rw [pow_two]
    nlinarith [Nat.mul_le_mul_right s (Nat.mul_le_mul_left r rpos)]
  have total := sum.trans (sumBound (slotSignRows p))
  rw [rowsLen] at total
  change cost₁ p + cost₂ p + (size (slotSignRows p) + costSum binaryPrefixCost (slotSignRows p)) + 1 ≤
    100 * (C + 1) * (D + 1) * (v + 1)
  nlinarith [Nat.mul_le_mul_left D pre, Nat.zero_le (C * v), Nat.zero_le (D * v),
    Nat.zero_le (C * D), Nat.zero_le (C * D * v)]

theorem emitSlotPairSignBlock_task :
    Computes (fun p : Tally × Tally => (2 ^ p.1.length)^2 * size p.2)
      emitSlotPairSignBlock := by
  let cost (p : Tally × Tally) := (2 ^ p.1.length)^2 * size p.2
  obtain ⟨C, produced⟩ := slotPairSignRows_task.sizeBound
  refine (slotPairSignRows_task.compose ((Easy.flatten (X := SignTag)).on slotPairSignRows)).bound
    (C + 8) (fun p => ?_)
  have input : size p ≤ 6 * cost p := by
    let r := 2 ^ p.1.length
    let s := size p.2
    have width : p.1.length + 1 ≤ r := Nat.lt_two_pow_self
    have rpos : 1 ≤ r := Nat.one_le_two_pow
    have spos : 1 ≤ s := size_pos _
    have hr : r ≤ r ^ 2 * s := by
      rw [pow_two]
      exact (by simpa using Nat.mul_le_mul_left r rpos : r ≤ r * r).trans
        (by simpa using Nat.mul_le_mul_left (r * r) spos)
    have hs : s ≤ r ^ 2 * s := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right s (Nat.one_le_pow 2 r rpos)
    change size p ≤ 6 * (r ^ 2 * s)
    rw [size_prod, size_tally]
    change 2 * p.1.length + 1 + s + 1 ≤ _
    omega
  have out := produced p
  change size (slotPairSignRows p) ≤ size p + C * (cost p + 1) at out
  change cost p + size (slotPairSignRows p) + 1 ≤ (C + 8) * (cost p + 1)
  rw [Nat.add_mul]
  omega

#print axioms emitSlotPairSignBlock_task

private def slotSignTag : Ordering → SignTag
  | .lt => (true, false)
  | .eq => (false, false)
  | .gt => (false, true)

private theorem slotPairSignRows_length (p : Tally × Tally) :
    (slotPairSignRows p).length = 2 ^ p.1.length := by
  simp [slotPairSignRows, slotSignRows, attachSlotSignSuffix, slotCountWords]

private theorem slotPairSignRows_get (p : Tally × Tally) (i : Fin (2 ^ p.1.length)) :
    (slotPairSignRows p)[i.val]? =
      some ((slotSignRuns (2 ^ p.1.length) i.val p.2.length).map slotSignTag) := by
  unfold slotPairSignRows slotSignRows attachSlotSignSuffix
  simp only [List.getElem?_map, slotCountWords_get p.1.length i, Option.map_some]
  exact congrArg some (emitBinaryPrefixSlotSigns_spec _ i p.2)

private theorem slotPairSignRows_uniform (p : Tally × Tally) :
    ∀ row ∈ slotPairSignRows p, row.length = 2 ^ p.1.length * p.2.length := by
  intro row mem
  obtain ⟨j, hj, eq⟩ := List.getElem_of_mem mem
  let i : Fin (2 ^ p.1.length) := ⟨j, slotPairSignRows_length p ▸ hj⟩
  have get := slotPairSignRows_get p i
  rw [List.getElem?_eq_getElem hj, eq, Option.some.injEq] at get
  rw [get, List.length_map, slotSignRuns_length _ _ _ i.isLt]

private theorem signRows_flatten_get (rows : List (List SignTag)) (w : ℕ)
    (shape : ∀ row ∈ rows, row.length = w) (r : ℕ) (c : Fin w) :
    rows.flatten[r * w + c.val]? = rows[r]?.bind (fun row => row[c.val]?) := by
  induction rows generalizing r with
  | nil => simp
  | cons row rows ih =>
    have head := shape row (by simp)
    cases r with
    | zero =>
      simp only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getElem?_cons_zero,
        Option.bind]
      exact List.getElem?_append_left (head.symm ▸ c.isLt)
    | succ r =>
      simp only [List.flatten_cons, List.getElem?_cons_succ, Nat.succ_mul]
      rw [List.getElem?_append_right (by rw [head]; omega), head]
      rw [show r * w + w + c.val - w = r * w + c.val by omega]
      exact ih (fun row mem => shape row (List.mem_cons_of_mem _ mem)) r

/-- The generated block gives the slot comparison at its row-major address. -/
theorem emitSlotPairSignBlock_get (p : Tally × Tally)
    (left right : Fin (2 ^ p.1.length)) (offset : Fin p.2.length) :
    (emitSlotPairSignBlock p)[left.val * (2 ^ p.1.length * p.2.length) +
      (right.val * p.2.length + offset.val)]? =
      some (slotSignTag (if right.val < left.val then .lt else
        if right.val = left.val then .eq else .gt)) := by
  let j : Fin (2 ^ p.1.length * p.2.length) :=
    ⟨right.val * p.2.length + offset.val, by
      calc
        _ < (right.val + 1) * p.2.length := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_lt_add_left offset.isLt _
        _ ≤ _ := Nat.mul_le_mul_right _ right.isLt⟩
  change (slotPairSignRows p).flatten[left.val * (2 ^ p.1.length * p.2.length) + j.val]? = _
  rw [signRows_flatten_get (slotPairSignRows p) _ (slotPairSignRows_uniform p) left.val j,
    slotPairSignRows_get]
  simp only [Option.bind, List.getElem?_map]
  change Option.map slotSignTag
    (slotSignRuns (2 ^ p.1.length) left.val p.2.length)[right.val * p.2.length + offset.val]? = _
  rw [slotSignRuns_get _ _ _ _ _ left.isLt right.isLt offset.isLt, Option.map_some]

#print axioms emitSlotPairSignBlock_get

/-- Repeat one complete stream in tape order. -/
private def repeatSignStream (p : Tally × List SignTag) : List SignTag :=
  (List.replicate p.1.length p.2).flatten

private theorem repeatSignStream_length (p : Tally × List SignTag) :
    (repeatSignStream p).length = p.1.length * p.2.length := by
  have aux (n : ℕ) : (List.replicate n p.2).flatten.length = n * p.2.length := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
  exact aux _

private theorem repeatSignStream_get (p : Tally × List SignTag)
    (i : Fin p.1.length) (j : Fin p.2.length) :
    (repeatSignStream p)[i.val * p.2.length + j.val]? = p.2[j.val]? := by
  unfold repeatSignStream
  rw [signRows_flatten_get _ _ (by simp) i.val j]
  simp [i.isLt]

private theorem repeatSignStream_task :
    Computes (fun p : Tally × List SignTag => (p.1.length + 1) * size p.2)
      repeatSignStream := by
  let copies (p : Tally × List SignTag) := List.replicate p.1.length p.2
  let cost (p : Tally × List SignTag) := (p.1.length + 1) * size p.2
  have duplicate : Computes cost copies :=
    (generate.on (fun p : Tally × List SignTag => p)).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have finish := (Easy.flatten (X := SignTag)).on copies
  refine (duplicate.compose finish).bound 3 (fun p => ?_)
  have len (n : ℕ) : size (List.replicate n p.2) = n * (size p.2 + 1) + 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, size_cons, ih, Nat.succ_mul]
      omega
  change cost p + size (copies p) + 1 ≤ _
  have positive : 1 ≤ size p.2 := size_pos _
  have h := Nat.mul_le_mul_left p.1.length positive
  rw [show size (copies p) = _ from len _, Nat.mul_add, Nat.mul_one]
  simp only [cost, Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_add, Nat.mul_add]
  omega

private def repeatTaggedRow (p : List SignTag × Tally) : List SignTag :=
  repeatSignStream (p.2, p.1)

private def repeatTaggedRowCost (p : List SignTag × Tally) : ℕ :=
  size p + (p.2.length + 1) * size p.1

private theorem repeatTaggedRow_task : Computes repeatTaggedRowCost repeatTaggedRow := by
  have swap : Easy (fun p : List SignTag × Tally => (p.2, p.1)) := by fun_prop
  exact Task.compose swap (repeatSignStream_task.on (fun p : List SignTag × Tally => (p.2, p.1)))

private def repeatTaggedRows (p : List (List SignTag) × Tally) : List SignTag :=
  ((attachSlotSignSuffix p).map repeatTaggedRow).flatten

private theorem repeatTaggedRows_task :
    Computes (fun p : List (List SignTag) × Tally =>
      (p.2.length + 1) * size p.1 + size p.2) repeatTaggedRows := by
  let I := List (List SignTag) × Tally
  let attached (p : I) := attachSlotSignSuffix p
  let expand (p : I) := (attached p).map repeatTaggedRow
  let budget (p : I) := (p.2.length + 1) * size p.1 + size p.2
  have attach := attachSlotSignSuffix_task (A := List SignTag)
  have expandTask := (Computes.mapping (f := repeatTaggedRow) repeatTaggedRow_task).on attached
  have setup := attach.compose expandTask
  have finish := (Easy.flatten (X := SignTag)).on expand
  obtain ⟨C, prepared⟩ := attach.sizeBound
  obtain ⟨D, expanded⟩ := setup.sizeBound
  refine (setup.compose finish).bound (100 * (C + 1) * (D + 1)) (fun p => ?_)
  let v := budget p
  have input : size p ≤ v + 1 := by
    have h := Nat.mul_le_mul_right (size p.1) (show 1 ≤ p.2.length + 1 by omega)
    change size p ≤ (p.2.length + 1) * size p.1 + size p.2 + 1
    rw [size_prod]
    omega
  have copies : (p.1.length + 1) * size p.2 ≤ 2 * v := by
    have bound := costSum_le_length_size p.1
    have h := Nat.mul_le_mul_right p.1.length (show size p.2 ≤ 2 * (p.2.length + 1) by
      rw [size_tally]; omega)
    have h' := Nat.mul_le_mul_left (2 * (p.2.length + 1)) (show p.1.length ≤ size p.1 by omega)
    change (p.1.length + 1) * size p.2 ≤
      2 * ((p.2.length + 1) * size p.1 + size p.2)
    nlinarith
  have sum (xs : List (List SignTag)) :
      costSum repeatTaggedRowCost (attachSlotSignSuffix (xs, p.2)) ≤
        size (attachSlotSignSuffix (xs, p.2)) + (p.2.length + 1) * size xs := by
    generalize p.2 = suffix
    induction xs with
    | nil => simp [attachSlotSignSuffix, costSum]
    | cons row rest ih =>
      change repeatTaggedRowCost (row, suffix) +
          costSum repeatTaggedRowCost (attachSlotSignSuffix (rest, suffix)) ≤
        size ((row, suffix) :: attachSlotSignSuffix (rest, suffix)) +
          (suffix.length + 1) * size (row :: rest)
      rw [size_cons, size_cons]
      simp only [repeatTaggedRowCost, Nat.mul_add, Nat.mul_one]
      omega
  have hattach := prepared p
  change size (attached p) ≤ size p + C * (size p + (p.1.length + 1) * size p.2 + 1) at hattach
  have hsum := sum p.1
  change costSum repeatTaggedRowCost (attached p) ≤
    size (attached p) + (p.2.length + 1) * size p.1 at hsum
  let paid := size p + (p.1.length + 1) * size p.2 +
    (size (attached p) + costSum repeatTaggedRowCost (attached p))
  have hpaid : paid + 1 ≤ 20 * (C + 1) * (v + 1) := by
    have h := Nat.mul_le_mul_left C (show size p + (p.1.length + 1) * size p.2 + 1 ≤
      3 * v + 2 by omega)
    have hv : (p.2.length + 1) * size p.1 ≤ v := Nat.le_add_right _ _
    dsimp [paid]
    nlinarith [Nat.zero_le (C * v)]
  have hout := expanded p
  change size (expand p) ≤ size p + D * (paid + 1) at hout
  change paid + size (expand p) + 1 ≤ 100 * (C + 1) * (D + 1) * (v + 1)
  nlinarith [Nat.mul_le_mul_left D hpaid, Nat.zero_le (C * D * v),
    Nat.zero_le (C * D), Nat.zero_le (C * v), Nat.zero_le (D * v)]

private def slotSignsWithGap (w h s : ℕ) : List SignTag :=
  ((slotPairSignRows (tally w, tally s)).map (fun row =>
    repeatSignStream (tally (2 ^ h), row))).flatten

private def slotSignGapInput (p : (Tally × Tally) × Tally) :
    List (List SignTag) × Tally :=
  (slotPairSignRows p.1, tally (2 ^ p.2.length))

private def slotSignGapResult (p : (Tally × Tally) × Tally) : List SignTag :=
  repeatTaggedRows (slotSignGapInput p)

private theorem slotSignGapResult_spec (p : (Tally × Tally) × Tally) :
    slotSignGapResult p = slotSignsWithGap p.1.1.length p.2.length p.1.2.length := by
  have unary (ts : Tally) : tally ts.length = ts := by
    apply List.ext_getElem
    · simp
    · intros
      exact Subsingleton.elim _ _
  simp [slotSignGapResult, slotSignGapInput, repeatTaggedRows, attachSlotSignSuffix,
    slotSignsWithGap, repeatTaggedRow, List.map_map, Function.comp_def, unary]

private def slotSignGapCost (p : (Tally × Tally) × Tally) : ℕ :=
  let r := 2 ^ p.1.1.length
  let g := 2 ^ p.2.length
  r^2 * size p.1.2 + size p.1 + size p.2 +
    ((size (slotPairSignRows p.1, p.2) +
      (g + size p.2 + size (slotPairSignRows p.1)) +
      size (tally g, slotPairSignRows p.1)) +
      ((g + 1) * size (slotPairSignRows p.1) + size (tally g)))

private theorem slotSignGapResult_bounded :
    BoundedTask slotSignGapCost slotSignGapCost
      (send : (Tally × Tally) × Tally → Tree) (fun p => send (slotSignGapResult p)) := by
  let I := (Tally × Tally) × Tally
  let rows (p : I) := slotPairSignRows p.1
  let gap (p : I) := tally (2 ^ p.2.length)
  have first := boundedTask_left (BoundedTask.of_time (slotPairSignRows_task.on
    (Prod.fst : I → Tally × Tally))) (fun p => send p.2)
  have moveGap : Easy (fun p : List (List SignTag) × Tally => (p.2, p.1)) := by fun_prop
  have moveRows : Easy (fun p : Tally × List (List SignTag) => (p.2, p.1)) := by fun_prop
  have turn := BoundedTask.of_time (moveGap.on (fun p : I => (rows p, p.2)))
  have expand := boundedTask_left (unaryPowerOfTwo_bounded.on (Prod.snd : I → Tally))
    (fun p => send (rows p))
  have restore := BoundedTask.of_time (moveRows.on (fun p : I => (gap p, rows p)))
  have third := BoundedTask.of_time (repeatTaggedRows_task.on slotSignGapInput)
  have run := (((first.compose turn).compose expand).compose restore).compose third
  refine run.bound 2 2 ?_ ?_
  · intro p
    simp only [slotSignGapCost, slotSignGapInput, rows, gap, tally_length]
    omega
  · intro p
    change max (max (max (max
      (size p.1 + (2 ^ p.1.1.length)^2 * size p.1.2 + size p.2)
      (size (rows p, p.2) + size (rows p, p.2)))
      (2 ^ p.2.length + size (rows p)))
      (size (gap p, rows p) + size (gap p, rows p)))
      (size (rows p, gap p) + (((gap p).length + 1) * size (rows p) + size (gap p))) + 1 ≤ _
    rw [show 2 * (slotSignGapCost p + 1) = (2 * slotSignGapCost p + 1) + 1 by omega,
      Nat.add_le_add_iff_right]
    simp only [max_le_iff, slotSignGapCost, rows, gap, tally_length, size_prod]
    have gapNonneg := Nat.zero_le (2 ^ p.2.length)
    have gapSizeNonneg := Nat.zero_le (size (tally (2 ^ p.2.length)))
    have scaledNonneg := Nat.zero_le ((2 ^ p.2.length + 1) * size (slotPairSignRows p.1))
    repeat' apply And.intro
    all_goals omega

#print axioms slotSignGapResult_bounded

/-- Prefix and gap dimensions repeat comparison tags in the same order
as the physical slot-address layout. -/
def emitSeparatedSlotSigns (a w h s : ℕ) : List SignTag :=
  repeatSignStream (tally (2 ^ a), slotSignsWithGap w h s)

abbrev SlotSignHeader := ((Tally × Tally) × Tally) × Tally

def separatedSlotSignCost (p : SlotSignHeader) : ℕ :=
  let block := slotSignGapResult p.1
  let outerCount := 2 ^ p.2.length
  slotSignGapCost p.1 + size p.2 +
    (size (block, p.2) + size p.2 + outerCount + size block) +
    (size (tally outerCount, block) + (outerCount + 1) * size block)

theorem emitSeparatedSlotSigns_bounded :
    BoundedTask separatedSlotSignCost separatedSlotSignCost (send : SlotSignHeader → Tree)
      (fun p => send (emitSeparatedSlotSigns p.2.length p.1.1.1.length
        p.1.2.length p.1.1.2.length)) := by
  let block (p : SlotSignHeader) := slotSignGapResult p.1
  let outerCount (p : SlotSignHeader) := tally (2 ^ p.2.length)
  have first := boundedTask_left (slotSignGapResult_bounded.on
    (Prod.fst : SlotSignHeader → (Tally × Tally) × Tally)) (fun p => send p.2)
  have swap : Easy (fun p : List SignTag × Tally => (p.2, p.1)) := by fun_prop
  have turn := BoundedTask.of_time (swap.on (fun p : SlotSignHeader => (block p, p.2)))
  have expand := boundedTask_left (unaryPowerOfTwo_bounded.on (Prod.snd : SlotSignHeader → Tally))
    (fun p => send (block p))
  have emit := BoundedTask.of_time (repeatSignStream_task.on
    (fun p : SlotSignHeader => (outerCount p, block p)))
  have run := (((first.compose turn).compose expand).compose emit).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => congrArg send (show repeatSignStream (outerCount p, block p) =
      emitSeparatedSlotSigns p.2.length p.1.1.1.length p.1.2.length p.1.1.2.length by
        simp [outerCount, block, slotSignGapResult_spec, emitSeparatedSlotSigns]))
  refine run.bound 2 2 ?_ ?_
  · intro p
    simp only [separatedSlotSignCost, block, outerCount, tally_length]
    omega
  · intro p
    change max (max (max (slotSignGapCost p.1 + size p.2)
      (size (block p, p.2) + size (block p, p.2)))
      (2 ^ p.2.length + size (block p)))
      (size (outerCount p, block p) + ((outerCount p).length + 1) * size (block p)) + 1 ≤ _
    rw [show 2 * (separatedSlotSignCost p + 1) = (2 * separatedSlotSignCost p + 1) + 1 by omega,
      Nat.add_le_add_iff_right]
    simp only [max_le_iff, separatedSlotSignCost, block, outerCount, tally_length]
    have n₁ := Nat.zero_le (2 ^ p.2.length)
    have n₂ := Nat.zero_le (size (tally (2 ^ p.2.length), slotSignGapResult p.1))
    have n₃ := Nat.zero_le ((2 ^ p.2.length + 1) * size (slotSignGapResult p.1))
    repeat' apply And.intro
    all_goals omega

#print axioms emitSeparatedSlotSigns_bounded

private theorem slotSignsWithGap_length (w h s : ℕ) :
    (slotSignsWithGap w h s).length = 2 ^ w * (2 ^ h * (2 ^ w * s)) := by
  let rows := slotPairSignRows (tally w, tally s)
  have aux (xs : List (List SignTag)) (shape : ∀ row ∈ xs, row.length = 2 ^ w * s) :
      ((xs.map (fun row => repeatSignStream (tally (2 ^ h), row))).flatten).length =
        xs.length * (2 ^ h * (2 ^ w * s)) := by
    induction xs with
    | nil => simp
    | cons row rest ih =>
      have head := shape row (by simp)
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        repeatSignStream_length, tally_length, head, Nat.succ_mul,
        ih (fun row mem => shape row (List.mem_cons_of_mem _ mem))]
      omega
  have bound := aux rows (by
    simpa [rows] using slotPairSignRows_uniform (tally w, tally s))
  simpa [slotSignsWithGap, rows, slotPairSignRows_length] using bound

theorem emitSeparatedSlotSigns_length (a w h s : ℕ) :
    (emitSeparatedSlotSigns a w h s).length = 2 ^ a * 2 ^ w * 2 ^ h * 2 ^ w * s := by
  unfold emitSeparatedSlotSigns
  rw [repeatSignStream_length, tally_length, slotSignsWithGap_length]
  ac_rfl

private theorem size_signTags_le (xs : List SignTag) :
    size xs ≤ 8 * xs.length + 1 := by
  induction xs with
  | nil => simp
  | cons tag rest ih =>
    obtain ⟨a, b⟩ := tag
    have tagSize : size (a, b) ≤ 7 := by cases a <;> cases b <;> decide
    rw [size_cons, List.length_cons]
    omega

/-- The layout volume with one reserved suffix position, including empty suffixes. -/
def separatedSlotVolume (p : SlotSignHeader) : ℕ :=
  2 ^ p.2.length * (2 ^ p.1.2.length * ((2 ^ p.1.1.1.length)^2 * size p.1.1.2))

set_option maxHeartbeats 1000000 in
theorem separatedSlotSignCost_le_volume (p : SlotSignHeader) :
    separatedSlotSignCost p ≤ 200 * separatedSlotVolume p := by
  let r : ℕ := 2 ^ p.1.1.1.length
  let g : ℕ := 2 ^ p.1.2.length
  let a : ℕ := 2 ^ p.2.length
  let s := size p.1.1.2
  let base := r ^ 2 * s
  let gap := g * base
  let volume := a * gap
  have hr : 1 ≤ r := Nat.one_le_two_pow
  have hg : 1 ≤ g := Nat.one_le_two_pow
  have ha : 1 ≤ a := Nat.one_le_two_pow
  have hs : 1 ≤ s := size_pos _
  have rb : r ≤ base := by dsimp [base]; rw [pow_two]; nlinarith
  have sb : s ≤ base := by
    simpa [base] using Nat.mul_le_mul_right s (Nat.one_le_pow 2 r hr)
  have suffix : p.1.1.2.length ≤ s := by
    dsimp [s]
    rw [size_tally]
    omega
  have bg : base ≤ gap := by simpa [gap] using Nat.mul_le_mul_right base hg
  have gg : g ≤ gap := by
    simpa [gap] using Nat.mul_le_mul_left g (hr.trans rb)
  have gv : gap ≤ volume := by simpa [volume] using Nat.mul_le_mul_right gap ha
  have av : a ≤ volume := by
    simpa [volume] using Nat.mul_le_mul_left a (hr.trans (rb.trans bg))
  have whead : size p.1.1.1 ≤ 2 * r := by
    rw [size_tally]
    have : p.1.1.1.length < r := Nat.lt_two_pow_self
    omega
  have ghead : size p.1.2 ≤ 2 * g := by
    rw [size_tally]
    have : p.1.2.length < g := Nat.lt_two_pow_self
    omega
  have ahead : size p.2 ≤ 2 * a := by
    rw [size_tally]
    have : p.2.length < a := Nat.lt_two_pow_self
    omega
  have rows (xs : List (List SignTag))
      (h : ∀ row ∈ xs, row.length = r * p.1.1.2.length) :
      size xs ≤ xs.length * (8 * (r * p.1.1.2.length) + 2) + 1 := by
    induction xs with
    | nil => simp
    | cons row rest ih =>
      have bound := size_signTags_le row
      rw [h row (List.mem_cons_self ..)] at bound
      have tail := ih (fun row mem => h row (List.mem_cons_of_mem _ mem))
      rw [size_cons, List.length_cons, Nat.succ_mul]
      omega
  let R := size (slotPairSignRows p.1.1)
  have Rb : R ≤ 12 * base := by
    have bound := rows _ (slotPairSignRows_uniform p.1.1)
    rw [slotPairSignRows_length] at bound
    change R ≤ r * (8 * (r * p.1.1.2.length) + 2) + 1 at bound
    have scaled := Nat.mul_le_mul_left (r * r) suffix
    dsimp [base] at *
    rw [pow_two] at *
    nlinarith
  let B := size (slotSignGapResult p.1)
  have Bg : B ≤ 9 * gap := by
    have bound := size_signTags_le (slotSignGapResult p.1)
    rw [slotSignGapResult_spec, slotSignsWithGap_length] at bound
    rw [← slotSignGapResult_spec p.1] at bound
    change B ≤ 8 * (r * (g * (r * p.1.1.2.length))) + 1 at bound
    have scaled := Nat.mul_le_mul_left (g * (r * r)) suffix
    dsimp [gap, base] at *
    rw [pow_two] at *
    nlinarith
  have Rg : g * R ≤ 12 * gap := by
    simpa [gap, Nat.mul_left_comm] using Nat.mul_le_mul_left g Rb
  have Ba : a * B ≤ 9 * volume := by
    simpa [volume, Nat.mul_left_comm] using Nat.mul_le_mul_left a Bg
  unfold separatedSlotSignCost slotSignGapCost
  simp only [size_prod]
  change base + (size p.1.1.1 + s + 1) + size p.1.2 +
      ((R + size p.1.2 + 1 + (g + size p.1.2 + R) + (size (tally g) + R + 1)) +
        ((g + 1) * R + size (tally g))) + size p.2 +
      ((B + size p.2 + 1) + size p.2 + a + B) +
      ((size (tally a) + B + 1) + (a + 1) * B) ≤ 200 * volume
  simp only [size_tally, tally_length, Nat.add_mul, Nat.one_mul]
  simp only [size_tally] at whead ghead ahead
  omega

theorem emitSeparatedSlotSigns_volume_bounded :
    BoundedTask separatedSlotVolume separatedSlotVolume (send : SlotSignHeader → Tree)
      (fun p => send (emitSeparatedSlotSigns p.2.length p.1.1.1.length
        p.1.2.length p.1.1.2.length)) := by
  refine emitSeparatedSlotSigns_bounded.bound 200 200 ?_ ?_ <;>
    intro p <;>
    have h := separatedSlotSignCost_le_volume p <;>
    omega

theorem separatedSlotVolume_le_bank (p : SlotSignHeader) (positive : 0 < p.1.1.2.length) :
    separatedSlotVolume p ≤ 3 * (emitSeparatedSlotSigns p.2.length p.1.1.1.length
        p.1.2.length p.1.1.2.length).length := by
  rw [emitSeparatedSlotSigns_length]
  have suffix : size p.1.1.2 ≤ 3 * p.1.1.2.length := by
    rw [size_tally]
    omega
  unfold separatedSlotVolume
  rw [pow_two]
  have h := Nat.mul_le_mul_left
    (2 ^ p.2.length * 2 ^ p.1.1.1.length * 2 ^ p.1.2.length * 2 ^ p.1.1.1.length) suffix
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

#print axioms emitSeparatedSlotSigns_volume_bounded
#print axioms separatedSlotVolume_le_bank

theorem emitSeparatedSlotSigns_get (a w h s : ℕ)
    (pre : Fin (2 ^ a)) (left : Fin (2 ^ w)) (gap : Fin (2 ^ h))
    (right : Fin (2 ^ w)) (off : Fin s) :
    (emitSeparatedSlotSigns a w h s)[slotAddress w h s pre.val left.val gap.val right.val off.val]? =
      some (slotSignTag (if right.val < left.val then .lt else
        if right.val = left.val then .eq else .gt)) := by
  let width := 2 ^ w * s
  let span := 2 ^ h * width
  let p := (tally w, tally s)
  let rows := slotPairSignRows p
  let expanded := rows.map (fun row => repeatSignStream (tally (2 ^ h), row))
  have hright : right.val * s + off.val < width := by
    calc
      _ < (right.val + 1) * s := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left off.isLt _
      _ ≤ _ := Nat.mul_le_mul_right _ right.isLt
  have hgap : gap.val * width + (right.val * s + off.val) < span := by
    calc
      _ < (gap.val + 1) * width := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hright _
      _ ≤ _ := Nat.mul_le_mul_right _ gap.isLt
  have hleft : left.val * span + (gap.val * width + (right.val * s + off.val)) <
      (slotSignsWithGap w h s).length := by
    rw [slotSignsWithGap_length]
    calc
      _ < (left.val + 1) * span := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hgap _
      _ ≤ _ := Nat.mul_le_mul_right _ left.isLt
  let i : Fin (tally (2 ^ a)).length := ⟨pre.val, by simp⟩
  let j : Fin (slotSignsWithGap w h s).length := ⟨_, hleft⟩
  have index : slotAddress w h s pre.val left.val gap.val right.val off.val =
      i.val * (slotSignsWithGap w h s).length + j.val := by
    simp only [slotAddress, slotSignsWithGap_length, i, j, span, width]
    ring
  rw [index, emitSeparatedSlotSigns, repeatSignStream_get (tally (2 ^ a), slotSignsWithGap w h s) i j]
  have uniform : ∀ row ∈ expanded, row.length = span := by
    intro row mem
    obtain ⟨base, found, rfl⟩ := List.mem_map.mp mem
    have hlen := slotPairSignRows_uniform p base found
    simp only [p, tally_length] at hlen
    rw [repeatSignStream_length, tally_length, hlen]
  let k : Fin span := ⟨_, hgap⟩
  change expanded.flatten[left.val * span + k.val]? = _
  rw [signRows_flatten_get expanded span uniform left.val k]
  let l : Fin (2 ^ p.1.length) := ⟨left.val, by simp [p]⟩
  have row := slotPairSignRows_get p l
  let base := (slotSignRuns (2 ^ w) left.val s).map slotSignTag
  have row' : rows[left.val]? = some base := by simpa [rows, p, l, base] using row
  simp only [expanded, List.getElem?_map, row', Option.map_some, Option.bind]
  have baseLen : base.length = width := by
    simp [base, width, slotSignRuns_length _ _ _ left.isLt]
  let g : Fin (tally (2 ^ h)).length := ⟨gap.val, by simp⟩
  let b : Fin base.length := ⟨right.val * s + off.val, baseLen.symm ▸ hright⟩
  have offset : k.val = g.val * base.length + b.val := by
    change gap.val * width + (right.val * s + off.val) = gap.val * base.length + (right.val * s + off.val)
    rw [baseLen]
  rw [offset, repeatSignStream_get (tally (2 ^ h), base) g b]
  simp only [base, b, List.getElem?_map,
    slotSignRuns_get _ _ _ _ _ left.isLt right.isLt off.isLt, Option.map_some]

#print axioms repeatSignStream_task
#print axioms repeatTaggedRows_task
#print axioms emitSeparatedSlotSigns_length
#print axioms emitSeparatedSlotSigns_get

def slotSignsForHeader (p : SlotSignHeader) : List SignTag :=
  emitSeparatedSlotSigns p.2.length p.1.1.1.length p.1.2.length p.1.1.2.length

/-- A nonempty suffix and a bank covering exactly the specified layout. -/
abbrev SlotSignBank (A : Type*) :=
  {p : SlotSignHeader × List A //
    0 < p.1.1.1.2.length ∧ (slotSignsForHeader p.1).length = p.2.length}

def tagSlotSignBank {A : Type*} (p : SlotSignBank A) : List (SignTag × A) :=
  (slotSignsForHeader p.val.1).zip p.val.2

private theorem slotBank_length_le_size {A : Type*} [Codec A] (xs : List A) :
    xs.length ≤ size xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, size_cons]
    omega

theorem tagSlotSignBank_bounded {A : Type*} [Codec A] :
    BoundedTask (fun p : SlotSignBank A => size p.val.2)
      (fun p => size p.val.2) (fun p => send p.val)
      (fun p => send (tagSlotSignBank p)) := by
  have emit := boundedTask_left (emitSeparatedSlotSigns_volume_bounded.on
    (fun p : SlotSignBank A => p.val.1)) (fun p => send p.val.2)
  let aligned (p : SlotSignBank A) :
      {q : List SignTag × List A // q.1.length = q.2.length} :=
    ⟨(slotSignsForHeader p.val.1, p.val.2), p.property.2⟩
  have zip := BoundedTask.of_time (zip_spec.on aligned)
  refine (emit.compose zip).bound 20 20 ?_ ?_
  all_goals
    intro p
    have entries := slotBank_length_le_size p.val.2
    have volume := separatedSlotVolume_le_bank p.val.1 p.property.1
    change separatedSlotVolume p.val.1 ≤ 3 * (slotSignsForHeader p.val.1).length at volume
    have tags := size_signTags_le (slotSignsForHeader p.val.1)
    rw [p.property.2] at tags volume
  · change separatedSlotVolume p.val.1 + size (slotSignsForHeader p.val.1, p.val.2) + 1 ≤ _
    simp only [size_prod, Prod.fst, Prod.snd]
    omega
  · change max (separatedSlotVolume p.val.1 + size p.val.2)
      (size (slotSignsForHeader p.val.1, p.val.2) +
        size (slotSignsForHeader p.val.1, p.val.2)) + 1 ≤ _
    simp only [size_prod, Prod.fst, Prod.snd]
    omega

#print axioms tagSlotSignBank_bounded

theorem tagSlotSignBank_get {A : Type*} (p : SlotSignBank A)
    (pre : Fin (2 ^ p.val.1.2.length))
    (left : Fin (2 ^ p.val.1.1.1.1.length))
    (gap : Fin (2 ^ p.val.1.1.2.length))
    (right : Fin (2 ^ p.val.1.1.1.1.length))
    (off : Fin p.val.1.1.1.2.length) :
    let i := slotAddress p.val.1.1.1.1.length p.val.1.1.2.length p.val.1.1.1.2.length
      pre.val left.val gap.val right.val off.val
    (tagSlotSignBank p)[i]? = p.val.2[i]?.map
      (fun x => (slotSignTag (if right.val < left.val then .lt else
        if right.val = left.val then .eq else .gt), x)) := by
  dsimp only [tagSlotSignBank, slotSignsForHeader]
  rw [List.zip, List.getElem?_zipWith', emitSeparatedSlotSigns_get _ _ _ _ pre left gap right off]
  rfl

#print axioms tagSlotSignBank_get

private theorem size_zip_le {A B : Type*} [Codec A] [Codec B] (xs : List A) (ys : List B) :
    size (xs.zip ys) ≤ size xs + size ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      have tail := ih ys
      simp only [List.zip_cons_cons, size_cons, size_prod, Prod.fst, Prod.snd]
      omega

/-- Run a fixed local operation on each entry as soon as its address tag is available. -/
theorem mapSlotSigns_bounded {A B : Type*} [Codec A] [Codec B]
    (op : SignTag × A → B) (hop : Easy op) :
    BoundedTask (fun p : SlotSignBank A => size p.val.2)
      (fun p => size p.val.2) (fun p => send p.val)
      (fun p => send ((tagSlotSignBank p).map op)) := by
  have scan := BoundedTask.of_time (hop.mapping.on (tagSlotSignBank (A := A)))
  refine (tagSlotSignBank_bounded.compose scan).bound 20 20 ?_ ?_
  all_goals
    intro p
    have entries := slotBank_length_le_size p.val.2
    have signs := size_signTags_le (slotSignsForHeader p.val.1)
    rw [p.property.2] at signs
    have zipped := size_zip_le (slotSignsForHeader p.val.1) p.val.2
    change size (tagSlotSignBank p) ≤ _ at zipped
  · change size p.val.2 + size (tagSlotSignBank p) + 1 ≤ _
    omega
  · change max (size p.val.2) (size (tagSlotSignBank p) + size (tagSlotSignBank p)) + 1 ≤ _
    omega

/-- The two input words at a location are its original and swap-routed values. -/
def slotSpectrumEntry {K : Type*} [Field K] (p : SignTag × (K × K)) : K :=
  if p.1.1 then p.2.2 - p.2.1 else if p.1.2 then p.2.1 + p.2.2 else p.2.1

/-- The local operation agrees with the forward spectral formula at the physical
address, including the fixed-point case. -/
theorem slotSpectrumEntry_correct {K : Type*} [Field K]
    (w h s pre left gap right off : ℕ) (hw : 0 < w) (hs : 0 < s) (f : ℕ → K) :
    let i := slotAddress w h s pre left gap right off
    let j := slotAddress w h s pre right gap left off
    slotSpectrumEntry (slotSignTag (if right < left then .lt else
        if right = left then .eq else .gt), f i, f j) =
      swapSpectrum (fun _ => j) f i := by
  dsimp only
  have low := slotAddress_swap_lt_iff w h s pre left gap right off hw hs
  have high := slotAddress_swap_lt_iff w h s pre right gap left off hw hs
  rcases lt_trichotomy right left with hlt | heq | hgt
  · simp [slotSpectrumEntry, slotSignTag, swapSpectrum, hlt, high, low, hlt.not_gt]
  · subst right
    simp [slotSpectrumEntry, slotSignTag, swapSpectrum]
  · simp [slotSpectrumEntry, slotSignTag, swapSpectrum, hgt, hgt.not_gt, hgt.ne.symm, high]

#print axioms mapSlotSigns_bounded
#print axioms slotSpectrumEntry_correct

theorem slotSpectrumBank_get {K : Type*} [Field K] (p : SlotSignBank (K × K))
    (pre : Fin (2 ^ p.val.1.2.length))
    (left : Fin (2 ^ p.val.1.1.1.1.length))
    (gap : Fin (2 ^ p.val.1.1.2.length))
    (right : Fin (2 ^ p.val.1.1.1.1.length))
    (off : Fin p.val.1.1.1.2.length)
    (width : 0 < p.val.1.1.1.1.length) (f : ℕ → K)
    (paired : let i := slotAddress p.val.1.1.1.1.length p.val.1.1.2.length
                p.val.1.1.1.2.length pre.val left.val gap.val right.val off.val
              let j := slotAddress p.val.1.1.1.1.length p.val.1.1.2.length
                p.val.1.1.1.2.length pre.val right.val gap.val left.val off.val
              p.val.2[i]? = some (f i, f j)) :
    let i := slotAddress p.val.1.1.1.1.length p.val.1.1.2.length
      p.val.1.1.1.2.length pre.val left.val gap.val right.val off.val
    let j := slotAddress p.val.1.1.1.1.length p.val.1.1.2.length
      p.val.1.1.1.2.length pre.val right.val gap.val left.val off.val
    ((tagSlotSignBank p).map slotSpectrumEntry)[i]? = some (swapSpectrum (fun _ => j) f i) := by
  dsimp only at paired ⊢
  rw [List.getElem?_map, tagSlotSignBank_get p pre left gap right off, paired]
  exact congrArg some (slotSpectrumEntry_correct _ _ _ _ _ _ _ _ width p.property.1 f)

#print axioms slotSpectrumBank_get

def directSlotSignHeader (h : Tally × SeparatedBitHeader) : SlotSignHeader :=
  (((() :: h.1, h.2.2), h.2.1.2), h.2.1.1)

/-- Pair the original and routed values at each address of a cutoff bank. -/
def directSlotSpectrumInput {A : Type*} (p : DirectSlotInput A) : SlotSignBank (A × A) :=
  ⟨(directSlotSignHeader p.val.1, p.val.2.zip (directSlotSwap p)), by
    constructor
    · exact p.property.1
    · rw [List.length_zip, (directSlotSwap_perm p).length_eq, min_self]
      simpa only [slotSignsForHeader, directSlotSignHeader, List.length_cons,
        emitSeparatedSlotSigns_length] using p.property.2.symm⟩

theorem directSlotSpectrumInput_bounded {A : Type*} [Codec A] :
    BoundedTask (fun p : DirectSlotInput A => (size p.val.2 + 1) * (p.val.1.1.length + 1))
      (fun p => size p.val.2) (fun p => send p.val)
      (fun p => send (directSlotSpectrumInput p).val) := by
  let frame (p : (Tally × SeparatedBitHeader) × List A) :=
    ((p, p.2), directSlotSignHeader p.1)
  let order (p : (List A × List A) × SlotSignHeader) := ((p.1.2, p.1.1), p.2)
  let finish (p : List (A × A) × SlotSignHeader) := (p.2, p.1)
  have frameEasy : Easy frame := by unfold frame directSlotSignHeader; fun_prop
  have orderEasy : Easy order := by unfold order; fun_prop
  have finishEasy : Easy finish := by unfold finish; fun_prop
  let header (p : DirectSlotInput A) := directSlotSignHeader p.val.1
  let packed (p : DirectSlotInput A) := ((directSlotSwap p, p.val.2), header p)
  let aligned (p : DirectSlotInput A) :
      {q : List A × List A // q.1.length = q.2.length} :=
    ⟨(p.val.2, directSlotSwap p), (directSlotSwap_perm p).length_eq.symm⟩
  have start := BoundedTask.of_time (frameEasy.on (fun p : DirectSlotInput A => p.val))
  have route := boundedTask_left (boundedTask_left (directSlotSwap_bounded (A := A))
    (fun p => send p.val.2)) (fun p => send (header p))
  have reorder := BoundedTask.of_time (orderEasy.on packed)
  have zip := boundedTask_left (BoundedTask.of_time (zip_spec.on aligned))
    (fun p => send (header p))
  have done := BoundedTask.of_time (finishEasy.on (fun p : DirectSlotInput A =>
    (p.val.2.zip (directSlotSwap p), header p)))
  refine ((((start.compose route).compose reorder).compose zip).compose done).bound 100 100 ?_ ?_
  all_goals
    intro p
    let V := size p.val.2
    have entries := slotBank_length_le_size p.val.2
    have shape := p.property.2
    have positive := p.property.1
    have lengths : p.val.1.2.1.1.length + p.val.1.1.length +
        p.val.1.2.1.2.length + p.val.1.2.2.length ≤ 4 * V := by
      have factor (a b c d e : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
          (hd : 1 ≤ d) (he : 1 ≤ e) :
          a + b + c + e ≤ 4 * (a * b * c * d * e) := by
        have h₁ : a ≤ a * b := Nat.le_mul_of_pos_right _ hb
        have h₂ : b ≤ a * b := Nat.le_mul_of_pos_left _ ha
        have h₃ : a * b ≤ a * b * c := Nat.le_mul_of_pos_right _ hc
        have h₄ : c ≤ a * b * c := Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb)
        have h₅ : a * b * c ≤ a * b * c * d * e :=
          (Nat.le_mul_of_pos_right _ hd).trans (Nat.le_mul_of_pos_right _ he)
        have h₆ : e ≤ a * b * c * d * e :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hc) hd)
        omega
      have v := factor (2 ^ p.val.1.2.1.1.length) (2 ^ (p.val.1.1.length + 1))
        (2 ^ p.val.1.2.1.2.length) (2 ^ (p.val.1.1.length + 1)) _
        Nat.one_le_two_pow Nat.one_le_two_pow
        Nat.one_le_two_pow Nat.one_le_two_pow positive
      rw [← shape] at v
      have a := Nat.lt_two_pow_self (n := p.val.1.2.1.1.length)
      have b := Nat.lt_two_pow_self (n := p.val.1.1.length + 1)
      have c := Nat.lt_two_pow_self (n := p.val.1.2.1.2.length)
      change p.val.2.length ≤ V at entries
      omega
    have source : size p.val ≤ 10 * V + 10 := by
      change size (p.val.1, p.val.2) ≤ _
      simp only [size_prod, size_tally, Prod.fst, Prod.snd]
      change 2 * p.val.1.1.length + 1 +
          ((2 * p.val.1.2.1.1.length + 1 + (2 * p.val.1.2.1.2.length + 1) + 1) +
            (2 * p.val.1.2.2.length + 1) + 1) + 1 + V + 1 ≤ _
      omega
    have head : size (header p) ≤ 10 * V + 10 := by
      simp only [header, directSlotSignHeader, size_prod, size_tally, Prod.fst, Prod.snd,
        List.length_cons]
      omega
    have perm := directSlotSwap_size p
    have pair := size_zip_le p.val.2 (directSlotSwap p)
    have paid : V + 1 ≤ (V + 1) * (p.val.1.1.length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    simp only [size_prod] at source head
    dsimp only [V] at *
  · change size p.val + (V + 1) * (p.val.1.1.length + 1) +
      size ((directSlotSwap p, p.val.2), header p) + size (p.val.2, directSlotSwap p) +
      size (p.val.2.zip (directSlotSwap p), header p) + 1 ≤ _
    simp only [size_prod, Prod.fst, Prod.snd] at source head ⊢
    dsimp only [V] at *
    omega
  · change max (max (max (max (size p.val + size p.val) (V + V + size (header p)))
      (size ((directSlotSwap p, p.val.2), header p) +
        size ((directSlotSwap p, p.val.2), header p)))
      (size (p.val.2, directSlotSwap p) + size (p.val.2, directSlotSwap p) + size (header p)))
      (size (p.val.2.zip (directSlotSwap p), header p) +
        size (p.val.2.zip (directSlotSwap p), header p)) + 1 ≤ _
    simp only [size_prod, Prod.fst, Prod.snd] at source head ⊢
    dsimp only [V] at *
    rw [show 100 * (size p.val.2 + 1) = (100 * (size p.val.2 + 1) - 1) + 1 by omega,
      Nat.add_le_add_iff_right]
    simp only [max_le_iff]
    repeat' apply And.intro
    all_goals omega

#print axioms directSlotSpectrumInput_bounded

theorem directSlotSpectrumScan_bounded {A B : Type*} [Codec A] [Codec B]
    (op : SignTag × (A × A) → B) (hop : Easy op) :
    BoundedTask (fun p : DirectSlotInput A => (size p.val.2 + 1) * (p.val.1.1.length + 1))
      (fun p => size p.val.2) (fun p => send p.val)
      (fun p => send ((tagSlotSignBank (directSlotSpectrumInput p)).map op)) := by
  have scan := (mapSlotSigns_bounded op hop).on directSlotSpectrumInput
  refine (directSlotSpectrumInput_bounded.compose scan).bound 4 4 ?_ ?_
  all_goals
    intro p
    have pair := size_zip_le p.val.2 (directSlotSwap p)
    rw [directSlotSwap_size p] at pair
  · let t := (size p.val.2 + 1) * (p.val.1.1.length + 1)
    have paid : size p.val.2 + 1 ≤ t := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    change t + size (p.val.2.zip (directSlotSwap p)) + 1 ≤ 4 * (t + 1)
    omega
  · change max (size p.val.2) (size (p.val.2.zip (directSlotSwap p))) + 1 ≤ _
    omega

#print axioms directSlotSpectrumScan_bounded

open OAI.Computability.IntegerMultiplication in
/-- Exact signed-word spectral arithmetic. A bank sharing a fixed dyadic
denominator can use the same operation on its numerators. -/
def signedSlotSpectrumEntry (p : SignTag × (Grid.S × Grid.S)) : Grid.S :=
  bif p.1.1 then Grid.plus (p.2.2, Grid.neg p.2.1)
  else bif p.1.2 then Grid.plus p.2 else p.2.1

open OAI.Computability.IntegerMultiplication in
theorem easy_signedSlotSpectrumEntry : Easy signedSlotSpectrumEntry := by
  unfold signedSlotSpectrumEntry
  apply Grid.easy_bool
  · fun_prop
  · fun_prop
  · apply Grid.easy_bool <;> fun_prop

open OAI.Computability.IntegerMultiplication in
theorem signedSlotSpectrumEntry_value {K : Type*} [Field K]
    (p : SignTag × (Grid.S × Grid.S)) :
    (Grid.whole (signedSlotSpectrumEntry p) : K) =
      slotSpectrumEntry (p.1, (Grid.whole p.2.1 : K), (Grid.whole p.2.2 : K)) := by
  obtain ⟨⟨a, b⟩, x, y⟩ := p
  cases a <;> cases b <;>
    simp [signedSlotSpectrumEntry, slotSpectrumEntry, Grid.plus_v, Grid.neg_r, sub_eq_add_neg]

open OAI.Computability.IntegerMultiplication in
def directSignedSlotSpectrum (p : DirectSlotInput Grid.S) : List Grid.S :=
  (tagSlotSignBank (directSlotSpectrumInput p)).map signedSlotSpectrumEntry

open OAI.Computability.IntegerMultiplication in
theorem directSignedSlotSpectrum_bounded :
    BoundedTask (fun p : DirectSlotInput Grid.S => (size p.val.2 + 1) * (p.val.1.1.length + 1))
      (fun p => size p.val.2) (fun p => send p.val)
      (fun p => send (directSignedSlotSpectrum p)) :=
  directSlotSpectrumScan_bounded signedSlotSpectrumEntry easy_signedSlotSpectrumEntry

#print axioms signedSlotSpectrumEntry_value
#print axioms directSignedSlotSpectrum_bounded

open OAI.Computability.IntegerMultiplication in
/-- Numerators for the inverse pass with the common denominator doubled.
The fixed-point branch doubles its numerator to preserve its value. -/
def signedInverseSlotSpectrumEntry (p : SignTag × (Grid.S × Grid.S)) : Grid.S :=
  bif p.1.1 then Grid.plus (p.2.2, Grid.neg p.2.1)
  else bif p.1.2 then Grid.plus p.2 else Grid.plus (p.2.1, p.2.1)

open OAI.Computability.IntegerMultiplication in
theorem easy_signedInverseSlotSpectrumEntry : Easy signedInverseSlotSpectrumEntry := by
  unfold signedInverseSlotSpectrumEntry
  apply Grid.easy_bool
  · fun_prop
  · fun_prop
  · apply Grid.easy_bool <;> fun_prop

open OAI.Computability.IntegerMultiplication in
def directSignedInverseSlotSpectrum (p : DirectSlotInput Grid.S) : List Grid.S :=
  (tagSlotSignBank (directSlotSpectrumInput p)).map signedInverseSlotSpectrumEntry

open OAI.Computability.IntegerMultiplication in
theorem directSignedInverseSlotSpectrum_bounded :
    BoundedTask (fun p : DirectSlotInput Grid.S => (size p.val.2 + 1) * (p.val.1.1.length + 1))
      (fun p => size p.val.2) (fun p => send p.val)
      (fun p => send (directSignedInverseSlotSpectrum p)) :=
  directSlotSpectrumScan_bounded signedInverseSlotSpectrumEntry easy_signedInverseSlotSpectrumEntry

open OAI.Computability.IntegerMultiplication in
theorem signedInverseSlotSpectrumEntry_value {K : Type*} [Field K] (two : (2 : K) ≠ 0)
    (w h s pre left gap right off : ℕ) (hw : 0 < w) (hs : 0 < s)
    (f : ℕ → Grid.S) (den : K) :
    let i := slotAddress w h s pre left gap right off
    let j := slotAddress w h s pre right gap left off
    (Grid.whole (signedInverseSlotSpectrumEntry
      (slotSignTag (if right < left then .lt else if right = left then .eq else .gt),
        f i, f j)) : K) / (2 * den) =
      swapSpectrumInverse (fun _ => j) (fun k => (Grid.whole (f k) : K) / den) i := by
  dsimp only
  have low := slotAddress_swap_lt_iff w h s pre left gap right off hw hs
  have high := slotAddress_swap_lt_iff w h s pre right gap left off hw hs
  rcases lt_trichotomy right left with hlt | heq | hgt
  · simp [signedInverseSlotSpectrumEntry, slotSignTag, swapSpectrumInverse, hlt, high, low,
      hlt.not_gt, Grid.plus_v, Grid.neg_r, sub_eq_add_neg]
    rw [div_mul_eq_div_div_swap]
    simp only [div_eq_mul_inv]
    ring
  · subst right
    simp [signedInverseSlotSpectrumEntry, slotSignTag, swapSpectrumInverse, Grid.plus_v]
    rw [← two_mul]
    exact mul_div_mul_left _ _ two
  · simp [signedInverseSlotSpectrumEntry, slotSignTag, swapSpectrumInverse, hgt, hgt.not_gt,
      hgt.ne.symm, high, Grid.plus_v]
    rw [div_mul_eq_div_div_swap]
    simp only [div_eq_mul_inv]
    ring

#print axioms directSignedInverseSlotSpectrum_bounded
#print axioms signedInverseSlotSpectrumEntry_value

theorem directSlotSpectrumScan_get {A B : Type*} (p : DirectSlotInput A)
    (op : SignTag × (A × A) → B)
    (pre : Fin (2 ^ p.val.1.2.1.1.length))
    (left : Fin (2 ^ (p.val.1.1.length + 1)))
    (gap : Fin (2 ^ p.val.1.2.1.2.length))
    (right : Fin (2 ^ (p.val.1.1.length + 1)))
    (off : Fin p.val.1.2.2.length) :
    let i := slotAddress (p.val.1.1.length + 1) p.val.1.2.1.2.length
      p.val.1.2.2.length pre.val left.val gap.val right.val off.val
    let j := slotAddress (p.val.1.1.length + 1) p.val.1.2.1.2.length
      p.val.1.2.2.length pre.val right.val gap.val left.val off.val
    ((tagSlotSignBank (directSlotSpectrumInput p)).map op)[i]? =
      p.val.2[i]?.bind (fun x => p.val.2[j]?.map (fun y =>
        op (slotSignTag (if right.val < left.val then .lt else
          if right.val = left.val then .eq else .gt), x, y))) := by
  dsimp only
  rw [List.getElem?_map]
  have tagged := tagSlotSignBank_get (directSlotSpectrumInput p) pre left gap right off
  dsimp only [directSlotSpectrumInput, directSlotSignHeader, List.length_cons] at tagged ⊢
  rw [tagged]
  rw [List.zip, List.getElem?_zipWith', directSlotSwap_get p pre left gap right off]
  simp only [Option.map_bind, Option.bind_map, Option.map_map, Function.comp_def]

#print axioms directSlotSpectrumScan_get

open OAI.Computability.IntegerMultiplication in
theorem directSignedInverseSlotSpectrum_get {K : Type*} [Field K] (two : (2 : K) ≠ 0)
    (p : DirectSlotInput Grid.S) (f : ℕ → Grid.S) (den : K)
    (pre : Fin (2 ^ p.val.1.2.1.1.length))
    (left : Fin (2 ^ (p.val.1.1.length + 1)))
    (gap : Fin (2 ^ p.val.1.2.1.2.length))
    (right : Fin (2 ^ (p.val.1.1.length + 1)))
    (off : Fin p.val.1.2.2.length) :
    let i := slotAddress (p.val.1.1.length + 1) p.val.1.2.1.2.length
      p.val.1.2.2.length pre.val left.val gap.val right.val off.val
    let j := slotAddress (p.val.1.1.length + 1) p.val.1.2.1.2.length
      p.val.1.2.2.length pre.val right.val gap.val left.val off.val
    p.val.2[i]? = some (f i) → p.val.2[j]? = some (f j) →
      (directSignedInverseSlotSpectrum p)[i]?.map (fun x => (Grid.whole x : K) / (2 * den)) =
        some (swapSpectrumInverse (fun _ => j) (fun k => (Grid.whole (f k) : K) / den) i) := by
  dsimp only [directSignedInverseSlotSpectrum]
  intro input swapped
  rw [directSlotSpectrumScan_get p signedInverseSlotSpectrumEntry pre left gap right off,
    input, swapped]
  exact congrArg some (signedInverseSlotSpectrumEntry_value two _ _ _ _ _ _ _ _
    (Nat.succ_pos _) p.property.1 f den)

#print axioms directSignedInverseSlotSpectrum_get

open OAI.Computability.IntegerMultiplication in
private def slotSpectrumRuler (p : SignTag × (Grid.S × Grid.S)) : Tally :=
  let x := ruler p.2.1.2
  let y := ruler p.2.2.2
  () :: (x ++ (cutLists (x, y)).2)

open OAI.Computability.IntegerMultiplication in
private theorem slotSpectrumRuler_length (p : SignTag × (Grid.S × Grid.S)) :
    (slotSpectrumRuler p).length = max p.2.1.2.length p.2.2.2.length + 1 := by
  simp only [slotSpectrumRuler, List.length_cons, List.length_append, cutLists,
    List.length_drop, ruler_length]
  omega

open OAI.Computability.IntegerMultiplication in
/-- Trim the arithmetic result to one more magnitude bit than the wider input. -/
def narrowSignedSlotEntry (inverse : Bool) (p : SignTag × (Grid.S × Grid.S)) : Grid.S :=
  Grid.truncate0 (slotSpectrumRuler p,
    bif inverse then signedInverseSlotSpectrumEntry p else signedSlotSpectrumEntry p)

open OAI.Computability.IntegerMultiplication in
theorem easy_narrowSignedSlotEntry (inverse : Bool) : Easy (narrowSignedSlotEntry inverse) := by
  have width : Easy slotSpectrumRuler := by
    let X := SignTag × (Grid.S × Grid.S)
    have x : Easy (fun p : X => ruler p.2.1.2) := by fun_prop
    have y : Easy (fun p : X => ruler p.2.2.2) := by fun_prop
    have drop := (easy_cut (x.pair y)).sndCompose
    have prepend : Easy (fun t : Tally => () :: t) := by fun_prop
    exact (((x.pair drop).compose Easy.append).compose prepend)
  cases inverse
  · exact (width.pair easy_signedSlotSpectrumEntry).compose Grid.easy_t
  · exact (width.pair easy_signedInverseSlotSpectrumEntry).compose Grid.easy_t

open OAI.Computability.IntegerMultiplication in
theorem narrowSignedSlotEntry_length (inverse : Bool) (p : SignTag × (Grid.S × Grid.S)) :
    (narrowSignedSlotEntry inverse p).2.length = max p.2.1.2.length p.2.2.2.length + 1 := by
  simp [narrowSignedSlotEntry, Grid.truncate0, resize, cutLists, fill,
    slotSpectrumRuler_length]

set_option maxHeartbeats 2500000 in
open OAI.Computability.IntegerMultiplication in
theorem narrowSignedSlotEntry_value (inverse : Bool) (p : SignTag × (Grid.S × Grid.S)) :
    Grid.whole (narrowSignedSlotEntry inverse p) =
      Grid.whole (bif inverse then signedInverseSlotSpectrumEntry p else signedSlotSpectrumEntry p) := by
  let n := max p.2.1.2.length p.2.2.2.length
  have radixPos : 0 < (2 : ℤ)^n := by positivity
  have x : |Grid.whole p.2.1| < (2 : ℤ)^n :=
    (Grid.zone p.2.1).trans_le (pow_le_pow_right₀ (by decide) (Nat.le_max_left _ _))
  have y : |Grid.whole p.2.2| < (2 : ℤ)^n :=
    (Grid.zone p.2.2).trans_le (pow_le_pow_right₀ (by decide) (Nat.le_max_right _ _))
  have sum (u v : ℤ) (hu : |u| < (2 : ℤ)^n) (hv : |v| < (2 : ℤ)^n) :
      |u + v| < (2 : ℤ)^(n+1) := by
    have h := abs_add_le u v
    rw [pow_succ]
    omega
  let r := bif inverse then signedInverseSlotSpectrumEntry p else signedSlotSpectrumEntry p
  have fit : |Grid.whole r| < (2 : ℤ)^(n+1) := by
    obtain ⟨⟨a, b⟩, u, v⟩ := p
    cases inverse <;> cases a <;> cases b <;>
      simp only [r, signedSlotSpectrumEntry, signedInverseSlotSpectrumEntry, Bool.cond_true,
        Bool.cond_false, Grid.plus_v, Grid.neg_r]
    all_goals dsimp only at x y
    all_goals first
      | exact sum _ _ y (by simpa only [abs_neg] using x)
      | exact sum _ _ x y
      | exact sum _ _ x x
      | rw [pow_succ]; omega
  have fitNat : (Grid.whole r).natAbs < 2 ^ (n+1) := by
    exact_mod_cast (show ((Grid.whole r).natAbs : ℤ) < (2 : ℤ)^(n+1) by
      simpa only [Int.natCast_natAbs] using fit)
  have unary (ts : Tally) : tally ts.length = ts := by
    apply List.ext_getElem
    · simp
    · intros
      exact Subsingleton.elim _ _
  change Grid.whole (Grid.truncate0 (slotSpectrumRuler p, r)) = Grid.whole r
  rw [← unary (slotSpectrumRuler p), slotSpectrumRuler_length]
  exact Grid.t_small _ _ fitNat

#print axioms narrowSignedSlotEntry_length
#print axioms narrowSignedSlotEntry_value

open OAI.Computability.IntegerMultiplication in
def narrowSignedSlotSpectrum (inverse : Bool) (p : DirectSlotInput Grid.S) : List Grid.S :=
  (tagSlotSignBank (directSlotSpectrumInput p)).map (narrowSignedSlotEntry inverse)

open OAI.Computability.IntegerMultiplication in
theorem narrowSignedSlotSpectrum_bounded (inverse : Bool) :
    BoundedTask (fun p : DirectSlotInput Grid.S => (size p.val.2 + 1) * (p.val.1.1.length + 1))
      (fun p => size p.val.2) (fun p => send p.val)
      (fun p => send (narrowSignedSlotSpectrum inverse p)) :=
  directSlotSpectrumScan_bounded _ (easy_narrowSignedSlotEntry inverse)

#print axioms narrowSignedSlotSpectrum_bounded

open OAI.Computability.IntegerMultiplication in
theorem narrowSignedSlotSpectrum_length (inverse : Bool) (p : DirectSlotInput Grid.S) :
    (narrowSignedSlotSpectrum inverse p).length = p.val.2.length := by
  have signs := (directSlotSpectrumInput p).property.2
  unfold narrowSignedSlotSpectrum tagSlotSignBank
  rw [List.length_map, List.length_zip, signs, min_self]
  change (p.val.2.zip (directSlotSwap p)).length = p.val.2.length
  rw [List.length_zip, (directSlotSwap_perm p).length_eq, min_self]

open OAI.Computability.IntegerMultiplication in
theorem narrowSignedSlotSpectrum_uniform (inverse : Bool) (p : DirectSlotInput Grid.S)
    (width : ℕ) (uniform : ∀ x ∈ p.val.2, x.2.length = width) :
    ∀ x ∈ narrowSignedSlotSpectrum inverse p, x.2.length = width + 1 := by
  intro x mem
  obtain ⟨⟨tag, y, z⟩, tagged, rfl⟩ := List.mem_map.mp mem
  have paired := (List.of_mem_zip tagged).2
  change (y, z) ∈ p.val.2.zip (directSlotSwap p) at paired
  obtain ⟨hy, hz⟩ := List.of_mem_zip paired
  rw [narrowSignedSlotEntry_length, uniform y hy,
    uniform z ((directSlotSwap_perm p).mem_iff.mp hz), max_self]

open OAI.Computability.IntegerMultiplication in
private theorem size_uniform_signed_words (xs : List Grid.S) (width : ℕ)
    (uniform : ∀ x ∈ xs, x.2.length = width) :
    size xs = (2 * width + 4) * xs.length + 1 := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have head : Grid.dept x = width := uniform x (List.mem_cons_self ..)
    rw [size_cons, Grid.sign_area, head,
      ih (fun y mem => uniform y (List.mem_cons_of_mem _ mem)), List.length_cons, Nat.mul_succ]
    omega

open OAI.Computability.IntegerMultiplication in
/-- A pass increases the encoded bank by two cells per entry at uniform width. -/
theorem narrowSignedSlotSpectrum_size (inverse : Bool) (p : DirectSlotInput Grid.S)
    (width : ℕ) (uniform : ∀ x ∈ p.val.2, x.2.length = width) :
    size (narrowSignedSlotSpectrum inverse p) = size p.val.2 + 2 * p.val.2.length := by
  rw [size_uniform_signed_words _ _ (narrowSignedSlotSpectrum_uniform inverse p width uniform),
    size_uniform_signed_words _ _ uniform, narrowSignedSlotSpectrum_length]
  ring

#print axioms narrowSignedSlotSpectrum_length
#print axioms narrowSignedSlotSpectrum_uniform
#print axioms narrowSignedSlotSpectrum_size

open OAI.Computability.IntegerMultiplication in
/-- Reuse any valid layout of the input bank for the next pass. -/
def narrowSignedSlotSpectrum_next (inverse : Bool) (p next : DirectSlotInput Grid.S)
    (same : next.val.2.length = p.val.2.length) : DirectSlotInput Grid.S :=
  ⟨(next.val.1, narrowSignedSlotSpectrum inverse p),
    next.property.1, (narrowSignedSlotSpectrum_length inverse p).trans (same.symm.trans next.property.2)⟩

open OAI.Computability.IntegerMultiplication in
def signedSpectrumStage (inverse : Bool) (d : Tally × SeparatedBitHeader) (xs : List Grid.S) :
    List Grid.S :=
  haveI : Decidable (directSlotStageValid d xs) := by unfold directSlotStageValid; infer_instance
  if h : directSlotStageValid d xs then narrowSignedSlotSpectrum inverse ⟨(d, xs), h⟩ else xs

open OAI.Computability.IntegerMultiplication in
private theorem signedSpectrumStage_valid (inverse : Bool) (p : DirectSlotInput Grid.S) :
    signedSpectrumStage inverse p.val.1 p.val.2 = narrowSignedSlotSpectrum inverse p := by
  unfold signedSpectrumStage
  have valid : directSlotStageValid p.val.1 p.val.2 := p.property
  rw [dif_pos valid]
  apply congrArg (narrowSignedSlotSpectrum inverse)
  exact Subtype.ext (Prod.eta _)

open OAI.Computability.IntegerMultiplication in
/-- A scheduled step has the same decoded entries as the full-width arithmetic scan. -/
theorem signedSpectrumStage_whole (inverse : Bool) (p : DirectSlotInput Grid.S) :
    (signedSpectrumStage inverse p.val.1 p.val.2).map Grid.whole =
      (bif inverse then directSignedInverseSlotSpectrum p else directSignedSlotSpectrum p).map
        Grid.whole := by
  rw [signedSpectrumStage_valid]
  cases inverse <;>
    simp only [Bool.cond_false, Bool.cond_true, narrowSignedSlotSpectrum,
      directSignedInverseSlotSpectrum, directSignedSlotSpectrum, List.map_map]
  all_goals
    apply congrArg (fun f => (tagSlotSignBank (directSlotSpectrumInput p)).map f)
    funext z
    exact narrowSignedSlotEntry_value _ z

private theorem splitSlotDigit (j n radix : ℕ) (pos : 0 < radix) (bound : j < n * radix) :
    ∃ (q : Fin n) (r : Fin radix), q.val * radix + r.val = j := by
  refine ⟨⟨j / radix, (Nat.div_lt_iff_lt_mul pos).2 bound⟩, ⟨j % radix, Nat.mod_lt _ pos⟩, ?_⟩
  simpa only [Nat.mul_comm (j / radix), Nat.add_comm] using Nat.mod_add_div j radix

/-- Shared row-major layout for the disjoint crossed pairs `a,c` and `b,d`. -/
def crossedSlotAddress (u v e g s pre a x b gap c y d off : ℕ) : ℕ :=
  (((((((pre * u + a) * e + x) * v + b) * g + gap) * u + c) * e + y) * v + d) * s + off

theorem crossedSlotAddress_first (w z k h s pre a x b gap c y d off : ℕ) :
    crossedSlotAddress (2 ^ w) (2 ^ z) (2 ^ k) (2 ^ h) s pre a x b gap c y d off =
      slotAddress w (k + z + h) (2 ^ (k + z) * s) pre a ((x * 2 ^ z + b) * 2 ^ h + gap) c ((y * 2 ^ z + d) * s + off) := by
  simp only [crossedSlotAddress, slotAddress, Nat.pow_add]
  ring

theorem crossedSlotAddress_second (w z k h s pre a x b gap c y d off : ℕ) :
    crossedSlotAddress (2 ^ w) (2 ^ z) (2 ^ k) (2 ^ h) s pre a x b gap c y d off =
      slotAddress z (h + w + k) s ((pre * 2 ^ w + a) * 2 ^ k + x) b ((gap * 2 ^ w + c) * 2 ^ k + y) d off := by
  simp only [crossedSlotAddress, slotAddress, Nat.pow_add]
  ring

/-- Every occupied address has coordinates in the shared layout. -/
theorem crossedSlotAddress_cover (p u v e g s i : ℕ)
    (up : 0 < u) (vp : 0 < v) (ep : 0 < e) (gp : 0 < g) (sp : 0 < s)
    (inside : i < p * u * e * v * g * u * e * v * s) :
    ∃ (pre : Fin p) (a : Fin u) (x : Fin e) (b : Fin v) (gap : Fin g) (c : Fin u) (y : Fin e) (d : Fin v)
      (off : Fin s), crossedSlotAddress u v e g s pre.val a.val x.val b.val gap.val c.val y.val d.val off.val = i := by
  obtain ⟨q, off, h₀⟩ := splitSlotDigit _ _ _ sp inside
  obtain ⟨r, d, h₁⟩ := splitSlotDigit _ _ _ vp q.isLt
  obtain ⟨t, y, h₂⟩ := splitSlotDigit _ _ _ ep r.isLt
  obtain ⟨m, c, h₃⟩ := splitSlotDigit _ _ _ up t.isLt
  obtain ⟨n, gap, h₄⟩ := splitSlotDigit _ _ _ gp m.isLt
  obtain ⟨k, b, h₅⟩ := splitSlotDigit _ _ _ vp n.isLt
  obtain ⟨l, x, h₆⟩ := splitSlotDigit _ _ _ ep k.isLt
  obtain ⟨pre, a, h₇⟩ := splitSlotDigit _ _ _ up l.isLt
  exact ⟨pre, a, x, b, gap, c, y, d, off, by
    unfold crossedSlotAddress
    rw [h₇, h₆, h₅, h₄, h₃, h₂, h₁, h₀]⟩

/-- A swap of either crossed pair is a spectator for the other pair. -/
theorem crossedSlotAddress_spectator (p u v e g s : ℕ)
    (up : 0 < u) (vp : 0 < v) (ep : 0 < e) (gp : 0 < g) (sp : 0 < s)
    (active spectator : ℕ → ℕ)
    (activeRoutes : ∀ (pre : Fin p) (a : Fin u) (x : Fin e) (b : Fin v) (gap : Fin g)
      (c : Fin u) (y : Fin e) (d : Fin v) (off : Fin s),
      active (crossedSlotAddress u v e g s pre.val a.val x.val b.val gap.val c.val y.val d.val off.val) =
        crossedSlotAddress u v e g s pre.val c.val x.val b.val gap.val a.val y.val d.val off.val)
    (spectatorRoutes : ∀ (pre : Fin p) (a : Fin u) (x : Fin e) (b : Fin v) (gap : Fin g)
      (c : Fin u) (y : Fin e) (d : Fin v) (off : Fin s),
      spectator (crossedSlotAddress u v e g s pre.val a.val x.val b.val gap.val c.val y.val d.val off.val) =
        crossedSlotAddress u v e g s pre.val a.val x.val d.val gap.val c.val y.val b.val off.val)
    (outside : ∀ i, p * u * e * v * g * u * e * v * s ≤ i → active i = i ∧ spectator i = i) :
    SwapSpectator active spectator := by
  apply SwapSpectator.of_address_displacement active spectator (fun i => (i : ℤ))
  · exact fun _ _ => Int.ofNat_lt
  · intro i
    by_cases inside : i < p * u * e * v * g * u * e * v * s
    · obtain ⟨pre, a, x, b, gap, c, y, d, off, addr⟩ :=
        crossedSlotAddress_cover p u v e g s i up vp ep gp sp inside
      rw [← addr, spectatorRoutes, activeRoutes, activeRoutes, spectatorRoutes]
    · obtain ⟨ha, hs⟩ := outside i (Nat.le_of_not_gt inside)
      simp [hs, ha]
  · intro i
    by_cases inside : i < p * u * e * v * g * u * e * v * s
    · obtain ⟨pre, a, x, b, gap, c, y, d, off, addr⟩ :=
        crossedSlotAddress_cover p u v e g s i up vp ep gp sp inside
      rw [← addr, activeRoutes, spectatorRoutes, spectatorRoutes]
      simp only [crossedSlotAddress, Nat.cast_add, Nat.cast_mul]
      ring
    · obtain ⟨ha, hs⟩ := outside i (Nat.le_of_not_gt inside)
      rw [ha, hs]

#print axioms crossedSlotAddress_spectator

/-- Every physical bank address has a decomposition into the five layout coordinates. -/
theorem directSlotAddress_cover {A : Type*} (p : DirectSlotInput A)
    (i : Fin p.val.2.length) :
    ∃ (pre : Fin (2 ^ p.val.1.2.1.1.length))
      (left : Fin (2 ^ (p.val.1.1.length + 1)))
      (gap : Fin (2 ^ p.val.1.2.1.2.length))
      (right : Fin (2 ^ (p.val.1.1.length + 1))) (off : Fin p.val.1.2.2.length),
      slotAddress (p.val.1.1.length + 1) p.val.1.2.1.2.length p.val.1.2.2.length
        pre.val left.val gap.val right.val off.val = i.val := by
  let a := 2 ^ p.val.1.2.1.1.length
  let w := 2 ^ (p.val.1.1.length + 1)
  let g := 2 ^ p.val.1.2.1.2.length
  let s := p.val.1.2.2.length
  have wp : 0 < w := by dsimp [w]; positivity
  have gp : 0 < g := by dsimp [g]; positivity
  have sp : 0 < s := p.property.1
  have bound : i.val < a * w * g * w * s := by
    rw [← p.property.2]
    exact i.isLt
  obtain ⟨q, off, eq₀⟩ := splitSlotDigit _ _ _ sp bound
  obtain ⟨r, right, eq₁⟩ := splitSlotDigit _ _ _ wp q.isLt
  obtain ⟨t, gap, eq₂⟩ := splitSlotDigit _ _ _ gp r.isLt
  obtain ⟨pre, left, eq₃⟩ := splitSlotDigit _ _ _ wp t.isLt
  exact ⟨pre, left, gap, right, off, by
    change (((pre.val * w + left.val) * g + gap.val) * w + right.val) * s + off.val = i.val
    rw [eq₃, eq₂, eq₁, eq₀]⟩

private theorem extendSlotDigit {j n radix r : ℕ} (hj : j < n) (hr : r < radix) :
    j * radix + r < n * radix := by
  calc
    j * radix + r < (j + 1) * radix := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ n * radix := Nat.mul_le_mul_right _ hj

/-- Any address assembled from in-range coordinates is in the physical bank. -/
theorem directSlotAddress_lt {A : Type*} (p : DirectSlotInput A)
    (pre : Fin (2 ^ p.val.1.2.1.1.length))
    (left : Fin (2 ^ (p.val.1.1.length + 1)))
    (gap : Fin (2 ^ p.val.1.2.1.2.length))
    (right : Fin (2 ^ (p.val.1.1.length + 1))) (off : Fin p.val.1.2.2.length) :
    slotAddress (p.val.1.1.length + 1) p.val.1.2.1.2.length p.val.1.2.2.length
      pre.val left.val gap.val right.val off.val < p.val.2.length := by
  rw [p.property.2]
  exact extendSlotDigit (extendSlotDigit (extendSlotDigit (extendSlotDigit pre.isLt left.isLt) gap.isLt)
    right.isLt) off.isLt

#print axioms directSlotAddress_cover
#print axioms directSlotAddress_lt

/-- Read the index permutation by running the same routing on a bank of indices.
Addresses outside the bank are fixed. -/
def directSlotRoute (d : Tally × SeparatedBitHeader) (n : ℕ) (i : ℕ) : ℕ :=
  haveI : Decidable (directSlotStageValid d (List.range n)) := by
    unfold directSlotStageValid
    infer_instance
  if h : directSlotStageValid d (List.range n) then
    (directSlotSwap (⟨(d, List.range n), h⟩ : DirectSlotInput ℕ))[i]?.getD i
  else i

theorem directSlotRoute_address {A : Type*} (p : DirectSlotInput A)
    (pre : Fin (2 ^ p.val.1.2.1.1.length))
    (left : Fin (2 ^ (p.val.1.1.length + 1)))
    (gap : Fin (2 ^ p.val.1.2.1.2.length))
    (right : Fin (2 ^ (p.val.1.1.length + 1))) (off : Fin p.val.1.2.2.length) :
    directSlotRoute p.val.1 p.val.2.length
      (slotAddress (p.val.1.1.length + 1) p.val.1.2.1.2.length p.val.1.2.2.length
        pre.val left.val gap.val right.val off.val) =
      slotAddress (p.val.1.1.length + 1) p.val.1.2.1.2.length p.val.1.2.2.length
        pre.val right.val gap.val left.val off.val := by
  have valid : directSlotStageValid p.val.1 (List.range p.val.2.length) := by
    simpa only [directSlotStageValid, List.length_range] using p.property
  unfold directSlotRoute
  rw [dif_pos valid]
  let q : DirectSlotInput ℕ := ⟨(p.val.1, List.range p.val.2.length), valid⟩
  change (directSlotSwap q)[_]?.getD _ = _
  rw [directSlotSwap_get q pre left gap right off]
  rw [List.getElem?_eq_getElem
    (by simpa only [q, List.length_range] using directSlotAddress_lt p pre right gap left off)]
  simp [q]

theorem directSlotRoute_outside (d : Tally × SeparatedBitHeader) (n i : ℕ)
    (outside : n ≤ i) : directSlotRoute d n i = i := by
  unfold directSlotRoute
  split
  next h =>
    let p : DirectSlotInput ℕ := ⟨(d, List.range n), h⟩
    have len : (directSlotSwap p).length = n :=
      (directSlotSwap_perm p).length_eq.trans List.length_range
    change (directSlotSwap p)[i]?.getD i = i
    rw [List.getElem?_eq_none (by simpa only [len] using outside)]
    rfl
  next => rfl

theorem directSlotRoute_involutive {A : Type*} (p : DirectSlotInput A) :
    Function.Involutive (directSlotRoute p.val.1 p.val.2.length) := by
  intro i
  by_cases inside : i < p.val.2.length
  · obtain ⟨pre, left, gap, right, off, addr⟩ := directSlotAddress_cover p ⟨i, inside⟩
    change slotAddress _ _ _ _ _ _ _ _ = i at addr
    rw [← addr, directSlotRoute_address p pre left gap right off,
      directSlotRoute_address p pre right gap left off]
  · rw [directSlotRoute_outside _ _ _ (Nat.le_of_not_gt inside),
      directSlotRoute_outside _ _ _ (Nat.le_of_not_gt inside)]

#print axioms directSlotRoute_involutive

/-- Descriptor for a positive-width slot pair from unary dimensions. -/
def slotRouteHeader (pre w gap suffix : ℕ) : Tally × SeparatedBitHeader :=
  (tally (w - 1), ((tally pre, tally gap), tally suffix))

private theorem slotRouteHeader_input {A : Type*} (xs : List A) (pre w gap suffix : ℕ)
    (wp : 0 < w) (sp : 0 < suffix)
    (shape : xs.length = 2 ^ pre * 2 ^ w * 2 ^ gap * 2 ^ w * suffix) :
    directSlotStageValid (slotRouteHeader pre w gap suffix) xs := by
  unfold directSlotStageValid slotRouteHeader
  simp only [tally_length]
  simpa only [show w - 1 + 1 = w by omega] using And.intro sp shape

theorem slotRouteHeader_address {A : Type*} (xs : List A) (pre w gap suffix : ℕ)
    (wp : 0 < w) (sp : 0 < suffix)
    (shape : xs.length = 2 ^ pre * 2 ^ w * 2 ^ gap * 2 ^ w * suffix)
    (pref : Fin (2 ^ pre)) (a : Fin (2 ^ w)) (g : Fin (2 ^ gap))
    (b : Fin (2 ^ w)) (off : Fin suffix) :
    directSlotRoute (slotRouteHeader pre w gap suffix) xs.length
      (slotAddress w gap suffix pref.val a.val g.val b.val off.val) =
      slotAddress w gap suffix pref.val b.val g.val a.val off.val := by
  let header := slotRouteHeader pre w gap suffix
  let p : DirectSlotInput A := ⟨(header, xs), slotRouteHeader_input _ _ _ _ _ wp sp shape⟩
  have dims : header.1.length + 1 = w := by simp [header, slotRouteHeader]; omega
  have p₀ : pref.val < 2 ^ p.val.1.2.1.1.length := by simpa [p, header, slotRouteHeader] using pref.isLt
  have p₁ : a.val < 2 ^ (p.val.1.1.length + 1) := by
    change a.val < 2 ^ (header.1.length + 1)
    rw [dims]
    exact a.isLt
  have p₂ : g.val < 2 ^ p.val.1.2.1.2.length := by simpa [p, header, slotRouteHeader] using g.isLt
  have p₃ : b.val < 2 ^ (p.val.1.1.length + 1) := by
    change b.val < 2 ^ (header.1.length + 1)
    rw [dims]
    exact b.isLt
  have p₄ : off.val < p.val.1.2.2.length := by simpa [p, header, slotRouteHeader] using off.isLt
  have routes := directSlotRoute_address p ⟨pref.val, p₀⟩ ⟨a.val, p₁⟩ ⟨g.val, p₂⟩
    ⟨b.val, p₃⟩ ⟨off.val, p₄⟩
  simpa [p, header, slotRouteHeader, show w - 1 + 1 = w by omega] using routes

/-- The tape routes for two crossed field pairs satisfy the spectral spectator condition,
including spectator fields between successive slots in both blocks. -/
theorem slotRouteHeader_crossed_spectator (n pre w z between gap suffix : ℕ)
    (wp : 0 < w) (zp : 0 < z) (sp : 0 < suffix)
    (shape : n = 2 ^ pre * 2 ^ w * 2 ^ between * 2 ^ z * 2 ^ gap *
      2 ^ w * 2 ^ between * 2 ^ z * suffix) :
    SwapSpectator
      (directSlotRoute (slotRouteHeader pre w (between + z + gap) (2 ^ (between + z) * suffix)) n)
      (directSlotRoute (slotRouteHeader (pre + w + between) z (gap + w + between) suffix) n) := by
  let xs := List.range n
  have firstShape : xs.length =
      2 ^ pre * 2 ^ w * 2 ^ (between + z + gap) * 2 ^ w * (2 ^ (between + z) * suffix) := by
    rw [List.length_range, shape]
    simp only [Nat.pow_add]
    ring
  have secondShape : xs.length =
      2 ^ (pre + w + between) * 2 ^ z * 2 ^ (gap + w + between) * 2 ^ z * suffix := by
    rw [List.length_range, shape]
    simp only [Nat.pow_add]
    ring
  apply crossedSlotAddress_spectator (2 ^ pre) (2 ^ w) (2 ^ z) (2 ^ between) (2 ^ gap) suffix
    (by positivity) (by positivity) (by positivity) (by positivity) sp
  · intro pref a x b g c y d off
    rw [crossedSlotAddress_first w z between gap, crossedSlotAddress_first w z between gap]
    have middle : (x.val * 2 ^ z + b.val) * 2 ^ gap + g.val < 2 ^ (between + z + gap) := by
      simp only [Nat.pow_add]
      exact extendSlotDigit (extendSlotDigit x.isLt b.isLt) g.isLt
    have tail : (y.val * 2 ^ z + d.val) * suffix + off.val < 2 ^ (between + z) * suffix := by
      simp only [Nat.pow_add]
      exact extendSlotDigit (extendSlotDigit y.isLt d.isLt) off.isLt
    simpa only [xs, List.length_range] using
      slotRouteHeader_address xs pre w (between + z + gap) (2 ^ (between + z) * suffix) wp
        (Nat.mul_pos (by positivity) sp) firstShape pref a ⟨_, middle⟩ c ⟨_, tail⟩
  · intro pref a x b g c y d off
    rw [crossedSlotAddress_second w z between gap, crossedSlotAddress_second w z between gap]
    have leading : (pref.val * 2 ^ w + a.val) * 2 ^ between + x.val < 2 ^ (pre + w + between) := by
      simp only [Nat.pow_add]
      exact extendSlotDigit (extendSlotDigit pref.isLt a.isLt) x.isLt
    have middle : (g.val * 2 ^ w + c.val) * 2 ^ between + y.val < 2 ^ (gap + w + between) := by
      simp only [Nat.pow_add]
      exact extendSlotDigit (extendSlotDigit g.isLt c.isLt) y.isLt
    simpa only [xs, List.length_range] using
      slotRouteHeader_address xs (pre + w + between) z (gap + w + between) suffix zp sp secondShape
        ⟨_, leading⟩ b ⟨_, middle⟩ d off
  · intro i hi
    rw [← shape] at hi
    exact ⟨directSlotRoute_outside _ _ _ hi, directSlotRoute_outside _ _ _ hi⟩

#print axioms slotRouteHeader_crossed_spectator

/-- A cutoff descriptor with its unary suffix factored into a power of two and a base. -/
abbrev CompactSlotRouteHeader := (Tally × Tally) × ((Tally × Tally) × Tally)

def expandCompactSlotRouteHeader (p : CompactSlotRouteHeader) : Tally × SeparatedBitHeader :=
  (p.2.1.1, ((p.2.1.2, p.2.2), tally (2 ^ p.1.1.length * p.1.2.length)))

def compactSlotRouteCost (p : CompactSlotRouteHeader) : ℕ :=
  size p + (2 ^ p.1.1.length + 1) * (size p.1.2 + 1)

/-- Expand the suffix of a compact cutoff descriptor using space linear in the
encoded descriptor and the expanded suffix. -/
theorem expandCompactSlotRouteHeader_bounded :
    BoundedTask compactSlotRouteCost compactSlotRouteCost (send : CompactSlotRouteHeader → Tree)
      (fun p => send (expandCompactSlotRouteHeader p)) := by
  let factor (p : CompactSlotRouteHeader) := tally (2 ^ p.1.1.length)
  let raw (p : CompactSlotRouteHeader) := (factor p, p.1.2)
  let scaled (p : CompactSlotRouteHeader) := scaleSlotRun (raw p)
  let finish (q : Tally × ((Tally × Tally) × Tally)) : Tally × SeparatedBitHeader :=
    (q.2.1.1, ((q.2.1.2, q.2.2), q.1))
  have finishEasy : Easy finish := by unfold finish; fun_prop
  have expand := boundedTask_left
    (boundedTask_left (unaryPowerOfTwo_bounded.on (fun p : CompactSlotRouteHeader => p.1.1))
      (fun p => send p.1.2)) (fun p => send p.2)
  have multiply := boundedTask_left (BoundedTask.of_time (scaleSlotRun_task.on raw))
    (fun p => send p.2)
  have repack := BoundedTask.of_time (finishEasy.on (fun p : CompactSlotRouteHeader =>
    (scaled p, p.2)))
  have run := ((expand.compose multiply).compose repack).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by
      change send (finish (scaled p, p.2)) = send (expandCompactSlotRouteHeader p)
      simp [finish, scaled, raw, factor, scaleSlotRun_spec, expandCompactSlotRouteHeader])
  refine run.bound 12 12 ?_ ?_
  all_goals
    intro p
    let F := 2 ^ p.1.1.length
    let B := size p.1.2
    have factorLen : (factor p).length = F := by simp [factor, F]
    have rawSize : size (raw p) = 2 * F + B + 2 := by simp [raw, factor, F, B, size_prod, size_tally]; omega
    have scaledSize : size (scaled p) ≤ 2 * ((F + 1) * (B + 1)) := by
      have h : 2 * p.1.2.length + 1 = B := by simp [B, size_tally]
      simp only [scaled, raw, factor, scaleSlotRun_spec, tally_length, size_tally]
      rw [show 2 ^ p.1.1.length = F from rfl, show 2 * (F * p.1.2.length) = F * (2 * p.1.2.length) by ring]
      have hb : 2 * p.1.2.length ≤ B + 1 := by omega
      have hb' := Nat.mul_le_mul_left F hb
      rw [Nat.add_mul]
      omega
    have t : F + B ≤ (F + 1) * (B + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
    have desc : size p.2 ≤ size p := by
      change size p.2 ≤ size p.1 + size p.2 + 1
      omega
    have costRel : (F + 1) * (B + 1) = (F + 1) * B + (F + 1) := Nat.mul_succ _ _
  · change F + ((factor p).length + 1) * B + size (scaled p, p.2) + 1 ≤ 12 * (compactSlotRouteCost p + 1)
    change _ ≤ 12 * (size p + (F + 1) * (B + 1) + 1)
    rw [factorLen, show size (scaled p, p.2) = size (scaled p) + size p.2 + 1 by rw [size_prod]]
    rw [costRel] at scaledSize t ⊢
    omega
  · change max (max (F + B + size p.2) (size (raw p) + ((factor p).length + 1) * B + size p.2))
      (size (scaled p, p.2) + size (scaled p, p.2)) + 1 ≤ 12 * (compactSlotRouteCost p + 1)
    change _ ≤ 12 * (size p + (F + 1) * (B + 1) + 1)
    rw [factorLen, rawSize, show size (scaled p, p.2) = size (scaled p) + size p.2 + 1 by rw [size_prod]]
    rw [costRel] at scaledSize t ⊢
    omega

#print axioms expandCompactSlotRouteHeader_bounded

/-- Expand a supplied list of compact descriptors with one bounded tape traversal. -/
theorem expandCompactSlotRouteSchedule_bounded :
    let I := {p : List CompactSlotRouteHeader × ℕ //
      ∀ d ∈ p.1, compactSlotRouteCost d ≤ p.2}
    let expanded (p : I) := p.val.1.map expandCompactSlotRouteHeader
    BoundedTask (fun p : I => size p.val.1 + size (expanded p) +
      ∑ j ∈ Finset.range p.val.1.length, (p.val.1[j]?.map compactSlotRouteCost).getD 0)
      (fun p => size p.val.1 + size (expanded p) + p.val.2)
      (fun p => send p.val.1) (fun p => send (expanded p)) := by
  intro I expanded
  have run := boundedRowMapEncoded (fun p : I => p.val.1) id expandCompactSlotRouteHeader
    compactSlotRouteCost compactSlotRouteCost (fun p => p.val.2)
    (expandCompactSlotRouteHeader_bounded.on (fun p : (i : I) × Fin i.val.1.length =>
      p.1.val.1[p.2.val])) (fun p => p.property)
  simpa only [List.map_id] using run

#print axioms expandCompactSlotRouteSchedule_bounded

/-- The layout of pair `j` in two blocks of `count` equal-width slots.
Slots of other pairs and all exterior fields stay in the spectator ranges. -/
def slotBlockHeader (pre w gap suffix count j : ℕ) : Tally × SeparatedBitHeader :=
  slotRouteHeader (pre + j * w) w (gap + (count - 1) * w) (2 ^ ((count - 1 - j) * w) * suffix)

def slotBlockSchedule (pre w gap suffix count : ℕ) : List (Tally × SeparatedBitHeader) :=
  (List.range count).map (slotBlockHeader pre w gap suffix count)

def compactSlotBlockSchedule (pre w gap suffix count : ℕ) : List CompactSlotRouteHeader :=
  (List.range count).map fun j =>
    ((tally ((count - 1 - j) * w), tally suffix),
      ((tally (w - 1), tally (pre + j * w)), tally (gap + (count - 1) * w)))

theorem compactSlotBlockSchedule_expand (pre w gap suffix count : ℕ) :
    (compactSlotBlockSchedule pre w gap suffix count).map expandCompactSlotRouteHeader =
      slotBlockSchedule pre w gap suffix count := by
  simp [compactSlotBlockSchedule, slotBlockSchedule, slotBlockHeader, slotRouteHeader,
    expandCompactSlotRouteHeader, List.map_map, Function.comp_def]

#print axioms compactSlotBlockSchedule_expand

private abbrev CompactBlockState :=
  (Tally × Tally × Tally) × (Tally × Tally × List CompactSlotRouteHeader)

private def compactBlockStep (_ : Unit) (s : CompactBlockState) : CompactBlockState :=
  let width := s.1.1
  let gap := s.1.2.1
  let suffix := s.1.2.2
  let pref := s.2.1
  let exp := s.2.2.1
  let desc := ((exp, suffix), (((cutLists ([()], width)).2, pref), gap))
  (s.1, pref ++ width, (cutLists (width, exp)).2, desc :: s.2.2.2)

private theorem tally_eq_of_length (a b : Tally) (h : a.length = b.length) : a = b := by
  apply List.ext_getElem h
  intros
  exact Subsingleton.elim _ _

private def compactBlockState (pre w gap suffix count j : ℕ) : CompactBlockState :=
  ((tally w, tally (gap + (count - 1) * w), tally suffix),
    tally (pre + j * w), tally ((count - 1 - j) * w),
    (((compactSlotBlockSchedule pre w gap suffix count).take j).reverse))

private theorem compactBlockStep_spec (pre w gap suffix count j : ℕ) (hj : j < count) :
    compactBlockStep () (compactBlockState pre w gap suffix count j) =
      compactBlockState pre w gap suffix count (j + 1) := by
  have jlen : j < (compactSlotBlockSchedule pre w gap suffix count).length := by
    simpa [compactSlotBlockSchedule] using hj
  have row : (compactSlotBlockSchedule pre w gap suffix count)[j] =
      ((tally ((count - 1 - j) * w), tally suffix),
        ((tally (w - 1), tally (pre + j * w)), tally (gap + (count - 1) * w))) := by
    simp [compactSlotBlockSchedule]
  have prefixNext : tally (pre + j * w) ++ tally w = tally (pre + (j + 1) * w) := by
    apply tally_eq_of_length
    simp [Nat.add_mul, Nat.add_assoc]
  have predWidth : (cutLists ([()], tally w)).2 = tally (w - 1) := by
    apply tally_eq_of_length
    simp [cutLists]
  have expNext : (cutLists (tally w, tally ((count - 1 - j) * w))).2 =
      tally ((count - 1 - (j + 1)) * w) := by
    apply tally_eq_of_length
    simp only [cutLists, List.length_drop, tally_length]
    rw [show count - 1 - (j + 1) = (count - 1 - j) - 1 by omega]
    simpa only [Nat.one_mul] using (Nat.sub_mul (count - 1 - j) 1 w).symm
  simp only [compactBlockStep, compactBlockState, prefixNext, predWidth, expNext,
    List.take_succ_eq_append_getElem jlen, List.reverse_append, List.reverse_singleton,
    List.singleton_append, row]

private theorem compactBlockLoop_spec (pre w gap suffix count j : ℕ) (ticks : Tally)
    (room : j + ticks.length ≤ count) :
    runStages compactBlockStep ticks (compactBlockState pre w gap suffix count j) =
      compactBlockState pre w gap suffix count (j + ticks.length) := by
  induction ticks generalizing j with
  | nil => rfl
  | cons u ticks ih =>
    cases u
    rw [runStages, compactBlockStep_spec pre w gap suffix count j (by
      simp only [List.length_cons] at room
      omega)]
    rw [ih (j + 1) (by simp only [List.length_cons] at room; omega)]
    congr 1
    simp only [List.length_cons]
    omega

/-- The compact schedule can be generated by unary prefix increases and
suffix-exponent decreases, keeping the other descriptor fields unchanged. -/
theorem compactSlotBlockSchedule_loop (pre w gap suffix count : ℕ) :
    (runStages compactBlockStep (tally count)
      (compactBlockState pre w gap suffix count 0)).2.2.2.reverse =
      compactSlotBlockSchedule pre w gap suffix count := by
  have run := compactBlockLoop_spec pre w gap suffix count 0 (tally count) (by simp)
  rw [run]
  simp [compactBlockState, compactSlotBlockSchedule]

#print axioms compactSlotBlockSchedule_loop

/-- Run the compact descriptor generator after setting up the common gap and initial exponent. -/
theorem compactSlotBlockSchedule_loop_bounded :
    let I := {p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ //
      ∀ j ≤ p.2.2.2.2.1,
        size (compactBlockState p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 j) ≤ p.2.2.2.2.2}
    let count (p : I) := p.val.2.2.2.2.1
    let cap (p : I) := p.val.2.2.2.2.2
    let state (p : I) := compactBlockState p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2.1 (count p)
    BoundedTask (fun p : I => (cap p + 1) * (count p + 1) + size (tally (count p)))
      (fun p => cap p + size (tally (count p)))
      (fun p => send (tally (count p), state p 0))
      (fun p => send (compactSlotBlockSchedule p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2.1 (count p))) := by
  intro I count cap state
  have easyStep : Easy (fun p : Unit × CompactBlockState => compactBlockStep p.1 p.2) := by
    let X := Unit × CompactBlockState
    have predWidth : Easy (fun p : X => (cutLists (([()] : Tally), p.2.1.1)).2) :=
      (easy_cut (show Easy (fun p : X => (([()] : Tally), p.2.1.1)) by fun_prop)).sndCompose
    have dec : Easy (fun p : X => (cutLists (p.2.1.1, p.2.2.2.1)).2) :=
      (easy_cut (show Easy (fun p : X => (p.2.1.1, p.2.2.2.1)) by fun_prop)).sndCompose
    dsimp only [compactBlockStep]
    fun_prop
  let J := {p : Unit × CompactBlockState // True}
  have one : BoundedTask (fun p : J => size p.val) (fun p => size p.val) (fun p => send p.val)
      (fun p => send (compactBlockStep p.val.1 p.val.2)) :=
    (BoundedTask.of_time (easyStep.on (Subtype.val : J → Unit × CompactBlockState))).bound
      3 3 (fun _ => by omega) (fun p => by change size p.val + size p.val + 1 ≤ _; omega)
  have invariant (p : I) (ticks : Tally) (j : ℕ) (room : j + ticks.length ≤ count p) :
      ValidStages (fun _ _ => True) compactBlockStep ticks (state p j) ∧
        SizedStages (cap p) compactBlockStep ticks (state p j) := by
    induction ticks generalizing j with
    | nil => exact ⟨trivial, p.property j (by simpa using room)⟩
    | cons u ticks ih =>
      cases u
      obtain ⟨valid, sized⟩ := ih (j + 1) (by simp only [List.length_cons] at room; omega)
      have step : compactBlockStep () (state p j) = state p (j + 1) :=
        compactBlockStep_spec _ _ _ _ _ _ (by simp only [List.length_cons] at room; omega)
      exact ⟨⟨trivial, by rw [step]; exact valid⟩, ⟨p.property j (show j ≤ count p by omega), by rw [step]; exact sized⟩⟩
  have loop := (runStages_bounded_withCap (fun _ _ => True) compactBlockStep one).on (fun p : I =>
    ⟨(cap p, tally (count p), state p 0), invariant p _ 0 (by simp)⟩)
  let final (p : I) := runStages compactBlockStep (tally (count p)) (state p 0)
  have reverse : Easy (fun s : CompactBlockState => s.2.2.2.reverse) :=
    Easy.snd.compose (Easy.snd.compose (Easy.snd.compose Easy.reverse))
  have finish := BoundedTask.of_time (reverse.on final)
  have run := (loop.compose finish).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by
      change send ((final p).2.2.2.reverse) =
        send (compactSlotBlockSchedule p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2.1 (count p))
      exact congrArg send (compactSlotBlockSchedule_loop _ _ _ _ _))
  refine run.bound 4 4 ?_ ?_
  all_goals
    intro p
    have finalEq : final p = state p (count p) := by
      simpa only [final, state, tally_length, Nat.zero_add] using
        compactBlockLoop_spec p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2.1 (count p) 0
          (tally (count p)) (by simp)
    have funded : size (final p) ≤ cap p := by rw [finalEq]; exact p.property _ le_rfl
  · simp only [tally_length, Nat.mul_succ]
    omega
  · change max (cap p + size (tally (count p))) (size (final p) + size (final p)) + 1 ≤ _
    omega

#print axioms compactSlotBlockSchedule_loop_bounded

set_option maxHeartbeats 1000000 in
/-- Build the initial gap and suffix exponent on tape from the five original
layout fields, then generate the compact descriptors. -/
theorem compactSlotBlockSchedule_fromDimensions_bounded :
    let I := {p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ //
      ∀ j ≤ p.2.2.2.2.1,
        size (compactBlockState p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 j) ≤ p.2.2.2.2.2}
    let input (p : I) := ((tally p.val.2.2.2.2.1, tally p.val.2.1),
      (tally p.val.1, tally p.val.2.2.1, tally p.val.2.2.2.1))
    let budget (p : I) := size (input p) + p.val.2.2.2.2.2 + 1
    BoundedTask (fun p : I => budget p * (p.val.2.2.2.2.1 + 1))
      (fun p => budget p) (fun p => send (input p))
      (fun p => send (compactSlotBlockSchedule p.val.1 p.val.2.1 p.val.2.2.1
        p.val.2.2.2.1 p.val.2.2.2.2.1)) := by
  intro I input budget
  let X := (Tally × Tally) × (Tally × Tally × Tally)
  let cutCount (s : X) := (((cutLists (([()] : Tally), s.1.1)).2, s.1.2), s)
  have easyCut : Easy cutCount := by
    have predecessor : Easy (fun s : X => (cutLists (([()] : Tally), s.1.1)).2) :=
      (easy_cut (show Easy (fun s : X => (([()] : Tally), s.1.1)) by fun_prop)).sndCompose
    dsimp only [cutCount]
    fun_prop
  let multiply (p : I) := (cutCount (input p)).1
  let offset (p : I) := scaleSlotRun (multiply p)
  let pack (s : Tally × X) : Tally × CompactBlockState :=
    (s.2.1.1, ((s.2.1.2, s.2.2.2.1 ++ s.1, s.2.2.2.2), s.2.2.1, s.1, []))
  have easyPack : Easy pack := by dsimp only [pack, X]; fun_prop
  let initial (p : I) := compactBlockState p.val.1 p.val.2.1 p.val.2.2.1
    p.val.2.2.2.1 p.val.2.2.2.2.1 0
  have offsetEq (p : I) : offset p = tally ((p.val.2.2.2.2.1 - 1) * p.val.2.1) := by
    simp [offset, multiply, cutCount, input, cutLists, scaleSlotRun_spec]
  have packEq (p : I) : pack (offset p, input p) = (tally p.val.2.2.2.2.1, initial p) := by
    have add : tally p.val.2.2.1 ++ offset p =
        tally (p.val.2.2.1 + (p.val.2.2.2.2.1 - 1) * p.val.2.1) := by
      apply tally_eq_of_length
      simp [offsetEq]
    simp [pack, initial, compactBlockState, input, ← offsetEq, add]
  have prepare := BoundedTask.of_time (easyCut.on input)
  have scale := boundedTask_left (BoundedTask.of_time (scaleSlotRun_task.on multiply))
    (fun p => send (input p))
  have repack := BoundedTask.of_time (easyPack.on (fun p : I => (offset p, input p)))
  have loop := compactSlotBlockSchedule_loop_bounded
  have setup := ((prepare.compose scale).compose repack).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun p => congrArg send (packEq p))
  refine (setup.compose loop).bound 8 8 ?_ ?_
  all_goals
    intro p
    let n := p.val.2.2.2.2.1
    let w := p.val.2.1
    let cap := p.val.2.2.2.2.2
    let s := size (input p)
    have initialBound : size (initial p) ≤ cap := p.property 0 (Nat.zero_le _)
    have offsetLength : (offset p).length = (n - 1) * w := by
      rw [offsetEq, tally_length]
    have stateOffset : (initial p).2.2.1 = offset p := by
      simp [initial, compactBlockState, offsetEq]
    have offsetBound : size (offset p) ≤ cap := by
      rw [← stateOffset]
      have h : size (initial p).1 + (size (initial p).2.1 +
          (size (initial p).2.2.1 + size (initial p).2.2.2 + 1) + 1) + 1 ≤ cap := by
        simpa only [size_prod] using initialBound
      omega
    have widthBound : size (tally w) ≤ s := by
      dsimp only [s, input, w]
      simp only [size_prod]
      omega
    have countBound : size (tally n) ≤ s := by
      dsimp only [s, input, n]
      simp only [size_prod]
      omega
    have multiplyLen : (multiply p).1.length = n - 1 := by
      simp [multiply, cutCount, input, cutLists, n]
    have multiplyTime : ((multiply p).1.length + 1) * size (multiply p).2 ≤ cap + 2 * s := by
      change ((multiply p).1.length + 1) * size (tally w) ≤ _
      rw [multiplyLen, Nat.add_mul, size_tally, tally_length, Nat.mul_add, ← Nat.mul_assoc,
        Nat.mul_comm (n - 1) 2, Nat.mul_assoc, Nat.mul_one]
      have h := offsetBound
      rw [size_tally, offsetLength] at h
      have hn : n - 1 ≤ s := by simp [size_tally] at countBound; omega
      simp only [size_tally, tally_length] at widthBound
      omega
    have multiplySize : size (multiply p) ≤ 2 * s + 1 := by
      change size ((multiply p).1, tally w) ≤ _
      simp only [size_prod, size_tally, tally_length, multiplyLen]
      have h := countBound
      simp only [size_tally, tally_length] at h
      simp only [size_tally, tally_length] at widthBound
      omega
    have repackSize : size (offset p, input p) = size (offset p) + s + 1 :=
      size_prod _
  · change s + ((multiply p).1.length + 1) * size (multiply p).2 +
        size (offset p, input p) + ((cap + 1) * (n + 1) + size (tally n)) + 1 ≤ _
    rw [repackSize]
    change _ ≤ 8 * ((s + cap + 1) * (n + 1) + 1)
    rw [show (s + cap + 1) * (n + 1) = s * (n + 1) + (cap + 1) * (n + 1) by ring]
    have hs : s ≤ s * (n + 1) := Nat.le_mul_of_pos_right s (Nat.succ_pos n)
    have hcap : cap + 1 ≤ (cap + 1) * (n + 1) :=
      Nat.le_mul_of_pos_right (cap + 1) (Nat.succ_pos n)
    omega
  · change max (max (max (s + s) (size (multiply p) + ((multiply p).1.length + 1) * size (multiply p).2 + s))
        (size (offset p, input p) + size (offset p, input p))) (cap + size (tally n)) + 1 ≤ _
    rw [repackSize]
    change _ ≤ 8 * (s + cap + 1 + 1)
    omega

#print axioms compactSlotBlockSchedule_fromDimensions_bounded

/-- A bound on every intermediate descriptor bank in terms of the original
layout. It includes the prefix and exponent tallies stored by each row. -/
theorem compactBlockState_size_le (pre w gap suffix count j : ℕ) (hj : j ≤ count) :
    size (compactBlockState pre w gap suffix count j) ≤
      (count + 1) * (2 * (pre + w + gap + suffix + 3 * (count * w)) + 20) := by
  let span := count * w
  let rowCap := 2 * (pre + w + gap + suffix + 3 * span) + 20
  have rowBound : ∀ d ∈ compactSlotBlockSchedule pre w gap suffix count, size d + 1 ≤ rowCap := by
    intro d hd
    simp only [compactSlotBlockSchedule, List.mem_map, List.mem_range] at hd
    obtain ⟨i, hi, rfl⟩ := hd
    have expLe : (count - 1 - i) * w ≤ span :=
      Nat.mul_le_mul_right w (by omega)
    have prefLe : i * w ≤ span := Nat.mul_le_mul_right w hi.le
    have gapLe : (count - 1) * w ≤ span := Nat.mul_le_mul_right w (by omega)
    simp only [size_prod, size_tally, tally_length]
    dsimp only [rowCap]
    omega
  have listBound (xs : List CompactSlotRouteHeader)
      (fit : ∀ d ∈ xs, size d + 1 ≤ rowCap) : size xs ≤ xs.length * rowCap + 1 := by
    induction xs with
    | nil => simp
    | cons d ds ih =>
      have hd := fit d (by simp)
      have hds := ih (fun e he => fit e (List.mem_cons_of_mem d he))
      rw [size_cons, List.length_cons, Nat.succ_mul]
      omega
  let rows := ((compactSlotBlockSchedule pre w gap suffix count).take j).reverse
  have len : rows.length ≤ count := by simp [rows, compactSlotBlockSchedule]
  have hRows := (listBound rows (fun d hd =>
    rowBound d (List.mem_of_mem_take (List.mem_reverse.mp hd)))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right rowCap len) 1)
  have expLe : (count - 1 - j) * w ≤ span :=
    Nat.mul_le_mul_right w (by omega)
  have prefLe : j * w ≤ span := Nat.mul_le_mul_right w hj
  have gapLe : (count - 1) * w ≤ span := Nat.mul_le_mul_right w (by omega)
  change size ((tally w, tally (gap + (count - 1) * w), tally suffix),
    tally (pre + j * w), tally ((count - 1 - j) * w), rows) ≤ (count + 1) * rowCap
  rw [Nat.succ_mul]
  simp only [size_prod, size_tally, tally_length]
  dsimp only [rowCap] at hRows ⊢
  omega

#print axioms compactBlockState_size_le

/-- The unannotated layout parameters from which the compact schedule is built. -/
structure CompactBlockDimensions where
  pre : ℕ
  width : ℕ
  gap : ℕ
  suffix : ℕ
  count : ℕ
  deriving DecidableEq, Repr

/-- A uniform tape-space ceiling for every intermediate state in the compact
schedule, obtained from its dimensions rather than supplied as an assumption. -/
def compactBlockCapacity (d : CompactBlockDimensions) : ℕ :=
  (d.count + 1) * (2 * (d.pre + d.width + d.gap + d.suffix +
    3 * (d.count * d.width)) + 20)

/-- Generate and execute the compact schedule from layout dimensions alone.
This removes the state-capacity witness from the caller-facing interface. -/
theorem compactSlotBlockSchedule_fromDimensions_auto_bounded :
    let I := {d : CompactBlockDimensions // True}
    let input (p : I) := ((tally p.val.count, tally p.val.width),
      (tally p.val.pre, tally p.val.gap, tally p.val.suffix))
    let capacity (p : I) := compactBlockCapacity p.val
    let budget (p : I) := size (input p) + capacity p + 1
    BoundedTask (fun p : I => budget p * (p.val.count + 1))
      (fun p => budget p) (fun p => send (input p))
      (fun p => send (compactSlotBlockSchedule p.val.pre p.val.width p.val.gap
        p.val.suffix p.val.count)) := by
  intro I input capacity budget
  let J := {p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ //
    ∀ j ≤ p.2.2.2.2.1,
      size (compactBlockState p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 j) ≤
        p.2.2.2.2.2}
  let embed (p : I) : J := by
    refine ⟨(p.val.pre, p.val.width, p.val.gap, p.val.suffix, p.val.count,
      compactBlockCapacity p.val), ?_⟩
    intro j hj
    exact compactBlockState_size_le p.val.pre p.val.width p.val.gap p.val.suffix
      p.val.count j hj
  have core := compactSlotBlockSchedule_fromDimensions_bounded
  exact core.on embed

#print axioms compactSlotBlockSchedule_fromDimensions_auto_bounded

private theorem cost_le_map_sum_of_mem {α : Type*} (xs : List α) (f : α → ℕ)
    {a : α} (ha : a ∈ xs) : f a ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    simp only [List.map_cons, List.sum_cons]
    rcases ha with rfl | ha
    · omega
    · have h := ih ha
      omega

/-- From dimensions alone, generate the compact descriptors, expand every
suffix to the concrete routing layouts, and produce the full slot schedule.
The time and space charges are the composed costs of those two tape programs. -/
theorem slotBlockSchedule_fromDimensions_bounded :
    let I := {d : CompactBlockDimensions // True}
    let input (p : I) := ((tally p.val.count, tally p.val.width),
      (tally p.val.pre, tally p.val.gap, tally p.val.suffix))
    let compact (p : I) := compactSlotBlockSchedule p.val.pre p.val.width
      p.val.gap p.val.suffix p.val.count
    let expanded (p : I) := (compact p).map expandCompactSlotRouteHeader
    let totalCost (p : I) := ((compact p).map compactSlotRouteCost).sum
    let generationBudget (p : I) := size (input p) + compactBlockCapacity p.val + 1
    let generationTime (p : I) := generationBudget p * (p.val.count + 1)
    let expansionTime (p : I) := size (compact p) + size (expanded p) +
      ∑ j ∈ Finset.range (compact p).length,
        (((compact p)[j]?.map compactSlotRouteCost).getD 0)
    let expansionSpace (p : I) := size (compact p) + size (expanded p) + totalCost p
    BoundedTask (fun p : I => generationTime p + expansionTime p)
      (fun p => max (generationBudget p) (expansionSpace p))
      (fun p => send (input p))
      (fun p => send (slotBlockSchedule p.val.pre p.val.width p.val.gap
        p.val.suffix p.val.count)) := by
  intro I input compact expanded totalCost generationBudget generationTime expansionTime expansionSpace
  let embed (p : I) :
      {q : List CompactSlotRouteHeader × ℕ //
        ∀ d ∈ q.1, compactSlotRouteCost d ≤ q.2} := by
    refine ⟨(compact p, totalCost p), ?_⟩
    intro d hd
    exact cost_le_map_sum_of_mem (compact p) compactSlotRouteCost hd
  have generate := compactSlotBlockSchedule_fromDimensions_auto_bounded
  have expand := expandCompactSlotRouteSchedule_bounded.on embed
  have combined := generate.compose expand
  refine combined.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  intro p
  apply congrArg send
  simpa only [expanded, compact] using
    (compactSlotBlockSchedule_expand p.val.pre p.val.width p.val.gap p.val.suffix p.val.count)

#print axioms slotBlockSchedule_fromDimensions_bounded

theorem slotBlockSchedule_length (pre w gap suffix count : ℕ) :
    (slotBlockSchedule pre w gap suffix count).length = count := by
  simp [slotBlockSchedule]

theorem slotBlockHeader_valid {A : Type*} (xs : List A) (pre w gap suffix count j : ℕ)
    (wp : 0 < w) (sp : 0 < suffix) (hj : j < count)
    (shape : xs.length = 2 ^ pre * 2 ^ (count * w) * 2 ^ gap * 2 ^ (count * w) * suffix) :
    directSlotStageValid (slotBlockHeader pre w gap suffix count j) xs := by
  unfold slotBlockHeader
  apply slotRouteHeader_input xs _ _ _ _ wp (Nat.mul_pos (by positivity) sp)
  have left : j * w + w + (count - 1 - j) * w = count * w := by
    calc
      _ = (j + 1 + (count - 1 - j)) * w := by ring
      _ = _ := congrArg (· * w) (by omega)
  have right : (count - 1) * w + w = count * w := by
    calc
      _ = (count - 1 + 1) * w := by ring
      _ = _ := congrArg (· * w) (by omega)
  rw [shape]
  simp only [Nat.pow_add]
  have leftPow : 2 ^ (j * w) * 2 ^ w * 2 ^ ((count - 1 - j) * w) = 2 ^ (count * w) := by
    rw [← Nat.pow_add, ← Nat.pow_add, left]
  have rightPow : 2 ^ ((count - 1) * w) * 2 ^ w = 2 ^ (count * w) := by
    rw [← Nat.pow_add, right]
  calc
    2 ^ pre * 2 ^ (count * w) * 2 ^ gap * 2 ^ (count * w) * suffix =
      2 ^ pre * (2 ^ (j * w) * 2 ^ w * 2 ^ ((count - 1 - j) * w)) * 2 ^ gap *
        (2 ^ ((count - 1) * w) * 2 ^ w) * suffix := by rw [leftPow, rightPow]
    _ = _ := by ring

/-- Every scheduled cutoff layout fits the same physical bank, with the same slot width. -/
theorem slotBlockSchedule_valid {A : Type*} (xs : List A) (pre w gap suffix count : ℕ)
    (wp : 0 < w) (sp : 0 < suffix)
    (shape : xs.length = 2 ^ pre * 2 ^ (count * w) * 2 ^ gap * 2 ^ (count * w) * suffix) :
    ∀ d ∈ slotBlockSchedule pre w gap suffix count,
      directSlotStageValid d xs ∧ d.1.length + 1 = w := by
  intro d mem
  obtain ⟨j, inRange, rfl⟩ := List.mem_map.mp mem
  refine ⟨slotBlockHeader_valid xs pre w gap suffix count j wp sp
    (List.mem_range.mp inRange) shape, ?_⟩
  simp only [slotBlockHeader, slotRouteHeader, tally_length]
  omega

#print axioms slotBlockSchedule_valid

/-- Every earlier pair is unaffected by any later pair in the block schedule. -/
theorem slotBlockHeader_spectator (n pre w gap suffix count i j : ℕ)
    (wp : 0 < w) (sp : 0 < suffix) (ij : i < j) (hj : j < count)
    (shape : n = 2 ^ pre * 2 ^ (count * w) * 2 ^ gap * 2 ^ (count * w) * suffix) :
    SwapSpectator (directSlotRoute (slotBlockHeader pre w gap suffix count i) n)
      (directSlotRoute (slotBlockHeader pre w gap suffix count j) n) := by
  let between := (j - i - 1) * w
  let middle := gap + (count - 1 - j + i) * w
  let tail := (count - 1 - j) * w
  have headEq : i * w + w + between = j * w := by
    dsimp [between]
    calc
      _ = (i + 1 + (j - i - 1)) * w := by ring
      _ = _ := congrArg (· * w) (by omega)
  have blockEq : i * w + w + between + w + tail = count * w := by
    rw [headEq]
    dsimp [tail]
    calc
      _ = (j + 1 + (count - 1 - j)) * w := by ring
      _ = _ := congrArg (· * w) (by omega)
  have gapEq : between + w + middle = gap + (count - 1) * w := by
    dsimp [between, middle]
    calc
      _ = gap + ((j - i - 1) + 1 + (count - 1 - j + i)) * w := by ring
      _ = _ := congrArg (fun k => gap + k * w) (by omega)
  have tailEq : between + w + tail = (count - 1 - i) * w := by
    dsimp [between, tail]
    calc
      _ = ((j - i - 1) + 1 + (count - 1 - j)) * w := by ring
      _ = _ := congrArg (· * w) (by omega)
  have split : n = 2 ^ (pre + i * w) * 2 ^ w * 2 ^ between * 2 ^ w * 2 ^ middle *
      2 ^ w * 2 ^ between * 2 ^ w * (2 ^ tail * suffix) := by
    rw [shape]
    simp only [Nat.pow_add]
    have h : 2 ^ (i * w) * 2 ^ w * 2 ^ between * 2 ^ w * 2 ^ tail = 2 ^ (count * w) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, blockEq]
    have m : 2 ^ middle = 2 ^ gap * 2 ^ tail * 2 ^ (i * w) := by
      simp [middle, tail, Nat.add_mul, Nat.pow_add, Nat.mul_assoc]
    rw [m, ← h]
    ring
  have result := slotRouteHeader_crossed_spectator n (pre + i * w) w w between middle
    (2 ^ tail * suffix) wp wp (Nat.mul_pos (by positivity) sp) split
  have prefEq : pre + i * w + w + between = pre + j * w := by omega
  have gapEq' : middle + w + between = gap + (count - 1) * w := by omega
  have sufEq : (2 : ℕ) ^ (between + w) * (2 ^ tail * suffix) =
      2 ^ ((count - 1 - i) * w) * suffix := by rw [← Nat.mul_assoc, ← Nat.pow_add, tailEq]
  rw [gapEq, gapEq', prefEq, sufEq] at result
  exact result

theorem slotBlockSchedule_spectators (n pre w gap suffix count : ℕ)
    (wp : 0 < w) (sp : 0 < suffix)
    (shape : n = 2 ^ pre * 2 ^ (count * w) * 2 ^ gap * 2 ^ (count * w) * suffix) :
    ((slotBlockSchedule pre w gap suffix count).reverse.map (fun d => directSlotRoute d n)).Pairwise
      (fun first later => SwapSpectator later first) := by
  unfold slotBlockSchedule
  rw [List.pairwise_map, ← List.map_reverse, List.pairwise_map, List.pairwise_reverse,
    List.pairwise_iff_getElem]
  simp only [List.length_range, List.getElem_range]
  intro i j _ hj ij
  exact slotBlockHeader_spectator n pre w gap suffix count i j wp sp ij hj shape

#print axioms slotBlockSchedule_spectators

open OAI.Computability.IntegerMultiplication in
/-- Decode one scheduled output at the same dyadic denominator in the forward direction
and at twice the denominator in the inverse direction. -/
theorem signedSpectrumStage_get {K : Type*} [Field K] (two : (2 : K) ≠ 0)
    (inverse : Bool) (p : DirectSlotInput Grid.S) (f : ℕ → Grid.S) (den : K)
    (pre : Fin (2 ^ p.val.1.2.1.1.length))
    (left : Fin (2 ^ (p.val.1.1.length + 1)))
    (gap : Fin (2 ^ p.val.1.2.1.2.length))
    (right : Fin (2 ^ (p.val.1.1.length + 1)))
    (off : Fin p.val.1.2.2.length) :
    let i := slotAddress (p.val.1.1.length + 1) p.val.1.2.1.2.length
      p.val.1.2.2.length pre.val left.val gap.val right.val off.val
    let j := slotAddress (p.val.1.1.length + 1) p.val.1.2.1.2.length
      p.val.1.2.2.length pre.val right.val gap.val left.val off.val
    let values := fun k => (Grid.whole (f k) : K) / den
    p.val.2[i]? = some (f i) → p.val.2[j]? = some (f j) →
      (signedSpectrumStage inverse p.val.1 p.val.2)[i]?.map
        (fun x => (Grid.whole x : K) / (bif inverse then 2 * den else den)) =
        some (bif inverse then swapSpectrumInverse (fun _ => j) values i
          else swapSpectrum (fun _ => j) values i) := by
  dsimp only
  intro input swapped
  rw [signedSpectrumStage_valid, narrowSignedSlotSpectrum,
    directSlotSpectrumScan_get p (narrowSignedSlotEntry inverse) pre left gap right off,
    input, swapped]
  simp only [Option.bind_some, Option.map_some, narrowSignedSlotEntry_value]
  apply congrArg some
  cases inverse
  · simp only [Bool.cond_false, signedSlotSpectrumEntry_value]
    rw [← slotSpectrumEntry_correct _ _ _ _ _ _ _ _ (Nat.succ_pos _) p.property.1]
    generalize (slotSignTag _) = tag
    obtain ⟨a, b⟩ := tag
    cases a <;> cases b <;> simp [slotSpectrumEntry, add_div, sub_div]
  · exact signedInverseSlotSpectrumEntry_value two _ _ _ _ _ _ _ _
      (Nat.succ_pos _) p.property.1 f den

#print axioms signedSpectrumStage_get

open OAI.Computability.IntegerMultiplication in
/-- Decode a bank at its shared denominator, with zeros outside the bank. -/
def decodeSignedSpectrum {K : Type*} [Field K] (xs : List Grid.S) (den : K) (i : ℕ) : K :=
  (xs[i]?.map (fun x => (Grid.whole x : K) / den)).getD 0

open OAI.Computability.IntegerMultiplication in
theorem signedSpectrumStage_decode {K : Type*} [Field K] (two : (2 : K) ≠ 0)
    (inverse : Bool) (p : DirectSlotInput Grid.S) (den : K) :
    let route := directSlotRoute p.val.1 p.val.2.length
    let values := decodeSignedSpectrum p.val.2 den
    decodeSignedSpectrum (signedSpectrumStage inverse p.val.1 p.val.2)
      (bif inverse then 2 * den else den) =
      (bif inverse then swapSpectrumInverse route values else swapSpectrum route values) := by
  dsimp only
  funext i
  by_cases inside : i < p.val.2.length
  · obtain ⟨pre, left, gap, right, off, addr⟩ := directSlotAddress_cover p ⟨i, inside⟩
    change slotAddress _ _ _ _ _ _ _ _ = i at addr
    rw [← addr]
    let f (k : ℕ) : Grid.S := p.val.2[k]?.getD default
    have get (k : ℕ) (bound : k < p.val.2.length) : p.val.2[k]? = some (f k) := by
      simp [f, List.getElem?_eq_getElem bound]
    have h := signedSpectrumStage_get two inverse p f den pre left gap right off
      (get _ (directSlotAddress_lt p pre left gap right off))
      (get _ (directSlotAddress_lt p pre right gap left off))
    unfold decodeSignedSpectrum
    rw [h]
    cases inverse <;>
      simp only [Bool.cond_false, Bool.cond_true, Option.getD_some, swapSpectrum,
        swapSpectrumInverse, directSlotRoute_address p pre left gap right off,
        get _ (directSlotAddress_lt p pre left gap right off),
        get _ (directSlotAddress_lt p pre right gap left off), Option.map_some]
  · have outside := Nat.le_of_not_gt inside
    have len : (signedSpectrumStage inverse p.val.1 p.val.2).length = p.val.2.length :=
      (congrArg List.length (signedSpectrumStage_valid inverse p)).trans
        (narrowSignedSlotSpectrum_length inverse p)
    have output : (signedSpectrumStage inverse p.val.1 p.val.2)[i]? = none :=
      List.getElem?_eq_none (by simpa only [len] using outside)
    cases inverse <;> simp [decodeSignedSpectrum, output, directSlotRoute_outside _ _ _ outside,
      List.getElem?_eq_none outside, swapSpectrum, swapSpectrumInverse]

#print axioms signedSpectrumStage_decode

open OAI.Computability.IntegerMultiplication in
/-- A supplied schedule refines the same sequence of spectral operators on decoded banks. -/
theorem signedSpectrumStages_decode {K : Type*} [Field K] (two : (2 : K) ≠ 0)
    (inverse : Bool) (ds : List (Tally × SeparatedBitHeader)) (xs : List Grid.S) (den : K)
    (valid : ∀ d ∈ ds, directSlotStageValid d xs) :
    decodeSignedSpectrum (runStages (signedSpectrumStage inverse) ds xs)
      (bif inverse then 2 ^ ds.length * den else den) =
      runStages (fun d =>
        let route := directSlotRoute d xs.length
        bif inverse then swapSpectrumInverse route else swapSpectrum route)
        ds (decodeSignedSpectrum xs den) := by
  induction ds generalizing xs den with
  | nil => cases inverse <;> simp [runStages]
  | cons d ds ih =>
    let p : DirectSlotInput Grid.S := ⟨(d, xs), valid d (by simp)⟩
    let ys := signedSpectrumStage inverse d xs
    have len : ys.length = xs.length :=
      (congrArg List.length (signedSpectrumStage_valid inverse p)).trans
        (narrowSignedSlotSpectrum_length inverse p)
    have tail : ∀ e ∈ ds, directSlotStageValid e ys := fun e mem => by
      have layout := valid e (List.mem_cons_of_mem d mem)
      simpa only [directSlotStageValid, len] using layout
    have dec := signedSpectrumStage_decode two inverse p den
    change decodeSignedSpectrum ys (bif inverse then 2 * den else den) = _ at dec
    have factor : (bif inverse then (2 : K) ^ (d :: ds).length * den else den) =
        (bif inverse then 2 ^ ds.length * (bif inverse then 2 * den else den)
          else (bif inverse then 2 * den else den)) := by
      cases inverse <;> simp [pow_succ, mul_assoc]
    rw [runStages, runStages, factor]
    change decodeSignedSpectrum (runStages (signedSpectrumStage inverse) ds ys) _ = _
    rw [ih ys _ tail, len, dec]
    cases inverse <;> rfl

#print axioms signedSpectrumStages_decode

open OAI.Computability.IntegerMultiplication in
/-- A valid schedule adds one magnitude bit per pass and preserves the bank's entry count. -/
theorem signedSpectrumStages_shape (inverse : Bool)
    (ds : List (Tally × SeparatedBitHeader)) (xs : List Grid.S) (width : ℕ)
    (uniform : ∀ x ∈ xs, x.2.length = width)
    (valid : ∀ d ∈ ds, directSlotStageValid d xs) :
    (runStages (signedSpectrumStage inverse) ds xs).length = xs.length ∧
    ∀ x ∈ runStages (signedSpectrumStage inverse) ds xs, x.2.length = width + ds.length := by
  induction ds generalizing xs width with
  | nil => simpa [runStages] using uniform
  | cons d ds ih =>
    let p : DirectSlotInput Grid.S := ⟨(d, xs), valid d (by simp)⟩
    have step : signedSpectrumStage inverse d xs = narrowSignedSlotSpectrum inverse p :=
      signedSpectrumStage_valid inverse p
    have len : (narrowSignedSlotSpectrum inverse p).length = xs.length :=
      narrowSignedSlotSpectrum_length inverse p
    rw [runStages, step]
    obtain ⟨length, widths⟩ := ih _ (width + 1)
      (narrowSignedSlotSpectrum_uniform inverse p width uniform) (fun e mem => by
        have layout := valid e (List.mem_cons_of_mem d mem)
        simpa only [directSlotStageValid, len] using layout)
    refine ⟨length.trans len, fun x mem => (widths x mem).trans ?_⟩
    simp only [List.length_cons]
    omega

#print axioms signedSpectrumStage_whole
#print axioms signedSpectrumStages_shape

private theorem runStages_spectral_append {D A : Type*} (step : D → A → A)
    (ds es : List D) (x : A) :
    runStages step (ds ++ es) x = runStages step es (runStages step ds x) := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih => exact ih (step d x)

open OAI.Computability.IntegerMultiplication in
/-- Undo a forward tape schedule with inverse passes in reverse order.
The returned bank represents the original values with a larger common denominator. -/
theorem signedSpectrumStages_roundTrip {K : Type*} [Field K] (two : (2 : K) ≠ 0)
    (ds : List (Tally × SeparatedBitHeader)) (xs : List Grid.S) (width : ℕ) (den : K)
    (uniform : ∀ x ∈ xs, x.2.length = width)
    (valid : ∀ d ∈ ds, directSlotStageValid d xs) :
    decodeSignedSpectrum
        (runStages (signedSpectrumStage true) ds.reverse
          (runStages (signedSpectrumStage false) ds xs)) (2 ^ ds.length * den) =
      decodeSignedSpectrum xs den := by
  let ys := runStages (signedSpectrumStage false) ds xs
  have len : ys.length = xs.length :=
    (signedSpectrumStages_shape false ds xs width uniform valid).1
  have back : ∀ d ∈ ds.reverse, directSlotStageValid d ys := fun d mem => by
    have h := valid d (List.mem_reverse.mp mem)
    simpa only [directSlotStageValid, len] using h
  have forward := signedSpectrumStages_decode two false ds xs den valid
  have backward := signedSpectrumStages_decode two true ds.reverse ys den back
  simp only [Bool.cond_false] at forward
  simp only [Bool.cond_true, List.length_reverse, len] at backward
  change decodeSignedSpectrum (runStages (signedSpectrumStage true) ds.reverse ys)
    (2 ^ ds.length * den) = _
  rw [backward, forward]
  let route (d : Tally × SeparatedBitHeader) := directSlotRoute d xs.length
  change runStages (fun d => swapSpectrumInverse (route d)) ds.reverse
    (runStages (fun d => swapSpectrum (route d)) ds (decodeSignedSpectrum xs den)) = _
  have cancel (es : List (Tally × SeparatedBitHeader)) (f : ℕ → K)
      (ok : ∀ d ∈ es, Function.Involutive (route d)) :
      runStages (fun d => swapSpectrumInverse (route d)) es.reverse
        (runStages (fun d => swapSpectrum (route d)) es f) = f := by
    induction es generalizing f with
    | nil => rfl
    | cons d es ih =>
      rw [List.reverse_cons, runStages_spectral_append]
      change swapSpectrumInverse (route d)
        (runStages (fun d => swapSpectrumInverse (route d)) es.reverse
          (runStages (fun d => swapSpectrum (route d)) es (swapSpectrum (route d) f))) = f
      rw [ih _ (fun e mem => ok e (List.mem_cons_of_mem d mem))]
      exact swapSpectrum_inverse_apply _ (ok d (by simp)) two f
  exact cancel ds _ (fun d mem =>
    directSlotRoute_involutive (⟨(d, xs), valid d mem⟩ : DirectSlotInput Grid.S))

#print axioms signedSpectrumStages_roundTrip

private theorem runStages_swapSpectrum {K : Type*} [Field K] {D : Type*}
    (route : D → ℕ → ℕ) (ds : List D) (f : ℕ → K) :
    runStages (fun d => swapSpectrum (route d)) ds f =
      simultaneousSwapSpectrum (ds.reverse.map route) f := by
  have snoc (rs : List (ℕ → ℕ)) (r : ℕ → ℕ) (g : ℕ → K) :
      simultaneousSwapSpectrum (rs ++ [r]) g =
        simultaneousSwapSpectrum rs (swapSpectrum r g) := by
    induction rs with
    | nil => rfl
    | cons s rs ih => simp only [List.cons_append, simultaneousSwapSpectrum, ih]
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih =>
    rw [runStages, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, snoc, ih]

private theorem runStages_swapSpectrumInverse {K : Type*} [Field K] {D : Type*}
    (route : D → ℕ → ℕ) (ds : List D) (f : ℕ → K) :
    runStages (fun d => swapSpectrumInverse (route d)) ds f =
      simultaneousSwapSpectrumInverse (ds.map route) f := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih =>
    simp only [runStages, List.map_cons, simultaneousSwapSpectrumInverse, ih]

open OAI.Computability.IntegerMultiplication in
/-- If the pointwise predictor and sparse correction have been assembled on a bank,
the inverse cutoff schedule decodes it as the composed slot permutation. -/
theorem signedSpectrumStages_sparseRepair {K : Type*} [Field K] (two : (2 : K) ≠ 0)
    (ds : List (Tally × SeparatedBitHeader)) (xs repaired : List Grid.S) (den repairedDen : K)
    (sizeEq : repaired.length = xs.length)
    (valid : ∀ d ∈ ds, directSlotStageValid d xs)
    (prediction correction : ℕ → K) (bad : ℕ → Prop) [DecidablePred bad] :
    let swaps := ds.reverse.map (fun d => directSlotRoute d xs.length)
    let f := decodeSignedSpectrum xs den
    let spectrum := decodeSignedSpectrum (runStages (signedSpectrumStage false) ds xs) den
    swaps.Pairwise (fun first later => SwapSpectator later first) →
    (∀ i, ¬bad i → prediction i = swapSignProduct swaps i) →
    (∀ i, bad i → correction i = (swapSignProduct swaps i - prediction i) * spectrum i) →
    (∀ i, decodeSignedSpectrum repaired repairedDen i =
      prediction i * spectrum i + if bad i then correction i else 0) →
    decodeSignedSpectrum (runStages (signedSpectrumStage true) ds.reverse repaired)
      (2 ^ ds.length * repairedDen) = applySwapList swaps f := by
  dsimp only
  intro spectators good fixes assembled
  have back : ∀ d ∈ ds.reverse, directSlotStageValid d repaired := fun d mem => by
    have h := valid d (List.mem_reverse.mp mem)
    simpa only [directSlotStageValid, sizeEq] using h
  have forward := signedSpectrumStages_decode two false ds xs den valid
  simp only [Bool.cond_false, runStages_swapSpectrum] at forward
  have backward := signedSpectrumStages_decode two true ds.reverse repaired repairedDen back
  simp only [Bool.cond_true, List.length_reverse, sizeEq, runStages_swapSpectrumInverse] at backward
  rw [backward, funext assembled, forward]
  apply simultaneousSwapSpectrum_sparseRepair _ _ spectators two _ _ _ bad good
  · simpa only [forward] using fixes
  · intro s mem
    obtain ⟨d, inRev, rfl⟩ := List.mem_map.mp mem
    exact directSlotRoute_involutive (⟨(d, xs), valid d (List.mem_reverse.mp inRev)⟩ :
      DirectSlotInput Grid.S)

#print axioms signedSpectrumStages_sparseRepair

open OAI.Computability.IntegerMultiplication in
def addMaskedSpectrumCorrection (p : Grid.S × (Bool × Grid.S)) : Grid.S :=
  narrowSignedSlotEntry false ((false, p.2.1), p.1, p.2.2)

open OAI.Computability.IntegerMultiplication in
def assembleSpectrumRepair (p : List Grid.S × List (Bool × Grid.S)) : List Grid.S :=
  (p.1.zip p.2).map addMaskedSpectrumCorrection

open OAI.Computability.IntegerMultiplication in
/-- Merge two aligned numerator streams with the same denominator in one linear pass. -/
theorem assembleSpectrumRepair_bounded :
    let I := {p : List Grid.S × List (Bool × Grid.S) // p.1.length = p.2.length}
    BoundedTask (fun p : I => size p.val) (fun p => size p.val)
      (fun p => send p.val) (fun p => send (assembleSpectrumRepair p.val)) := by
  intro I
  have entry : Easy addMaskedSpectrumCorrection := by
    exact (show Easy (fun p : Grid.S × (Bool × Grid.S) =>
      ((false, p.2.1), p.1, p.2.2)) by fun_prop).compose (easy_narrowSignedSlotEntry false)
  have scan := BoundedTask.of_time (entry.mapping.on (fun p : I => p.val.1.zip p.val.2))
  refine ((BoundedTask.of_time (zip_spec.on (fun p : I => p))).compose scan).bound 4 4 ?_ ?_
  all_goals
    intro p
    have cap : size (p.val.1.zip p.val.2) ≤ size p.val := by
      rw [size_prod]
      exact (size_zip_le p.val.1 p.val.2).trans (Nat.le_succ _)
  · change size p.val + size (p.val.1.zip p.val.2) + 1 ≤ _
    omega
  · change max (size p.val + size p.val)
      (size (p.val.1.zip p.val.2) + size (p.val.1.zip p.val.2)) + 1 ≤ _
    omega

open OAI.Computability.IntegerMultiplication in
theorem assembleSpectrumRepair_decode {K : Type*} [Field K]
    (base : List Grid.S) (patches : List (Bool × Grid.S)) (den : K)
    (aligned : base.length = patches.length) :
    decodeSignedSpectrum (assembleSpectrumRepair (base, patches)) den =
      fun i => decodeSignedSpectrum base den i +
        (patches[i]?.map (fun p => bif p.1 then (Grid.whole p.2 : K) / den else 0)).getD 0 := by
  funext i
  unfold decodeSignedSpectrum assembleSpectrumRepair
  dsimp only
  rw [List.getElem?_map, List.zip, List.getElem?_zipWith']
  by_cases inRange : i < base.length
  · have patch : i < patches.length := aligned ▸ inRange
    rw [List.getElem?_eq_getElem inRange, List.getElem?_eq_getElem patch]
    cases flag : patches[i].1 <;>
      simp [addMaskedSpectrumCorrection, narrowSignedSlotEntry_value, signedSlotSpectrumEntry,
        flag, Grid.plus_v, add_div]
  · have patch : patches.length ≤ i := aligned ▸ Nat.le_of_not_gt inRange
    simp [List.getElem?_eq_none (Nat.le_of_not_gt inRange), List.getElem?_eq_none patch]

#print axioms assembleSpectrumRepair_bounded
#print axioms assembleSpectrumRepair_decode

open OAI.Computability.IntegerMultiplication in
theorem assembleSpectrumRepair_shape
    (base : List Grid.S) (patches : List (Bool × Grid.S)) (width : ℕ)
    (aligned : base.length = patches.length)
    (baseWidth : ∀ x ∈ base, x.2.length = width)
    (patchWidth : ∀ x ∈ patches, x.2.2.length = width) :
    (assembleSpectrumRepair (base, patches)).length = base.length ∧
    ∀ x ∈ assembleSpectrumRepair (base, patches), x.2.length = width + 1 := by
  constructor
  · simp [assembleSpectrumRepair, List.length_zip, ← aligned]
  · intro x mem
    obtain ⟨⟨v, tag, delta⟩, paired, rfl⟩ := List.mem_map.mp mem
    obtain ⟨hv, hd⟩ := List.of_mem_zip paired
    rw [addMaskedSpectrumCorrection, narrowSignedSlotEntry_length,
      baseWidth v hv, patchWidth (tag, delta) hd, max_self]

open OAI.Computability.IntegerMultiplication in
theorem assembleSpectrumRepair_then_inverse {K : Type*} [Field K] (two : (2 : K) ≠ 0)
    (ds : List (Tally × SeparatedBitHeader)) (xs base : List Grid.S)
    (patches : List (Bool × Grid.S)) (den repairedDen : K)
    (baseLen : base.length = xs.length) (aligned : base.length = patches.length)
    (valid : ∀ d ∈ ds, directSlotStageValid d xs)
    (prediction correction : ℕ → K) (bad : ℕ → Prop) [DecidablePred bad] :
    let swaps := ds.reverse.map (fun d => directSlotRoute d xs.length)
    let spectrum := decodeSignedSpectrum (runStages (signedSpectrumStage false) ds xs) den
    swaps.Pairwise (fun first later => SwapSpectator later first) →
    (∀ i, ¬bad i → prediction i = swapSignProduct swaps i) →
    (∀ i, bad i → correction i = (swapSignProduct swaps i - prediction i) * spectrum i) →
    (∀ i, decodeSignedSpectrum base repairedDen i = prediction i * spectrum i) →
    (∀ i, (patches[i]?.map
      (fun p => bif p.1 then (Grid.whole p.2 : K) / repairedDen else 0)).getD 0 =
        if bad i then correction i else 0) →
    decodeSignedSpectrum
      (runStages (signedSpectrumStage true) ds.reverse (assembleSpectrumRepair (base, patches)))
      (2 ^ ds.length * repairedDen) = applySwapList swaps (decodeSignedSpectrum xs den) := by
  dsimp only
  intro spectators good fixes predicted masked
  have len : (assembleSpectrumRepair (base, patches)).length = xs.length := by
    simpa [assembleSpectrumRepair, List.length_zip, ← aligned] using baseLen
  apply signedSpectrumStages_sparseRepair two ds xs _ den repairedDen len valid
    prediction correction bad spectators good fixes
  intro i
  simpa only [assembleSpectrumRepair_decode base patches repairedDen aligned, predicted i, masked i]

#print axioms assembleSpectrumRepair_shape
#print axioms assembleSpectrumRepair_then_inverse

open OAI.Computability.IntegerMultiplication in
def signedSpectrumScheduleVolume (ds : List (Tally × SeparatedBitHeader)) (xs : List Grid.S) : ℕ :=
  size xs + 2 * xs.length * ds.length

open OAI.Computability.IntegerMultiplication in
/-- Execute supplied cutoff layouts at a fixed direction, reusing workspace.
The largest bank is charged once in space, and once per descriptor in time. -/
theorem signedSpectrumStages_bounded (inverse : Bool) :
    let D := Tally × SeparatedBitHeader
    let I := {p : ℕ × List D × List Grid.S //
      0 < p.1 ∧ (∃ width, ∀ x ∈ p.2.2, x.2.length = width) ∧
        ∀ d ∈ p.2.1, directSlotStageValid d p.2.2 ∧ d.1.length + 1 ≤ p.1}
    BoundedTask (fun p : I =>
      ((signedSpectrumScheduleVolume p.val.2.1 p.val.2.2 + 1) * p.val.1 + 1) *
        p.val.2.1.length + size p.val.2.1)
      (fun p => signedSpectrumScheduleVolume p.val.2.1 p.val.2.2 + size p.val.2.1)
      (fun p => send p.val.2)
      (fun p => send (runStages (signedSpectrumStage inverse) p.val.2.1 p.val.2.2)) := by
  intro D I
  let ok (_ : Unit) := directSlotStageValid (A := Grid.S)
  let step := signedSpectrumStage inverse
  let time (_ : Unit) (d : D) (xs : List Grid.S) := (size xs + 1) * (d.1.length + 1)
  let space (_ : Unit) (_ : D) (xs : List Grid.S) := size xs
  let J := {p : Unit × D × List Grid.S // ok p.1 p.2.1 p.2.2}
  have one : BoundedTask (fun p : J => time p.val.1 p.val.2.1 p.val.2.2)
      (fun p => space p.val.1 p.val.2.1 p.val.2.2) (fun p => send p.val.2)
      (fun p => send (step p.val.2.1 p.val.2.2)) := by
    let input (p : J) : DirectSlotInput Grid.S := ⟨p.val.2, p.property⟩
    apply ((narrowSignedSlotSpectrum_bounded inverse).on input).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    intro p
    exact congrArg send (signedSpectrumStage_valid inverse (input p)).symm
  have invariant (ds : List D) (xs : List Grid.S) (w width : ℕ) (pos : 0 < w)
      (uniform : ∀ x ∈ xs, x.2.length = width)
      (valid : ∀ d ∈ ds, ok () d xs ∧ d.1.length + 1 ≤ w) :
      let cap := signedSpectrumScheduleVolume ds xs
      ValidStages (ok ()) step ds xs ∧ StageBudget (space ()) cap step ds xs ∧
        StageBudget (time ()) ((cap + 1) * w) step ds xs := by
    induction ds generalizing xs width with
    | nil =>
      change True ∧ size xs ≤ signedSpectrumScheduleVolume [] xs ∧
        size xs ≤ (signedSpectrumScheduleVolume [] xs + 1) * w
      simp only [signedSpectrumScheduleVolume, List.length_nil, Nat.mul_zero, Nat.add_zero,
        le_refl, true_and]
      exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ pos)
    | cons d ds ih =>
      have h := valid d (by simp)
      let p : DirectSlotInput Grid.S := ⟨(d, xs), h.1⟩
      have stepEq : step d xs = narrowSignedSlotSpectrum inverse p :=
        signedSpectrumStage_valid inverse p
      have len : (step d xs).length = xs.length :=
        stepEq ▸ narrowSignedSlotSpectrum_length inverse p
      have grown : size (step d xs) = size xs + 2 * xs.length := by
        rw [stepEq]
        exact narrowSignedSlotSpectrum_size inverse p width uniform
      have capEq : signedSpectrumScheduleVolume ds (step d xs) =
          signedSpectrumScheduleVolume (d :: ds) xs := by
        simp only [signedSpectrumScheduleVolume, grown, len, List.length_cons, Nat.mul_succ]
        omega
      have tail := ih (step d xs) (width + 1) (stepEq ▸
        narrowSignedSlotSpectrum_uniform inverse p width uniform) (fun e mem => by
          obtain ⟨layout, bound⟩ := valid e (List.mem_cons_of_mem d mem)
          exact ⟨by simpa only [ok, directSlotStageValid, len] using layout, bound⟩)
      dsimp only at tail
      rw [capEq] at tail
      let cap := signedSpectrumScheduleVolume (d :: ds) xs
      have funded : size xs ≤ cap := Nat.le_add_right _ _
      have localTime : time () d xs ≤ (cap + 1) * w :=
        Nat.mul_le_mul (Nat.succ_le_succ funded) h.2
      have bank : size xs ≤ (cap + 1) * w :=
        funded.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ pos))
      exact ⟨⟨h.1, tail.1⟩,
        ⟨funded, (funded.trans (Nat.le_add_right _ _)).trans (Nat.le_succ _), tail.2.1⟩,
        ⟨bank, (localTime.trans (Nat.le_add_right _ _)).trans (Nat.le_succ _), tail.2.2⟩⟩
  exact (runStages_bounded_separate ok step time space one).on (fun p : I =>
    ⟨((), (signedSpectrumScheduleVolume p.val.2.1 p.val.2.2 + 1) * p.val.1,
        signedSpectrumScheduleVolume p.val.2.1 p.val.2.2, p.val.2), by
      obtain ⟨width, uniform⟩ := p.property.2.1
      exact invariant _ _ _ width p.property.1 uniform p.property.2.2⟩)

#print axioms signedSpectrumStages_bounded

open OAI.Computability.IntegerMultiplication in
/-- Generate a complete slot-block schedule from dimensions while retaining the
uniform-width data bank, then execute all signed spectral stages on that bank.
The generated concrete layouts are checked against the bank shape before the
bounded stage machine is instantiated. Inverting a pipeline reverses the layout order. -/
theorem generatedSlotBlockSpectrum_bounded (inverse : Bool) :
    let I := {p : CompactBlockDimensions × List Grid.S //
      0 < p.1.width ∧ 0 < p.1.suffix ∧
      (∃ rowWidth, ∀ x ∈ p.2, x.2.length = rowWidth) ∧
      p.2.length = 2 ^ p.1.pre * 2 ^ (p.1.count * p.1.width) *
        2 ^ p.1.gap * 2 ^ (p.1.count * p.1.width) * p.1.suffix}
    let dimHeader (p : I) := ((tally p.val.1.count, tally p.val.1.width),
      (tally p.val.1.pre, tally p.val.1.gap, tally p.val.1.suffix))
    let compact (p : I) := compactSlotBlockSchedule p.val.1.pre p.val.1.width
      p.val.1.gap p.val.1.suffix p.val.1.count
    let forward (p : I) := slotBlockSchedule p.val.1.pre p.val.1.width
      p.val.1.gap p.val.1.suffix p.val.1.count
    let schedule (p : I) := if inverse then (forward p).reverse else forward p
    let expanded (p : I) := (compact p).map expandCompactSlotRouteHeader
    let totalCost (p : I) := ((compact p).map compactSlotRouteCost).sum
    let generationBudget (p : I) := size (dimHeader p) + compactBlockCapacity p.val.1 + 1
    let generationTime (p : I) := generationBudget p * (p.val.1.count + 1) +
      size (compact p) + size (expanded p) +
      ∑ j ∈ Finset.range (compact p).length,
        (((compact p)[j]?.map compactSlotRouteCost).getD 0)
    let generationSpace (p : I) := max (generationBudget p)
      (size (compact p) + size (expanded p) + totalCost p)
    let parked (p : I) := p.val.2
    let stageVolume (p : I) := signedSpectrumScheduleVolume (schedule p) p.val.2
    let stageTime (p : I) := ((stageVolume p + 1) * p.val.1.width + 1) *
      (schedule p).length + size (schedule p)
    let stageSpace (p : I) := stageVolume p + size (schedule p)
    let orderCost (p : I) := size (forward p, parked p)
    BoundedTask (fun p : I => generationTime p + orderCost p + stageTime p)
      (fun p => max (max (generationSpace p + size (parked p))
        (orderCost p + orderCost p)) (stageSpace p))
      (fun p => send (dimHeader p, parked p))
      (fun p => send (runStages (signedSpectrumStage inverse) (schedule p) p.val.2)) := by
  intro I dimHeader compact forward schedule expanded totalCost generationBudget generationTime
    generationSpace parked stageVolume stageTime stageSpace orderCost
  let dimensions (p : I) : {d : CompactBlockDimensions // True} :=
    ⟨p.val.1, trivial⟩
  let generate := slotBlockSchedule_fromDimensions_bounded.on dimensions
  let generateAndPark := boundedTask_left generate (fun p : I => send (parked p))
  have first : BoundedTask (fun p : I => generationTime p)
      (fun p : I => generationSpace p + size (parked p))
      (fun p => send (dimHeader p, parked p))
      (fun p => send (forward p, parked p)) := by
    refine generateAndPark.conform ?_ ?_ ?_ ?_
    · intro p
      simp [generateAndPark, generate, dimensions, generationTime, generationBudget,
        compact, expanded, totalCost, dimHeader] <;> omega
    · intro p
      simp [generateAndPark, generate, dimensions, generationSpace, generationBudget,
        compact, expanded, totalCost, dimHeader,
        show (send (parked p)).count = size (parked p) from rfl]
    · intro p
      simp [send_prod, dimensions, dimHeader, parked]
    · intro p
      simp [send_prod, forward, dimensions]
  let reorder (q : List (Tally × SeparatedBitHeader) × List Grid.S) :=
    (if inverse then q.1.reverse else q.1, q.2)
  have easyOrder : Easy reorder := by
    cases inverse
    · exact Easy.identity
    · exact (Easy.fst.compose Easy.reverse).pair Easy.snd
  have ordered : BoundedTask (fun p : I => orderCost p)
      (fun p => orderCost p + orderCost p)
      (fun p => send (forward p, parked p)) (fun p => send (schedule p, parked p)) :=
    BoundedTask.of_time (easyOrder.on (fun p : I => (forward p, parked p)))
  let stageFamily := {q : ℕ × List (Tally × SeparatedBitHeader) × List Grid.S //
    0 < q.1 ∧ (∃ rowWidth, ∀ x ∈ q.2.2, x.2.length = rowWidth) ∧
      ∀ d ∈ q.2.1, directSlotStageValid d q.2.2 ∧ d.1.length + 1 ≤ q.1}
  let embedStage (p : I) : stageFamily := by
    refine ⟨(p.val.1.width, schedule p, p.val.2), ?_⟩
    obtain ⟨hw, hs, ⟨rowWidth, hrows⟩, hshape⟩ := p.property
    refine ⟨hw, ⟨rowWidth, hrows⟩, ?_⟩
    intro d hd
    have hm : d ∈ forward p := by
      cases inverse <;> simpa [schedule, List.mem_reverse] using hd
    obtain ⟨valid, widthEq⟩ := slotBlockSchedule_valid p.val.2 p.val.1.pre
      p.val.1.width p.val.1.gap p.val.1.suffix p.val.1.count hw hs hshape d hm
    exact ⟨valid, by simpa [slotBlockHeader] using widthEq.le⟩
  have execute := (signedSpectrumStages_bounded inverse).on embedStage
  have second : BoundedTask (fun p : I => stageTime p) (fun p : I => stageSpace p)
      (fun p => send (schedule p, p.val.2))
      (fun p => send (runStages (signedSpectrumStage inverse) (schedule p) p.val.2)) := by
    exact execute.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  exact (first.compose ordered).compose second

#print axioms generatedSlotBlockSpectrum_bounded

open OAI.Computability.IntegerMultiplication in
/-- The dimension-generated inverse used by the machine cancels its generated
forward transform, with the denominator determined by the number of slots. -/
theorem generatedSlotBlockSpectrum_roundTrip {K : Type*} [Field K] (two : (2 : K) ≠ 0)
    (d : CompactBlockDimensions) (xs : List Grid.S) (width : ℕ) (den : K)
    (wp : 0 < d.width) (sp : 0 < d.suffix)
    (uniform : ∀ x ∈ xs, x.2.length = width)
    (shape : xs.length = 2 ^ d.pre * 2 ^ (d.count * d.width) * 2 ^ d.gap *
      2 ^ (d.count * d.width) * d.suffix) :
    let ds := slotBlockSchedule d.pre d.width d.gap d.suffix d.count
    decodeSignedSpectrum (runStages (signedSpectrumStage true) ds.reverse
      (runStages (signedSpectrumStage false) ds xs)) (2 ^ d.count * den) =
      decodeSignedSpectrum xs den := by
  intro ds
  have valid : ∀ z ∈ ds, directSlotStageValid z xs := fun z mem =>
    (slotBlockSchedule_valid xs d.pre d.width d.gap d.suffix d.count wp sp shape z mem).1
  simpa only [ds, slotBlockSchedule_length] using
    signedSpectrumStages_roundTrip two ds xs width den uniform valid

#print axioms generatedSlotBlockSpectrum_roundTrip

open OAI.Computability.IntegerMultiplication in
/-- Merge predicted and correction numerators, then run the supplied inverse layouts.
The width ceiling and uniform-width witnesses are used only for the resource bounds. -/
theorem assembleSpectrumRepair_inverse_bounded :
    let D := Tally × SeparatedBitHeader
    let B := List Grid.S × List (Bool × Grid.S)
    let I := {p : ℕ × B × List D //
      0 < p.1 ∧ p.2.1.1.length = p.2.1.2.length ∧
      (∃ width, (∀ x ∈ p.2.1.1, x.2.length = width) ∧
        ∀ x ∈ p.2.1.2, x.2.2.length = width) ∧
      ∀ d ∈ p.2.2, directSlotStageValid d p.2.1.1 ∧ d.1.length + 1 ≤ p.1}
    let bank (p : I) := assembleSpectrumRepair p.val.2.1
    let volume (p : I) := signedSpectrumScheduleVolume p.val.2.2 (bank p)
    BoundedTask (fun p : I => size p.val.2.1 + size p.val.2.2 +
        volume p + ((volume p + 1) * p.val.1 + 1) * p.val.2.2.length)
      (fun p => size p.val.2.1 + size p.val.2.2 + volume p)
      (fun p => send p.val.2)
      (fun p => send (runStages (signedSpectrumStage true) p.val.2.2 (bank p))) := by
  intro D B I bank volume
  let flip (s : List Grid.S × List D) := (s.2, s.1)
  have flipEasy : Easy flip := by unfold flip; fun_prop
  have merge := boundedTask_left
    (assembleSpectrumRepair_bounded.on (fun p : I => ⟨p.val.2.1, p.property.2.1⟩))
    (fun p => send p.val.2.2)
  have reorder := BoundedTask.of_time (flipEasy.on (fun p : I => (bank p, p.val.2.2)))
  have inverse := (signedSpectrumStages_bounded true).on (fun p : I =>
    ⟨(p.val.1, p.val.2.2, bank p), by
      obtain ⟨width, baseWidth, patchWidth⟩ := p.property.2.2.1
      obtain ⟨len, uniform⟩ :=
        assembleSpectrumRepair_shape _ _ width p.property.2.1 baseWidth patchWidth
      refine ⟨p.property.1, ⟨width + 1, uniform⟩, fun d mem => ?_⟩
      obtain ⟨layout, cap⟩ := p.property.2.2.2 d mem
      refine ⟨⟨layout.1, ?_⟩, cap⟩
      exact len.trans layout.2⟩)
  have combined := (merge.compose reorder).compose inverse
  refine combined.bound 4 4 ?_ ?_
  all_goals
    intro p
    have fits : size (bank p) ≤ volume p := Nat.le_add_right _ _
  · change size p.val.2.1 + size (bank p, p.val.2.2) +
      (((volume p + 1) * p.val.1 + 1) * p.val.2.2.length + size p.val.2.2) + 1 ≤ _
    simp only [size_prod, Prod.fst, Prod.snd]
    omega
  · change max (max (size p.val.2.1 + size p.val.2.2)
        (size (bank p, p.val.2.2) + size (bank p, p.val.2.2)))
        (volume p + size p.val.2.2) + 1 ≤ _
    simp only [size_prod, Prod.fst, Prod.snd]
    omega

#print axioms assembleSpectrumRepair_inverse_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
