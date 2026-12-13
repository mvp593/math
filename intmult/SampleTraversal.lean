/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import WordHorner
import ChartBatch
import OAI.Computability.NearSquareRoot.BoundedProgramCompile

/-! Bounded serial traversal of a prepared table of interpolation nodes. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

/-- Prefix truncation has a one-scan tape implementation: split at the
unary tally length and discard the suffix. -/
theorem easy_take_list {A : Type*} [Codec A] (n : ℕ) :
    Easy (fun xs : List A => xs.take n) := by
  have prepare : Easy (fun xs : List A => (tally n, xs)) :=
    (Easy.const (tally n)).pair Easy.identity
  have split : Easy (fun xs : List A => cutLists (tally n, xs)) :=
    OAI.Computability.IntegerMultiplication.Code.easy_cut prepare
  have first : Easy (fun xs : List A => (cutLists (tally n, xs)).1) :=
    split.compose Easy.fst
  change Computes size (fun xs : List A => (cutLists (tally n, xs)).1) at first
  change Computes size (fun xs : List A => xs.take n)
  exact first.conform (fun _ => rfl) (fun _ => rfl)
    (fun xs => by simp [cutLists, tally_length])

 /-- Truncation at a unary counter is uniformly easy when the requested prefix
length is part of the input. -/
theorem easy_take_list_variable {A : Type*} [Codec A] :
    Easy (fun p : Tally × List A => (cutLists p).1) := by
  exact (easy_cut Easy.identity).compose Easy.fst

#print axioms easy_take_list_variable

def sharedSampleNodeWordPrefix (p : Tally × Tally) : List Word :=
  (scalingRunWords p.1.length).take p.2.length

private theorem easy_clipSharedSampleWords :
    Easy (fun p : List Word × Tally =>
      (cutLists (p.2, p.1)).1) := by
  have reorder : Easy (fun p : List Word × Tally => (p.2, p.1)) := Easy.exchange
  exact reorder.compose (easy_take_list_variable (A := Word))

/-- A single composed machine enumerates the power-of-two node candidates
and clips them using the supplied tally. The output is exactly the prefix
used by the interpolation table. -/
theorem sharedSampleNodeWordPrefix_computes :
    Computes
      (fun p : Tally × Tally =>
        12 * (p.1.length + 1) * 2 ^ p.1.length +
          size (scalingRunWords p.1.length, p.2))
      sharedSampleNodeWordPrefix := by
  have enumerate : Computes
      (fun p : Tally × Tally => 12 * (p.1.length + 1) * 2 ^ p.1.length)
      (fun p => (scalingRunWords p.1.length, p.2)) := by
    have pairTask := (scalingRunWords_task.on Prod.fst).left
      (fun p : Tally × Tally => send p.2)
    exact pairTask.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => by simp [send_prod])
  have composed := Computes.comp easy_clipSharedSampleWords enumerate
  refine composed.conform ?_ (fun _ => rfl) ?_
  · intro p
    simp [size_prod]
  · intro p
    simp [sharedSampleNodeWordPrefix, cutLists]

#print axioms easy_take_list_variable
#print axioms sharedSampleNodeWordPrefix_computes

/-- The padded power-of-two node generator has fewer than `4*r`
candidates; truncating it to the required sample prefix is constant-factor
padding for every positive `r`. -/
theorem sharedSampleNodeCandidateCount_lt (r : ℕ) (hr : 0 < r) :
    2 ^ Nat.clog 2 (2 * r) < 4 * r := by
  have hn : 1 < 2 * r := by omega
  have hclog : 0 < Nat.clog 2 (2 * r) := Nat.clog_pos (by decide) hn
  have hpred : 2 ^ (Nat.clog 2 (2 * r) - 1) < 2 * r :=
    Nat.pow_pred_clog_lt_self (by decide) hn
  have hexp : Nat.clog 2 (2 * r) - 1 + 1 = Nat.clog 2 (2 * r) :=
    Nat.sub_add_cancel hclog
  have hpow : 2 ^ Nat.clog 2 (2 * r) =
      2 ^ (Nat.clog 2 (2 * r) - 1) * 2 := by
    calc
      2 ^ Nat.clog 2 (2 * r) =
          2 ^ (Nat.clog 2 (2 * r) - 1 + 1) := by rw [hexp]
      _ = 2 ^ (Nat.clog 2 (2 * r) - 1) * 2 := by rw [Nat.pow_succ]
  rw [hpow]
  calc
    2 ^ (Nat.clog 2 (2 * r) - 1) * 2 < (2 * r) * 2 :=
      Nat.mul_lt_mul_of_pos_right hpred (by decide)
    _ = 4 * r := by omega

#print axioms sharedSampleNodeCandidateCount_lt

/-- Truncating the padded binary-node enumeration leaves exactly the desired
number of entries, with no dependence on whether its height is exact. -/
theorem sharedSampleCandidatePrefix_length (r : ℕ) (hr : 0 < r) :
    ((scalingRunWords (Nat.clog 2 (2 * r))).take (2 * r - 1)).length = 2 * r - 1 := by
  rw [List.length_take, scalingRunWords_length, Nat.min_eq_left]
  have hpow := Nat.le_pow_clog (by decide : 1 < 2) (2 * r)
  omega

#print axioms sharedSampleCandidatePrefix_length

theorem sharedSampleCandidatePrefix_eq_range (r : ℕ) (hr : 0 < r) :
    (scalingRunWords (Nat.clog 2 (2 * r))).take (2 * r - 1) =
      (List.range (2 * r - 1)).map (phrase (Nat.clog 2 (2 * r))) := by
  simp only [scalingRunWords]
  rw [← List.map_take, List.take_range, Nat.min_eq_left]
  have hpow := Nat.le_pow_clog (by decide : 1 < 2) (2 * r)
  omega

#print axioms sharedSampleCandidatePrefix_eq_range

theorem sharedSampleCandidatePrefix_value_lt (r : ℕ) (hr : 0 < r)
    {w : Word}
    (hw : w ∈ (scalingRunWords (Nat.clog 2 (2 * r))).take (2 * r - 1)) :
    value w < 2 * r := by
  rw [sharedSampleCandidatePrefix_eq_range r hr] at hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  have hii : i < 2 * r - 1 := List.mem_range.mp hi
  have hle : 2 * r - 1 ≤ 2 ^ Nat.clog 2 (2 * r) := by
    have hpow := Nat.le_pow_clog (by decide : 1 < 2) (2 * r)
    omega
  have hfit : i < 2 ^ Nat.clog 2 (2 * r) := hii.trans_le hle
  rw [value_phrase hfit]
  omega

#print axioms sharedSampleCandidatePrefix_value_lt

/-- A candidate word carrying its certified range bound. Its tape encoding is
exactly the underlying fixed-width word, so attaching the proof costs no scan. -/
abbrev SharedSampleCandidateWord (r : ℕ) := {w : Word // value w < 2 * r}

instance (r : ℕ) : Codec (SharedSampleCandidateWord r) := ⟨fun w => send w.1⟩

def sharedSampleCandidateWords (r : ℕ) (hr : 0 < r) :
    List (SharedSampleCandidateWord r) :=
  ((scalingRunWords (Nat.clog 2 (2 * r))).take (2 * r - 1)).pmap
    (fun w hw => ⟨w, hw⟩)
    (fun w hw => sharedSampleCandidatePrefix_value_lt r hr hw)

theorem sharedSampleCandidateWords_value (r : ℕ) (hr : 0 < r) :
    (sharedSampleCandidateWords r hr).map Subtype.val =
      (scalingRunWords (Nat.clog 2 (2 * r))).take (2 * r - 1) := by
  unfold sharedSampleCandidateWords
  rw [List.map_pmap]
  rw [List.pmap_eq_map (fun w hw => sharedSampleCandidatePrefix_value_lt r hr hw)]
  simp

#print axioms sharedSampleCandidateWords_value

theorem sharedSampleCandidateWords_computes (r : ℕ) (hr : 0 < r) :
    Computes
      (fun _ : Unit => size (() : Unit) +
        (12 * (Nat.clog 2 (2 * r) + 1) * 2 ^ Nat.clog 2 (2 * r) +
          size (scalingRunWords (Nat.clog 2 (2 * r)), tally (2 * r - 1))))
      (fun _ => sharedSampleCandidateWords r hr) := by
  let args : Unit → Tally × Tally := fun _ =>
    (tally (Nat.clog 2 (2 * r)), tally (2 * r - 1))
  have argsEasy : Easy args := by fun_prop
  have base := Computes.comp sharedSampleNodeWordPrefix_computes argsEasy
  refine base.conform ?_ (fun _ => rfl) ?_
  · intro _
    simp [args, tally_length]
  · intro x
    simp only [Function.comp_apply, args, sharedSampleNodeWordPrefix, tally_length]
    symm
    calc
      send (sharedSampleCandidateWords r hr) =
          send ((sharedSampleCandidateWords r hr).map Subtype.val) := by
        induction sharedSampleCandidateWords r hr with
        | nil => rfl
        | cons a as ih =>
          change Tree.fork (send a.1) (send as) =
            Tree.fork (send a.1) (send (as.map Subtype.val))
          rw [ih]
      _ = send ((scalingRunWords (Nat.clog 2 (2 * r))).take (2 * r - 1)) := by
        rw [sharedSampleCandidateWords_value]

#print axioms sharedSampleCandidateWords_computes

theorem sharedSampleCandidatePrefix_values (r : ℕ) (hr : 0 < r) :
    ((scalingRunWords (Nat.clog 2 (2 * r))).take (2 * r - 1)).map value =
      List.range (2 * r - 1) := by
  rw [sharedSampleCandidatePrefix_eq_range r hr]
  simp only [List.map_map, Function.comp_def]
  calc
    List.map (fun j => value (phrase (Nat.clog 2 (2 * r)) j))
        (List.range (2 * r - 1)) = List.map id (List.range (2 * r - 1)) := by
      apply List.map_congr_left
      intro j hj
      have hjlt : j < 2 * r := List.mem_range.mp hj |>.trans (by omega)
      have hpow := Nat.le_pow_clog (by decide : 1 < 2) (2 * r)
      rw [value_phrase (hjlt.trans_le hpow)]
      rfl
    _ = List.range (2 * r - 1) := by simp

#print axioms sharedSampleCandidatePrefix_values

def sharedSampleNodeRows_fromCandidates (u r : ℕ) (xs ys : List Word)
    (hr : 0 < r) (hxs : xs.length ≤ r) (hys : ys.length ≤ r)
    (hx : ∀ d ∈ xs, d.length ≤ u) (hy : ∀ d ∈ ys, d.length ≤ u) :
    List (SharedSampleInput u r) :=
  List.pmap (fun (w : Word) (hw : value w < 2 * r) =>
    (⟨(w, xs, ys), hw, hxs, hys, hx, hy⟩ : SharedSampleInput u r))
    ((scalingRunWords (Nat.clog 2 (2 * r))).take (2 * r - 1))
    (fun w hw => sharedSampleCandidatePrefix_value_lt r hr hw)

theorem sharedSampleNodeRows_fromCandidates_length (u r : ℕ) (xs ys : List Word)
    (hr : 0 < r) (hxs : xs.length ≤ r) (hys : ys.length ≤ r)
    (hx : ∀ d ∈ xs, d.length ≤ u) (hy : ∀ d ∈ ys, d.length ≤ u) :
    (sharedSampleNodeRows_fromCandidates u r xs ys hr hxs hys hx hy).length =
      2 * r - 1 := by
  simp [sharedSampleNodeRows_fromCandidates, sharedSampleCandidatePrefix_length r hr]

#print axioms sharedSampleNodeRows_fromCandidates_length

theorem sharedSampleNodeRows_fromCandidates_values (u r : ℕ) (xs ys : List Word)
    (hr : 0 < r) (hxs : xs.length ≤ r) (hys : ys.length ≤ r)
    (hx : ∀ d ∈ xs, d.length ≤ u) (hy : ∀ d ∈ ys, d.length ≤ u) :
    (sharedSampleNodeRows_fromCandidates u r xs ys hr hxs hys hx hy).map
        (fun p => value p.val.1) = List.range (2 * r - 1) := by
  unfold sharedSampleNodeRows_fromCandidates
  rw [List.map_pmap]
  change List.pmap (fun (w : Word) (_ : value w < 2 * r) => value w)
      ((scalingRunWords (Nat.clog 2 (2 * r))).take (2 * r - 1)) _ = _
  rw [List.pmap_eq_map]
  exact sharedSampleCandidatePrefix_values r hr

#print axioms sharedSampleNodeRows_fromCandidates_values

instance (u r : ℕ) : Codec (SharedSampleInput u r) := ⟨fun p => send p.val⟩

def sharedSampleInputDefault {u r : ℕ} (hr : 0 < r) : SharedSampleInput u r := by
  refine ⟨(List.replicate 1 false, [], []), ?_⟩
  simp
  omega

/-- Valid input row for one consecutive interpolation node. The node is stored
in a fixed-width little-endian word; its width is exactly the binary width of
`2*r`. -/
def sharedSampleNodeRow (u r : ℕ) (xs ys : List Word) (j : ℕ)
    (hj : j < 2 * r) (hxs : xs.length ≤ r) (hys : ys.length ≤ r)
    (hx : ∀ d ∈ xs, d.length ≤ u) (hy : ∀ d ∈ ys, d.length ≤ u) :
    SharedSampleInput u r := by
  refine ⟨(phrase (Nat.clog 2 (2 * r)) j, xs, ys), ?_⟩
  refine ⟨?_, hxs, hys, hx, hy⟩
  rw [value_phrase]
  · exact hj
  · exact Nat.lt_of_lt_of_le hj (Nat.le_pow_clog (by decide : 1 < 2) (2 * r))

/-- The fully prepared, ordered table for nodes `0,...,2*r-2`. This is a
mathematical list constructor, not yet a tape-level table-generation program. -/
def sharedSampleNodeRows (u r : ℕ) (xs ys : List Word) (hr : 0 < r)
    (hxs : xs.length ≤ r) (hys : ys.length ≤ r)
    (hx : ∀ d ∈ xs, d.length ≤ u) (hy : ∀ d ∈ ys, d.length ≤ u) :
    List (SharedSampleInput u r) :=
  List.ofFn fun j : Fin (2 * r - 1) =>
    sharedSampleNodeRow u r xs ys j.val (by have := j.isLt; omega)
      hxs hys hx hy

theorem sharedSampleNodeRows_fromCandidates_eq (u r : ℕ) (xs ys : List Word)
    (hr : 0 < r) (hxs : xs.length ≤ r) (hys : ys.length ≤ r)
    (hx : ∀ d ∈ xs, d.length ≤ u) (hy : ∀ d ∈ ys, d.length ≤ u) :
    sharedSampleNodeRows_fromCandidates u r xs ys hr hxs hys hx hy =
      sharedSampleNodeRows u r xs ys hr hxs hys hx hy := by
  unfold sharedSampleNodeRows_fromCandidates sharedSampleNodeRows
  simp only [sharedSampleCandidatePrefix_eq_range r hr]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 2 * r - 1
  · simp [hi, sharedSampleNodeRow]
  · simp [hi]

#print axioms sharedSampleNodeRows_fromCandidates_eq

@[simp] theorem sharedSampleNodeRows_length (u r : ℕ) (xs ys : List Word)
    (hr : 0 < r) (hxs : xs.length ≤ r) (hys : ys.length ≤ r)
    (hx : ∀ d ∈ xs, d.length ≤ u) (hy : ∀ d ∈ ys, d.length ≤ u) :
    (sharedSampleNodeRows u r xs ys hr hxs hys hx hy).length = 2 * r - 1 := by
  simp [sharedSampleNodeRows]

/-- Canonical exact raw-product word returned for one prepared node. -/
def sharedSampleRowResult {u r : ℕ} (p : SharedSampleInput u r) : Word :=
  interpolationSample u r (value p.val.1) (p.val.2.1.map value) (p.val.2.2.map value)

theorem sharedSampleNodeRows_fromCandidates_outputs (u r : ℕ) (xs ys : List Word)
    (hr : 0 < r) (hxs : xs.length ≤ r) (hys : ys.length ≤ r)
    (hx : ∀ d ∈ xs, d.length ≤ u) (hy : ∀ d ∈ ys, d.length ≤ u) :
    (sharedSampleNodeRows_fromCandidates u r xs ys hr hxs hys hx hy).map
        (sharedSampleRowResult (u := u) (r := r)) =
      (List.range (2 * r - 1)).map
        (fun j => interpolationSample u r j (xs.map value) (ys.map value)) := by
  unfold sharedSampleNodeRows_fromCandidates sharedSampleRowResult
  rw [List.map_pmap]
  change List.pmap
      (fun (w : Word) (_ : value w < 2 * r) =>
        interpolationSample u r (value w) (xs.map value) (ys.map value))
      ((scalingRunWords (Nat.clog 2 (2 * r))).take (2 * r - 1)) _ = _
  rw [List.pmap_eq_map, sharedSampleCandidatePrefix_eq_range r hr]
  simp only [List.map_map]
  apply List.map_congr_left
  intro j hj
  have hjlt : j < 2 * r := List.mem_range.mp hj |>.trans (by omega)
  have hpow := Nat.le_pow_clog (by decide : 1 < 2) (2 * r)
  change interpolationSample u r
    (value (phrase (Nat.clog 2 (2 * r)) j)) (xs.map value) (ys.map value) = _
  rw [value_phrase (hjlt.trans_le hpow)]

#print axioms sharedSampleNodeRows_fromCandidates_outputs

/-- At each node the prepared row's pure output is precisely the fixed-width
sample from `InterpolationSamples.lean`, in the same node order. -/
theorem sharedSampleNodeRows_outputs (u r : ℕ) (xs ys : List Word)
    (hr : 0 < r) (hxs : xs.length ≤ r) (hys : ys.length ≤ r)
    (hx : ∀ d ∈ xs, d.length ≤ u) (hy : ∀ d ∈ ys, d.length ≤ u) :
    (sharedSampleNodeRows u r xs ys hr hxs hys hx hy).map
        (sharedSampleRowResult (u := u) (r := r)) =
      (List.ofFn fun j : Fin (2 * r - 1) =>
        interpolationSample u r j.val (xs.map value) (ys.map value)) := by
  simp only [sharedSampleNodeRows, List.map_ofFn]
  congr 1
  funext j
  simp only [Function.comp_apply, sharedSampleRowResult, sharedSampleNodeRow]
  have hj : j.val < 2 * r := by have := j.isLt; omega
  rw [value_phrase (Nat.lt_of_lt_of_le hj
    (Nat.le_pow_clog (by decide : 1 < 2) (2 * r)))]

/-- One row's input encoding for the shared Horner command. -/
def sharedSampleRowInput {u r : ℕ} (p : SharedSampleInput u r) :=
  (tally (interpolationOperandWidth u r), p.val)

/-- Exact local time budget for one prepared row, before the generic table
scan's bank movement and append costs. -/
def sharedSampleRowTime {u r t : ℕ} (p : SharedSampleInput u r) : ℕ :=
  size (sharedSampleRowInput p) +
    (sampleOperandTime (sharedSamplePair p).val.1 +
      (size (sampleOperandWord (sharedSamplePair p).val.1) +
        sampleOperandTime (sharedSamplePair p).val.2) + t)

/-- The row cost does not depend on the sample-node value: all node words
have one fixed length, so the digit data, operand work, and code sizes are
uniform over the generated table. -/
theorem sharedSampleNodeRowTime_eq (u r t : ℕ) (xs ys : List Word)
    (hr : 0 < r) (hxs : xs.length ≤ r) (hys : ys.length ≤ r)
    (hx : ∀ d ∈ xs, d.length ≤ u) (hy : ∀ d ∈ ys, d.length ≤ u)
    (j k : Fin (2 * r - 1)) :
    sharedSampleRowTime (t := t)
      (sharedSampleNodeRow u r xs ys j.val (by have := j.isLt; omega) hxs hys hx hy) =
    sharedSampleRowTime (t := t)
      (sharedSampleNodeRow u r xs ys k.val (by have := k.isLt; omega) hxs hys hx hy) := by
  simp [sharedSampleRowTime, sharedSampleRowInput, sharedSamplePair,
    sharedSampleNodeRow, sampleOperandTime, sampleOperandPacked, sampleOperandWord,
    sampleOperandCap, sampleOperandOutSize, interpolationOperand, size_word,
    phrase_length]

/-- For the generated table, the traversal's serial-work sum is exactly the
number of nodes times one row's cost; it is not a repeated whole-table scan. -/
theorem sharedSampleNodeRows_time_sum (u r t : ℕ) (xs ys : List Word)
    (hr : 0 < r) (hxs : xs.length ≤ r) (hys : ys.length ≤ r)
    (hx : ∀ d ∈ xs, d.length ≤ u) (hy : ∀ d ∈ ys, d.length ≤ u) :
    (∑ j ∈ Finset.range (2 * r - 1),
      (((sharedSampleNodeRows u r xs ys hr hxs hys hx hy)[j]?.map
        (sharedSampleRowTime (t := t))).getD 0)) =
      (2 * r - 1) * sharedSampleRowTime (t := t)
        (sharedSampleNodeRow u r xs ys 0 (by omega) hxs hys hx hy) := by
  let rows := sharedSampleNodeRows u r xs ys hr hxs hys hx hy
  have hlen : rows.length = 2 * r - 1 := by simp [rows]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (2 * r - 1)) :
      (rows[j]?.map (sharedSampleRowTime (t := t))).getD 0 =
        sharedSampleRowTime (t := t)
          (sharedSampleNodeRow u r xs ys 0 (by omega) hxs hys hx hy) := by
    have hindex : j < 2 * r - 1 := Finset.mem_range.mp hj
    simp only [rows, sharedSampleNodeRows, List.getElem?_ofFn,
      dite_eq_left hindex, Option.map_some, Option.getD_some]
    exact sharedSampleNodeRowTime_eq u r t xs ys hr hxs hys hx hy
      ⟨j, hindex⟩ ⟨0, by omega⟩
  calc
    _ = (Finset.range (2 * r - 1)).card *
        sharedSampleRowTime (t := t)
          (sharedSampleNodeRow u r xs ys 0 (by omega) hxs hys hx hy) := by
      exact Finset.sum_const_nat (fun j hj => hterm j hj)
    _ = _ := by simp

/-- One-row live-space bound of the paired Horner/raw call. -/
def sharedSampleRowSpace {u r v : ℕ} (p : SharedSampleInput u r) : ℕ :=
  max (size (sharedSampleRowInput p) + size (sharedSampleRowInput p))
    (max (max (sampleOperandSpace (sharedSamplePair p).val.1 +
        size (sampleOperandPacked (sharedSamplePair p).val.2))
      (sampleOperandSpace (sharedSamplePair p).val.2 +
        size (sampleOperandWord (sharedSamplePair p).val.1))) v)

/-- The row's peak-space expression is likewise uniform in its node. -/
theorem sharedSampleNodeRowSpace_eq (u r v : ℕ) (xs ys : List Word)
    (hr : 0 < r) (hxs : xs.length ≤ r) (hys : ys.length ≤ r)
    (hx : ∀ d ∈ xs, d.length ≤ u) (hy : ∀ d ∈ ys, d.length ≤ u)
    (j k : Fin (2 * r - 1)) :
    sharedSampleRowSpace (v := v)
      (sharedSampleNodeRow u r xs ys j.val (by have := j.isLt; omega) hxs hys hx hy) =
    sharedSampleRowSpace (v := v)
      (sharedSampleNodeRow u r xs ys k.val (by have := k.isLt; omega) hxs hys hx hy) := by
  simp [sharedSampleRowSpace, sharedSampleRowInput, sharedSamplePair,
    sharedSampleNodeRow, sampleOperandSpace, sampleOperandPacked, sampleOperandWord,
    sampleOperandCap, sampleOperandOutSize, interpolationOperand, size_word,
    phrase_length]

/-- Run the bounded shared Horner/raw-multiplication call over a caller-prepared
node table. The scan retains only completed samples, reuses the row workspace,
and charges the full sample bank and maximum row workspace separately. `room`
records the uniform bound on an individual row's scratch. The raw multiplier is
still an explicit hypothesis; no claim about generating the node table is made. -/
theorem sharedSampleRows_bounded (u r t v : ℕ) (hr : 0 < r)
    (raw : BoundedTask (fun _ : SamplePairInput u r => t) (fun _ => v)
      (fun p => send (sampleOperandWord p.val.1, sampleOperandWord p.val.2))
      (fun p => send (sampleCallWord p)))
    {I : Type*} (rows : I → List (SharedSampleInput u r)) (W : I → ℕ)
    (room : ∀ i p, p ∈ rows i → sharedSampleRowSpace (v := v) p ≤ W i) :
    BoundedTask
      (fun i => size ((rows i).map (sharedSampleRowInput (u := u) (r := r))) +
        size ((rows i).map sharedSampleRowResult) +
        (∑ j ∈ Finset.range (rows i).length,
          (((rows i)[j]?.map (sharedSampleRowTime (t := t))).getD 0)))
      (fun i => size ((rows i).map (sharedSampleRowInput (u := u) (r := r))) +
        size ((rows i).map sharedSampleRowResult) + W i)
      (fun i => send ((rows i).map (sharedSampleRowInput (u := u) (r := r))))
      (fun i => send ((rows i).map sharedSampleRowResult)) := by
  letI : Inhabited (SharedSampleInput u r) := ⟨sharedSampleInputDefault hr⟩
  let call := sharedSampleCall_bounded u r t v raw
  have call' : BoundedTask
      (fun p : (i : I) × Fin (rows i).length => sharedSampleRowTime (t := t) (rows p.1)[p.2.val])
      (fun p => sharedSampleRowSpace (v := v) (rows p.1)[p.2.val])
      (fun p => send (sharedSampleRowInput (rows p.1)[p.2.val]))
      (fun p => send (sharedSampleRowResult (rows p.1)[p.2.val])) := by
    simpa only [sharedSampleRowTime, sharedSampleRowSpace, sharedSampleRowInput,
      sharedSampleRowResult] using
        (call.on (fun p : (i : I) × Fin (rows i).length => (rows p.1)[p.2.val]))
  exact boundedRowMapEncoded rows (sharedSampleRowInput (u := u) (r := r))
    sharedSampleRowResult (sharedSampleRowTime (t := t))
    (sharedSampleRowSpace (v := v)) W call' room

/-- The concrete ordered node table can be evaluated in one serial bounded
traversal with the exact `(2*r-1)`-fold one-row time charge and one reusable
row-space bound. This still assumes that the table is prepared in memory; it
makes no tape-generation or raw-multiplier claim. -/
theorem sharedSampleNodeTable_bounded (u r t v : ℕ) (hr : 0 < r)
    (xs ys : List Word) (hxs : xs.length ≤ r) (hys : ys.length ≤ r)
    (hx : ∀ d ∈ xs, d.length ≤ u) (hy : ∀ d ∈ ys, d.length ≤ u)
    (raw : BoundedTask (fun _ : SamplePairInput u r => t) (fun _ => v)
      (fun p => send (sampleOperandWord p.val.1, sampleOperandWord p.val.2))
      (fun p => send (sampleCallWord p))) :
    let table := sharedSampleNodeRows u r xs ys hr hxs hys hx hy
    BoundedTask
      (fun _ : Unit =>
        size (table.map (sharedSampleRowInput (u := u) (r := r))) +
          size (table.map sharedSampleRowResult) +
          (2 * r - 1) * sharedSampleRowTime (t := t)
            (sharedSampleNodeRow u r xs ys 0 (by omega) hxs hys hx hy))
      (fun _ =>
        size (table.map (sharedSampleRowInput (u := u) (r := r))) +
          size (table.map sharedSampleRowResult) +
          sharedSampleRowSpace (v := v)
            (sharedSampleNodeRow u r xs ys 0 (by omega) hxs hys hx hy))
      (fun _ => send (table.map (sharedSampleRowInput (u := u) (r := r))))
      (fun _ => send (table.map sharedSampleRowResult)) := by
  dsimp
  let table := sharedSampleNodeRows u r xs ys hr hxs hys hx hy
  let zero := sharedSampleNodeRow u r xs ys 0 (by omega) hxs hys hx hy
  have room : ∀ p ∈ table, sharedSampleRowSpace (v := v) p ≤
      sharedSampleRowSpace (v := v) zero := by
    intro p hp
    change p ∈ sharedSampleNodeRows u r xs ys hr hxs hys hx hy at hp
    rw [sharedSampleNodeRows, List.mem_ofFn] at hp
    obtain ⟨j, rfl⟩ := hp
    exact le_of_eq (sharedSampleNodeRowSpace_eq u r v xs ys hr hxs hys hx hy j
      ⟨0, by omega⟩)
  have run := sharedSampleRows_bounded u r t v hr raw
    (fun _ : Unit => table) (fun _ => sharedSampleRowSpace (v := v) zero)
    (fun _ p hp => room p hp)
  have time := sharedSampleNodeRows_time_sum u r t xs ys hr hxs hys hx hy
  simpa [table, zero, time] using run

#print axioms easy_take_list
#print axioms sharedSampleNodeRows_length
#print axioms sharedSampleNodeRows_time_sum
#print axioms sharedSampleNodeRows_outputs
#print axioms sharedSampleNodeRowTime_eq
#print axioms sharedSampleNodeRowSpace_eq
#print axioms sharedSampleRows_bounded
#print axioms sharedSampleNodeTable_bounded

/-- The oversampled-enumerator prefix, once converted to valid rows, has the
same bounded row traversal as the canonical node table. This is still a
pure-list input to the traversal: enumeration and conversion have not been
composed into a tape task. -/
theorem sharedSampleCandidateNodeTable_bounded (u r t v : ℕ) (hr : 0 < r)
    (xs ys : List Word) (hxs : xs.length ≤ r) (hys : ys.length ≤ r)
    (hx : ∀ d ∈ xs, d.length ≤ u) (hy : ∀ d ∈ ys, d.length ≤ u)
    (raw : BoundedTask (fun _ : SamplePairInput u r => t) (fun _ => v)
      (fun p => send (sampleOperandWord p.val.1, sampleOperandWord p.val.2))
      (fun p => send (sampleCallWord p))) :
    let table := sharedSampleNodeRows_fromCandidates u r xs ys hr hxs hys hx hy
    BoundedTask
      (fun _ : Unit =>
        size (table.map (sharedSampleRowInput (u := u) (r := r))) +
          size (table.map sharedSampleRowResult) +
          (2 * r - 1) * sharedSampleRowTime (t := t)
            (sharedSampleNodeRow u r xs ys 0 (by omega) hxs hys hx hy))
      (fun _ =>
        size (table.map (sharedSampleRowInput (u := u) (r := r))) +
          size (table.map sharedSampleRowResult) +
          sharedSampleRowSpace (v := v)
            (sharedSampleNodeRow u r xs ys 0 (by omega) hxs hys hx hy))
      (fun _ => send (table.map (sharedSampleRowInput (u := u) (r := r))))
      (fun _ => send (table.map sharedSampleRowResult)) := by
  dsimp
  rw [sharedSampleNodeRows_fromCandidates_eq]
  exact sharedSampleNodeTable_bounded u r t v hr xs ys hxs hys hx hy raw

#print axioms sharedSampleCandidateNodeTable_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
