/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChargedWire
import AdaptiveWalshChargedEndpointTape
import AdaptiveWalshTapeRowIndex

/-! # Decoding the flat charged Walsh row

`walshChargedWireBits` writes one charged candidate as a flat physical bit
word: the `L` support-mask bits in position order, followed by the `b`-bit
letter blocks of the set positions in the pinned tuple code
(`walshChargedWireAssignments`). This module proves the *conventions* of that
word and then reads it back with genuine list primitives.

* `phrase_split`, `phrase_testBit`: `Bits.phrase m n` is the list of the first
  `m` binary digits of `n`, least significant digit first, so it splits into a
  low-digit prefix and a high-digit suffix.
* `walshTupleIndex_succ_val`, `walshTupleIndex_digit`,
  `phrase_walshTupleIndex`: the pinned tuple index is little-endian mixed
  radix, `(walshTupleIndex q (L+1) u).val = (u (last L)).val + q *
  (walshTupleIndex q L (u ∘ castSucc)).val`; consequently the flat block word
  of a tuple is the *reversed* block list, and the `phrase` of one letter code
  is the reversed letter word.
* `phrase_walshChargedWireMaskCode`, `phrase_walshChargedWireAssign`,
  `walshChargedWireBits_eq`: the mixed-radix decomposition of the actual
  emitted row.
* `walshChargedFlatDecode`, `_row`, `_blocks_row`, `_poly`, `_bounded`,
  `_blocks_selector`: the executable `cutLists`/`binaryCoefficientBlocks`
  read-back of an emitted row, its exact value on rows, its polynomial tape
  budget, and its agreement with the word-level endpoint selector. -/

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

/-! ## `Bits.phrase` as a digit list -/

/-- `phrase` peeled at its least significant digit. -/
theorem phrase_cons (k n : ℕ) :
    phrase (k + 1) n = decide (n % 2 = 1) :: phrase k (n / 2) := by
  rw [phrase]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- `phrase m n` is the list of the first `m` binary digits of `n`, least
significant digit first. -/
theorem phrase_testBit (m n : ℕ) : phrase m n = List.ofFn (fun i : Fin m => n.testBit i) := by
  induction m generalizing n with
  | zero => simp [phrase]
  | succ m ih =>
    have hhead : (if n % 2 = 0 then false else true) = n.testBit 0 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [phrase, ih (n / 2), List.ofFn_succ, hhead]
    congr 1
    rw [List.ofFn_inj]
    funext i
    exact (Nat.testBit_succ n i.val).symm

/-- `phrase` splits into its low `d` digits and its remaining high digits. -/
theorem phrase_split {d s r : ℕ} (hr : r < 2 ^ (d + s)) :
    phrase (d + s) r = phrase d (r % 2 ^ d) ++ phrase s (r / 2 ^ d) := by
  have hdiv : r / 2 ^ d < 2 ^ s :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).2
      (by simpa [pow_add, Nat.mul_comm] using hr)
  have hmod := Nat.mod_lt r (Nat.two_pow_pos d)
  apply word_inject
  · simp [phrase_length]
  · rw [value_phrase hr, value_append, phrase_length, value_phrase hmod, value_phrase hdiv]
    exact (Nat.mod_add_div r (2 ^ d)).symm

/-! ## Reversing an `ofFn` list -/

theorem ofFn_rev {α : Type} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (fun i : Fin n => f (Fin.rev i)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
    congr 1
    exact Fin.ext (by simp [Fin.rev]; omega)

/-- `ofFn` splits as its first `n` entries and its last entry. -/
theorem ofFn_castSucc_append_last {α : Type} {n : ℕ} (f : Fin (n + 1) → α) :
    List.ofFn f = List.ofFn (fun i : Fin n => f i.castSucc) ++ [f (Fin.last n)] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < n + 1 := by simpa using h1
    rw [List.getElem_ofFn]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
      exact congrArg f (Fin.ext rfl)
    · subst h
      rw [List.getElem_append_right (by simp)]
      simp [Fin.last]

/-! ## The pinned tuple index is little-endian mixed radix -/

/-- One step of the pinned tuple index, read as a mixed-radix value: the last
coordinate is the least significant digit. -/
theorem walshTupleIndex_succ_val (q : ℕ) {L : ℕ} (u : Fin (L + 1) → Fin q) :
    (walshTupleIndex q (L + 1) u).val =
      (u (Fin.last L)).val +
        q * (walshTupleIndex q L (fun i : Fin L => u i.castSucc)).val := rfl

/-- Peeling one factor off a division by a power. -/
theorem nat_div_pow_succ (V q j : ℕ) : V / q ^ (j + 1) = V / q / q ^ j := by
  rw [pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]

/-- The mixed-radix digits of the pinned tuple index are the coordinates, read
in reverse order. -/
theorem walshTupleIndex_digit_nat {q L : ℕ} (u : Fin L → Fin q) {i : ℕ} (hi : i < L) :
    (walshTupleIndex q L u).val / q ^ i % q = (u ⟨L - 1 - i, by omega⟩).val := by
  cases L with
  | zero => omega
  | succ L =>
    have hlt : (u (Fin.last L)).val < q := (u (Fin.last L)).isLt
    cases i with
    | zero =>
      have harg : (⟨L + 1 - 1 - 0, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext (by simp)
      rw [harg, pow_zero, Nat.div_one, walshTupleIndex_succ_val,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    | succ j =>
      have hj : j < L := by omega
      have hq : 0 < q := (u ⟨0, Nat.succ_pos L⟩).pos
      have hdiv : (walshTupleIndex q (L + 1) u).val / q =
          (walshTupleIndex q L (fun i : Fin L => u i.castSucc)).val := by
        rw [walshTupleIndex_succ_val, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hlt,
          Nat.zero_add]
      have harg : (⟨L + 1 - 1 - (j + 1), by omega⟩ : Fin (L + 1)) =
          (⟨L - 1 - j, by omega⟩ : Fin L).castSucc :=
        Fin.ext (by simp only [Fin.val_castSucc]; omega)
      rw [harg, nat_div_pow_succ, hdiv]
      exact walshTupleIndex_digit_nat (fun i : Fin L => u i.castSucc) hj

/-- The mixed-radix digits of the pinned tuple index, indexed by `Fin`. -/
theorem walshTupleIndex_digit {q L : ℕ} (u : Fin L → Fin q) (i : Fin L) :
    (walshTupleIndex q L u).val / q ^ i.val % q = (u (Fin.rev i)).val := by
  rw [walshTupleIndex_digit_nat u i.isLt]
  exact congrArg (fun z : Fin L => (u z).val) (Fin.ext (by simp [Fin.rev]; omega))

/-! ## The flat block word of a tuple -/

theorem flatten_singletons {α : Type} (l : List α) : (l.map (fun x => [x])).flatten = l := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [ih]

theorem flatten_singletons_ofFn {α : Type} {n : ℕ} (f : Fin n → α) :
    (List.ofFn (fun k : Fin n => [f k])).reverse.flatten = (List.ofFn f).reverse := by
  have h : List.ofFn (fun k : Fin n => [f k]) = (List.ofFn f).map (fun x => [x]) := by
    rw [List.map_ofFn]
    rfl
  rw [h, ← List.map_reverse, flatten_singletons]

/-- The flat block word of a tuple is its block list in reverse order. -/
theorem phrase_walshTupleIndex (b L : ℕ) (u : Fin L → Fin (2 ^ b)) :
    phrase (b * L) (walshTupleIndex (2 ^ b) L u).val =
      (List.ofFn (fun k : Fin L => phrase b (u k).val)).reverse.flatten := by
  induction L with
  | zero => simp [walshTupleIndex, phrase]
  | succ L ih =>
    have hlt : (u (Fin.last L)).val < 2 ^ b := (u (Fin.last L)).isLt
    have hpow : (2 ^ b) ^ (L + 1) = 2 ^ (b + b * L) := by
      rw [pow_succ, ← pow_mul, ← pow_add, Nat.add_comm]
    have hr : (walshTupleIndex (2 ^ b) (L + 1) u).val < 2 ^ (b + b * L) :=
      hpow ▸ (walshTupleIndex (2 ^ b) (L + 1) u).isLt
    have hmod : (walshTupleIndex (2 ^ b) (L + 1) u).val % 2 ^ b = (u (Fin.last L)).val := by
      rw [walshTupleIndex_succ_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hdiv : (walshTupleIndex (2 ^ b) (L + 1) u).val / 2 ^ b =
        (walshTupleIndex (2 ^ b) L (fun i : Fin L => u i.castSucc)).val := by
      rw [walshTupleIndex_succ_val, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b),
        Nat.div_eq_of_lt hlt, Nat.zero_add]
    rw [Nat.mul_succ, Nat.add_comm (b * L), phrase_split hr, hmod, hdiv,
      ih (fun i : Fin L => u i.castSucc), ofFn_castSucc_append_last, List.reverse_append,
      List.reverse_singleton, List.flatten_append, List.flatten_cons, List.flatten_nil]
    simp

/-- The `phrase` of one letter code is the reversed letter word. -/
theorem phrase_walshLetterIndex (b : ℕ) (v : BitLetter b) :
    phrase b (walshLetterIndex b v).val = (walshChargedLetterWord v).reverse := by
  have htuple := phrase_walshTupleIndex 1 b (fun k : Fin b => finTwoEquiv.symm (v k))
  have hval : (walshLetterIndex b v).val =
      (walshTupleIndex (2 ^ 1) b (fun k : Fin b => finTwoEquiv.symm (v k))).val := rfl
  have hbit : (fun k : Fin b => phrase 1 ((finTwoEquiv.symm (v k)).val)) =
      fun k => [v k] := by
    funext k
    cases hv : v k <;> simp [finTwoEquiv, phrase, hv]
  have key : phrase (1 * b) (walshLetterIndex b v).val = (walshChargedLetterWord v).reverse := by
    rw [hval, htuple, hbit, flatten_singletons_ofFn]
    rfl
  simpa using key

/-! ## The decomposition of an emitted row -/

/-- The pinned assignment code is exactly the tuple of letter codes of the
assigned letters. -/
theorem walshChargedWireAssignments_tuple {L b : ℕ} (S : Finset (Fin L))
    (code : Fin ((2 ^ b) ^ S.card)) :
    walshTupleIndex (2 ^ b) S.card
        (fun k : Fin S.card =>
          walshLetterIndex b ((walshChargedWireAssignments b S code)
            (S.orderIsoOfFin rfl k))) = code := by
  have hsymm : (fun k : Fin S.card =>
        walshLetterIndex b ((walshChargedWireAssignments b S code)
          (S.orderIsoOfFin rfl k))) = (walshTupleIndex (2 ^ b) S.card).symm code := by
    funext k
    simp [walshChargedWireAssignments, Equiv.piCongrLeft'_apply, Equiv.piCongrRight_apply,
      Equiv.symm_apply_apply, Equiv.left_inv]
  rw [hsymm, Equiv.apply_symm_apply]

/-- The mask prefix of the flat row is the reversed support word. -/
theorem phrase_walshChargedWireMaskCode {L b t : ℕ} (r : WalshChargedWireRow L b t) :
    phrase L (walshChargedWireMaskCode r).val =
      (walshChargedSupportWord L r.supportMask).reverse := by
  rw [walshChargedWireMaskCode]
  rw [phrase_walshLetterIndex]
  rfl

/-- The payload of the flat row is the reversed block list, flattened. -/
theorem phrase_walshChargedWireAssign {L b t : ℕ} (r : WalshChargedWireRow L b t) :
    phrase (b * r.supportMask.card) r.assignmentCode.val =
      (List.ofFn (fun k : Fin r.supportMask.card =>
        (walshChargedLetterWord ((walshChargedWireAssignments b r.supportMask r.assignmentCode)
          (r.supportMask.orderIsoOfFin rfl k))).reverse)).reverse.flatten := by
  have hcode := walshChargedWireAssignments_tuple r.supportMask r.assignmentCode
  have h := phrase_walshTupleIndex b r.supportMask.card
    (u := fun k => walshLetterIndex b ((walshChargedWireAssignments b r.supportMask
      r.assignmentCode) (r.supportMask.orderIsoOfFin rfl k)))
  rw [hcode] at h
  rw [h]
  refine congrArg (fun l : List Word => l.reverse.flatten) ?_
  rw [List.ofFn_inj]
  funext k
  exact phrase_walshLetterIndex b _

/-- **The flat row is a mask prefix plus the reversed block list.** -/
theorem walshChargedWireBits_eq {L b t : ℕ} (r : WalshChargedWireRow L b t) :
    walshChargedWireBits r =
      (walshChargedSupportWord L r.supportMask).reverse ++
        (List.ofFn (fun k : Fin r.supportMask.card =>
          (walshChargedLetterWord ((walshChargedWireAssignments b r.supportMask r.assignmentCode)
            (r.supportMask.orderIsoOfFin rfl k))).reverse)).reverse.flatten := by
  rw [walshChargedWireBits, phrase_walshChargedWireMaskCode, phrase_walshChargedWireAssign]

/-! ## The executable read-back -/

/-- Read one flat charged row: split off the `L` support bits with `cutLists`,
then cut the remaining word into the `b`-bit letter blocks. -/
def walshChargedFlatDecode (b : ℕ) (p : (Tally × Tally) × Word) : Word × List Word :=
  ((cutLists (p.1.1, p.2)).1,
    binaryCoefficientBlocks ((tally b, p.1.2), (cutLists (p.1.1, p.2)).2))

/-- The block cutter inverts the flat block word of a pinned tuple. -/
theorem binaryCoefficientBlocks_phrase {d L : ℕ} (u : Fin L → Fin (2 ^ d)) :
    binaryCoefficientBlocks
        ((tally d, tally L), phrase (d * L) (walshTupleIndex (2 ^ d) L u).val) =
      (List.ofFn (fun k : Fin L => phrase d (u k).val)).reverse := by
  rw [binaryCoefficientBlocks_correct d L (walshTupleIndex (2 ^ d) L u), ofFn_rev,
    List.ofFn_inj]
  funext i
  have hdigit : ((finFunctionFinEquiv.symm (walshTupleIndex (2 ^ d) L u)) i).val =
      (u (Fin.rev i)).val := by
    change (walshTupleIndex (2 ^ d) L u).val / (2 ^ d) ^ i.val % 2 ^ d = _
    exact walshTupleIndex_digit u i
  rw [hdigit]

/-- The block cutter inverts the flat block word of a wire row. -/
theorem binaryCoefficientBlocks_phrase_row {L b t : ℕ} (r : WalshChargedWireRow L b t) :
    binaryCoefficientBlocks
        ((tally b, tally r.supportMask.card),
          phrase (b * r.supportMask.card) r.assignmentCode.val) =
      (List.ofFn (fun k : Fin r.supportMask.card =>
        phrase b (walshLetterIndex b ((walshChargedWireAssignments b r.supportMask
          r.assignmentCode) (r.supportMask.orderIsoOfFin rfl k))).val)).reverse := by
  have hcode := walshChargedWireAssignments_tuple r.supportMask r.assignmentCode
  have h := binaryCoefficientBlocks_phrase (d := b) (L := r.supportMask.card)
    (u := fun k => walshLetterIndex b ((walshChargedWireAssignments b r.supportMask
      r.assignmentCode) (r.supportMask.orderIsoOfFin rfl k)))
  rw [hcode] at h
  exact h

/-- **The decoder recovers the mask and the reversed letter-block list.** -/
theorem walshChargedFlatDecode_row {L b t : ℕ} (r : WalshChargedWireRow L b t) :
    walshChargedFlatDecode b ((tally L, tally r.supportMask.card), walshChargedWireBits r) =
      ((walshChargedSupportWord L r.supportMask).reverse,
        (List.ofFn (fun k : Fin r.supportMask.card =>
          phrase b (walshLetterIndex b ((walshChargedWireAssignments b r.supportMask r.assignmentCode)
            (r.supportMask.orderIsoOfFin rfl k))).val)).reverse) := by
  have hlen : (List.reverse (walshChargedSupportWord L r.supportMask)).length = L := by
    simp [walshChargedSupportWord]
  rw [walshChargedFlatDecode, walshChargedWireBits_eq]
  simp only [cutLists, tally_length]
  rw [List.take_left' hlen, List.drop_left' hlen]
  congr 1
  rw [← phrase_walshChargedWireAssign r]
  exact binaryCoefficientBlocks_phrase_row r

/-- The decoded blocks re-oriented into forward support order. -/
def walshChargedFlatDecodeBlocks (b : ℕ) (p : (Tally × Tally) × Word) : List Word :=
  ((walshChargedFlatDecode b p).2.map List.reverse).reverse

/-- **On emitted rows the decoded blocks are the letters of the candidate.** -/
theorem walshChargedFlatDecodeBlocks_row {L b t : ℕ} (r : WalshChargedWireRow L b t) :
    walshChargedFlatDecodeBlocks b ((tally L, tally r.supportMask.card),
        walshChargedWireBits r) =
      List.ofFn (fun k : Fin r.supportMask.card =>
        walshChargedLetterWord ((walshChargedWireAssignments b r.supportMask r.assignmentCode)
          (r.supportMask.orderIsoOfFin rfl k))) := by
  rw [walshChargedFlatDecodeBlocks, walshChargedFlatDecode_row]
  simp only [List.map_reverse, List.reverse_reverse, List.map_ofFn]
  rw [List.ofFn_inj]
  funext k
  show List.reverse (phrase b (walshLetterIndex b ((walshChargedWireAssignments b r.supportMask
    r.assignmentCode) (r.supportMask.orderIsoOfFin rfl k))).val) = _
  rw [phrase_walshLetterIndex, List.reverse_reverse]

/-! ## The decoder is one bounded tape command -/

theorem walshChargedFlatDecode_poly (b : ℕ) : Poly (walshChargedFlatDecode b) := by
  have hcut : Poly (fun p : (Tally × Tally) × Word => cutLists (p.1.1, p.2)) :=
    (by fun_prop : Easy (fun p : (Tally × Tally) × Word => cutLists (p.1.1, p.2))).poly
  have hpair : Poly (fun p : (Tally × Tally) × Word => (p, cutLists (p.1.1, p.2))) :=
    Poly.identity.pair hcut
  have hrepack : Easy (fun q : ((Tally × Tally) × Word) × (Word × Word) =>
      (((tally b, q.1.1.2), q.2.2), q.2.1)) := by fun_prop
  have hblocks : Poly (fun r : ((Tally × Tally) × Word) × Word =>
      (binaryCoefficientBlocks r.1, r.2)) := binaryCoefficientBlocks_poly.onleft
  have hswap : Easy (fun r : List Word × Word => (r.2, r.1)) := by fun_prop
  exact ((hpair.compose hrepack.poly).compose hblocks).compose hswap.poly

/-- The read-back runs in polynomial time and space on the physical row. -/
theorem walshChargedFlatDecode_bounded (b : ℕ) :
    ∃ C d : ℕ,
      let budget (p : (Tally × Tally) × Word) := C * (size p + 1) ^ d
      BoundedTask budget (fun p => size p + budget p)
        (fun p => send p) (fun p => send (walshChargedFlatDecode b p)) := by
  obtain ⟨_, ⟨d, C, bound⟩, task⟩ := walshChargedFlatDecode_poly b
  exact ⟨C, d, BoundedTask.of_time (task.mono bound)⟩

/-! ## Agreement with the word-level endpoint selector -/

/-- Reading the paired row of a support keeps the letter blocks of the set
positions, in support order. -/
theorem walshChargedEndpointBlocksRead_supportPairs {L b : ℕ} (S : Finset (Fin L))
    (v : BitLabel L b) :
    walshChargedEndpointBlocksRead (walshChargedSupportPairs L b S v) =
      List.ofFn (fun k : Fin S.card =>
        walshChargedLetterWord (v (S.orderIsoOfFin rfl k))) := by
  unfold walshChargedEndpointBlocksRead walshChargedSupportPairs
  rw [ribbon_read_eq]
  rw [show (fun q : Bool × Word => decide (q.1 = true)) = (fun q : Bool × Word => q.1) from
    funext fun q => by simp]
  rw [filter_map_ofFn_pairs, walshSupportEnumerationBridge L S, List.map_ofFn]
  rfl

/-- **The flat decoder decides the charged endpoint test.** The blocks read out
of the emitted flat row agree with the blocks the tape-level endpoint selector
keeps exactly when `walshChargedEndpointTest` accepts the label. -/
theorem walshChargedFlatDecodeBlocks_selector {L b t : ℕ} (r : WalshChargedWireRow L b t)
    (v : BitLabel L b) :
    walshChargedFlatDecodeBlocks b ((tally L, tally r.supportMask.card),
        walshChargedWireBits r) =
        walshChargedEndpointBlocksRead (walshChargedSupportPairs L b r.supportMask v) ↔
      walshChargedEndpointTest (walshChargedWireDecode r) v = true := by
  rw [walshChargedFlatDecodeBlocks_row, walshChargedEndpointBlocksRead_supportPairs,
    walshChargedEndpointTest_correct]
  have hE : (v ∈ chargedEndpoint (walshChargedWireDecode r)) ↔
      ∀ i : ↥r.supportMask,
        walshChargedWireAssignments b r.supportMask r.assignmentCode i = v i.val := Iff.rfl
  rw [hE, List.ofFn_inj, funext_iff]
  simp only [walshChargedLetterWord_inj]
  constructor
  · intro h i
    simpa using h ((r.supportMask.orderIsoOfFin rfl).symm i)
  · intro h k
    exact h _

end AdaptiveTape
#print axioms AdaptiveTape.phrase_testBit
#print axioms AdaptiveTape.phrase_split
#print axioms AdaptiveTape.walshTupleIndex_digit
#print axioms AdaptiveTape.phrase_walshTupleIndex
#print axioms AdaptiveTape.phrase_walshLetterIndex
#print axioms AdaptiveTape.walshChargedWireBits_eq
#print axioms AdaptiveTape.walshChargedFlatDecode_row
#print axioms AdaptiveTape.walshChargedFlatDecodeBlocks_row
#print axioms AdaptiveTape.walshChargedFlatDecode_poly
#print axioms AdaptiveTape.walshChargedFlatDecode_bounded
#print axioms AdaptiveTape.walshChargedFlatDecodeBlocks_selector
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
