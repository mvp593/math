/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativeFieldScan
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Tile inject: bit rows to one-word-per-bit field records, low-bit decode

Encoding (one word per bit): `bitWord false = [false]`,
`bitWord true = [true]`, so `value (bitWord b) = digit b ∈ {0, 1}`.
`encodeRows` maps this over rows, e.g. over `flatRows p`.

Decoding reads the *low bit* `w.head?.getD false` (little-endian head;
`value w % 2 = digit (lowBit w)` for nonempty `w`), never the parity of
a bare `ZMod P` residue: for odd `P`, parity is **not** determined by
the residue class (`0` and `P` agree mod `P`, differ in parity).  The
bridge is: `value w < P`, `1 < P`, and
`(value w : ZMod P) = (digit b : ZMod P)` imply `value w = digit b` as
naturals (`ZMod.natCast_eq_natCast_iff` + `Nat.mod_eq_of_lt` both
sides), hence low bit `= b`.  Lifted to ordered lists via `zip`
hypotheses (map order/length preserved), and applied after
`liveFieldStep`/`liveFieldCombine`, whose coordinate values are
`% value p`, hence `< value p` — the bound comes from the operation,
not from the residue.
-/

namespace AdaptiveTape.NativeTileInject

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativePacketFlatRead
open OAI.Computability.NearSquareRoot.AdaptivePacketNative
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open AdaptiveTape.NativeLiveFieldStep

noncomputable section

/-! ## §1. Encoding: one word per bit -/

/-- One word per bit: the singleton word carrying the bit itself. -/
def bitWord (b : Bool) : Word := [b]

/-- Encode a row of bits to a record of words, one per bit, order kept. -/
def encodeRow (row : List Bool) : List Word := row.map bitWord

/-- Encode a bank of bit rows to field records. -/
def encodeRows (rows : List (List Bool)) : List (List Word) :=
  rows.map encodeRow

/-- Encoding a packet's flat bit bank. -/
def encodeFlatRowsBits (p : Packet) : List (List Word) :=
  encodeRows (flatRows p)

theorem value_bitWord (b : Bool) : value (bitWord b) = digit b := by
  cases b <;> rfl

theorem value_bitWord_false : value (bitWord false) = 0 := rfl

theorem value_bitWord_true : value (bitWord true) = 1 := rfl

theorem value_bitWord_le_one (b : Bool) : value (bitWord b) ≤ 1 := by
  cases b <;> decide

theorem value_mem_encodeRow {row : List Bool} {w : Word} (hw : w ∈ encodeRow row) :
    value w ≤ 1 := by
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hw
  exact value_bitWord_le_one b

theorem encodeRow_length (row : List Bool) :
    (encodeRow row).length = row.length := by simp [encodeRow]

theorem encodeRows_length (rows : List (List Bool)) :
    (encodeRows rows).length = rows.length := by simp [encodeRows]

/-- Encoded words are `< P` for any `P > 1`. -/
theorem value_bitWord_lt {P : ℕ} (hP : 1 < P) (b : Bool) :
    value (bitWord b) < P := by
  have h := value_bitWord_le_one b
  omega

theorem bitWord_easy : Easy bitWord := Easy.finite _

/-- Encoding is `Easy` (two nested maps of an `Easy` cell map). -/
theorem encodeRows_easy : Easy encodeRows :=
  bitWord_easy.mapping.mapping

theorem encodeRow_easy : Easy encodeRow := bitWord_easy.mapping

/-! ## §2. Decoding by low bit, direct roundtrip -/

/-- Low bit of a word: its head bit (`false` for `[]`); little-endian. -/
def lowBit (w : Word) : Bool := w.head?.getD false

/-- Decode one field word back to a bit by its low bit. -/
def decodeWord (w : Word) : Bool := lowBit w

/-- Decode a record, order preserved. -/
def decodeRow (rec : List Word) : List Bool := rec.map decodeWord

/-- Decode a bank of records, order preserved. -/
def decodeRows (bank : List (List Word)) : List (List Bool) :=
  bank.map decodeRow

theorem decodeWord_bitWord (b : Bool) : decodeWord (bitWord b) = b := rfl

theorem decodeRow_encodeRow (row : List Bool) :
    decodeRow (encodeRow row) = row := by
  have hfun : decodeWord ∘ bitWord = id := by
    funext b
    cases b <;> rfl
  unfold decodeRow encodeRow
  rw [List.map_map, hfun, List.map_id]

/-- **Roundtrip on arbitrary bit banks (incl. `flatRows p`), ordered.** -/
theorem decodeRows_encodeRows (rows : List (List Bool)) :
    decodeRows (encodeRows rows) = rows := by
  have hfun : decodeRow ∘ encodeRow = id := by
    funext row
    exact decodeRow_encodeRow row
  unfold decodeRows encodeRows
  rw [List.map_map, hfun, List.map_id]

theorem decodeRows_encodeFlatRowsBits (p : Packet) :
    decodeRows (encodeFlatRowsBits p) = flatRows p :=
  decodeRows_encodeRows _

theorem decodeWord_easy : Easy decodeWord := by
  have heq : decodeWord = (fun w => List.casesOn (motive := fun _ : Word => Bool) w false (fun b _ => b)) := by
    funext w
    cases w <;> rfl
  rw [heq]
  exact Easy.listCase false Easy.fst

theorem decodeRows_easy : Easy decodeRows :=
  decodeWord_easy.mapping.mapping

/-! ## §3. Bridge: bounded residue determines the bit (never parity alone) -/

theorem value_eq_zero_imp_lowBit {w : Word} (h : value w = 0) :
    lowBit w = false := by
  cases w with
  | nil => rfl
  | cons b l =>
    cases b with
    | false => rfl
    | true => simp [value_cons] at h

theorem value_eq_one_imp_lowBit {w : Word} (h : value w = 1) :
    lowBit w = true := by
  cases w with
  | nil => simp [value_nil] at h
  | cons b l =>
    cases b with
    | false =>
      rw [value_cons] at h
      simp only [digit, Nat.zero_add] at h
      omega
    | true => rfl

/-- If `value w < P`, `1 < P`, and `(value w : ZMod P) = (digit b : ZMod P)`,
then `value w = digit b`.  The bound is essential: without it,
`value w = digit b + P` has the same residue but (odd `P`) opposite
parity. -/
theorem value_eq_digit_of_zmod_eq_of_lt {P : ℕ} (hP : 1 < P) (b : Bool) {w : Word}
    (hlt : value w < P)
    (hz : (value w : ZMod P) = (digit b : ZMod P)) :
    value w = digit b := by
  have hmod : value w % P = digit b % P :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
  rw [Nat.mod_eq_of_lt hlt] at hmod
  have hdig : digit b < P := Nat.lt_of_le_of_lt (digit_le b) (by omega)
  rwa [Nat.mod_eq_of_lt hdig] at hmod

/-- **Core bridge, any word (any field-permuted representative):**
bounded (`< P`) + same `ZMod P` value as the original bit `b`
implies low-bit decode returns `b`. -/
theorem decodeWord_of_bounded_zmod {P : ℕ} (hP : 1 < P) (b : Bool) {w : Word}
    (hlt : value w < P)
    (hz : (value w : ZMod P) = (digit b : ZMod P)) :
    decodeWord w = b := by
  have hv := value_eq_digit_of_zmod_eq_of_lt hP b hlt hz
  show lowBit w = b
  cases b with
  | false =>
    have h0 : value w = 0 := hv
    exact value_eq_zero_imp_lowBit h0
  | true =>
    have h1 : value w = 1 := hv
    exact value_eq_one_imp_lowBit h1

/-- Odd-prime form: `P` prime (given odd via `PrimeModulusHyp` at the
call sites below); primality gives `1 < P`. -/
theorem decodeWord_of_bounded_zmod_prime {P : ℕ} (hP : Nat.Prime P) (b : Bool)
    {w : Word} (hlt : value w < P)
    (hz : (value w : ZMod P) = (digit b : ZMod P)) :
    decodeWord w = b :=
  decodeWord_of_bounded_zmod hP.one_lt b hlt hz

/-! ## §4. Ordered list lifts (zip hypotheses) -/

/-- One bounded word carrying bit `b` over `ZMod P`. -/
def WordOK (P : ℕ) (b : Bool) (w : Word) : Prop :=
  value w < P ∧ (value w : ZMod P) = (digit b : ZMod P)

/-- A record carrying `row` over `ZMod P`, same length, pointwise OK. -/
def RowOK (P : ℕ) (row : List Bool) (rec : List Word) : Prop :=
  rec.length = row.length ∧
    ∀ bw ∈ List.zip row rec, WordOK P bw.1 bw.2

theorem decodeWord_of_wordOK {P : ℕ} (hP : 1 < P) {b : Bool} {w : Word}
    (h : WordOK P b w) : decodeWord w = b :=
  decodeWord_of_bounded_zmod hP b h.1 h.2

theorem wordOK_bitWord {P : ℕ} (hP : 1 < P) (b : Bool) :
    WordOK P b (bitWord b) := by
  refine ⟨value_bitWord_lt hP b, ?_⟩
  rw [value_bitWord]

/-- **Row lift, ordered:** a length-matched record whose zipped words
are all bounded residue-carriers of the row's bits decodes (low bit) to
exactly that row. -/
theorem decodeRow_of_rowOK {P : ℕ} (hP : 1 < P) (row : List Bool) (rec : List Word)
    (h : RowOK P row rec) : decodeRow rec = row := by
  induction row generalizing rec with
  | nil =>
    have hrec : rec = [] := List.length_eq_zero_iff.mp h.1
    subst hrec
    rfl
  | cons b row ih =>
    cases rec with
    | nil =>
      have hh := h.1
      simp only [List.length_cons, List.length_nil] at hh
      omega
    | cons w rec =>
      have hlen : rec.length = row.length := by
        have hh := h.1
        rw [List.length_cons, List.length_cons] at hh
        omega
      have hhead : WordOK P b w := h.2 (b, w) (by simp)
      have htail : RowOK P row rec := by
        refine ⟨hlen, fun bw hbw => h.2 bw ?_⟩
        simp only [List.zip_cons_cons]
        exact List.mem_cons_of_mem _ hbw
      show decodeWord w :: decodeRow rec = b :: row
      rw [decodeWord_of_wordOK hP hhead, ih rec htail]

/-- **Bank lift, ordered:** length-matched banks decode row-by-row to
exactly the original bit bank (in original order). -/
theorem decodeRows_of_rowOKs {P : ℕ} (hP : 1 < P) (rows : List (List Bool))
    (bank : List (List Word)) (hlen : bank.length = rows.length)
    (h : ∀ rb ∈ List.zip rows bank, RowOK P rb.1 rb.2) :
    decodeRows bank = rows := by
  induction rows generalizing bank with
  | nil =>
    have hbank : bank = [] := List.length_eq_zero_iff.mp hlen
    subst hbank
    rfl
  | cons row rows ih =>
    cases bank with
    | nil => simp at hlen
    | cons rec bank =>
      have hlen' : bank.length = rows.length := by
        simp only [List.length_cons] at hlen
        omega
      have hhead : RowOK P row rec := h (row, rec) (by simp)
      have htail : ∀ rb ∈ List.zip rows bank, RowOK P rb.1 rb.2 := by
        intro rb hrb
        refine h rb ?_
        simp only [List.zip_cons_cons]
        exact List.mem_cons_of_mem _ hrb
      show decodeRow rec :: decodeRows bank = row :: rows
      rw [decodeRow_of_rowOK hP row rec hhead, ih bank hlen' htail]

theorem rowOK_encodeRow {P : ℕ} (hP : 1 < P) (row : List Bool) :
    RowOK P row (encodeRow row) := by
  induction row with
  | nil => exact ⟨rfl, by simp⟩
  | cons b row ih =>
    refine ⟨by simp [encodeRow_length], fun bw hbw => ?_⟩
    simp only [encodeRow, bitWord, List.map_cons, List.zip_cons_cons,
      List.mem_cons] at hbw ⊢
    cases hbw with
    | inl h => subst h; exact wordOK_bitWord hP b
    | inr h => exact ih.2 bw h

theorem rowsOK_encodeRows {P : ℕ} (hP : 1 < P) (rows : List (List Bool)) :
    ∀ rb ∈ List.zip rows (encodeRows rows), RowOK P rb.1 rb.2 := by
  induction rows with
  | nil => intro rb hrb; simp at hrb
  | cons row rows ih =>
    intro rb hrb
    simp only [encodeRows, List.map_cons, List.zip_cons_cons, List.mem_cons] at hrb
    cases hrb with
    | inl h => subst h; exact rowOK_encodeRow hP row
    | inr h => exact ih rb h


private theorem snd_mem_of_mem_zip {α β : Type*} {xs : List α} {ys : List β}
    {bw : α × β} (h : bw ∈ xs.zip ys) : bw.2 ∈ ys := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp h
  have hi2 : i < xs.length ∧ i < ys.length := by
    have hlen : (xs.zip ys).length = min xs.length ys.length := List.length_zip
    have hlt : i < min xs.length ys.length := hlen ▸ hi
    exact ⟨Nat.lt_of_lt_of_le hlt (min_le_left _ _), Nat.lt_of_lt_of_le hlt (min_le_right _ _)⟩
  have hget2 : (xs.zip ys)[i]'hi = (xs[i]'hi2.1, ys[i]'hi2.2) := by
    rw [List.getElem_zip]
  rw [hget2] at hget
  have : bw.2 = ys[i]'hi2.2 := by rw [← hget]
  rw [this]
  exact List.getElem_mem _

/-! ## §5. After live-field operations: values `% P` give the bound -/

/-- `liveFieldStep` coordinates are `< value p` (their values are `% value p`). -/
theorem value_liveFieldStep_lt {p a : Word} (hp : 0 < value p)
    (acc src : List Word) (i : ℕ) (hi : i < (liveFieldStep (p, a, acc, src)).length) :
    value ((liveFieldStep (p, a, acc, src))[i]'hi) < value p := by
  rw [liveFieldStep_value (p, a, acc, src) hp i hi]
  exact Nat.mod_lt _ hp

theorem value_liveFieldCombine_lt {p a : Word} (hp : 0 < value p)
    (acc src rect : List Word) (i : ℕ)
    (hi : i < (liveFieldCombine (p, a, acc, src, rect)).length) :
    value ((liveFieldCombine (p, a, acc, src, rect))[i]'hi) < value p := by
  rw [liveFieldCombine_value (p, a, acc, src, rect) hp i hi]
  exact Nat.mod_lt _ hp

/-- **Live step roundtrip:** if every coordinate of `liveFieldStep` output
carries (in `ZMod P`, `P = value p`) the original bit (e.g. acc bit with
`a = [true]`, `src` zero coordinates), low-bit decode of the step output
row is the original bit row.  Bound `< P` comes from `value_liveFieldStep_lt`,
not from the residue. -/
theorem decodeRow_liveFieldStep {pw a : Word} (hprime : Nat.Prime (value pw))
    (hP1 : 1 < value pw) (hp : 0 < value pw)
    (acc src : List Word) (row : List Bool)
    (hlen : (liveFieldStep (pw, a, acc, src)).length = row.length)
    (hz : ∀ bw ∈ List.zip row (liveFieldStep (pw, a, acc, src)),
      (value bw.2 : ZMod (value pw)) = (digit bw.1 : ZMod (value pw))) :
    decodeRow (liveFieldStep (pw, a, acc, src)) = row := by
  apply decodeRow_of_rowOK hP1
  refine ⟨hlen, fun bw hbw => ⟨?_, hz bw hbw⟩⟩
  -- recover the index of bw.2 in the step output from zip membership
  obtain ⟨i, hi, hbw2⟩ : ∃ i, ∃ hi : i < (liveFieldStep (pw, a, acc, src)).length,
      (liveFieldStep (pw, a, acc, src))[i]'hi = bw.2 := by
    have hmem : bw.2 ∈ liveFieldStep (pw, a, acc, src) := by
      exact snd_mem_of_mem_zip hbw
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨i, hi, hget⟩
  have hlt := value_liveFieldStep_lt hp acc src i hi
  rw [hbw2] at hlt
  exact hlt

/-- **Live combine roundtrip** (same, for `acc + a•src - rect`). -/
theorem decodeRow_liveFieldCombine {pw a : Word} (hprime : Nat.Prime (value pw))
    (hP1 : 1 < value pw) (hp : 0 < value pw)
    (acc src rect : List Word) (row : List Bool)
    (hlen : (liveFieldCombine (pw, a, acc, src, rect)).length = row.length)
    (hz : ∀ bw ∈ List.zip row (liveFieldCombine (pw, a, acc, src, rect)),
      (value bw.2 : ZMod (value pw)) = (digit bw.1 : ZMod (value pw))) :
    decodeRow (liveFieldCombine (pw, a, acc, src, rect)) = row := by
  apply decodeRow_of_rowOK hP1
  refine ⟨hlen, fun bw hbw => ⟨?_, hz bw hbw⟩⟩
  obtain ⟨i, hi, hbw2⟩ : ∃ i, ∃ hi : i < (liveFieldCombine (pw, a, acc, src, rect)).length,
      (liveFieldCombine (pw, a, acc, src, rect))[i]'hi = bw.2 := by
    have hmem : bw.2 ∈ liveFieldCombine (pw, a, acc, src, rect) := by
      exact snd_mem_of_mem_zip hbw
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨i, hi, hget⟩
  have hlt := value_liveFieldCombine_lt hp acc src rect i hi
  rw [hbw2] at hlt
  exact hlt

/-- Stream-length fact used with `decodeRows_of_rowOKs`: step output
length is the accumulator length (`liveFieldStep_length`). -/
theorem liveFieldStep_decode_length (pw a : Word) (acc src : List Word) (row : List Bool)
    (hrow : row.length = acc.length) :
    (liveFieldStep (pw, a, acc, src)).length = row.length := by
  rw [(liveFieldStep_length (pw, a, acc, src)).1, hrow]

-- Parity-from-residue counterexample (documentation): for odd prime
-- `P = 3`, words `[true,true,true]` (value 7? no—) — see note below.
-- Empty word `[]` (value 0) and `[true, true]` (value 3 = P) share the
-- `ZMod 3` residue 0 but have opposite low bits; hence no decode from
-- residue alone.  Proved as a sanity lemma:
theorem lowBit_parity_not_from_residue :
    ((value ([] : Word) : ZMod 3) = (value [true, true] : ZMod 3))
      ∧ lowBit ([] : Word) ≠ lowBit [true, true] := by
  constructor
  · decide
  · simp [lowBit]

#print axioms decodeRows_encodeRows
#print axioms decodeWord_of_bounded_zmod
#print axioms decodeRow_of_rowOK
#print axioms decodeRows_of_rowOKs
#print axioms decodeRow_liveFieldStep
#print axioms decodeRow_liveFieldCombine
#print axioms encodeRows_easy
#print axioms decodeRows_easy

end
end AdaptiveTape.NativeTileInject
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
