/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativeSignedLabelMetered

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Uniform signed kernel at native width: encoded row size vs packet widths

`AdaptiveNativeFieldUniformRow.uniformBank_bounded` prices a full aligned
bank by `bankClock a` = broadcast + scan + `costSum (rowClock a tpl) rs`,
and that sum is then bounded row-by-row by
`C * (size tpl + recordWidth r + 1)^e` — still a *sum of different* row
budgets.  This file removes the sum at the native-width end:

* **Exact encoded row size.**  `recordWidth r = size r` is computed in
  closed form from the *actual packet widths*: if the three component
  streams have packet counts `n₁,n₂,n₃` and total word lengths
  `L₁,L₂,L₃` (sum of `w.length` over each stream), then
  `recordWidth r = 2*(L₁+L₂+L₃) + 2*(n₁+n₂+n₃) + 5`
  (`streamSize_eq`, `recordWidth_eq`).  The `+1` per empty/pad word and
  the `+1` per cons cell / product node are exactly the codec overhead;
  a missing src/rect chunk padded to `[]` contributes one empty word
  (size `1`) per missing coordinate and nothing else.
* **Equal arity including pads.**  A row is at padded native width
  `(K, W)` (`RowAtPad`) when each of the three streams has at most `K`
  packets and every packet word has length at most `W`.  Pads (shorter
  src/rect streams, whole missing chunks `[]`) only lower the counts and
  lengths, so every such row satisfies
  `recordWidth r ≤ paddedWidth K W := 6*K*W + 6*K + 5`
  (`recordWidth_le_of_rowAtPad`), with equality of the formula at
  `nᵢ = K`, `Lᵢ = K*W`.
* **Common-budget bank bound.**  Under this single width hypothesis on
  the whole finite stream, every row shares the *one* budget
  `B(tpl,K,W) := C * (size tpl + paddedWidth K W + 1)^e`
  (template priced once, through `size tpl = 2*(|p|+|a|)+3`), and the
  bank clock factors as rows times that common budget:
  `bankClock a (tpl,rs) ≤ 2*(size rs + (len+1)*size tpl + len*B) + len`
  (`bankClock_le_rows_mul_common`, and the `BoundedTask` form
  `uniformBank_rowAtPad_bounded` on the subtype of `(K,W)`-bounded
  banks).  No polynomial in the whole bank and no re-derivation of the
  kernel clock: `a, C, e` are the ones from `uniformBank_bounded`.
* **Actual finite stream, alignment not reimplemented.**  Applied to
  `NativeSignedLabelMetered.alignedBank q` — the real
  segment-then-zip stream of a `SignedJoinInput`, whose output is
  `signedJoin q` by `signedJoin_eq_bank` — each row is read back from
  the actual zip (`alignedBank_get`): row `z` is
  `(accDec[z], srcDec[z]?.getD [], rectDec[z]?.getD [])`, i.e. interior
  cells are the decoded chunks and cells past a shorter src/rect label
  are the whole-chunk pad `[]`.  Hence every row is at padded width
  `(Kq q, Wq q)` computed from the three decoded labels
  (`alignedBank_rows_rowAtPad`), the stream has
  `(decodeLabel acc).length` rows (`alignedBank_length`), and the
  composed `signedJoin` task is repriced with the bank part replaced by
  scan + `rows * B` (`signedJoin_rowRate_bounded`), on top of the
  existing header-replication leaf clock of
  `signedJoin_uniformBank_bounded` (unchanged, not re-derived).
-/

namespace AdaptiveTape.NativeFieldRowRate

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.NativeFieldUniformRow
open AdaptiveTape.NativeSignedLabelMetered

noncomputable section

/-! ## §1. Encoded sizes in terms of actual packet widths -/

/-- Encoded size of one packet word: `2*|w|+1` (one atom per bit, one
fork per cons cell, one terminating atom).  The empty pad word has
size `1`. -/
theorem wordSize_eq (w : Word) : size w = 2 * w.length + 1 := by
  induction w with
  | nil => simp
  | cons b w ih => simp [ih]; omega

/-- Total packet width (sum of word lengths) of one stream. -/
def streamWidth (s : List Word) : ℕ := (s.map List.length).sum

/-- Encoded size of a stream from its packet count and total width:
`size s = 2*(total width) + 2*(packet count) + 1`. -/
theorem streamSize_eq (s : List Word) :
    size s = 2 * streamWidth s + 2 * s.length + 1 := by
  induction s with
  | nil => simp [streamWidth]
  | cons w s ih =>
    simp only [streamWidth, List.map_cons, List.sum_cons, List.length_cons,
      size_cons, ih, wordSize_eq]
    omega

/-- **Exact encoded row size from actual packet widths.**
`recordWidth (acc,src,rect) = 2*(|acc|+|src|+|rect| widths)
+ 2*(counts) + 5`, the `5` being three stream terminators and the two
product forks.  Pads enter only through their true (smaller) counts
and widths. -/
theorem recordWidth_eq (r : AlignedRecord) :
    recordWidth r
      = 2 * (streamWidth r.1 + streamWidth r.2.1 + streamWidth r.2.2)
        + 2 * (r.1.length + r.2.1.length + r.2.2.length) + 5 := by
  simp only [recordWidth, size_prod, streamSize_eq]
  omega

/-- Encoded template size from the actual modulus/pivot word lengths:
`size (p,a) = 2*(|p|+|a|)+3`. -/
theorem templateSize_eq (tpl : FieldTemplate) :
    size tpl = 2 * (tpl.1.length + tpl.2.length) + 3 := by
  simp [size_prod, wordSize_eq]; omega

/-- Total width of a stream whose every word has length `≤ W` is at
most `count * W`. -/
theorem streamWidth_le {s : List Word} {W : ℕ}
    (h : ∀ w ∈ s, w.length ≤ W) : streamWidth s ≤ s.length * W := by
  induction s with
  | nil => simp [streamWidth]
  | cons w s ih =>
    have hw : w.length ≤ W := h w (List.mem_cons_self ..)
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem w hx))
    show w.length + streamWidth s ≤ (s.length + 1) * W
    have key : w.length + streamWidth s ≤ W + s.length * W := Nat.add_le_add hw hs
    have heq : (s.length + 1) * W = W + s.length * W := by ring
    rw [heq]; exact key

/-! ## §2. Padded native width and the common row budget -/

/-- A row at padded native width `(K, W)`: all three streams have at
most `K` packets (shorter/padded streams allowed — a missing chunk is
the pad `[]`, of length `0 ≤ K`) and every actual packet word in any
stream has length at most `W`. -/
def RowAtPad (r : AlignedRecord) (K W : ℕ) : Prop :=
  r.1.length ≤ K ∧ r.2.1.length ≤ K ∧ r.2.2.length ≤ K ∧
    (∀ w ∈ r.1, w.length ≤ W) ∧ (∀ w ∈ r.2.1, w.length ≤ W) ∧
    (∀ w ∈ r.2.2, w.length ≤ W)

/-- The common encoded-width bound of every `(K,W)` row:
`6*K*W + 6*K + 5`, i.e. the exact formula at equal arity `K` in all
three streams and maximal total width `K*W` per stream. -/
def paddedWidth (K W : ℕ) : ℕ := 6 * K * W + 6 * K + 5

theorem recordWidth_le_of_rowAtPad {r : AlignedRecord} {K W : ℕ}
    (h : RowAtPad r K W) : recordWidth r ≤ paddedWidth K W := by
  obtain ⟨h1, h2, h3, hw1, hw2, hw3⟩ := h
  rw [recordWidth_eq]
  have e1 := streamWidth_le hw1
  have e2 := streamWidth_le hw2
  have e3 := streamWidth_le hw3
  unfold paddedWidth
  nlinarith [Nat.mul_le_mul h1 (le_refl W), Nat.mul_le_mul h2 (le_refl W),
    Nat.mul_le_mul h3 (le_refl W)]

/-- The one common per-row budget at padded width `(K,W)` and template
`tpl`: the uniform per-row polynomial evaluated at the common width. -/
def commonBudget (C e : ℕ) (tpl : FieldTemplate) (K W : ℕ) : ℕ :=
  C * (size tpl + paddedWidth K W + 1) ^ e

theorem uniform_le_commonBudget {a : FieldTemplate × AlignedRecord → ℕ}
    {C e : ℕ}
    (hbound : ∀ (tpl : FieldTemplate) (r : AlignedRecord),
      a (tpl, r) ≤ C * (size tpl + recordWidth r + 1) ^ e)
    (tpl : FieldTemplate) {r : AlignedRecord} {K W : ℕ}
    (hr : RowAtPad r K W) :
    a (tpl, r) ≤ commonBudget C e tpl K W :=
  (hbound tpl r).trans
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by
      have h := recordWidth_le_of_rowAtPad hr
      omega) _))

/-- Constant `costSum` is the factor form: rows times the common budget. -/
theorem costSum_const_local {X : Type} (c : ℕ) (l : List X) :
    costSum (fun _ : X => c) l = c * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [costSum_cons, ih, List.length_cons, Nat.mul_succ]; ring

/-- Summed per-row clocks at a common padded width factor as
`rows * commonBudget`. -/
theorem costSum_rowClock_le_rows_mul_common
    {a : FieldTemplate × AlignedRecord → ℕ} {C e : ℕ}
    (hbound : ∀ (tpl : FieldTemplate) (r : AlignedRecord),
      a (tpl, r) ≤ C * (size tpl + recordWidth r + 1) ^ e)
    (tpl : FieldTemplate) (rs : List AlignedRecord) (K W : ℕ)
    (hrs : ∀ r ∈ rs, RowAtPad r K W) :
    costSum (rowClock a tpl) rs
      ≤ rs.length * commonBudget C e tpl K W := by
  have hle : costSum (rowClock a tpl) rs
      ≤ costSum (fun _ : AlignedRecord => commonBudget C e tpl K W) rs :=
    costSum_le (fun r hr => uniform_le_commonBudget hbound tpl (hrs r hr))
  rw [costSum_const_local, Nat.mul_comm] at hle
  exact hle

/-- The explicit common-width bank time: twice the broadcast/scan terms
plus `rows * commonBudget`, plus one length scan — the right-hand side
of `bankClock_le` with the summed per-row clocks replaced by the
factored common budget. -/
def bankTimeCommon (C e : ℕ) (K W : ℕ)
    (s : FieldTemplate × List AlignedRecord) : ℕ :=
  2 * (size s.2 + (s.2.length + 1) * size s.1
    + s.2.length * commonBudget C e s.1 K W) + s.2.length

theorem bankClock_le_rows_mul_common
    {a : FieldTemplate × AlignedRecord → ℕ} {C e : ℕ}
    (hbound : ∀ (tpl : FieldTemplate) (r : AlignedRecord),
      a (tpl, r) ≤ C * (size tpl + recordWidth r + 1) ^ e)
    (tpl : FieldTemplate) (rs : List AlignedRecord) (K W : ℕ)
    (hrs : ∀ r ∈ rs, RowAtPad r K W) :
    bankClock a (tpl, rs) ≤ bankTimeCommon C e K W (tpl, rs) := by
  refine (bankClock_le a (tpl, rs)).trans ?_
  have h := costSum_rowClock_le_rows_mul_common hbound tpl rs K W hrs
  show 2 * (size rs + (rs.length + 1) * size tpl
      + costSum (rowClock a tpl) rs) + rs.length
    ≤ bankTimeCommon C e K W (tpl, rs)
  have hRHS : bankTimeCommon C e K W (tpl, rs)
      = 2 * (size rs + (rs.length + 1) * size tpl
        + rs.length * commonBudget C e tpl K W) + rs.length := rfl
  rw [hRHS]
  omega

/-- **Bank bound at common width (time inequality).**  One uniform
clock `a` and constants `C, e` (from `uniformBank_bounded`, fixed
before any template/row), and for every finite aligned stream whose
rows are all at padded width `(K,W)` — including pad-only shorter
streams — the actual bank clock is at most scan terms plus
`rows * commonBudget`. -/
theorem uniformBank_rowAtPad_bound :
    ∃ (a : FieldTemplate × AlignedRecord → ℕ) (C e : ℕ),
      Computes a uniformKernelPair ∧
      (∀ (tpl : FieldTemplate) (r : AlignedRecord),
        a (tpl, r) ≤ C * (size tpl + recordWidth r + 1) ^ e) ∧
      ∀ (tpl : FieldTemplate) (rs : List AlignedRecord) (K W : ℕ),
        (∀ r ∈ rs, RowAtPad r K W) →
        bankClock a (tpl, rs) ≤ bankTimeCommon C e K W (tpl, rs) ∧
        costSum (rowClock a tpl) rs
          ≤ rs.length * commonBudget C e tpl K W := by
  obtain ⟨a, C, e, hcomp, hbound, _⟩ := uniformBank_bounded
  exact ⟨a, C, e, hcomp, hbound, fun tpl rs K W hrs =>
    ⟨bankClock_le_rows_mul_common hbound tpl rs K W hrs,
     costSum_rowClock_le_rows_mul_common hbound tpl rs K W hrs⟩⟩

/-- Banks all of whose rows are at padded width `(K,W)` (subtype of
finite aligned streams). -/
abbrev RowBank (K W : ℕ) :=
  { s : FieldTemplate × List AlignedRecord // ∀ r ∈ s.2, RowAtPad r K W }

/-- **Bank `BoundedTask` at common width.**  The actual uniform bank
command (`uniformBank_bounded`: broadcast template + mapped pair
kernel, output `rs.map (uniformKernel tpl)`) restricted to
`(K,W)`-bounded finite streams, repriced at
scan + `rows * commonBudget` — no polynomial in the whole bank, the
template charged once per row only through the common budget's
`size tpl`. -/
theorem uniformBank_rowAtPad_bounded :
    ∃ (a : FieldTemplate × AlignedRecord → ℕ) (C e : ℕ),
      Computes a uniformKernelPair ∧
      (∀ (tpl : FieldTemplate) (r : AlignedRecord),
        a (tpl, r) ≤ C * (size tpl + recordWidth r + 1) ^ e) ∧
      ∀ K W, BoundedTask (fun s : RowBank K W => bankTimeCommon C e K W s.1)
        (fun s : RowBank K W => size s.1 + bankTimeCommon C e K W s.1)
        (fun s => send s.1)
        (fun s => send (s.1.2.map (uniformKernel s.1.1))) := by
  obtain ⟨a, C, e, hcomp, hbound, hbank⟩ := uniformBank_bounded
  refine ⟨a, C, e, hcomp, hbound, fun K W => ?_⟩
  refine (hbank.on Subtype.val).mono
    (fun s => bankClock_le_rows_mul_common hbound s.1.1 s.1.2 K W s.2)
    (fun s => Nat.add_le_add_left
      (bankClock_le_rows_mul_common hbound s.1.1 s.1.2 K W s.2) _)

/-! ## §3. Width maxima of finite streams (actual padded widths) -/

/-- Maximum word length in a stream (`0` for the empty/pad stream). -/
def maxWordLen (s : List Word) : ℕ := (s.map List.length).foldr max 0

/-- Maximum packet count over a list of streams. -/
def maxStreamLen (ss : List (List Word)) : ℕ := (ss.map List.length).foldr max 0

/-- Maximum word length over a list of streams. -/
def maxWordLenList (ss : List (List Word)) : ℕ :=
  (ss.map maxWordLen).foldr max 0

theorem le_maxWordLen {w : Word} {s : List Word} (hw : w ∈ s) :
    w.length ≤ maxWordLen s := by
  induction s with
  | nil => simp at hw
  | cons x s ih =>
    simp only [maxWordLen, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hw with rfl | hw
    · exact le_max_left _ _
    · exact (ih hw).trans (le_max_right _ _)

theorem le_maxStreamLen {s : List Word} {ss : List (List Word)} (hs : s ∈ ss) :
    s.length ≤ maxStreamLen ss := by
  induction ss with
  | nil => simp at hs
  | cons x ss ih =>
    simp only [maxStreamLen, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hs with rfl | hs
    · exact le_max_left _ _
    · exact (ih hs).trans (le_max_right _ _)

theorem le_maxWordLenList {w : Word} {s : List Word} {ss : List (List Word)}
    (hs : s ∈ ss) (hw : w ∈ s) :
    w.length ≤ maxWordLenList ss := by
  induction ss with
  | nil => simp at hs
  | cons x ss ih =>
    simp only [maxWordLenList, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hs with rfl | hs
    · exact (le_maxWordLen hw).trans (le_max_left _ _)
    · exact (ih hs).trans (le_max_right _ _)

/-- Word lengths in a whole-chunk pad or a decoded chunk: a word of
`ss[z]?.getD []` (pad `[]` past the end) has length at most the maximum
word length of `ss`. -/
theorem word_le_of_getD {ss : List (List Word)} {z : ℕ} {w : Word}
    (hw : w ∈ ss[z]?.getD []) : w.length ≤ maxWordLenList ss := by
  by_cases hz : z < ss.length
  · have hmem : w ∈ ss[z]'hz := by
      have h1 : ss[z]?.getD [] = ss[z]'hz := by
        rw [List.getElem?_eq_getElem]; rfl
      rwa [h1] at hw
    exact le_maxWordLenList (List.getElem_mem hz) hmem
  · have hnone : ss[z]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hz)
    rw [hnone] at hw
    simp at hw

/-- Packet count of a whole-chunk pad or decoded chunk is at most the
maximum stream length of `ss`. -/
theorem length_getD_le {ss : List (List Word)} {z : ℕ} :
    (ss[z]?.getD []).length ≤ maxStreamLen ss := by
  by_cases hz : z < ss.length
  · have h1 : ss[z]?.getD [] = ss[z]'hz := by
      rw [List.getElem?_eq_getElem]; rfl
    rw [h1]
    exact le_maxStreamLen (List.getElem_mem hz)
  · have hnone : ss[z]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hz)
    rw [hnone]
    simp [maxStreamLen]

/-! ## §4. The actual aligned finite stream of a signed join -/

/-- The three decoded labels of a join input (actual chunk streams). -/
abbrev decAcc (q : AdaptiveTape.NativeLiveSignedJoin.SignedJoinInput) :=
  AdaptiveTape.NativeLiveSignedJoin.decodeLabel q.2.2.1
abbrev decSrc (q : AdaptiveTape.NativeLiveSignedJoin.SignedJoinInput) :=
  AdaptiveTape.NativeLiveSignedJoin.decodeLabel q.2.2.2.1
abbrev decRect (q : AdaptiveTape.NativeLiveSignedJoin.SignedJoinInput) :=
  AdaptiveTape.NativeLiveSignedJoin.decodeLabel q.2.2.2.2

/-- Stream length of the actual aligned bank: one row per accumulator
chunk (zipFair spine, as in `signedJoin_length`). -/
theorem seg_eq_decode (l : AdaptiveTape.FlatFragmentLabel
      AdaptiveTape.NativeLiveFragment.Record) :
    (OAI.Computability.IntegerMultiplication.Code.Piecework.segment
      (fill l.1.2 l.1.1) l.2).1
      = AdaptiveTape.NativeLiveSignedJoin.decodeLabel l := by
  rw [fill_eq]
  rfl

theorem alignedBank_length (q : AdaptiveTape.NativeLiveSignedJoin.SignedJoinInput) :
    (alignedBank q).2.length = (decAcc q).length := by
  show (segZip (prep q)).2.length = _
  rw [segZip, prep, seg_eq_decode, seg_eq_decode, seg_eq_decode,
    List.length_map,
    AdaptiveTape.NativeLiveSignedJoin.zipFair_length_local,
    AdaptiveTape.NativeLiveSignedJoin.zipFair_length_local]

/-- Row `z` of the actual aligned bank, read back from the segment/zip
spine of `segZip` (not reimplemented): interior cells are the decoded
acc/src/rect chunks at `z`; a src/rect label shorter than the acc label
contributes the whole-chunk pad `[]` at `z`. -/
theorem alignedBank_get (q : AdaptiveTape.NativeLiveSignedJoin.SignedJoinInput)
    (z : ℕ) (hz : z < (alignedBank q).2.length) :
    (alignedBank q).2[z]'hz
      = ((decAcc q)[z]'(by rwa [alignedBank_length] at hz),
         (decSrc q)[z]?.getD [], (decRect q)[z]?.getD []) := by
  have hzacc : z < (decAcc q).length := by rwa [alignedBank_length] at hz
  have hbank : (alignedBank q).2
      = (zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word)
          ([] : List Word)
          (zipFair ([] : List Word) ([] : List Word)
            (decAcc q, decSrc q), decRect q)).map
          (fun t => (t.1.1, t.1.2, t.2)) := by
    show (segZip (prep q)).2 = _
    rw [segZip, prep, seg_eq_decode, seg_eq_decode, seg_eq_decode]
  have hget : (alignedBank q).2[z]'hz
      = ((zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word)
          ([] : List Word)
          (zipFair ([] : List Word) ([] : List Word) (decAcc q, decSrc q),
            decRect q)).map (fun t => (t.1.1, t.1.2, t.2)))[z]'
          (by have h2 := hz; rw [hbank] at h2; exact h2) := by
    simp only [hbank]
  have hlenO : z < (zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word)
      ([] : List Word)
      (zipFair ([] : List Word) ([] : List Word) (decAcc q, decSrc q),
        decRect q)).length := by
    rw [AdaptiveTape.NativeLiveSignedJoin.zipFair_length_local,
      AdaptiveTape.NativeLiveSignedJoin.zipFair_length_local]
    exact hzacc
  have hlenI : z < (zipFair ([] : List Word) ([] : List Word)
      (decAcc q, decSrc q)).length := by
    rw [AdaptiveTape.NativeLiveSignedJoin.zipFair_length_local]
    exact hzacc
  rw [hget, List.getElem_map,
    AdaptiveTape.NativeLiveSignedJoin.zipFair_get_local _ _ _ _ z hlenI,
    AdaptiveTape.NativeLiveSignedJoin.zipFair_get_local _ _ _ _ z hzacc]

/-- Common padded arity of the actual aligned stream: max chunk length
over the three decoded labels. -/
def arityOf (q : AdaptiveTape.NativeLiveSignedJoin.SignedJoinInput) : ℕ :=
  max (maxStreamLen (decAcc q))
    (max (maxStreamLen (decSrc q)) (maxStreamLen (decRect q)))

/-- Common padded word width of the actual aligned stream: max word
length over all chunks of the three decoded labels. -/
def wordWidthOf (q : AdaptiveTape.NativeLiveSignedJoin.SignedJoinInput) : ℕ :=
  max (maxWordLenList (decAcc q))
    (max (maxWordLenList (decSrc q)) (maxWordLenList (decRect q)))

/-- **Every row of the actual aligned bank is at the common padded
width `(arityOf q, wordWidthOf q)`**, pads included: row `z` past the
end of the src/rect label is the pad chunk `[]` (length `0`, no words),
and interior rows are the decoded chunks themselves. -/
theorem alignedBank_rows_rowAtPad
    (q : AdaptiveTape.NativeLiveSignedJoin.SignedJoinInput) :
    ∀ r ∈ (alignedBank q).2, RowAtPad r (arityOf q) (wordWidthOf q) := by
  intro r hr
  obtain ⟨z, hz, rfl⟩ := List.mem_iff_getElem.mp hr
  rw [alignedBank_get q z hz]
  unfold arityOf wordWidthOf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (le_maxStreamLen (List.getElem_mem _)).trans (le_max_left _ _)
  · exact length_getD_le.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact length_getD_le.trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro w hw
    exact (le_maxWordLenList (List.getElem_mem _) hw).trans (le_max_left _ _)
  · intro w hw
    exact (word_le_of_getD hw).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro w hw
    exact (word_le_of_getD hw).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **Actual finite stream at the common budget.**  For the real
aligned bank of a join input (template `(q.1, q.2.1)`, output
`signedJoin q` by `signedJoin_eq_bank`), the uniform bank clock is at
most scan terms plus `(decodeLabel acc).length` rows times the one
common budget at `(arityOf q, wordWidthOf q)`; and the summed per-row
clocks factor the same way.  Alignment (segment + zip) is consumed as
`alignedBank`, not reimplemented. -/
theorem alignedBank_bankClock_le :
    ∃ (a : FieldTemplate × AlignedRecord → ℕ) (C e : ℕ),
      Computes a uniformKernelPair ∧
      (∀ (tpl : FieldTemplate) (r : AlignedRecord),
        a (tpl, r) ≤ C * (size tpl + recordWidth r + 1) ^ e) ∧
      ∀ q : AdaptiveTape.NativeLiveSignedJoin.SignedJoinInput,
        bankClock a (alignedBank q)
          ≤ bankTimeCommon C e (arityOf q) (wordWidthOf q) (alignedBank q) ∧
        costSum (rowClock a (alignedBank q).1) (alignedBank q).2
          ≤ (decAcc q).length
            * commonBudget C e (alignedBank q).1 (arityOf q) (wordWidthOf q) ∧
        (alignedBank q).1 = (q.1, q.2.1) := by
  obtain ⟨a, C, e, hcomp, hbound, hbank⟩ := uniformBank_rowAtPad_bound
  refine ⟨a, C, e, hcomp, hbound, fun q => ?_⟩
  have hrows := alignedBank_rows_rowAtPad q
  obtain ⟨h1, h2⟩ := hbank (alignedBank q).1 (alignedBank q).2
    (arityOf q) (wordWidthOf q) hrows
  refine ⟨h1, ?_, alignedBank_fst q⟩
  rwa [alignedBank_length q] at h2

/-- **Composed signed join repriced at rows × common budget.**  The
checked `signedJoin_uniformBank_bounded` task (header leaf `t1` +
segment/zip scan + `bankClock a (alignedBank q)`, output exactly
`signedJoin q`) with only the bank-clock part replaced by
`bankTimeCommon` at the actual stream's `(arityOf q, wordWidthOf q)`:
time is `(t1 q + size (prep q)) + 2*(size rows + (rows+1)*size tpl
+ rows * commonBudget) + rows`.  The header leaf `t1 ≤ C1*(size q+1)^e1`
is inherited verbatim; nothing about alignment is redone. -/
theorem signedJoin_rowRate_bounded :
    ∃ (a : FieldTemplate × AlignedRecord → ℕ) (C e : ℕ)
      (t1 : AdaptiveTape.NativeLiveSignedJoin.SignedJoinInput → ℕ) (C1 e1 : ℕ),
      Computes a uniformKernelPair ∧
      (∀ (tpl : FieldTemplate) (r : AlignedRecord),
        a (tpl, r) ≤ C * (size tpl + recordWidth r + 1) ^ e) ∧
      Computes t1 prep ∧
      (∀ q, t1 q ≤ C1 * (size q + 1) ^ e1) ∧
      (∀ q, bankClock a (alignedBank q)
        ≤ bankTimeCommon C e (arityOf q) (wordWidthOf q) (alignedBank q)) ∧
      BoundedTask
        (fun q => (t1 q + size (prep q))
          + bankTimeCommon C e (arityOf q) (wordWidthOf q) (alignedBank q))
        (fun q => size q + size (prep q) + size (alignedBank q)
          + ((t1 q + size (prep q))
            + bankTimeCommon C e (arityOf q) (wordWidthOf q) (alignedBank q)))
        (fun q => send q)
        (fun q => send (AdaptiveTape.NativeLiveSignedJoin.signedJoin q)) := by
  obtain ⟨a, C, e, t1, C1, e1, hcompPair, hbound, hcompPrep, ht1, _, htask⟩ :=
    signedJoin_uniformBank_bounded
  have hbankle : ∀ q : AdaptiveTape.NativeLiveSignedJoin.SignedJoinInput,
      bankClock a (alignedBank q)
        ≤ bankTimeCommon C e (arityOf q) (wordWidthOf q) (alignedBank q) :=
    fun q => bankClock_le_rows_mul_common hbound (alignedBank q).1
      (alignedBank q).2 (arityOf q) (wordWidthOf q)
      (alignedBank_rows_rowAtPad q)
  refine ⟨a, C, e, t1, C1, e1, hcompPair, hbound, hcompPrep, ht1, hbankle, ?_⟩
  refine htask.mono (fun q => ?_) (fun q => ?_)
  · unfold totalClock
    exact Nat.add_le_add_left (hbankle q) _
  · unfold totalClock
    have := hbankle q
    omega

#print axioms recordWidth_eq
#print axioms recordWidth_le_of_rowAtPad
#print axioms uniformBank_rowAtPad_bounded
#print axioms alignedBank_rows_rowAtPad
#print axioms signedJoin_rowRate_bounded

end

end AdaptiveTape.NativeFieldRowRate
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
