/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAddressMatrix

/-!
# The live mask word of the native frame: layout, streaming entries, star delivery

`AdaptiveNativeAddressMatrix` names the matrix at the `reduceAddress` seam and produces it
from a mask word, but its matrix argument is an abstract `bits : List Bool`.  This module
supplies the missing producer end of that seam: it identifies that word with the packet's
**own stored bit field** at the record the stage actually reads, proves that the layout
indices `FlatAtlas.maskIdx` are actual in-bounds positions of that field, turns the entry
map into one bounded streaming read (never an `l × l` bank), and delivers the star-refined
reduction of the *live* address matrix through the exact minor factorization.

## The producer/consumer seam, exactly

* **Producer (`Packet.bits`).**  `AdaptivePacketSlice.PacketAddress p` is the record type
  `SpanKey p.P p.G p.B (Block 2 p.n)`; the packet stores one word per record,
  `InterchangeROMBinary.Packet.bits`, with `Packet.exactWidth : (bits u).length = w`.  The
  whole stage bank is `Strip.stripe q.rows (send ∘ q.bits)` (the pivot stage's `chain`,
  `PivotBatchSpec.hx`), so the record word is the only mask data that exists.
* **Layout.**  `TemplateMasks.mask` (and therefore `addressMatrix`, which is
  `TemplateMasks.matrix`) reads position `FlatAtlas.maskIdx l t side key v =
  (side * t + key) * l + v` of that word — labels `0 .. l-1`, keys `0 .. t-1`, sources
  after destinations.  `liveMask p u = p.bits u` is the live word; `stageMatrix p u l t =
  addressMatrix (liveMask p u) l t` is the stage matrix.
* **Consumer (`GeneratedStageData.reduceAddress`).**  Its matrix argument is forced by an
  accepted minor certificate (`middle_eq_inv_minor`, `minor_factor_eq`); this module
  composes that factorization with the star-refined alternative reduction
  (`AdaptiveNativeStarStage.lvStarReduction`) of the live address matrix.

## What is proved (all with no data supplied)

**1. The word is the packet's, not a supplied stripe.**
`liveMask_length` reads the width off `Packet.exactWidth`; `child_liveMask` /
`restore_liveMask` show that the slotted child word (`Slice.child`) and the restored word
(`Slice.restore`) are the parent packet's stored field at an actual record, so every word
a native stage can reach is `p.bits u` for the original packet `p`; and
`stageMatrix_eq_of_live` says any word that agrees with `p.bits u` gives the same matrix
(the matrix is a function of the live descriptor).

**2. The indices are actual positions (`no default`).**
`maskIdx_lt_two_mul` bounds every mask index by `2 * t * l`; with the stage geometry
`2 * t * l ≤ w` (`maskIdx_lt_liveMask`) every read is in bounds, and
`mask_eq_getElem` / `maskEntry_eq_getElem` replace the `getD … false` default by the
actual stored bit.  `stageEntry_eq` is the entry formula with those live entries.

**3. One bounded streaming entry read, no `l²` bank.**
`entryTrace` is the exact list of positions read to produce one entry; it is `2 * t` long
(`entryTrace_length`) and all its positions are in bounds (`entryTrace_lt`).  A streamed
column is `columnStream` (`l` values, `columnStream_length`), its read trace is
`columnTrace` (`l * (2 * t)` positions, `columnTrace_length`, in bounds by
`columnTrace_lt`), it fits in one pass of the stripe (`columnTrace_length_le_width`), and
it is `l` times cheaper than materializing the `l × l` bank (`bankTrace`, `bankTrace_length`,
`columnTrace_lt_bankTrace`).  `columnStream_length_lt_bank` says the streamed column of
values itself is `l` long, never `l * l`.  On the computability side, `liveEntryPR` and
`liveEntryPR_eval` are the `EntryPR` adapter of `Raw` at the packet's own live word — one
`getD` per flag, evaluated per coordinate — so the consumer streams entries instead of
building the matrix.

The trace lengths are a **read-count model** of those `getD` calls (one position per
flag), not a runtime, arena or ledger claim; this module makes no such budget claim.

**4. Star-refined factorization and delivery at the live matrix.**
`liveRect` is the incidence family *spelled by* the live word, `maskRepresents_liveRect`
shows the word represents it, and `liveStageMatrix_eq_rectangleMatrix_own` proves the
stage address matrix is literally that family's `rectangleMatrix` — so no rectangle family
is supplied either.  `liveRowsLocal` gives the odd-denominator invariant from integrality;
`liveStarReduction` is the star-refined alternative reduction of the live address matrix,
with the `8 * l` ledger (`liveStarReduction_ledger`), `IsStar` batches
(`liveStarReduction_isStar_left/right`), the exact product identity
(`liveStarReduction_product`), the emitted-order identities
(`liveStarReduction_flatten_left/right`, `liveStarReduction_order`), the split
"star order then diagonal" (`liveStarReduction_stream_decompose`), the live cell order
(`liveStarReduction_cells`) and odd-denominator coefficients
(`liveStarReduction_coefficients_local`).  `liveMiddle_eq_inv_minor` records the forced
`reduceAddress` input, and `liveDelivery` composes it with the ordered star batches:
`L * (A.submatrix id c.col * c.middle * A.submatrix c.row id) * R = diagonal base.diagonal`.
`livePivotReductionCert_star` is the same bundle in exactly the shape of
`pivotReductionCert`, at the live matrix, with the generator's own coefficient table.

**No Hamming label matrix is used anywhere**: the family is read off the live mask
(`liveRect`), and the root family's `hammingLabelMatrix` is not substituted.  No pivot,
selection, schedule, matrix family or flat stripe is supplied; the production modules and
the endpoint qualifier are untouched.

## Residuals (unchanged by this module)

* The map from star batches to recursive child packets (the `uses` function of a
  `PivotBatchSpec`) is still not produced; `liveStarReduction_ledger` only gives the
  `8 * l` batch count that such a map would need.
* The front sub-stages (`sourceChart`, `predictorRepair`) and the `PivotBatchSpec` /
  `DestChartSpec` data are not modified here.
* The layout hypothesis `2 * t * l ≤ w` is a geometric fact a concrete stage must
  establish from its own width allocation; nothing here chooses that allocation.
-/

namespace AdaptiveTape
namespace InterchangeNativeMaskEntryStream

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw
open OAI.Computability.NearSquareRoot.Interchange.TemplateMasks
open Matrix
open OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptivePacketSlice
open InterchangeNativeAddressMatrix
open InterchangeNativeStarStage
open AdaptiveTape.InterchangeLeastValuationReduction
open AdaptiveTape.InterchangeLeastValuationPivot
open AdaptiveTape.InterchangeLeastValuationBatch
open Matrix Matrix.TransvectionStruct

/-! ## Layout arithmetic -/

theorem maskIdx_lt_two_mul (l t : ℕ) (s : Bool) (k v : ℕ) (hk : k < t) (hv : v < l) :
    FlatAtlas.maskIdx l t s k v < 2 * t * l := by
  have ht : 0 < t := lt_of_le_of_lt (Nat.zero_le _) hk
  have hl : 0 < l := lt_of_le_of_lt (Nat.zero_le _) hv
  have hk' : k ≤ t - 1 := Nat.le_sub_one_of_lt hk
  have hvlt : v < l := hv
  unfold FlatAtlas.maskIdx
  cases s with
  | false =>
    simp only [Bool.toNat_false, Nat.zero_mul, Nat.zero_add]
    have h1 : k * l ≤ (t - 1) * l := Nat.mul_le_mul_right l hk'
    have h2 : k * l + v < (t - 1) * l + l :=
      Nat.add_lt_add_of_le_of_lt h1 hvlt
    have h3 : (t - 1) * l + l = t * l := by
      rw [← Nat.succ_mul]; congr 1; omega
    have h4 : t * l ≤ 2 * t * l := by
      have : t * l * 1 ≤ t * l * 2 := Nat.mul_le_mul_left _ (by norm_num)
      nlinarith
    omega
  | true =>
    simp only [Bool.toNat_true, Nat.one_mul]
    have h1 : (t + k) * l ≤ (2 * t - 1) * l := by
      apply Nat.mul_le_mul_right; omega
    have h2 : (t + k) * l + v < (2 * t - 1) * l + l :=
      Nat.add_lt_add_of_le_of_lt h1 hvlt
    have h3 : (2 * t - 1) * l + l = 2 * t * l := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega

/-! ## The live mask word and the exact read -/

/-- The live mask word of the packet at the actual record `u`. -/
def liveMask (p : Packet) (u : PacketAddress p) : List Bool := p.bits u

theorem liveMask_length (p : Packet) (u : PacketAddress p) : (liveMask p u).length = p.w :=
  p.exactWidth u

/-- The stage address matrix read off the packet's own bit field at the live record. -/
def stageMatrix (p : Packet) (u : PacketAddress p) (l t : ℕ) : Mat :=
  addressMatrix (liveMask p u) l t

theorem stageMatrix_eq (p : Packet) (u : PacketAddress p) (l t : ℕ) :
    stageMatrix p u l t = matrix (p.bits u) l t := rfl

theorem maskIdx_lt_liveMask (p : Packet) (u : PacketAddress p) (l t : ℕ)
    (hfit : 2 * t * l ≤ p.w) (s : Bool) {k v : ℕ} (hk : k < t) (hv : v < l) :
    FlatAtlas.maskIdx l t s k v < (liveMask p u).length := by
  rw [liveMask_length]
  exact lt_of_lt_of_le (maskIdx_lt_two_mul l t s k v hk hv) hfit

theorem mask_eq_getElem (p : Packet) (u : PacketAddress p) (l t : ℕ)
    (hfit : 2 * t * l ≤ p.w) (s : Bool) {k v : ℕ} (hk : k < t) (hv : v < l) :
    FlatAtlas.mask (liveMask p u) l t s k v =
      (liveMask p u)[FlatAtlas.maskIdx l t s k v]'(maskIdx_lt_liveMask p u l t hfit s hk hv) := by
  unfold FlatAtlas.mask
  exact List.getD_eq_getElem _ _ _

theorem maskEntry_eq_getElem (p : Packet) (u : PacketAddress p) (l t : ℕ)
    (hfit : 2 * t * l ≤ p.w) (s : Bool) {k v : ℕ} (hk : k < t) (hv : v < l) :
    maskEntry (liveMask p u) l t s k v =
      (if (liveMask p u)[FlatAtlas.maskIdx l t s k v]'
            (maskIdx_lt_liveMask p u l t hfit s hk hv) then 1 else 0) := by
  unfold maskEntry flag
  rw [mask_eq_getElem p u l t hfit s hk hv]

/-- One entry's exact formula, in terms of the live mask entries. -/
theorem stageEntry_eq (p : Packet) (u : PacketAddress p) (l t i j : ℕ) :
    stageMatrix p u l t i j = (if i = j then 1 else 0) +
      ∑ k ∈ Finset.range t,
        maskEntry (liveMask p u) l t true k i * maskEntry (liveMask p u) l t false k j :=
  addressMatrix_apply (liveMask p u) l t i j

/-! ## The stage family is the live mask's own incidence family -/

/-- The rectangle family spelled by a mask word: key `k` sends the labels flagged on the
source side to the labels flagged on the destination side. -/
def liveRect (bits : List Bool) (l t : ℕ) (k : Fin t) : Rectangle (Fin l) where
  destinations := Finset.univ.filter fun i => FlatAtlas.mask bits l t true k i
  sources := Finset.univ.filter fun j => FlatAtlas.mask bits l t false k j

/-- The live mask represents its own incidence family. -/
theorem maskRepresents_liveRect (bits : List Bool) (l t : ℕ) :
    MaskRepresents bits (liveRect bits l t) := by
  intro s k v
  cases s with
  | false => simp [liveRect]
  | true => simp [liveRect]

/-- **The stage address matrix is the rectangle matrix of the live mask's own family.**
No rectangle family and no flat stripe are supplied: the family is extracted from the
packet's live word, and the address matrix is its rectangle matrix. -/
theorem liveStageMatrix_eq_rectangleMatrix_own (p : Packet) (u : PacketAddress p)
    (l t : ℕ) :
    addressMatrixQ (liveMask p u) l t =
      rectangleMatrix (K := ℚ) (liveRect (liveMask p u) l t) :=
  addressMatrixQ_eq_rectangleMatrix (maskRepresents_liveRect _ _ _)

/-! ## The read trace of one entry -/

/-- The exact list of positions in the live word that producing entry `(i, j)` reads:
two flag bits `(true, k, i)` and `(false, k, j)` for every key `k < t`. -/
def entryTrace (l t i j : ℕ) : List ℕ :=
  (List.range t).flatMap fun k =>
    [FlatAtlas.maskIdx l t true k i, FlatAtlas.maskIdx l t false k j]

theorem sum_map_eq_length_mul {α : Type} (l : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ a ∈ l, f a = c) : (l.map f).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons,
      ih (fun b hb => h b (List.mem_cons_of_mem a hb)), h a List.mem_cons_self]
    simp only [List.length_cons, Nat.succ_mul]
    omega

theorem flatMap_length_const {α β : Type} (l : List α) (f : α → List β) (c : ℕ)
    (h : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  rw [List.length_flatMap]
  exact sum_map_eq_length_mul l (fun a => (f a).length) c h

theorem entryTrace_length (l t i j : ℕ) : (entryTrace l t i j).length = 2 * t := by
  rw [entryTrace, flatMap_length_const _ _ 2 (fun k _ => by simp)]
  simp [Nat.mul_comm]

theorem entryTrace_lt (p : Packet) (u : PacketAddress p) (l t : ℕ) (hfit : 2 * t * l ≤ p.w)
    {i j : ℕ} (hi : i < l) (hj : j < l) :
    ∀ x ∈ entryTrace l t i j, x < (liveMask p u).length := by
  intro x hx
  simp only [entryTrace, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  obtain ⟨k, hk, rfl | rfl⟩ := hx
  · exact maskIdx_lt_liveMask p u l t hfit true hk hi
  · exact maskIdx_lt_liveMask p u l t hfit false hk hj

/-! ## A streamed column is `l` values, not an `l × l` bank -/

/-- One column of the stage matrix, produced entry by entry at the live record. -/
def columnStream (p : Packet) (u : PacketAddress p) (l t j : ℕ) : List ℕ :=
  (List.range l).map fun i => stageMatrix p u l t i j

theorem columnStream_length (p : Packet) (u : PacketAddress p) (l t j : ℕ) :
    (columnStream p u l t j).length = l := by
  simp [columnStream]

/-- The read trace of the whole streamed column. -/
def columnTrace (l t j : ℕ) : List ℕ :=
  (List.range l).flatMap fun i => entryTrace l t i j

theorem columnTrace_length (l t j : ℕ) : (columnTrace l t j).length = l * (2 * t) := by
  rw [columnTrace, flatMap_length_const _ _ (2 * t) (fun i _ => entryTrace_length l t i j)]
  simp [Nat.mul_comm]

theorem columnTrace_lt (p : Packet) (u : PacketAddress p) (l t : ℕ)
    (hfit : 2 * t * l ≤ p.w) {j : ℕ} (hj : j < l) :
    ∀ x ∈ columnTrace l t j, x < (liveMask p u).length := by
  intro x hx
  simp only [columnTrace, List.mem_flatMap, List.mem_range] at hx
  obtain ⟨i, hi, hxi⟩ := hx
  exact entryTrace_lt p u l t hfit hi hj x hxi

/-- The read trace of a full `l × l` bank materialization. -/
def bankTrace (l t : ℕ) : List ℕ :=
  (List.range l).flatMap fun i => (List.range l).flatMap fun j => entryTrace l t i j

theorem rowTrace_length (l t i : ℕ) :
    ((List.range l).flatMap fun j => entryTrace l t i j).length = l * (2 * t) := by
  rw [flatMap_length_const _ _ (2 * t) (fun j _ => entryTrace_length l t i j)]
  simp [Nat.mul_comm]

theorem bankTrace_length (l t : ℕ) : (bankTrace l t).length = l * l * (2 * t) := by
  rw [bankTrace, flatMap_length_const _ _ (l * (2 * t)) (fun i _ => rowTrace_length l t i)]
  simp [Nat.mul_assoc]

/-- **A streamed column reads `l` times fewer positions than the materialized bank.**
The bank trace is `l` copies of a column-sized read (`rowTrace`), so the streamed read of
one column costs `2 * l * t` positions while materializing the bank costs `2 * l * l * t`. -/
theorem columnTrace_lt_bankTrace {l t : ℕ} (hl : 1 < l) (ht : 0 < t) (j : ℕ) :
    (columnTrace l t j).length < (bankTrace l t).length := by
  rw [columnTrace_length, bankTrace_length]
  have h0 : 0 < 2 * t := by omega
  have h1 : l * (2 * t) < l * (2 * t) * l := by
    conv_lhs => rw [← Nat.mul_one (l * (2 * t))]
    exact Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos (by omega) h0)
  nlinarith

/-- The streamed column of entry values itself never has bank size: it is `l` long, not
`l * l`. -/
theorem columnStream_length_lt_bank {l : ℕ} (hl : 1 < l) (p : Packet) (u : PacketAddress p)
    (t j : ℕ) : (columnStream p u l t j).length < l * l := by
  rw [columnStream_length]
  have : l * 1 < l * l := Nat.mul_lt_mul_of_pos_left hl (by omega)
  simpa using this

/-- The streamed column fits in a single pass of the live stripe: all its reads land in
the first `2 * t * l` positions, which the stage geometry keeps inside the packet width. -/
theorem columnTrace_length_le_width {l t : ℕ} (j : ℕ) (w : ℕ) (hfit : 2 * t * l ≤ w) :
    (columnTrace l t j).length ≤ w := by
  rw [columnTrace_length]
  calc l * (2 * t) = 2 * t * l := by ring
    _ ≤ w := hfit

/-! ## The entry producer is primitive recursive at the live record -/

/-- **The bounded entry producer, at the packet's own live word.**  The bits are the
packet's stored field at the live record (`liveMask p u`), not a separately supplied
stripe: the only hypothesis is that reading that field is primitive recursive. -/
theorem liveEntryPR {X : Type} [Primcodable X] {p : Packet} {u : X → PacketAddress p}
    {l t : X → ℕ} (hb : Primrec fun x => p.bits (u x)) (hl : Primrec l) (ht : Primrec t) :
    EntryPR fun x => stageMatrix p (u x) (l x) (t x) :=
  primrec_addressMatrix hb hl ht

/-- One streamed entry, at actual coordinates `(i, j)`. -/
theorem liveEntryPR_eval {X : Type} [Primcodable X] {p : Packet} {u : X → PacketAddress p}
    {l t : X → ℕ} (hb : Primrec fun x => p.bits (u x)) (hl : Primrec l) (ht : Primrec t)
    {i j : X → ℕ} (hi : Primrec i) (hj : Primrec j) :
    Primrec fun x => stageMatrix p (u x) (l x) (t x) (i x) (j x) :=
  (liveEntryPR hb hl ht).eval Primrec.id hi hj

/-- Any stripe that agrees with the packet's live word gives the same matrix, so the
matrix is a function of the live descriptor, never of a supplied matrix. -/
theorem stageMatrix_eq_of_live {X : Type} {p : Packet} {u : X → PacketAddress p}
    {l t : X → ℕ} {b : X → List Bool} (hlive : ∀ x, b x = p.bits (u x)) (x : X) :
    addressMatrix (b x) (l x) (t x) = stageMatrix p (u x) (l x) (t x) := by
  rw [hlive x]
  rfl

/-! ## The reached word at a slice is the parent's stored field -/

/-- The slotted child's live word is the parent packet's own stored field, at the
record the slot view sends it to.  No flat stripe is introduced. -/
theorem child_liveMask (s : Slice) (u : PacketAddress s.child) :
    liveMask s.child u = s.parent.bits (s.view.cast.symm u) := rfl

/-- The restored packet's live word is the stage's returned word, at the record the
slot view sends it from. -/
theorem restore_liveMask (s : Slice) (bits : PacketAddress s.child → List Bool)
    (width : ∀ k, (bits k).length = s.child.w)
    (u : PacketAddress (s.restore bits width)) :
    liveMask (s.restore bits width) u = bits (s.view.cast u) := rfl

/-- The mask layout of a slotted child fits exactly as it fits its own width. -/
theorem childMaskIdx_lt_liveMask (s : Slice) (u : PacketAddress s.child) (l t : ℕ)
    (hfit : 2 * t * l ≤ s.child.w) (side : Bool) {k v : ℕ} (hk : k < t) (hv : v < l) :
    FlatAtlas.maskIdx l t side k v < (liveMask s.child u).length :=
  maskIdx_lt_liveMask s.child u l t hfit side hk hv

/-! ## Star-refined reduction of the live address matrix -/

/-- The live address matrix has odd denominators in every entry (it is integral). -/
theorem liveRowsLocal (p : Packet) (u : PacketAddress p) (l t : ℕ) :
    RowsLocal (addressMatrixQ (liveMask p u) l t) :=
  addressMatrixQ_rowsLocal (liveMask p u) l t

/-- The star-refined reduction of the live address matrix, at the live record. -/
def liveStarReduction (p : Packet) (u : PacketAddress p) (l t : ℕ) : StarReduction l :=
  lvStarReduction l (addressMatrixQ (liveMask p u) l t) (liveRowsLocal p u l t)

theorem liveStarReduction_base (p : Packet) (u : PacketAddress p) (l t : ℕ) :
    (liveStarReduction p u l t).base =
      lvReductionOutput l (addressMatrixQ (liveMask p u) l t) (liveRowsLocal p u l t) := rfl

/-- **The star-refined product identity at the live address matrix.** -/
theorem liveStarReduction_product (p : Packet) (u : PacketAddress p) (l t : ℕ) :
    (((liveStarReduction p u l t).leftStar.flatten.map toMatrix).prod *
        addressMatrixQ (liveMask p u) l t *
        ((liveStarReduction p u l t).rightStar.flatten.map toMatrix).prod) =
      Matrix.diagonal (liveStarReduction p u l t).base.diagonal :=
  lvStarReduction_product l _ (liveRowsLocal p u l t)

/-- **Every emitted coefficient is in `Z_(2)` at the live address matrix.** -/
theorem liveStarReduction_coefficients_local (p : Packet) (u : PacketAddress p) (l t : ℕ) :
    (∀ tr ∈ (liveStarReduction p u l t).leftStar.flatten, HasOddDenominator tr.c) ∧
      (∀ tr ∈ (liveStarReduction p u l t).rightStar.flatten, HasOddDenominator tr.c) ∧
      (∀ i, HasOddDenominator ((liveStarReduction p u l t).base.diagonal i)) :=
  lvStarReduction_coefficients_local l _ (liveRowsLocal p u l t)

/-- **The star batches are in the emitted order**: the star cut flattens to exactly the
alternative's emitted left/right transvection order. -/
theorem liveStarReduction_order (p : Packet) (u : PacketAddress p) (l t : ℕ) :
    (liveStarReduction p u l t).leftStar.flatten.map TransvectionStruct.c ++
        (liveStarReduction p u l t).rightStar.flatten.map TransvectionStruct.c =
      (liveStarReduction p u l t).base.left.flatten.map TransvectionStruct.c ++
        (liveStarReduction p u l t).base.right.flatten.map TransvectionStruct.c :=
  lvStarReduction_stream_order l _ (liveRowsLocal p u l t)

/-- **The delivered stream is the star order followed by the diagonal.** -/
theorem liveStarReduction_stream_decompose (p : Packet) (u : PacketAddress p) (l t : ℕ) :
    (liveStarReduction p u l t).base.coefficientStream =
      ((liveStarReduction p u l t).leftStar.flatten.map TransvectionStruct.c ++
        (liveStarReduction p u l t).rightStar.flatten.map TransvectionStruct.c) ++
        (List.finRange l).map (liveStarReduction p u l t).base.diagonal :=
  lvStarReduction_stream_decompose l _ (liveRowsLocal p u l t)

/-- **The live cells of the alternative's emitted stream read the star order followed by
the diagonal**, at the live address matrix. -/
theorem liveStarReduction_cells (p : Packet) (u : PacketAddress p) (l t : ℕ) :
    (InterchangeNativeStreamAlternative.lvSlots l (addressMatrixQ (liveMask p u) l t)
        (liveRowsLocal p u l t)).map InterchangeNativeLiveCatalog.cellRatValue =
      ((liveStarReduction p u l t).leftStar.flatten.map TransvectionStruct.c ++
        (liveStarReduction p u l t).rightStar.flatten.map TransvectionStruct.c) ++
        (List.finRange l).map (liveStarReduction p u l t).base.diagonal :=
  lvStarReduction_cells l _ (liveRowsLocal p u l t)

/-- **Delivery through the exact minor factorization and the star order.**  The accepted
minor certificate forces `A.submatrix id c.col * c.middle * A.submatrix c.row id = A`
(`minor_factor_eq`), and the star-refined batches of the live address matrix consume that
factorization in their emitted order, delivering the recorded diagonal. -/
theorem liveDelivery (p : Packet) (u : PacketAddress p) (l t h : ℕ)
    (c : Interchange.MinorROM.Code (Fin l) ℚ h)
    (hvalid : Interchange.MinorROM.valid (addressMatrixQ (liveMask p u) l t) c = true) :
    ((liveStarReduction p u l t).leftStar.flatten.map toMatrix).prod *
        ((addressMatrixQ (liveMask p u) l t).submatrix id c.col * c.middle *
          (addressMatrixQ (liveMask p u) l t).submatrix c.row id) *
        ((liveStarReduction p u l t).rightStar.flatten.map toMatrix).prod =
      Matrix.diagonal (liveStarReduction p u l t).base.diagonal := by
  rw [minor_factor_eq _ c hvalid]
  exact liveStarReduction_product p u l t

/-- The delivered middle matrix is the inverse of the selected live minor: the exact
matrix the `reduceAddress` seam receives is forced by the live descriptor. -/
theorem liveMiddle_eq_inv_minor (p : Packet) (u : PacketAddress p) (l t h : ℕ)
    (c : Interchange.MinorROM.Code (Fin l) ℚ h)
    (hvalid : Interchange.MinorROM.valid (addressMatrixQ (liveMask p u) l t) c = true) :
    c.middle = ((addressMatrixQ (liveMask p u) l t).submatrix c.row c.col)⁻¹ :=
  middle_eq_inv_minor _ c hvalid

/-! ## The live matrix at the two reduction seams -/

/-- **The concrete input identity at the live word.**  When the packet's own bit field
represents the stage's rectangle family, the rational stage address matrix is literally
that family's `rectangleMatrix`. -/
theorem liveStageMatrix_eq_rectangleMatrix {l t : ℕ} {p : Packet} {u : PacketAddress p}
    {r : Fin t → Rectangle (Fin l)} (hr : MaskRepresents (liveMask p u) r) :
    addressMatrixQ (liveMask p u) l t = rectangleMatrix (K := ℚ) r :=
  addressMatrixQ_eq_rectangleMatrix hr

/-- The mod-`p` reading of the same live word: the ROM middle matrix is the entrywise
`ZMod (p+1)` image of the live address matrix. -/
theorem liveStageMatrix_interpret (p : Packet) (u : PacketAddress p) (ell l t : ℕ)
    (i j : Fin l) :
    interpret ell l l (addressMatrix (liveMask p u) l t) i j =
      ((addressMatrix (liveMask p u) l t i j : ℕ) : ZMod (ell + 1)) :=
  addressMatrix_interpret ell l t (liveMask p u) i j

/-- The produced matrix lands in the production reduction seam, at the live word. -/
theorem liveStageMatrix_reduceAddress_spec (parameter w : ℕ) (p : Packet)
    (u : PacketAddress p) (l t : ℕ) :
    ((generateStageData parameter w).reduceAddress
        (addressMatrixQ (liveMask p u) l t)).Spec
      (addressMatrixQ (liveMask p u) l t) (3 * l) :=
  addressMatrix_reduceAddress_spec parameter w (liveMask p u) l t

/-- The produced matrix lands in the alternative seam, at the live word. -/
theorem liveStageMatrix_reduceAddressLV_eq (parameter w : ℕ) (p : Packet)
    (u : PacketAddress p) (l t : ℕ) :
    (generateStarStageData parameter w).reduceAddressLV
        (addressMatrixQ (liveMask p u) l t) (liveRowsLocal p u l t) =
      InterchangeNativeStarStage.lvStarReduction l
        (addressMatrixQ (liveMask p u) l t) (liveRowsLocal p u l t) :=
  generateStarStageData_reduceAddressLV_eq parameter w l _ _

/-! ## The star cut of the live address matrix -/

theorem liveStarReduction_isStar_left (p : Packet) (u : PacketAddress p) (l t : ℕ) :
    ∀ s ∈ (liveStarReduction p u l t).leftStar, IsStar s :=
  (liveStarReduction p u l t).isStar_left

theorem liveStarReduction_isStar_right (p : Packet) (u : PacketAddress p) (l t : ℕ) :
    ∀ s ∈ (liveStarReduction p u l t).rightStar, IsStar s :=
  (liveStarReduction p u l t).isStar_right

theorem liveStarReduction_flatten_left (p : Packet) (u : PacketAddress p) (l t : ℕ) :
    (liveStarReduction p u l t).leftStar.flatten =
      (liveStarReduction p u l t).base.left.flatten :=
  (liveStarReduction p u l t).flatten_left

theorem liveStarReduction_flatten_right (p : Packet) (u : PacketAddress p) (l t : ℕ) :
    (liveStarReduction p u l t).rightStar.flatten =
      (liveStarReduction p u l t).base.right.flatten :=
  (liveStarReduction p u l t).flatten_right

/-- **The `8 * l` star ledger at the live address matrix.** -/
theorem liveStarReduction_ledger (p : Packet) (u : PacketAddress p) (l t : ℕ) :
    (liveStarReduction p u l t).leftStar.length +
        (liveStarReduction p u l t).rightStar.length ≤ 8 * l :=
  lvStarReduction_ledger l _ (liveRowsLocal p u l t)

/-- **The alternative certificate at the live address matrix**, in exactly the shape of
`pivotReductionCert`: the star refinement, its ledger, the exact matrix identity, the
order identity and the generator's coefficient table, all read off the packet's own
live mask word.  This is the `reduceAddress`-seam certificate for the live stage, with no
Hamming label matrix substituted. -/
theorem livePivotReductionCert_star (parameter w threshold : ℕ) (p : Packet)
    (u : PacketAddress p) (l t : ℕ) :
    let A := addressMatrixQ (liveMask p u) l t
    let hA := liveRowsLocal p u l t
    let Ms := [A]
    let hMs : ∀ M ∈ Ms, RowsLocal M := fun M hM => by
      rw [List.mem_singleton] at hM
      rw [hM]
      exact hA
    let data := generateStarStageData parameter w
    let cs := starCatalogStream Ms hMs
    let b := data.coefficientRadix threshold cs
    (∀ M (hM' : M ∈ Ms),
      let o := data.reduceAddressLV M (hMs M hM')
      o.leftStar.length + o.rightStar.length ≤ 8 * l ∧
        (o.leftStar.flatten.map toMatrix).prod * M *
            (o.rightStar.flatten.map toMatrix).prod = Matrix.diagonal o.base.diagonal ∧
        (o.leftStar.flatten.map TransvectionStruct.c ++
            o.rightStar.flatten.map TransvectionStruct.c =
          o.base.left.flatten.map TransvectionStruct.c ++
            o.base.right.flatten.map TransvectionStruct.c)) ∧
    b.Prime ∧ threshold < b ∧ stageReserve parameter w < b ∧
    (∀ M (hM' : M ∈ Ms), ∀ q ∈ (lvReductionOutput l M (hMs M hM')).coefficientStream,
      ((generateStarStageData parameter w).coefficientTable threshold cs q = none ↔ q = 0) ∧
      ∀ f, OAI.Computability.IntegerMultiplication.Port.Token q
        (((generateStarStageData parameter w).coefficientTable threshold cs q).stamp f)) :=
  pivotReductionCert_star parameter w threshold l _ _

end InterchangeNativeMaskEntryStream
end AdaptiveTape

/-! ## Axiom audit -/

#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.maskIdx_lt_two_mul
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.liveMask_length
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.maskIdx_lt_liveMask
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.mask_eq_getElem
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.maskEntry_eq_getElem
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.entryTrace_length
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.entryTrace_lt
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.columnTrace_length
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.columnTrace_lt
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.bankTrace_length
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.columnTrace_lt_bankTrace
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.columnStream_length_lt_bank
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.columnTrace_length_le_width
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.liveEntryPR
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.liveEntryPR_eval
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.child_liveMask
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.restore_liveMask
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.liveRect
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.maskRepresents_liveRect
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.liveStageMatrix_eq_rectangleMatrix_own
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.liveRowsLocal
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.liveStarReduction_product
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.liveStarReduction_ledger
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.liveStarReduction_order
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.liveStarReduction_stream_decompose
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.liveStarReduction_cells
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.liveDelivery
#print axioms AdaptiveTape.InterchangeNativeMaskEntryStream.livePivotReductionCert_star
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
