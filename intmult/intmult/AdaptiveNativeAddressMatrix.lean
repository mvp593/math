/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterchangeGenerator
import AdaptiveNativeStarStage
import InterchangeSaturatedBasis
import OAI.Computability.NearSquareRoot.InterchangeTemplateMasks
import OAI.Computability.NearSquareRoot.InterchangeROMRepairPRMatrix
import OAI.Computability.NearSquareRoot.InterchangeMinorVerifier

/-!
# The address matrix of a native interchange stage, read from its live descriptor

## Where the matrix at the `reduceAddress` seam has to come from

`AdaptiveInterchangeWorkDraft.emitNativeStep` produces a `NativePacketStep` whose `run`
field is the physical frame body; the emitted main-slot children are the recursive
`reduceAddress` calls.  The whole chain, with the exact seam named at every step:

* `AdaptiveInterchangeWorkDraft.NativePacketStep.run` (`emitNativeStep`, `emitPacketFrames`)
  is filled by `AdaptiveInterchangeFrameExec.CompiledWideFrame.run`, i.e. by the fixed
  main-slot `Cmd` of `WideStageData`.
* `WideStageData.pivotStage` is `buildPivotStage F.pivotSpec` for a
  `AdaptiveInterchangePivotHeader.PivotBatchSpec` (`AdaptiveNativeFrame.NativeFrame`); its
  emitted child list is `F.pivotSpec.uses` (`base_pivotStage_calls`), and
  `PivotBatchSpec.chain` is stated on the **live packet records**
  `Strip.stripe q.rows (send ∘ q.bits)` — the packet row bank together with the packet's own
  mask bits.  `PivotBatchSpec.deliver` is the coefficient fan-out.
* `PivotBatchSpec` is produced by `AdaptiveInterchangePivotHeader.buildPivotStage`, whose
  data come from `pivotReductionCert`.  That is the only place a matrix enters:
  `pivotReductionCert` states its contract for a *supplied* catalog
  `Ms : List (Matrix (Fin r) (Fin r) ℚ)` of "rational address matrices", and the contract
  is `generateStageData_reduceAddress_spec`:
  `(generateStageData parameter w).reduceAddress M` has `Spec M (3 * r)`.
* `GeneratedStageData.reduceAddress` is `finiteReductionOutput r` — an elimination of an
  arbitrary `r × r` rational matrix.  Nothing in the tree constructs `Ms`; the production
  generator has no address-matrix field, and `AdaptiveNativeLiveCatalog` records the same
  gap as residual 1 for the coefficient side.

So the exact input seam is the matrix argument of
`Interchange.GeneratedStageData.reduceAddress`, and the question this file answers is:
**which matrix is that, at a native stage, and where is it read from?**

The two candidate sources in the native records are

* the slot chart of `AdaptiveNativeChartLayout` (`chartRows`, keyed by the spectator key
  `(before, gap, suffix)` with the two active wings as the chart axes): the chart rows are
  the stage's row bank in spectator-block order, re-read from `mainRead`
  (`AdaptiveInterchangeSlotRows.mainRead_stripe`); the chart header's third field is the
  *coefficient schedule*, explicitly supplied by the pivot stage and not the address
  matrix; and
* the predictor/repair stage, whose accepted data is the `InterchangeROMRepair.Raw`
  record `(prime, radix, arity, reserve, labels, rectangles, rank, incidence, bits,
  charts, rows, cols, middle, tape)`; `Raw.bits` is the stage's **mask table** and
  `Raw.read rank middle` is the reduced middle matrix, while the packed predictor is run
  on the same mask (`TemplateMasks.matrix`, `SwapRepair`).

The authoritative address matrix is therefore the **rectangle (mask Gram) matrix of the
stage's live mask**, not a matrix over the generator's label enumeration:

`addressMatrix bits l t i j = (if i = j then 1 else 0) + #{(side = true, key) : the key
has destination `i` and source `j`}`,

i.e. `TemplateMasks.matrix bits l t`, read at the packet's own bit stripe
(`FlatAtlas.maskIdx`), with the packet's label and key counts `l` and `t`.

## What is proved

* `addressMatrix` is the stage address matrix; `addressMatrix_apply` gives its exact
  entry formula; `addressMatrixQ` is its exact rational lift and
  `addressMatrixQ_rowsLocal` shows every entry has an odd denominator, so the produced
  matrix is a legal input to both reduction seams (`reduceAddress` has no hypothesis,
  `StarStageData.reduceAddressLV` needs exactly `RowsLocal`).
* `addressMatrixQ_eq_rectangleMatrix`: with the stage's `MaskRepresents` certificate, the
  rational matrix is *literally* the `rectangleMatrix` of the stage's rectangle family.
  This is the concrete input identity: the matrix is a function of the live mask, never
  supplied.
* `addressMatrix_interpret`: the matrix the ROM reduction reads
  (`Raw.interpret p l l (addressMatrix bits l t)`) is the entrywise `ZMod (p+1)` image of
  that same live descriptor — the mod-`p` middle matrix and the rational address matrix
  are two readings of one object.
* `primrec_addressMatrix`: the entry producer is primitive recursive in
  `(bits, l, t)`, i.e. a bounded tape adapter in the `EntryPR` sense used by the packed
  predictor (`InterchangeROMRepair.Raw.EntryPR`), built from the existing live fields.
* `middle_eq_inv_minor`, `minor_factor_eq`, `middle_unique`: **the exact `reduceAddress`
  input identity**.  For the stage address matrix `A` and an accepted minor certificate
  `c` (`MinorROM.Code`), `A.submatrix c.row c.col * c.middle = 1`,
  `c.middle = (A.submatrix c.row c.col)⁻¹` and
  `A.submatrix id c.col * c.middle * A.submatrix c.row id = A`.  Hence the input matrix of
  `reduceAddress` is *forced* by the live address matrix and the stage's two selections:
  it is the inverse of the selected minor, uniquely determined by `A.submatrix c.row
  c.col * M = 1`, and it cannot be an independent "address matrix family" chosen at the
  call site.
* `liveCodeTwo_middle_not_zeroOne` / `reduceAddress_input_not_zeroOne`: a concrete live two-label mask whose address matrix is the `0/1`
  matrix `!![1,1;0,1]`, for which the forced `reduceAddress` input is `!![1,-1;0,1]`.
  This refutes the tempting shortcut of plugging a `0/1` label matrix into the seam.
* `subfamily_zero`, `subfamily_one`, `subfamily_ne_full`: the exact distinction from the
  Hamming label matrix (and `pairRect_ne_full`, the same statement at two labels with every
  hypothesis discharged, and `addressMatrix_ne_hammingLabelMatrix`, the instance at the
  production node family).  `rectangleMatrix` of a **proper** rectangle sub-family (a stage
  mask that omits a key) is zero at that key's own label pair, while the full family's
  matrix is one there; and by `rectangleMatrix_hammingRectangle` the full family is
  exactly `hammingLabelMatrix`.  So the Hamming label matrix is the address matrix of the
  root stage only — the matrix `AdaptiveNativeStarStage.stageLabelMatrix` used for the
  `8*r` ledger is the root's address matrix over the generator's label enumeration, and
  is *not* the matrix at the `reduceAddress` seam of any stage.
* `addressMatrix_reduceAddress_spec`, `addressMatrix_reduceAddressLV_eq`: the produced matrix
  lands in both reduction seams with no supplied data (the production `Spec (3 * l)` and
  the alternative's exact star identity at `RowsLocal`).

Nothing here modifies the production reduction, the generator bundle, the window
allocation `liveWidths`, or the endpoint qualifier; no pivot, selection or schedule is
supplied anywhere.  What is still missing is the map from star batches to recursive child
packets and the concrete `DeliverSpec`, and the stage-level `PivotBatchSpec` data of the
two front sub-stages (unchanged by this file).

## Cost note (a residual risk for the ledger)

The adapter is an entry producer: each entry is one `getD` read of the live mask stripe at
`maskIdx l t side key v` plus one multiply, so *streaming* the matrix at the seam costs
`l * t` reads per streamed entry family and `l^2` entries for a full materialization.  An
`l × l` materialization of a wide stage would not fit the pivot ledger, so a consumer must
stream entries (as `EntryPR`-style call sites do) rather than build the matrix.  This file
does not claim a ledger bound for either choice.
-/

namespace AdaptiveTape
namespace InterchangeNativeAddressMatrix

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw
open OAI.Computability.NearSquareRoot.Interchange.TemplateMasks
open Matrix
open OAI.Computability.NearSquareRoot.AdaptiveTape
open InterchangeNativeStarStage

/-! ## 1. The address matrix of a stage, read from its live mask descriptor -/

/-- A stage's live mask entry.  This is exactly the packet's own bit stripe entry
`FlatAtlas.mask bits l t side key v = bits[(side * t + key) * l + v]`, the record the
native frame carries in `InterchangeROMBinary.Packet.bits` (and `Raw.bits` / `Data.mask`
in the flat form). -/
abbrev maskEntry (bits : List Bool) (l t : ℕ) (s : Bool) (key v : ℕ) : ℕ :=
  flag bits l t s key v

/-- **The address matrix of a stage.**  Rows index destinations and columns sources, both
in the packet's own unary label order `0 .. l-1`; key `k` contributes one to entry
`(i, j)` iff label `i` is a destination and label `j` a source of that key.  The diagonal
is the ident part, exactly as in `rectangleMatrix`. -/
abbrev addressMatrix (bits : List Bool) (l t : ℕ) : Mat :=
  matrix bits l t

/-- Exact entry formula of the address matrix, in terms of the live mask entries. -/
theorem addressMatrix_apply (bits : List Bool) (l t i j : ℕ) :
    addressMatrix bits l t i j =
      (if i = j then 1 else 0) +
        ∑ k ∈ Finset.range t, maskEntry bits l t true k i * maskEntry bits l t false k j :=
  rfl

/-- The exact rational lift of the stage address matrix.  `reduceAddress` consumes
`Matrix (Fin r) (Fin r) ℚ`, and this is the matrix read off the live descriptor. -/
def addressMatrixQ (bits : List Bool) (l t : ℕ) : Matrix (Fin l) (Fin l) ℚ :=
  fun i j => (addressMatrix bits l t i j : ℚ)

@[simp] theorem addressMatrixQ_apply (bits : List Bool) (l t : ℕ) (i j : Fin l) :
    addressMatrixQ bits l t i j = (addressMatrix bits l t i j : ℚ) := rfl

/-- Every integral rational has an odd denominator. -/
theorem hasOddDenominator_natCast (n : ℕ) : HasOddDenominator (n : ℚ) :=
  ⟨(n : ℤ), 1, by norm_num, one_ne_zero, by simp⟩

/-- **Every entry of the address matrix is an integer, hence has an odd denominator.**
This is what makes the produced matrix a legal argument to the least-valuation
alternative's `reduceAddressLV` (whose only hypothesis is `RowsLocal`), and it makes the
production `reduceAddress` applicable without any hypothesis at all. -/
theorem addressMatrixQ_rowsLocal (bits : List Bool) (l t : ℕ) :
    RowsLocal (addressMatrixQ bits l t) :=
  fun _ _ => hasOddDenominator_natCast _

/-- The mask entry cast to `ℚ` is the indicator of the live bit. -/
theorem maskEntry_cast (bits : List Bool) (l t : ℕ) (s : Bool) (key v : ℕ) :
    ((maskEntry bits l t s key v : ℕ) : ℚ) =
      if FlatAtlas.mask bits l t s key v then 1 else 0 := by
  unfold maskEntry flag
  split_ifs <;> simp

/-- **The concrete input identity.**  When the live mask represents the stage's
rectangle family, the rational address matrix is *literally* that family's
`rectangleMatrix` (the diagonal plus the containment sum).  No data is supplied: the
family and the mask are the same live record. -/
theorem addressMatrixQ_eq_rectangleMatrix {l t : ℕ} {bits : List Bool}
    {r : Fin t → Rectangle (Fin l)} (hr : TemplateMasks.MaskRepresents bits r) :
    addressMatrixQ bits l t = rectangleMatrix (K := ℚ) r := by
  ext i j
  change ((addressMatrix bits l t i j : ℕ) : ℚ) = rectangleMatrix (K := ℚ) r i j
  rw [addressMatrix_apply, rectangleMatrix, Matrix.of_apply]
  push_cast
  congr 1
  · simp only [Fin.val_inj]
  · rw [← Fin.sum_univ_eq_sum_range (fun x =>
      ((maskEntry bits l t true x (i : ℕ) : ℕ) : ℚ) *
        ((maskEntry bits l t false x (j : ℕ) : ℕ) : ℚ))]
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [maskEntry_cast, maskEntry_cast]
    have h1 := hr true b i
    have h2 := hr false b j
    split_ifs <;> simp_all

/-- **The matrix the ROM reduction reads is the same live record.**  The `ZMod (p+1)`
matrix `Raw.interpret p l l (addressMatrix bits l t)` is the entrywise image of the
rational address matrix; the mod-`p` "middle" matrix of the predictor and the rational
address matrix are two readings of one descriptor. -/
theorem addressMatrix_interpret (p l t : ℕ) (bits : List Bool) (i j : Fin l) :
    interpret p l l (addressMatrix bits l t) i j =
      ((addressMatrix bits l t i j : ℕ) : ZMod (p + 1)) :=
  rfl

/-! ## 2. The bounded tape adapter: the entry producer is primitive recursive -/

/-- **The exact bounded tape adapter.**  The address matrix is produced from the live
descriptor `(bits, l, t)` by the primitive-recursive entry producer `EntryPR` used by the
packed predictor (`Raw.EntryPR`), via the existing `TemplateMasks.primrec_matrix`.  It
reads each entry with a bounded index computation `maskIdx l t side key v`, so the whole
matrix is a bounded tape function of the packet's own mask stripe, the label count and the
key count — no matrix, selection or schedule is supplied. -/
theorem primrec_addressMatrix {X : Type} [Primcodable X]
    {bits : X → List Bool} {l t : X → ℕ}
    (hb : Primrec bits) (hl : Primrec l) (ht : Primrec t) :
    EntryPR fun x => addressMatrix (bits x) (l x) (t x) :=
  TemplateMasks.primrec_matrix hb hl ht

/-- Single-entry form of the adapter, for call sites that stream entries. -/
theorem primrec_addressMatrix_entry {X : Type} [Primcodable X]
    {bits : X → List Bool} {l t : X → ℕ}
    (hb : Primrec bits) (hl : Primrec l) (ht : Primrec t) :
    Primrec fun a : X × ℕ × ℕ => addressMatrix (bits a.1) (l a.1) (t a.1) a.2.1 a.2.2 :=
  primrec_addressMatrix hb hl ht

/-! ## 3. The exact `reduceAddress` input identity

`MinorROM.Code` is the accepted certificate of the stage's selected minor: two injections
`row`, `col` into the label set and a candidate middle matrix.  The two contract fields
(`A.submatrix row col * middle = 1` and
`A.submatrix id col * middle * A.submatrix row id = A`) *define* the matrix that the pivot
reduction consumes; the following three theorems extract them for the cut point
`GeneratedStageData.reduceAddress`, whose argument has exactly this type. -/

section Seam

variable {l h : ℕ}

/-- **The `reduceAddress` input is the inverse of the selected minor.**  The first minor
contract field forces the matrix at the seam: it is `(A.submatrix c.row c.col)⁻¹` for the
stage's live address matrix `A` and its own two selections. -/
theorem middle_eq_inv_minor (A : Matrix (Fin l) (Fin l) ℚ) (c : Interchange.MinorROM.Code (Fin l) ℚ h)
    (hvalid : Interchange.MinorROM.valid A c = true) :
    c.middle = (A.submatrix c.row c.col)⁻¹ := by
  have h := ((Interchange.MinorROM.valid_iff A c).mp hvalid).2.2.1
  exact (Matrix.inv_eq_right_inv h).symm

/-- **The concrete factorization at the seam.**  The stage's whole address matrix is
recovered from the middle matrix between its two selected submatrices; this is the
identity the pivot delivery uses, and it names the exact input. -/
theorem minor_factor_eq (A : Matrix (Fin l) (Fin l) ℚ) (c : Interchange.MinorROM.Code (Fin l) ℚ h)
    (hvalid : Interchange.MinorROM.valid A c = true) :
    A.submatrix id c.col * c.middle * A.submatrix c.row id = A :=
  ((Interchange.MinorROM.valid_iff A c).mp hvalid).2.2.2

/-- **The input is forced, never supplied.**  Any matrix satisfying the first minor
contract field is the stage's middle matrix, so no independent "address matrix family"
can be chosen at the `reduceAddress` call site. -/
theorem middle_unique (A : Matrix (Fin l) (Fin l) ℚ) (c : Interchange.MinorROM.Code (Fin l) ℚ h)
    (hvalid : Interchange.MinorROM.valid A c = true) {M : Matrix (Fin h) (Fin h) ℚ}
    (hleft : A.submatrix c.row c.col * M = 1) :
    M = c.middle := by
  rw [middle_eq_inv_minor A c hvalid]
  exact (Matrix.inv_eq_right_inv hleft).symm

end Seam

/-! ## 4. A live two-label mask whose forced input is not a `0/1` matrix

The mask `[false, true, true, false]` on `l = 2` labels and `t = 1` key is the live
descriptor of a single directed rectangle (`sources = {1}`, `destinations = {0}`): its
address matrix is the `0/1` matrix `!![1,1;0,1]`.  The matrix at the `reduceAddress` seam
is the inverse of the selected minor, `!![1,-1;0,1]`, which is not a `0/1` matrix.  This
is a checked refutation of instantiating the seam with a `0/1` label matrix. -/

/-- The live mask of the two-label, one-key stage. -/
def liveMaskTwo : List Bool := [false, true, true, false]

/-- Its address matrix is the `0/1` matrix `!![1,1;0,1]`. -/
theorem liveMaskTwo_addressMatrix :
    addressMatrixQ liveMaskTwo 2 1 = !![1, 1; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [addressMatrixQ, addressMatrix_apply, liveMaskTwo, maskEntry, flag, FlatAtlas.mask,
      FlatAtlas.maskIdx]

/-- The small `0/1` matrix and its exact inverse over `ℚ`. -/
theorem liveMatTwo_mul_inv :
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) * !![1, -1; 0, 1] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem liveMatTwo_inv :
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ)⁻¹ = !![1, -1; 0, 1] :=
  Matrix.inv_eq_right_inv liveMatTwo_mul_inv

/-- The accepted minor certificate of that stage: the selected minor is the whole
two-label matrix. -/
noncomputable def liveCodeTwo : Interchange.MinorROM.Code (Fin 2) ℚ 2 :=
  ⟨id, id, (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ)⁻¹⟩

theorem liveCodeTwo_valid :
    Interchange.MinorROM.valid (addressMatrixQ liveMaskTwo 2 1) liveCodeTwo = true := by
  rw [Interchange.MinorROM.valid_iff]
  refine ⟨fun _ _ h => h, fun _ _ h => h, ?_, ?_⟩
  · rw [liveMaskTwo_addressMatrix, liveCodeTwo, liveMatTwo_inv]
    exact liveMatTwo_mul_inv
  · rw [liveMaskTwo_addressMatrix, liveCodeTwo, liveMatTwo_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- **The forced input of the live stage is not a `0/1` matrix.** -/
theorem liveCodeTwo_middle_not_zeroOne :
    liveCodeTwo.middle 0 1 = -1 := by
  rw [liveCodeTwo, liveMatTwo_inv]
  simp

/-- **Checked refutation of the `0/1` bridge.**  For the live two-label mask above, the
address matrix is the `0/1` matrix `!![1,1;0,1]` and its accepted minor certificate forces
`reduceAddress` to receive `!![1,-1;0,1]` — a matrix with a negative entry. -/
theorem reduceAddress_input_not_zeroOne :
    ∃ c : Interchange.MinorROM.Code (Fin 2) ℚ 2,
      Interchange.MinorROM.valid (addressMatrixQ liveMaskTwo 2 1) c = true ∧
      c.middle = ((addressMatrixQ liveMaskTwo 2 1).submatrix c.row c.col)⁻¹ ∧
      c.middle 0 1 = -1 :=
  ⟨liveCodeTwo, liveCodeTwo_valid, middle_eq_inv_minor _ _ liveCodeTwo_valid,
    liveCodeTwo_middle_not_zeroOne⟩

/-! ## 5. The exact distinction from the Hamming label matrix

`rectangleMatrix` of a rectangle family is the stage address matrix.  The Hamming label
matrix is the rectangle matrix of the **full** node family
(`rectangleMatrix_hammingRectangle`), i.e. of the root stage only.  If a stage's live mask
omits a key, its address matrix is zero at that key's own label pair while the full family
is one there, so the two can never be identified. -/

section Subfamily

/-- A proper sub-family is zero at an omitted key's label pair. -/
theorem subfamily_zero {K : Type} [Field K] {L B : Type} [DecidableEq L]
    (r : B → Rectangle L) (S : Finset B) {b₀ : B} {w v : L}
    (hne : w ≠ v) (hS : b₀ ∉ S)
    (hw : w ∈ (r b₀).destinations) (hv : v ∈ (r b₀).sources)
    (disjoint : ∀ b c, w ∈ (r b).destinations → v ∈ (r b).sources →
      w ∈ (r c).destinations → v ∈ (r c).sources → b = c) :
    rectangleMatrix (K := K) (fun b : {b // b ∈ S} => r b.1) w v = 0 := by
  classical
  have hzero : ∀ x : {b // b ∈ S},
      (if w ∈ (r x.1).destinations ∧ v ∈ (r x.1).sources then (1 : K) else 0) = 0 := by
    intro x
    have hnot : ¬ (w ∈ (r x.1).destinations ∧ v ∈ (r x.1).sources) := by
      rintro ⟨hwx, hvx⟩
      exact hS ((disjoint x.1 b₀ hwx hvx hw hv) ▸ x.2)
    simp only [hnot, ite_false]
  unfold rectangleMatrix
  rw [Matrix.of_apply, ite_eq_right (by simp [hne]), zero_add, Finset.sum_eq_zero]
  intro x _
  exact hzero x

/-- The full family is one at the same label pair. -/
theorem subfamily_one {K : Type} [Field K] {L B : Type} [DecidableEq L] [Fintype B]
    (r : B → Rectangle L) {b₀ : B} {w v : L}
    (hne : w ≠ v)
    (hw : w ∈ (r b₀).destinations) (hv : v ∈ (r b₀).sources)
    (disjoint : ∀ b c, w ∈ (r b).destinations → v ∈ (r b).sources →
      w ∈ (r c).destinations → v ∈ (r c).sources → b = c) :
    rectangleMatrix (K := K) r w v = 1 := by
  classical
  unfold rectangleMatrix
  rw [Matrix.of_apply, ite_eq_right (by simp [hne]), zero_add, Finset.sum_eq_single b₀]
  · simp only [hw, hv, and_self, ite_true]
  · intro b _ hb
    have hnb : ¬ (w ∈ (r b).destinations ∧ v ∈ (r b).sources) := fun hmem =>
      hb (disjoint b b₀ hmem.1 hmem.2 hw hv)
    simp only [hnb, ite_false]
  · intro hb
    exact absurd (Finset.mem_univ b₀) hb

/-- **The distinction theorem.**  A stage mask that omits a key has an address matrix
which differs from the full family's — hence from the Hamming label matrix whenever the
full family is the Hamming node family. -/
theorem subfamily_ne_full {K : Type} [Field K] {L B : Type} [DecidableEq L] [Fintype B]
    (r : B → Rectangle L) (S : Finset B) {b₀ : B} {w v : L}
    (hne : w ≠ v) (hS : b₀ ∉ S)
    (hw : w ∈ (r b₀).destinations) (hv : v ∈ (r b₀).sources)
    (disjoint : ∀ b c, w ∈ (r b).destinations → v ∈ (r b).sources →
      w ∈ (r c).destinations → v ∈ (r c).sources → b = c) :
    rectangleMatrix (K := K) (fun b : {b // b ∈ S} => r b.1) ≠ rectangleMatrix (K := K) r := by
  intro h
  have h0 : rectangleMatrix (K := K) (fun b : {b // b ∈ S} => r b.1) w v = 0 :=
    subfamily_zero r S hne hS hw hv disjoint
  have h1 : rectangleMatrix (K := K) r w v = 1 :=
    subfamily_one r hne hw hv disjoint
  have h01 : (0 : K) = 1 :=
    (h0.symm.trans (congrFun (congrFun h w) v)).trans h1
  exact zero_ne_one h01

end Subfamily

/-! ## 5′. A worked two-label instance of the distinction

The smallest non-trivial case: the full two-key family of the two directed rectangles on
two labels has the all-ones address matrix `!![1,1;1,1]` (the smallest Hamming label
matrix), while the stage that keeps only one of the two keys has the identity.  This is
the same statement as `subfamily_ne_full`, with every hypothesis discharged. -/

/-- The two-key rectangle family on two labels. -/
def pairRect (b : Fin 2) : Rectangle (Fin 2) :=
  if b = 0 then ⟨{0}, {1}⟩ else ⟨{1}, {0}⟩

theorem pairRect_disjoint :
    ∀ b c : Fin 2, (1 : Fin 2) ∈ (pairRect b).destinations →
      (0 : Fin 2) ∈ (pairRect b).sources →
      (1 : Fin 2) ∈ (pairRect c).destinations → (0 : Fin 2) ∈ (pairRect c).sources → b = c := by
  decide

/-- The full family's address matrix is the all-ones `0/1` matrix. -/
theorem pairRect_full : rectangleMatrix (K := ℚ) pairRect = !![1, 1; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rectangleMatrix, pairRect, Fin.sum_univ_two] <;> norm_num

/-- **A proper stage's address matrix is not the full `0/1` label matrix.** -/
theorem pairRect_ne_full :
    rectangleMatrix (K := ℚ)
        (fun b : {b : Fin 2 // b ∈ ({1} : Finset (Fin 2))} => pairRect b.1) ≠
      rectangleMatrix (K := ℚ) pairRect := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hS : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hw : (1 : Fin 2) ∈ (pairRect 0).destinations := by decide
  have hv : (0 : Fin 2) ∈ (pairRect 0).sources := by decide
  exact subfamily_ne_full pairRect {1} hne hS hw hv pairRect_disjoint

/-- The root stage's rectangle family: the Hamming node rectangles at the production prime
certificate. -/
noncomputable abbrev nodeRect (p k : ℕ) [Fact p.Prime] :
    Interchange.HammingRectangleKey p k (Fact.out : p.Prime).pos → Rectangle (Interchange.Label p (2 ^ k)) :=
  fun b => Interchange.hammingRectangle (hp := (Fact.out : p.Prime).pos) b

/-- **The Hamming label matrix is exactly the root's address matrix.**  The production
generator's rectangle family is the *full* node family, and `rectangleMatrix` of the full
node family is `hammingLabelMatrix`; this is the named bridge between the seam's address
matrix and the label matrix. -/
theorem hammingLabelMatrix_is_fullFamily (p k : ℕ) [Fact p.Prime] :
    rectangleMatrix (K := ZMod p) (nodeRect p k) =
      Interchange.hammingLabelMatrix p (2 ^ k) :=
  Interchange.rectangleMatrix_hammingRectangle p k

/-- **The Hamming label matrix is never a proper stage's address matrix.**  The node
family's `rectangleMatrix` is `hammingLabelMatrix`; a stage whose live mask omits a node
key has a different address matrix, so `hammingLabelMatrix` cannot be substituted for the
matrix at the `reduceAddress` seam of such a stage. -/
theorem addressMatrix_ne_hammingLabelMatrix {p k : ℕ} [Fact p.Prime]
    (S : Finset (Interchange.HammingRectangleKey p k (Fact.out : p.Prime).pos))
    {b₀ : Interchange.HammingRectangleKey p k (Fact.out : p.Prime).pos}
    {w v : Interchange.Label p (2 ^ k)} (hne : w ≠ v) (hS : b₀ ∉ S)
    (hw : w ∈ (nodeRect p k b₀).destinations)
    (hv : v ∈ (nodeRect p k b₀).sources)
    (disjoint : ∀ b c,
      w ∈ (nodeRect p k b).destinations → v ∈ (nodeRect p k b).sources →
      w ∈ (nodeRect p k c).destinations → v ∈ (nodeRect p k c).sources → b = c) :
    rectangleMatrix (K := ZMod p) (fun b : {b // b ∈ S} => nodeRect p k b.1) ≠
      Interchange.hammingLabelMatrix p (2 ^ k) := by
  intro h
  exact subfamily_ne_full (nodeRect p k) S hne hS hw hv disjoint
    (h.trans (hammingLabelMatrix_is_fullFamily p k).symm)

/-! ## 6. The produced matrix lands in both production reduction seams -/

/-- The production seam accepts the produced matrix with no hypothesis. -/
theorem addressMatrix_reduceAddress_spec (parameter w : ℕ) (bits : List Bool) (l t : ℕ) :
    ((generateStageData parameter w).reduceAddress (addressMatrixQ bits l t)).Spec
      (addressMatrixQ bits l t) (3 * l) :=
  generateStageData_reduceAddress_spec parameter w l _

/-- The alternative seam's only hypothesis is discharged by the adapter's own
rows-locality, so the produced matrix is a legal input there too. -/
theorem addressMatrix_reduceAddressLV_eq (parameter w : ℕ) (bits : List Bool) (l t : ℕ) :
    (generateStarStageData parameter w).reduceAddressLV (addressMatrixQ bits l t)
        (addressMatrixQ_rowsLocal bits l t) =
      InterchangeNativeStarStage.lvStarReduction l (addressMatrixQ bits l t)
        (addressMatrixQ_rowsLocal bits l t) :=
  generateStarStageData_reduceAddressLV_eq parameter w l _ _

end InterchangeNativeAddressMatrix
end AdaptiveTape

/-! ## 7. Axiom audit -/

#print axioms AdaptiveTape.InterchangeNativeAddressMatrix.addressMatrixQ_eq_rectangleMatrix
#print axioms AdaptiveTape.InterchangeNativeAddressMatrix.addressMatrix_interpret
#print axioms AdaptiveTape.InterchangeNativeAddressMatrix.primrec_addressMatrix
#print axioms AdaptiveTape.InterchangeNativeAddressMatrix.middle_eq_inv_minor
#print axioms AdaptiveTape.InterchangeNativeAddressMatrix.minor_factor_eq
#print axioms AdaptiveTape.InterchangeNativeAddressMatrix.middle_unique
#print axioms AdaptiveTape.InterchangeNativeAddressMatrix.liveMaskTwo_addressMatrix
#print axioms AdaptiveTape.InterchangeNativeAddressMatrix.liveCodeTwo_valid
#print axioms AdaptiveTape.InterchangeNativeAddressMatrix.reduceAddress_input_not_zeroOne
#print axioms AdaptiveTape.InterchangeNativeAddressMatrix.subfamily_zero
#print axioms AdaptiveTape.InterchangeNativeAddressMatrix.subfamily_one
#print axioms AdaptiveTape.InterchangeNativeAddressMatrix.subfamily_ne_full
#print axioms AdaptiveTape.InterchangeNativeAddressMatrix.pairRect_ne_full
#print axioms AdaptiveTape.InterchangeNativeAddressMatrix.hammingLabelMatrix_is_fullFamily
#print axioms AdaptiveTape.InterchangeNativeAddressMatrix.addressMatrix_ne_hammingLabelMatrix
#print axioms AdaptiveTape.InterchangeNativeAddressMatrix.addressMatrix_reduceAddress_spec
#print axioms AdaptiveTape.InterchangeNativeAddressMatrix.addressMatrix_reduceAddressLV_eq
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
