/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMinorSize
import AdaptiveNativeStrokeGetWire
import AdaptiveNativeStrokeSelectMinor

/-!
# Rank-ordinal tally lookup for the deterministic stroke minor (RankWire30)

Chapters 03–04 of `intmult-handoff/completion-proof` (native predictor /
frame rates) put coefficient data on tally lists indexed by an ordinal
tally; `AdaptiveNativePolyAt` (`atT`, `Poly` via `Code.Iter.pick`) and
`AdaptiveNativeStrokeGetWire` (`GetWire28.matGet`, `Poly`) supply the
one-dimensional and matrix lookups.

Given `A : Matrix L L (ZMod p)` (`p` prime) and an enumeration
`e : L ≃ Fin N` (all of `L, N, p` varying; nothing hardcoded), the
deterministic minor run of `AdaptiveNativeStrokeIndexed` is
`run B = loop B (List.finRange N) N` for `B = A.submatrix e.symm e.symm`,
lifted back along `e` and cast from its height `(run B).1` to `A.rank`
via `MinorROM.rank_of_valid`, giving `indexed A e : MinorROM.Code L (ZMod p) A.rank`.
That module is queued (no olean in the root `.lake` yet), so its three
definitions/proofs (`liftCode`, `run`, `lift_valid`, `run_valid`,
`indexed`, `indexed_valid`) are mirrored verbatim here under the
file-specific suffix namespace `AdaptiveTape.StrokeMinor.RankWire30`
(`liftCode30`, `run30`, `indexed30`, …) — no new dependency on other
workers.  On integration these names coincide definitionally with
`StrokeMinor.run`/`StrokeMinor.indexed`.

With `SizeMass.encode` (`AdaptiveNativeStrokeMinorSize`) encoding a code
`c : MinorROM.Code (Fin N) (ZMod p) n` as
`(rows, cols, middle)` tally lists, this file proves the `Poly` ordinal
lookups by `tally i.val` for `i : Fin A.rank`:

* `rowLookup (encode (run30 B).2, tally i.val)
    = tally (e ((indexed30 A e).row i)).val`,
* `colLookup (encode (run30 B).2, tally i.val)
    = tally (e ((indexed30 A e).col i)).val`,
* `midLookup (encode (run30 B).2, tally i.val, tally j.val)
    = tally ((indexed30 A e).middle i j).val` (middle entry via
  `GetWire28.matGet`),

handling the height cast `(run30 B).1 = A.rank` explicitly through a
generic cast lemma for `MinorROM.Code.row`/`.col`/`.middle`.  The cubic
size bound `size (encode (run30 B).2) ≤ 50 * (N + p + 1)^3` is retained
from `SizeMass.loop_encode_size_le`.

No downstream or WalshVisit imports.  No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.RankWire30

open Matrix OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativePoly

noncomputable section

variable {L : Type} [Fintype L] [DecidableEq L] {N p : ℕ} [Fact p.Prime]
  (A : Matrix L L (ZMod p)) (e : L ≃ Fin N)

/-! ## The deterministic run, lifted and cast to `A.rank` (mirroring
`AdaptiveNativeStrokeIndexed`, queued) -/

/-- Lift a `Fin N` code back to an `L` code along `e` (verbatim mirror
of `StrokeMinor.liftCode`). -/
def liftCode30 {n : ℕ} (c : MinorROM.Code (Fin N) (ZMod p) n) :
    MinorROM.Code L (ZMod p) n :=
  ⟨e.symm ∘ c.row, e.symm ∘ c.col, c.middle⟩

theorem liftCode30_row {n : ℕ} (c : MinorROM.Code (Fin N) (ZMod p) n) (i : Fin n) :
    (liftCode30 e c).row i = e.symm (c.row i) := rfl

theorem liftCode30_col {n : ℕ} (c : MinorROM.Code (Fin N) (ZMod p) n) (i : Fin n) :
    (liftCode30 e c).col i = e.symm (c.col i) := rfl

theorem liftCode30_middle {n : ℕ} (c : MinorROM.Code (Fin N) (ZMod p) n) :
    (liftCode30 e c).middle = c.middle := rfl

theorem lift_valid30 {n : ℕ} (c : MinorROM.Code (Fin N) (ZMod p) n)
    (h : MinorROM.valid (A.submatrix e.symm e.symm) c = true) :
    MinorROM.valid A (liftCode30 e c) = true := by
  obtain ⟨hr, hc, hi, hf⟩ := (MinorROM.valid_iff _ _).mp h
  refine (MinorROM.valid_iff _ _).mpr
    ⟨e.symm.injective.comp hr, e.symm.injective.comp hc, hi, ?_⟩
  ext x y
  obtain ⟨i, rfl⟩ := e.symm.surjective x
  obtain ⟨j, rfl⟩ := e.symm.surjective y
  exact congrArg (fun B : Matrix (Fin N) (Fin N) (ZMod p) => B i j) hf

/-- The deterministic minor run on `Fin N` (verbatim mirror of
`StrokeMinor.run`). -/
def run30 (B : Matrix (Fin N) (Fin N) (ZMod p)) :
    Σ h, MinorROM.Code (Fin N) (ZMod p) h :=
  loop B (List.finRange N) N

theorem run30_valid (B : Matrix (Fin N) (Fin N) (ZMod p)) :
    MinorROM.valid B (run30 B).2 = true := by
  have h := AdaptiveTape.StrokeMinor.valid B (List.finRange N) (by simp)
  have hn : Fintype.card (Fin N) = N := Fintype.card_fin _
  exact (congrArg (fun t => MinorROM.valid B (loop B (List.finRange N) t).2) hn).symm.trans h

/-- Height cast of the run: `(run30 B).1 = (submatrix along e).rank`,
transported through the lift to `A.rank`. -/
theorem run30_height_eq :
    (run30 (A.submatrix e.symm e.symm)).1 = A.rank :=
  MinorROM.rank_of_valid A _
    (lift_valid30 A e _ (run30_valid (A.submatrix e.symm e.symm)))

/-- The indexed code at exact height `A.rank` (verbatim mirror of
`StrokeMinor.indexed`, with `rank_of_valid` along `e`). -/
def indexed30 : MinorROM.Code L (ZMod p) A.rank :=
  (MinorROM.rank_of_valid A _
    (lift_valid30 A e _ (run30_valid (A.submatrix e.symm e.symm)))) ▸
    liftCode30 e (run30 (A.submatrix e.symm e.symm)).2

theorem indexed30_valid : MinorROM.valid A (indexed30 A e) = true := by
  have transport {n m : ℕ} (h : n = m) (c : MinorROM.Code L (ZMod p) n) :
      MinorROM.valid A (h ▸ c : MinorROM.Code L (ZMod p) m) =
        MinorROM.valid A c := by
    subst m; rfl
  unfold indexed30
  rw [transport]
  exact lift_valid30 A e _ (run30_valid _)

/-! ## Handling the cast `(run30 B).1 = A.rank` -/

/-- Generic cast lemma: transporting a code along `h : n = m` sends the
`i`-th row to the `(i.val)`-th row of the original code. -/
theorem cast_row_apply {M K : Type} [Field K] {n m : ℕ} (h : n = m)
    (c : MinorROM.Code M K n) (i : Fin m) :
    (h ▸ c).row i = c.row ⟨i.val, h.symm ▸ i.isLt⟩ := by
  subst h; rfl

/-- Generic cast lemma for columns. -/
theorem cast_col_apply {M K : Type} [Field K] {n m : ℕ} (h : n = m)
    (c : MinorROM.Code M K n) (i : Fin m) :
    (h ▸ c).col i = c.col ⟨i.val, h.symm ▸ i.isLt⟩ := by
  subst h; rfl

/-- Generic cast lemma for the middle matrix. -/
theorem cast_middle_apply {M K : Type} [Field K] {n m : ℕ} (h : n = m)
    (c : MinorROM.Code M K n) (i j : Fin m) :
    (h ▸ c).middle i j = c.middle ⟨i.val, h.symm ▸ i.isLt⟩ ⟨j.val, h.symm ▸ j.isLt⟩ := by
  subst h; rfl

/-- Row of the indexed code: `e.symm` of the `i.val`-th row of the run. -/
theorem indexed30_row (i : Fin A.rank) :
    ∃ j : Fin (run30 (A.submatrix e.symm e.symm)).1, j.val = i.val ∧
      (indexed30 A e).row i =
        e.symm ((run30 (A.submatrix e.symm e.symm)).2.row j) := by
  have h_eq := run30_height_eq A e
  refine ⟨⟨i.val, by rw [h_eq]; exact i.isLt⟩, rfl, ?_⟩
  unfold indexed30
  rw [cast_row_apply]
  rfl

/-- Column of the indexed code: `e.symm` of the `i.val`-th column of the run. -/
theorem indexed30_col (i : Fin A.rank) :
    ∃ j : Fin (run30 (A.submatrix e.symm e.symm)).1, j.val = i.val ∧
      (indexed30 A e).col i =
        e.symm ((run30 (A.submatrix e.symm e.symm)).2.col j) := by
  have h_eq := run30_height_eq A e
  refine ⟨⟨i.val, by rw [h_eq]; exact i.isLt⟩, rfl, ?_⟩
  unfold indexed30
  rw [cast_col_apply]
  rfl

/-- Middle entry of the indexed code: the `(i.val, j.val)` entry of the
run's middle matrix. -/
theorem indexed30_middle (i j : Fin A.rank) :
    ∃ i' : Fin (run30 (A.submatrix e.symm e.symm)).1,
      ∃ j' : Fin (run30 (A.submatrix e.symm e.symm)).1,
        i'.val = i.val ∧ j'.val = j.val ∧
        (indexed30 A e).middle i j =
          (run30 (A.submatrix e.symm e.symm)).2.middle i' j' := by
  have h_eq := run30_height_eq A e
  refine ⟨⟨i.val, by rw [h_eq]; exact i.isLt⟩,
    ⟨j.val, by rw [h_eq]; exact j.isLt⟩, rfl, rfl, ?_⟩
  unfold indexed30
  rw [cast_middle_apply]
  rfl

/-! ## `Poly` ordinal lookups on `SizeMass.encode` -/

/-- The encoded triple type of `SizeMass.encode`. -/
abbrev Enc := List Tally × List Tally × List (List Tally)

/-- Row lookup by ordinal tally: `atT` on the rows component. -/
def rowLookup (q : Enc × Tally) : Tally := atT (q.1.1, q.2)

/-- Column lookup by ordinal tally: `atT` on the cols component. -/
def colLookup (q : Enc × Tally) : Tally := atT (q.1.2.1, q.2)

/-- Middle entry lookup by two ordinal tallies, via `GetWire28.matGet`
on the middle component. -/
def midLookup (q : Enc × Tally × Tally) : Tally :=
  GetWire28.matGet (q.1.2.2, q.2.1, q.2.2)

theorem rowLookup_poly : Poly rowLookup := by
  have hprep : Poly (fun q : Enc × Tally =>
      ((q.1.1, q.2) : List Tally × Tally)) := by
    have h : Easy (fun q : Enc × Tally =>
        ((q.1.1, q.2) : List Tally × Tally)) := by fun_prop
    exact h.poly
  exact hprep.compose atT_poly

theorem colLookup_poly : Poly colLookup := by
  have hprep : Poly (fun q : Enc × Tally =>
      ((q.1.2.1, q.2) : List Tally × Tally)) := by
    have h : Easy (fun q : Enc × Tally =>
        ((q.1.2.1, q.2) : List Tally × Tally)) := by fun_prop
    exact h.poly
  exact hprep.compose atT_poly

theorem midLookup_poly : Poly midLookup := by
  have hprep : Poly (fun q : Enc × Tally × Tally =>
      ((q.1.2.2, q.2.1, q.2.2) : List (List Tally) × Tally × Tally)) := by
    have h : Easy (fun q : Enc × Tally × Tally =>
        ((q.1.2.2, q.2.1, q.2.2) : List (List Tally) × Tally × Tally)) := by fun_prop
    exact h.poly
  exact hprep.compose GetWire28.matGet_poly

/-! ## Exact readback on `SizeMass.encode` of an arbitrary code -/

theorem rowLookup_encode {n : ℕ} (c : MinorROM.Code (Fin N) (ZMod p) n)
    (i : Fin n) :
    rowLookup (SizeMass.encode c, tally i.val) = tally (c.row i).val := by
  have hlen : i.val < (SizeMass.encode c).1.length := by
    simp [SizeMass.encode, i.isLt]
  unfold rowLookup
  rw [atT_tally_of_lt hlen]
  simp [SizeMass.encode]

theorem colLookup_encode {n : ℕ} (c : MinorROM.Code (Fin N) (ZMod p) n)
    (i : Fin n) :
    colLookup (SizeMass.encode c, tally i.val) = tally (c.col i).val := by
  have hlen : i.val < (SizeMass.encode c).2.1.length := by
    simp [SizeMass.encode, i.isLt]
  unfold colLookup
  rw [atT_tally_of_lt hlen]
  simp [SizeMass.encode]

theorem midLookup_encode {n : ℕ} (c : MinorROM.Code (Fin N) (ZMod p) n)
    (i j : Fin n) :
    midLookup (SizeMass.encode c, tally i.val, tally j.val) =
      tally (c.middle i j).val := by
  have hmid : (SizeMass.encode c).2.2 =
      GetWire28.encodeMatZMod c.middle := rfl
  unfold midLookup
  rw [hmid]
  exact GetWire28.matGet_encodeMatZMod c.middle i j

/-! ## The rank-ordinal readbacks for `indexed30 A e` -/

/-- **Row readback at rank ordinal `i`**: the `Poly` row lookup of the
`SizeMass.encode` of the deterministic run, at `tally i.val`, returns
`tally (e ((indexed30 A e).row i)).val`. -/
theorem rowLookup_indexed30 (i : Fin A.rank) :
    rowLookup (SizeMass.encode (run30 (A.submatrix e.symm e.symm)).2,
      tally i.val) =
      tally (e ((indexed30 A e).row i)).val := by
  obtain ⟨j, hjval, hrow⟩ := indexed30_row A e i
  have h1 := rowLookup_encode (N := N) (p := p)
    (run30 (A.submatrix e.symm e.symm)).2 j
  rw [hjval] at h1
  rw [hrow]
  simp only [Equiv.apply_symm_apply]
  exact h1

/-- **Column readback at rank ordinal `i`**. -/
theorem colLookup_indexed30 (i : Fin A.rank) :
    colLookup (SizeMass.encode (run30 (A.submatrix e.symm e.symm)).2,
      tally i.val) =
      tally (e ((indexed30 A e).col i)).val := by
  obtain ⟨j, hjval, hcol⟩ := indexed30_col A e i
  have h1 := colLookup_encode (N := N) (p := p)
    (run30 (A.submatrix e.symm e.symm)).2 j
  rw [hjval] at h1
  rw [hcol]
  simp only [Equiv.apply_symm_apply]
  exact h1

/-- **Middle readback at rank ordinals `i, j`**, via `GetWire28.matGet`. -/
theorem midLookup_indexed30 (i j : Fin A.rank) :
    midLookup (SizeMass.encode (run30 (A.submatrix e.symm e.symm)).2,
      tally i.val, tally j.val) =
      tally ((indexed30 A e).middle i j).val := by
  obtain ⟨i', j', hi'val, hj'val, hmid⟩ := indexed30_middle A e i j
  have h1 := midLookup_encode (N := N) (p := p)
    (run30 (A.submatrix e.symm e.symm)).2 i' j'
  rw [hi'val, hj'val] at h1
  rw [hmid]
  exact h1

/-- Cubic size control retained: the encoding of the deterministic run
is `≤ 50 * (N + p + 1)^3` (from `SizeMass.loop_encode_size_le` at
`t = N`). -/
theorem run30_encode_size_le :
    size (SizeMass.encode (run30 (A.submatrix e.symm e.symm)).2) ≤
      50 * (N + p + 1) ^ 3 :=
  SizeMass.loop_encode_size_le _ _ le_rfl

#print axioms lift_valid30
#print axioms run30_valid
#print axioms indexed30_valid
#print axioms cast_row_apply
#print axioms cast_col_apply
#print axioms cast_middle_apply
#print axioms indexed30_row
#print axioms indexed30_col
#print axioms indexed30_middle
#print axioms rowLookup_poly
#print axioms colLookup_poly
#print axioms midLookup_poly
#print axioms rowLookup_encode
#print axioms colLookup_encode
#print axioms midLookup_encode
#print axioms rowLookup_indexed30
#print axioms colLookup_indexed30
#print axioms midLookup_indexed30
#print axioms run30_encode_size_le

end

end AdaptiveTape.StrokeMinor.RankWire30
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
