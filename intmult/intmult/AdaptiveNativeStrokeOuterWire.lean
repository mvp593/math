/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyMul
import AdaptiveNativeStrokeMinor

/-!
# Bottom-right block of `StrokeMinor.grow` as a `Poly` tally wire

Per chapters 03 (§3: reductions mod `p` after every scalar operation) and 04
of `intmult-handoff/completion-proof`, this file builds the polynomial
compact control (`Poly`, from `OAI.Computability.IntegerMultiplication.Code`)
for the bottom-right block of `AdaptiveTape.StrokeMinor.grow`:

`c.middle i j + right c y i * d * left c x j`   (mod `p`)

where `d = (residual A c x y)⁻¹`.  It takes the tally tuple
`(tally p, tally d.val, encL, encR, encM)` — `encL`, `encR` are
`List.ofFn fun i => tally (vec i).val` and `encM` is the nested
`List.ofFn fun i => List.ofFn fun j => tally (M i j).val` for
`ZMod p`-valued `M`, `Lvec`, `Rvec` — and produces the nested tally matrix
of the block entries.  The head row/column of `grow` is not produced.
All parameters (`p`, `n`, `m`, `d`, vectors, matrix) vary freely; nothing
is hardcoded.  Assembled from the checked tally leaves of
`AdaptiveNativePriceStep` (`mulTally`, `modTally`, `addTally`, in
namespace `AdaptiveTape.NativePrice`) and the checked truncated zip of
`AdaptiveNativePolyMul` (`zipTruncT`), realised as a `List.zip` on
equal-length inputs and lifted with `Poly.push` (`polyPush`).

Deliverables (namespace `AdaptiveTape.StrokeMinor.OuterWire`):

* `cellT` (one entry `m + r*d*l`, reduced mod `p` at every step):
  `cellT_poly : Poly cellT` and its exact `ZMod p` semantics
  `cellT_tally_zmod`.
* `rowT` (one row, zipping the row against `Lvec` by `zipTruncT`):
  `rowT_poly : Poly rowT` and the nested-`ofFn` row semantics.
* `outerT` (zipping the matrix rows against `Rvec`): `outerT_poly :
  Poly outerT` and `outerT_zmod`, the whole-matrix semantics on
  nested `List.ofFn fun i => tally (vec i).val` encodings.
* `grow_tail_encoded`: `outerT` on the encodings of `left`, `right` and
  `c.middle` (with `d = (residual A c x y)⁻¹`) equals the nested tally
  encoding of the actual bottom-right block of
  `AdaptiveTape.StrokeMinor.grow A c x y`, entrywise
  `(grow A c x y).middle i.succ j.succ`.

No downstream imports beyond the upstream `AdaptiveNativePolyMul` and
`AdaptiveNativeStrokeMinor`.  No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.OuterWire

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.NativePrice
open AdaptiveTape.NativePoly

/-! ## One entry: `(m + r*d*l) % p` on tallies -/

/-- One bottom-right entry on the tally tuple `(p, r, d, l, m)`:
`((m + ((r*d*l) % p)) % p)`, reducing mod `p` after every scalar
operation (chapter 03 §3). -/
def cellT (q : Tally × Tally × Tally × Tally × Tally) : Tally :=
  modTally (addTally (q.2.2.2.2,
    modTally (mulTally (mulTally (q.2.1, q.2.2.1), q.2.2.2.1), q.1)), q.1)

@[fun_prop]
theorem cellT_poly : Poly cellT := by
  unfold cellT
  fun_prop

theorem cellT_tally (p r d l m : ℕ) :
    cellT (tally p, tally r, tally d, tally l, tally m) =
      tally ((m + (r * d * l) % p) % p) := by
  simp [cellT, mulTally_tally, modTally_tally, addTally_tally]

/-- Exact `ZMod p` semantics of one entry: on least-residue tallies the
output tally is `(m + r*d*l).val` for `[Fact p.Prime]`. -/
theorem cellT_tally_zmod {p : ℕ} [Fact p.Prime] (r d l m : ZMod p) :
    cellT (tally p, tally r.val, tally d.val, tally l.val, tally m.val) =
      tally (m + r * d * l).val := by
  apply tally_eq_of_length
  rw [cellT_tally, tally_length, tally_length]
  have hp : 0 < p := (Fact.out : p.Prime).pos
  haveI : NeZero p := ⟨hp.ne'⟩
  have hcast : (((m.val + (r.val * d.val * l.val) % p) % p : ℕ) : ZMod p) =
      m + r * d * l := by
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast, Nat.mod_mod]

/-! ## One row: zip the matrix row against `Lvec` -/

/-- Reorder `(p, r, d)` and a zipped pair `(mval, lval)` into the
`cellT` tuple `(p, r, d, l, m)`. -/
def cellFor (q : (Tally × Tally × Tally) × (Tally × Tally)) : Tally :=
  cellT (q.1.1, q.1.2.1, q.1.2.2, q.2.2, q.2.1)

theorem cellFor_poly : Poly cellFor := by
  have h : Easy (fun q : (Tally × Tally × Tally) × (Tally × Tally) =>
      ((q.1.1, q.1.2.1, q.1.2.2, q.2.2, q.2.1) :
        Tally × Tally × Tally × Tally × Tally)) := by fun_prop
  exact h.poly.compose cellT_poly

/-- One output row on `((p, d, r), row, Lvec)`: zip `row` with `Lvec`
(truncated by `zipTruncT`, the checked padded zip of
`AdaptiveNativePolyMul`) and apply `cellFor` pointwise. -/
def rowT (q : (Tally × Tally × Tally) × List Tally × List Tally) : List Tally :=
  (zipTruncT (q.2.1, q.2.2)).map (fun pr => cellFor ((q.1.1, q.1.2.2, q.1.2.1), pr))

theorem rowT_poly : Poly rowT := by
  have hzip : Poly (fun q : (Tally × Tally × Tally) × List Tally × List Tally =>
      zipTruncT (q.2.1, q.2.2)) := by
    have hg : Poly (fun q : (Tally × Tally × Tally) × List Tally × List Tally =>
        ((q.2.1, q.2.2) : List Tally × List Tally)) := by
      have h : Easy (fun q : (Tally × Tally × Tally) × List Tally × List Tally =>
          ((q.2.1, q.2.2) : List Tally × List Tally)) := by fun_prop
      exact h.poly
    exact zipTruncT_poly hg
  have hcommon : Poly (fun q : (Tally × Tally × Tally) × List Tally × List Tally =>
      ((q.1.1, q.1.2.2, q.1.2.1) : Tally × Tally × Tally)) := by
    have h : Easy (fun q : (Tally × Tally × Tally) × List Tally × List Tally =>
        ((q.1.1, q.1.2.2, q.1.2.1) : Tally × Tally × Tally)) := by fun_prop
    exact h.poly
  have hprep : Poly (fun q : (Tally × Tally × Tally) × List Tally × List Tally =>
      (((q.1.1, q.1.2.2, q.1.2.1), zipTruncT (q.2.1, q.2.2)) :
        (Tally × Tally × Tally) × List (Tally × Tally))) :=
    hcommon.pair hzip
  have hpush : Poly (polyPush cellFor) :=
    Poly.push (([] : Tally), ([] : Tally), ([] : Tally))
      (([] : Tally), ([] : Tally)) cellFor_poly
  have heq : rowT =
      fun q : (Tally × Tally × Tally) × List Tally × List Tally =>
        polyPush cellFor ((q.1.1, q.1.2.2, q.1.2.1), zipTruncT (q.2.1, q.2.2)) := by
    funext q
    simp [rowT, polyPush]
  rw [heq]
  exact hprep.compose hpush

/-! ## Generic clipped zip for matrix rows against `Rvec` -/

/-- `zipFair` (padded zip truncated to the first list) clipped to the
second list's length, for rows `List (List Tally)` against `List Tally`. -/
def zipRows (A : List (List Tally)) (B : List Tally) :
    List (List Tally × Tally) :=
  (cutLists (ruler B, zipFair ([] : List Tally) ([] : Tally) (A, B))).1

theorem zipFairRows_length (A : List (List Tally)) (B : List Tally) :
    (zipFair ([] : List Tally) ([] : Tally) (A, B)).length = A.length := by
  simp [zipFair, cutLists, zipSafe, Nat.add_comm]

theorem zipFairRows_get (A : List (List Tally)) (B : List Tally) (i : ℕ)
    (hi : i < A.length) :
    (zipFair ([] : List Tally) ([] : Tally) (A, B))[i]'
        (by rw [zipFairRows_length]; exact hi)
      = (A[i]'hi, B[i]?.getD ([] : Tally)) := by
  by_cases hb : i < B.length
  · simp [zipFair, cutLists, zipSafe, List.getElem_zip, List.getElem_append_left, hi, hb]
  · simp [zipFair, cutLists, zipSafe, List.getElem_zip, List.getElem_append_left, hi,
      List.getElem_append_right, Nat.le_of_not_gt hb]

theorem zipRows_eq_zip (A : List (List Tally)) (B : List Tally) :
    zipRows A B = A.zip B := by
  apply List.ext_getElem
  · simp [zipRows, cutLists, ruler_length, zipFairRows_length, List.length_zip,
      Nat.min_comm]
  · intro i hi hi'
    have hiA : i < A.length := by
      have h1 : i < (zipRows A B).length := hi
      simp [zipRows, cutLists, ruler_length, zipFairRows_length] at h1 ⊢
      omega
    have hiB : i < B.length := by
      have h1 : i < (zipRows A B).length := hi
      simp [zipRows, cutLists, ruler_length, zipFairRows_length] at h1 ⊢
      omega
    have hget : (zipRows A B)[i]'hi =
        (zipFair ([] : List Tally) ([] : Tally) (A, B))[i]'
          (by rw [zipFairRows_length]; exact hiA) := by
      simp [zipRows, cutLists, List.getElem_take]
    rw [hget, zipFairRows_get A B i hiA]
    simp [List.getElem_zip, hiA, hiB]

/-! ## The whole block: zip the matrix rows against `Rvec` -/

/-- Reorder the common data `(p, d, Lvec)` and a zipped pair
`(row, r)` into the `rowT` input `((p, d, r), row, Lvec)`. -/
def rowFor (q : (Tally × Tally × List Tally) × (List Tally × Tally)) : List Tally :=
  rowT ((q.1.1, q.1.2.1, q.2.2), q.2.1, q.1.2.2)

theorem rowFor_poly : Poly rowFor := by
  have h : Easy (fun q : (Tally × Tally × List Tally) × (List Tally × Tally) =>
      (((q.1.1, q.1.2.1, q.2.2), q.2.1, q.1.2.2) :
        (Tally × Tally × Tally) × List Tally × List Tally)) := by fun_prop
  exact h.poly.compose rowT_poly

/-- The bottom-right block on
`(p, d, Lvec, Rvec, Mrows)`: zip the matrix rows with `Rvec`
(truncated by `zipTruncT`) and apply `rowFor` pointwise; each row in
turn zips against `Lvec`.  Entry `(i, j)` is `M i j + R i * d * L j`
reduced mod `p`. -/
def outerT (q : Tally × Tally × List Tally × List Tally × List (List Tally)) :
    List (List Tally) :=
  (zipRows q.2.2.2.2 q.2.2.2.1).map
    (fun pr => rowFor ((q.1, q.2.1, q.2.2.1), pr))

theorem outerT_poly : Poly outerT := by
  have hzip : Poly (fun q : Tally × Tally × List Tally × List Tally ×
        List (List Tally) => zipRows q.2.2.2.2 q.2.2.2.1) := by
    have hAB : Easy (fun q : Tally × Tally × List Tally × List Tally ×
          List (List Tally) =>
        ((q.2.2.2.2, q.2.2.2.1) : List (List Tally) × List Tally)) := by fun_prop
    have hzipf : Easy (fun q : Tally × Tally × List Tally × List Tally ×
          List (List Tally) =>
        zipFair ([] : List Tally) ([] : Tally) (q.2.2.2.2, q.2.2.2.1)) :=
      hAB.compose (easy_zip ([] : List Tally) ([] : Tally))
    have hB : Easy (fun q : Tally × Tally × List Tally × List Tally ×
          List (List Tally) => q.2.2.2.1) := by fun_prop
    have hg : Easy (fun q : Tally × Tally × List Tally × List Tally ×
          List (List Tally) =>
        ((ruler q.2.2.2.1,
          zipFair ([] : List Tally) ([] : Tally) (q.2.2.2.2, q.2.2.2.1)) :
          Tally × List (List Tally × Tally))) :=
      (Easy.ruler hB).pair hzipf
    exact (easy_cut hg).fstCompose.poly
  have hcommon : Poly (fun q : Tally × Tally × List Tally × List Tally ×
        List (List Tally) =>
      ((q.1, q.2.1, q.2.2.1) : Tally × Tally × List Tally)) := by
    have h : Easy (fun q : Tally × Tally × List Tally × List Tally ×
          List (List Tally) =>
        ((q.1, q.2.1, q.2.2.1) : Tally × Tally × List Tally)) := by fun_prop
    exact h.poly
  have hprep : Poly (fun q : Tally × Tally × List Tally × List Tally ×
        List (List Tally) =>
      (((q.1, q.2.1, q.2.2.1), zipRows q.2.2.2.2 q.2.2.2.1) :
        (Tally × Tally × List Tally) × List (List Tally × Tally))) :=
    hcommon.pair hzip
  have hpush : Poly (polyPush rowFor) :=
    Poly.push (([] : Tally), ([] : Tally), ([] : List Tally))
      (([] : List Tally), ([] : Tally)) rowFor_poly
  have heq : outerT =
      fun q : Tally × Tally × List Tally × List Tally × List (List Tally) =>
        polyPush rowFor ((q.1, q.2.1, q.2.2.1), zipRows q.2.2.2.2 q.2.2.2.1) := by
    funext q
    simp [outerT, polyPush, rowFor]
  rw [heq]
  exact hprep.compose hpush

/-! ## Exact semantics on nested `List.ofFn` encodings over `ZMod p` -/

/-- Zipping two `ofFn` lists is the `ofFn` of pairs. -/
theorem zip_ofFn {α β : Type} {n : ℕ} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun i => (f i, g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.zip_cons_cons]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]

/-- One row of the block, exactly, on `ofFn` encodings. -/
theorem rowT_zmod {p m : ℕ} [Fact p.Prime] (d : ZMod p)
    (r : ZMod p) (Lvec : Fin m → ZMod p) (row : Fin m → ZMod p) :
    rowT ((tally p, tally d.val, tally r.val),
        List.ofFn fun j => tally (row j).val,
        List.ofFn fun j => tally (Lvec j).val) =
      List.ofFn fun j => tally (row j + r * d * Lvec j).val := by
  unfold rowT
  rw [zipTruncT_eq_zip_of_length_eq _ _ (by simp), zip_ofFn]
  simp only [List.map_ofFn, Function.comp_apply]
  congr 1
  funext j
  exact cellT_tally_zmod r d (Lvec j) (row j)

/-- **Whole-block semantics**: `outerT` on the nested `List.ofFn`
tally encodings of `Lvec`, `Rvec` and `M` over `ZMod p` is the nested
encoding of the bottom-right block `M i j + R i * d * L j`. -/
theorem outerT_zmod {p n m : ℕ} [Fact p.Prime] (d : ZMod p)
    (Rvec : Fin n → ZMod p) (Lvec : Fin m → ZMod p) (M : Fin n → Fin m → ZMod p) :
    outerT (tally p, tally d.val,
        List.ofFn fun j => tally (Lvec j).val,
        List.ofFn fun i => tally (Rvec i).val,
        List.ofFn fun i => List.ofFn fun j => tally (M i j).val) =
      List.ofFn fun i => List.ofFn fun j =>
        tally (M i j + Rvec i * d * Lvec j).val := by
  unfold outerT
  rw [zipRows_eq_zip, zip_ofFn]
  simp only [List.map_ofFn, Function.comp_apply]
  congr 1
  funext i
  show rowT ((tally p, tally d.val, tally (Rvec i).val),
      List.ofFn fun j => tally (M i j).val,
      List.ofFn fun j => tally (Lvec j).val) = _
  exact rowT_zmod d (Rvec i) Lvec (M i)

/-! ## The bottom-right block of the actual `StrokeMinor.grow` -/

/-- **The `grow` bottom-right block, encoded**: with
`d = (residual A c x y)⁻¹`, `outerT` on the tally encodings of
`left A c x`, `right A c y` and `c.middle` is exactly the nested tally
encoding of the `(grow A c x y).middle` bottom-right block
`c.middle i j + right A c y i * d * left A c x j` (entries at
`Fin.succ i`, `Fin.succ j`).  No head row/column is produced. -/
theorem grow_tail_encoded {p n : ℕ} [Fact p.Prime] {L : Type}
    (A : Matrix L L (ZMod p)) (c : MinorROM.Code L (ZMod p) n) (x y : L) :
    outerT (tally p,
        tally ((AdaptiveTape.StrokeMinor.residual A c x y)⁻¹).val,
        List.ofFn fun j => tally (AdaptiveTape.StrokeMinor.left A c x j).val,
        List.ofFn fun i => tally (AdaptiveTape.StrokeMinor.right A c y i).val,
        List.ofFn fun i => List.ofFn fun j => tally (c.middle i j).val) =
      List.ofFn fun i => List.ofFn fun j =>
        tally ((AdaptiveTape.StrokeMinor.grow A c x y).middle i.succ j.succ).val := by
  have hmain := outerT_zmod (d := (AdaptiveTape.StrokeMinor.residual A c x y)⁻¹)
    (Rvec := fun i => AdaptiveTape.StrokeMinor.right A c y i)
    (Lvec := fun j => AdaptiveTape.StrokeMinor.left A c x j)
    (M := fun i j => c.middle i j)
  rw [hmain]
  congr 1

#print axioms cellT_poly
#print axioms cellT_tally_zmod
#print axioms rowT_poly
#print axioms outerT_poly
#print axioms outerT_zmod
#print axioms grow_tail_encoded

end AdaptiveTape.StrokeMinor.OuterWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
