/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathABI
import AdaptiveNativePathMask
import AdaptiveNativeMatrixMint

/-!
# Poly generation of the diagonal-mask factors

From the compact input `(tally b, tally hsel.val)` alone (no other digit,
no unrelated data), the width-one diagonal mask matrix `maskWord hsel`
is generated as lists of words by nested `polyPush` maps over the checked
`rowSchedule`, and `mintMatrixFactors_poly` then mints exactly
`diagFactors` (the packed legal factors of `maskWord hsel`).
-/

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveNativePairedValue
open AdaptiveTape.InterchangeNativeMaskLiveColumn
open AdaptiveTape.NativeTileInject

noncomputable section

/-- One mask entry from `((tally b, tally sel), (tally j, tally h))`:
the width-one word `[true]` iff `h = j ∧ j = sel` (by tally lengths). -/
def maskEntryWord (q : (Tally × Tally) × (Tally × Tally)) : Word :=
  bitWord ((decide (q.2.2.length = q.2.1.length)) &&
    (decide (q.2.1.length = q.1.2.length)))

theorem maskEntryWord_poly : Poly maskEntryWord := by
  have he : Poly (fun p : Bool × Bool => p.1 && p.2) :=
    (Easy.finite (fun p : Bool × Bool => p.1 && p.2)).poly
  have e1 : Poly (fun q : (Tally × Tally) × (Tally × Tally) =>
      decide (q.2.2.length = q.2.1.length)) :=
    (show Poly (fun q : (Tally × Tally) × (Tally × Tally) => (q.2.2, q.2.1))
      from by fun_prop).compose Iter.linked.poly
  have e2 : Poly (fun q : (Tally × Tally) × (Tally × Tally) =>
      decide (q.2.1.length = q.1.2.length)) :=
    (show Poly (fun q : (Tally × Tally) × (Tally × Tally) => (q.2.1, q.1.2))
      from by fun_prop).compose Iter.linked.poly
  exact ((e1.pair e2).compose he).compose bitWord_easy.poly

/-- One mask entry with the row tally carried in the context. -/
def maskEntryOf (p : ((Tally × Tally) × Tally) × Tally) : Word :=
  maskEntryWord (p.1.1, (p.1.2, p.2))

theorem maskEntryOf_poly : Poly maskEntryOf :=
  (show Poly (fun p : ((Tally × Tally) × Tally) × Tally =>
      (p.1.1, (p.1.2, p.2))) from by fun_prop).compose maskEntryWord_poly

/-- One mask row: entries over the output-digest schedule of `tally b`. -/
def maskRow (q : (Tally × Tally) × Tally) : List Word :=
  polyPush maskEntryOf (q, rowSchedule q.1.1)

theorem maskRow_poly : Poly maskRow := by
  have hsched : Poly (fun q : (Tally × Tally) × Tally => rowSchedule q.1.1) :=
    (show Poly (fun q : (Tally × Tally) × Tally => q.1.1) from by fun_prop).compose
      rowSchedule_poly
  have hprep : Poly (fun q : (Tally × Tally) × Tally => (q, rowSchedule q.1.1)) :=
    Poly.identity.pair hsched
  have hpush : Poly (polyPush maskEntryOf) :=
    Poly.push (((tally 0, tally 0), tally 0)) (tally 0) maskEntryOf_poly
  exact hprep.compose hpush

/-- The full mask matrix as lists of words, from `(tally b, tally sel)`. -/
def maskMatrix (q : Tally × Tally) : List (List Word) :=
  polyPush maskRow (q, rowSchedule q.1)

theorem maskMatrix_poly : Poly maskMatrix := by
  have hsched : Poly (fun q : Tally × Tally => rowSchedule q.1) :=
    (show Poly (fun q : Tally × Tally => q.1) from by fun_prop).compose
      rowSchedule_poly
  have hprep : Poly (fun q : Tally × Tally => (q, rowSchedule q.1)) :=
    Poly.identity.pair hsched
  have hpush : Poly (polyPush maskRow) :=
    Poly.push (tally 0, tally 0) (tally 0) maskRow_poly
  exact hprep.compose hpush

/-- The minting generator of the diagonal-mask factors. -/
def mintDiagFactors (q : Tally × Tally) : List Factor :=
  mintMatrixFactors (q.1, maskMatrix q)

theorem mintDiagFactors_poly : Poly mintDiagFactors :=
  (Poly.fstCompose (f := fun q : Tally × Tally => q) Poly.identity).pair
    maskMatrix_poly |>.compose mintMatrixFactors_poly

/-- The generated mask matrix is exactly `maskWord hsel` as lists. -/
theorem maskMatrix_tally {b : ℕ} (hsel : Fin b) :
    maskMatrix (tally b, tally hsel.val) =
      List.ofFn (fun j => List.ofFn (maskWord hsel j)) := by
  have hsched : rowSchedule (tally b) =
      (List.finRange b).map (fun j : Fin b => tally j.val) := by
    rw [rowSchedule_tally, ← finRange_map_val b]
    simp only [List.map_map]
    rfl
  unfold maskMatrix maskRow polyPush
  rw [hsched, List.ofFn_eq_map]
  simp only [List.map_map, Function.comp_apply]
  congr 1
  funext j
  rw [hsched, List.ofFn_eq_map]
  simp only [polyPush, List.map_map, Function.comp_apply]
  congr 1
  funext h
  simp [maskEntryOf, maskEntryWord, maskWord, tally_length, Fin.ext_iff]

/-- **The mint generates `diagFactors` from `(tally b, tally hsel.val)`.** -/
theorem mintDiagFactors_tally {l : Limits} (P : ℕ) {b S : ℕ} (hb : 0 < b)
    (hS : 0 < S) (hw : 1 ≤ l.w) (hsel : Fin b) :
    mintDiagFactors (tally b, tally hsel.val) =
      diagFactors P hb hS hw hsel := by
  unfold mintDiagFactors diagFactors
  rw [maskMatrix_tally hsel]
  exact mintMatrixFactors_eq_legalFactors (i := diagShape l P b S hb hS)
    (maskWord hsel) (maskWordBound (i := diagShape l P b S hb hS) hsel hw)

/-- **Poly generation of `diagFactors` for a selected digit.** -/
theorem diagFactors_poly {l : Limits} (P : ℕ) {b S : ℕ} (hb : 0 < b)
    (hS : 0 < S) (hw : 1 ≤ l.w) (hsel : Fin b) :
    mintDiagFactors (tally b, tally hsel.val) =
      diagFactors P hb hS hw hsel ∧ Poly mintDiagFactors :=
  ⟨mintDiagFactors_tally P hb hS hw hsel, mintDiagFactors_poly⟩

#print axioms mintDiagFactors_poly
#print axioms mintDiagFactors_tally
#print axioms diagFactors_poly

end

end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
