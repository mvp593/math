/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI
import AdaptiveNativePolyRange

/-!
# Poly gathering a table over all tally indices

Per chapters 03 (elementary enumerations in ascending order;
coefficient tables indexed by `Fin n`) and 04 (trace by construction:
a finite loop concatenates the lists of its visited indices in
runtime order, proved by induction on the ordered visits) of
`intmult-handoff/completion-proof`, this file proves that a generic
`Poly` function on `(context, tally i)` gathers a whole table over
all indices `0 ≤ i < n` polynomially, with exact equality to
`List.ofFn`.  The full input is `(context, tally n)`; the index list
is `rangeT (tally n)` (itself `Poly`), and the per-index map with the
common context is `polyPush` (`Poly.push`, whose dummy values are the
default context and the empty tally; hence `[Inhabited C]`).  Nested
versions do the same for two and three indices, each with its given
tally bound, by nesting the one-index gather.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication.Code

variable {C B : Type} [Codec C] [Codec B] [Inhabited C]

/-! ## One index -/

/-- One-index gather: from `(context, tally n)`, build the table
`[f (context, tally i) | i < n]` via `rangeT` and a `polyPush` map. -/
def tabulateT (f : C × Tally → B) (q : C × Tally) : List B :=
  polyPush f (q.1, rangeT q.2)

theorem tabulateT_apply (f : C × Tally → B) (q : C × Tally) :
    tabulateT f q = (rangeT q.2).map (fun i => f (q.1, i)) := rfl

/-- Exact equality to `List.ofFn` over the tally bound `n`. -/
theorem tabulateT_tally (f : C × Tally → B) (c : C) (n : ℕ) :
    tabulateT f (c, tally n) =
      List.ofFn (fun i : Fin n => f (c, tally i.val)) := by
  unfold tabulateT polyPush
  rw [rangeT_tally, List.map_ofFn]
  rfl

/-- Exact equality to `List.ofFn` over the entries of `rangeT bound`
for an arbitrary bound tally. -/
theorem tabulateT_eq_ofFn (f : C × Tally → B) (q : C × Tally) :
    tabulateT f q =
      List.ofFn (fun i : Fin q.2.length => f (q.1, tally i.val)) := by
  unfold tabulateT polyPush
  rw [rangeT_eq_ofFn, List.map_ofFn]
  rfl

/-- **The one-index table gather is `Poly`**: prepare
`(context, rangeT bound)` from `(context, tally n)` (`rangeT_poly`),
then apply `Poly.push` at the default context/empty tally to the
given `Poly f`. -/
theorem tabulateT_poly {f : C × Tally → B} (hf : Poly f) :
    Poly (tabulateT f) := by
  have hprep : Poly (fun q : C × Tally => (q.1, rangeT q.2)) :=
    (by fun_prop : Poly (fun q : C × Tally => q.1)).pair
      ((by fun_prop : Poly (fun q : C × Tally => q.2)).compose rangeT_poly)
  have hpush : Poly (polyPush f) :=
    Poly.push (default : C) ([] : Tally) hf
  exact hprep.compose hpush

/-- The gathered table has exactly `n` entries on tally bound `n`. -/
theorem tabulateT_tally_length (f : C × Tally → B) (c : C) (n : ℕ) :
    (tabulateT f (c, tally n)).length = n := by
  rw [tabulateT_tally, List.length_ofFn]

/-! ## Two indices -/

/-- Reassociate a two-index function to left-associated context
`((context, tally i), tally j)`. -/
def nest2Inner (f : C × Tally × Tally → B) : (C × Tally) × Tally → B :=
  fun s => f (s.1.1, s.1.2, s.2)

theorem nest2Inner_poly {f : C × Tally × Tally → B} (hf : Poly f) :
    Poly (nest2Inner f) := by
  have hre : Easy (fun s : (C × Tally) × Tally =>
      ((s.1.1, s.1.2, s.2) : C × Tally × Tally)) := by fun_prop
  exact hre.poly.compose hf

/-- One row of the two-index table: all `j < m` at fixed outer index
`i`, from `((context, tally m), tally i)`. -/
def nest2Row (f : C × Tally × Tally → B) : (C × Tally) × Tally → List B :=
  fun p => tabulateT (nest2Inner f) ((p.1.1, p.2), p.1.2)

theorem nest2Row_poly {f : C × Tally × Tally → B} (hf : Poly f) :
    Poly (nest2Row f) := by
  have hprep : Easy (fun p : (C × Tally) × Tally =>
      (((p.1.1, p.2), p.1.2) : (C × Tally) × Tally)) := by fun_prop
  exact hprep.poly.compose (tabulateT_poly (nest2Inner_poly hf))

/-- Two-index gather: from `(context, tally n, tally m)`, the table
`[[f (context, tally i, tally j) | j < m] | i < n]`. -/
def tabulate2T (f : C × Tally × Tally → B) (q : C × Tally × Tally) :
    List (List B) :=
  tabulateT (nest2Row f) ((q.1, q.2.2), q.2.1)

/-- Exact equality to the nested `List.ofFn` on tally bounds. -/
theorem tabulate2T_tally (f : C × Tally × Tally → B) (c : C) (n m : ℕ) :
    tabulate2T f (c, tally n, tally m) =
      List.ofFn (fun i : Fin n =>
        List.ofFn (fun j : Fin m => f (c, tally i.val, tally j.val))) := by
  unfold tabulate2T
  rw [tabulateT_tally]
  congr 1
  funext i
  unfold nest2Row nest2Inner
  rw [tabulateT_tally]

/-- **The two-index table gather is `Poly`**, nesting `tabulateT_poly`
with the reassociated rows. -/
theorem tabulate2T_poly {f : C × Tally × Tally → B} (hf : Poly f) :
    Poly (tabulate2T f) := by
  have hprep : Easy (fun q : C × Tally × Tally =>
      (((q.1, q.2.2), q.2.1) : (C × Tally) × Tally)) := by fun_prop
  exact hprep.poly.compose (tabulateT_poly (nest2Row_poly hf))

theorem tabulate2T_tally_length (f : C × Tally × Tally → B) (c : C)
    (n m : ℕ) :
    (tabulate2T f (c, tally n, tally m)).length = n ∧
      ∀ row ∈ tabulate2T f (c, tally n, tally m), row.length = m := by
  rw [tabulate2T_tally]
  constructor
  · rw [List.length_ofFn]
  · intro row hrow
    rw [List.mem_ofFn] at hrow
    obtain ⟨i, rfl⟩ := hrow
    rw [List.length_ofFn]

/-! ## Three indices -/

/-- Reassociate a three-index function to `((context, tally i),
tally j, tally k)`. -/
def nest3Inner (f : C × Tally × Tally × Tally → B) :
    (C × Tally) × Tally × Tally → B :=
  fun s => f (s.1.1, s.1.2, s.2.1, s.2.2)

theorem nest3Inner_poly {f : C × Tally × Tally × Tally → B} (hf : Poly f) :
    Poly (nest3Inner f) := by
  have hre : Easy (fun s : (C × Tally) × Tally × Tally =>
      ((s.1.1, s.1.2, s.2.1, s.2.2) : C × Tally × Tally × Tally)) := by
    fun_prop
  exact hre.poly.compose hf

/-- One slab of the three-index table: all `j < m`, `k < l` at fixed
outer index `i`, from `((context, tally m, tally l), tally i)`. -/
def nest3Row (f : C × Tally × Tally × Tally → B) :
    (C × Tally × Tally) × Tally → List (List B) :=
  fun p => tabulate2T (nest3Inner f) ((p.1.1, p.2), p.1.2.1, p.1.2.2)

theorem nest3Row_poly {f : C × Tally × Tally × Tally → B} (hf : Poly f) :
    Poly (nest3Row f) := by
  have hprep : Easy (fun p : (C × Tally × Tally) × Tally =>
      (((p.1.1, p.2), p.1.2.1, p.1.2.2) : (C × Tally) × Tally × Tally)) := by
    fun_prop
  exact hprep.poly.compose (tabulate2T_poly (nest3Inner_poly hf))

/-- Three-index gather: from `(context, tally n, tally m, tally l)`,
the table `[[[f (context, tally i, tally j, tally k) | k < l]
| j < m] | i < n]`. -/
def tabulate3T (f : C × Tally × Tally × Tally → B)
    (q : C × Tally × Tally × Tally) : List (List (List B)) :=
  tabulateT (nest3Row f) ((q.1, q.2.2.1, q.2.2.2), q.2.1)

/-- Exact equality to the triply nested `List.ofFn` on tally bounds. -/
theorem tabulate3T_tally (f : C × Tally × Tally × Tally → B) (c : C)
    (n m l : ℕ) :
    tabulate3T f (c, tally n, tally m, tally l) =
      List.ofFn (fun i : Fin n =>
        List.ofFn (fun j : Fin m =>
          List.ofFn (fun k : Fin l =>
            f (c, tally i.val, tally j.val, tally k.val)))) := by
  unfold tabulate3T
  rw [tabulateT_tally]
  congr 1
  funext i
  unfold nest3Row nest3Inner
  rw [tabulate2T_tally]

/-- **The three-index table gather is `Poly`**, nesting `tabulateT_poly`
over `tabulate2T_poly` rows. -/
theorem tabulate3T_poly {f : C × Tally × Tally × Tally → B} (hf : Poly f) :
    Poly (tabulate3T f) := by
  have hprep : Easy (fun q : C × Tally × Tally × Tally =>
      (((q.1, q.2.2.1, q.2.2.2), q.2.1) : (C × Tally × Tally) × Tally)) := by
    fun_prop
  exact hprep.poly.compose (tabulateT_poly (nest3Row_poly hf))

theorem tabulate3T_tally_length (f : C × Tally × Tally × Tally → B) (c : C)
    (n m l : ℕ) :
    (tabulate3T f (c, tally n, tally m, tally l)).length = n ∧
      ∀ slab ∈ tabulate3T f (c, tally n, tally m, tally l),
        slab.length = m ∧ ∀ row ∈ slab, row.length = l := by
  rw [tabulate3T_tally]
  constructor
  · rw [List.length_ofFn]
  · intro slab h
    rw [List.mem_ofFn] at h
    obtain ⟨i, rfl⟩ := h
    constructor
    · rw [List.length_ofFn]
    · intro row hrow
      rw [List.mem_ofFn] at hrow
      obtain ⟨j, rfl⟩ := hrow
      rw [List.length_ofFn]

#print axioms tabulateT_poly
#print axioms tabulateT_tally
#print axioms tabulate2T_poly
#print axioms tabulate2T_tally
#print axioms tabulate3T_poly
#print axioms tabulate3T_tally

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
