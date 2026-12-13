/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyMul

/-!
# Assignment wire: rank vectors to picked values zipped with indices (StrokeMinor)

Per chapters 03 (§1–§2: per-query rectangle/stage routes carry a rank
vector; §3: tally-encoded data) and 04 (§1–§2: stage routes enumerated
in runtime order) of `intmult-handoff/completion-proof`, this file
builds, for *arbitrary* parameters `X N n M` (no hardcoded `m, p` or
any other parameter), the effective-order enumeration of assignments

`assign (indices, values, ranks) : List (List (Tally × X))`

where `indices : List Tally`, `values : List X` with `[Codec X]`
`[Inhabited X]`, and `ranks : List (List Tally)` is a list of rank
vectors.  For each rank vector, every rank tally `t` is mapped to the
value `Code.Iter.pick default (values, t)` (drop `t.length`, take the
head, default `default` out of range), and the resulting values are
zipped with `indices` by the padded truncated zip `zipTruncG`
(`zipSafe` clipped by `cutLists`, as in upstream `zipTrunc` /
`NativePoly.zipTruncT`).

* `assign_poly : Poly assign`, uniformly in all data: the inner pick
  row is `polyPush (Iter.pick default)`; the inner zip is the Poly
  padded zip clipped by `cutLists`; the outer map over rank vectors
  is `polyPush rowAssign`.
* `assign_ofFn_exact`: when `ranks = List.ofFn (fun i => List.ofFn
  (fun j => tally (V i j).val))` for `V : Fin N → Fin n → Fin M`,
  `values = List.ofFn f` for `f : Fin M → X`, and
  `indices.length = n`, the output is exactly
  `List.ofFn (fun i => indices.zip (List.ofFn (fun j => f (V i j))))`.

No downstream or WalshVisit imports; no dependence on other workers'
scratch files.  No `sorry`/`admit`/extra axioms/`native_decide`.
-/

namespace AdaptiveTape.StrokeMinor.AssignWire34

open OAI.Computability.IntegerMultiplication.Code

variable {X : Type} [Codec X] [Inhabited X]

/-! ## Generic truncated padded zip (clip `zipSafe` by `cutLists`) -/

/-- Truncated zip: pad both lists (`zipSafe`), then take the first
list's length. Equals `List.zip` when the lengths agree. -/
def zipTruncG {A B : Type} (c : A) (d : B) (p : List A × List B) :
    List (A × B) :=
  (zipSafe c d p).take p.1.length

theorem zipTruncG_poly {A B Z : Type} [Codec A] [Codec B] [Codec Z]
    (c : A) (d : B) {g : Z → List A × List B} (hg : Poly g) :
    Poly (fun z => zipTruncG c d (g z)) := by
  have h1 : Poly (fun z => zipSafe c d (g z)) :=
    hg.compose (Easy.zipSafe c d).poly
  have h2 : Poly (fun z => ((ruler (g z).1, zipSafe c d (g z)) :
      Tally × List (A × B))) :=
    Poly.pair
      ((hg.fstCompose).compose
        (Poly.maps (fun _ : A => ()) ((Easy.const (X := A) Unit.unit).poly))) h1
  have h3 : Poly (fun z =>
      cutLists (ruler (g z).1, zipSafe c d (g z))) :=
    h2.compose (easy_cut Easy.identity).poly
  have h4 : Poly (fun z =>
      (cutLists (ruler (g z).1, zipSafe c d (g z))).1) :=
    h3.compose Easy.fst.poly
  have heq : (fun z => zipTruncG c d (g z)) =
      (fun z => (cutLists (ruler (g z).1, zipSafe c d (g z))).1) := by
    funext z
    simp [zipTruncG, cutLists, ruler_length]
  rw [heq]
  exact h4

theorem zipTruncG_eq_zip_of_length_eq {A B : Type} (c : A) (d : B)
    (l : List A) (m : List B) (h : l.length = m.length) :
    zipTruncG c d (l, m) = l.zip m := by
  unfold zipTruncG zipSafe
  simp only []
  rw [List.zip_append h]
  have hlen : (List.replicate m.length c).zip (List.replicate l.length d) =
      List.replicate (min m.length l.length) (c, d) := List.zip_replicate
  rw [hlen, ← h]
  simp [List.length_zip, h]

/-! ## One rank row: pick values, then zip with the indices -/

/-- Map a rank vector to picked values: each rank tally `t` selects
`Iter.pick default (values, t)`. -/
def pickRow (q : List X × List Tally) : List X :=
  q.2.map (fun t => Iter.pick default (q.1, t))

theorem pickRow_poly : Poly (pickRow (X := X)) := by
  have hpush : Poly (polyPush (Iter.pick (default : X))) :=
    Poly.push ([] : List X) ([] : Tally) (Iter.facile (default : X)).poly
  have heq : pickRow (X := X) = polyPush (Iter.pick (default : X)) := rfl
  rw [heq]
  exact hpush

/-- One assignment row: zip `indices` with the values picked by one
rank vector from `values`. -/
def rowAssign (q : (List Tally × List X) × List Tally) : List (Tally × X) :=
  zipTruncG ([] : Tally) (default : X)
    (q.1.1, pickRow (q.1.2, q.2))

theorem rowAssign_poly : Poly (rowAssign (X := X)) := by
  have hprep : Poly (fun q : (List Tally × List X) × List Tally =>
      ((q.1.1, pickRow (q.1.2, q.2)) : List Tally × List X)) := by
    have hidx : Poly (fun q : (List Tally × List X) × List Tally => q.1.1) := by
      fun_prop
    have hpickprep : Poly (fun q : (List Tally × List X) × List Tally =>
        ((q.1.2, q.2) : List X × List Tally)) := by
      fun_prop
    exact hidx.pair (hpickprep.compose pickRow_poly)
  exact zipTruncG_poly ([] : Tally) (default : X) hprep

theorem rowAssign_ofFn {n M : ℕ} (indices : List Tally)
    (hidx : indices.length = n) (f : Fin M → X) (v : Fin n → Fin M) :
    rowAssign ((indices, List.ofFn f),
        List.ofFn (fun j => tally (v j).val)) =
      indices.zip (List.ofFn (fun j => f (v j))) := by
  have hpick : pickRow (List.ofFn f,
        List.ofFn (fun j => tally (v j).val)) =
      List.ofFn (fun j => f (v j)) := by
    unfold pickRow
    rw [List.map_ofFn]
    congr 1
    funext j
    exact Iter.entry f (v j) (default : X)
  unfold rowAssign
  rw [hpick]
  have hlen : (List.ofFn (fun j => f (v j))).length = indices.length := by
    simp [hidx]
  exact zipTruncG_eq_zip_of_length_eq ([] : Tally) (default : X)
    indices _ hlen.symm

/-! ## The whole assignment enumeration over rank vectors -/

/-- Enumerate assignments: for each rank vector in `ranks`, pick
values from `values` by its ranks and zip with `indices`. -/
def assign (q : List Tally × List X × List (List Tally)) :
    List (List (Tally × X)) :=
  q.2.2.map (fun row => rowAssign ((q.1, q.2.1), row))

theorem assign_poly : Poly (assign (X := X)) := by
  have hprep : Poly (fun q : List Tally × List X × List (List Tally) =>
      (((q.1, q.2.1), q.2.2) :
        (List Tally × List X) × List (List Tally))) := by
    fun_prop
  have hpush : Poly (polyPush (rowAssign (X := X))) :=
    Poly.push (([] : List Tally), ([] : List X)) ([] : List Tally)
      rowAssign_poly
  have heq : assign (X := X) =
      fun q : List Tally × List X × List (List Tally) =>
        polyPush (rowAssign (X := X)) ((q.1, q.2.1), q.2.2) := rfl
  rw [heq]
  exact hprep.compose hpush

theorem assign_length (q : List Tally × List X × List (List Tally)) :
    (assign q).length = q.2.2.length := by
  simp [assign]

/-- **Exact output on `ofFn` data**: for arbitrary `N n M`, arbitrary
`V : Fin N → Fin n → Fin M`, `f : Fin M → X`, and `indices` of length
`n`, the assignment enumeration over the rank matrix
`List.ofFn (fun i => List.ofFn (fun j => tally (V i j).val))` with
values `List.ofFn f` is exactly
`List.ofFn (fun i => indices.zip (List.ofFn (fun j => f (V i j))))`. -/
theorem assign_ofFn_exact {N n M : ℕ} (V : Fin N → Fin n → Fin M)
    (f : Fin M → X) (indices : List Tally) (hidx : indices.length = n) :
    assign (indices, List.ofFn f,
        List.ofFn (fun i => List.ofFn (fun j => tally (V i j).val))) =
      List.ofFn (fun i => indices.zip (List.ofFn (fun j => f (V i j)))) := by
  unfold assign
  rw [List.map_ofFn]
  congr 1
  funext i
  exact rowAssign_ofFn indices hidx f (V i)

#print axioms zipTruncG_poly
#print axioms zipTruncG_eq_zip_of_length_eq
#print axioms pickRow_poly
#print axioms rowAssign_poly
#print axioms rowAssign_ofFn
#print axioms assign_poly
#print axioms assign_length
#print axioms assign_ofFn_exact

end AdaptiveTape.StrokeMinor.AssignWire34
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
