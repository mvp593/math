/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyMul
import OAI.Computability.NearSquareRoot.InterchangeLabels

/-!
# Explicit Hamming test on tally-encoded labels (`entryWire`)

Per chapters 03–04 of `intmult-handoff/completion-proof`, this file builds,
for arbitrary `p` prime and arbitrary `q`, a single `Code.Poly` tally
function

`entryWire : Tally × List (List Tally) × List (List Tally) → Tally`

which, on the nested tally encodings
`List.ofFn (fun i => List.ofFn (fun j => tally (v i j).val))` of labels
`v w : Interchange.Label p q`, returns `tally (hammingLabelMatrix p q v w).val`
(i.e. length `1` exactly on the Hamming good pairs `v = w` or outer distance
`p` with inner distance `p` at every differing outer position, and `0`
otherwise).  The test is an explicit Hamming test on the encoded rows: inner
distances are counted coordinatewise by tally-length equality, summed with
`Carry.trek` folds; the outer distance and the bad-entry count are summed the
same way; no enumeration of the matrix/labels is performed.

All of `p, q` and the labels vary; nothing is hardcoded.  Namespace
`AdaptiveTape.StrokeMinor.EntryWire`.  No downstream/Walsh imports, no
dependence on other workers' scratch files.  No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.EntryWire

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry
open AdaptiveTape.NativePrice
open AdaptiveTape.NativePoly

/-! ## Scalar tally indicator leaves -/

/-- `1` if the tally is empty, else `0` (as a tally). -/
def isZero1 (t : Tally) : Tally :=
  bif decide (t.length = 0) then tally 1 else []

/-- Emptiness of a tally is `Easy`, via `Iter.linked` against `[]`. -/
theorem isZero1_test_easy : Easy (fun t : Tally => decide (t.length = 0)) := by
  have hp : Easy (fun v : Tally => (v, ([] : Tally))) :=
    Easy.identity.pair (Easy.const [])
  exact hp.compose Iter.linked

@[fun_prop]
theorem isZero1_poly : Poly isZero1 := by
  have htest : Poly (fun t : Tally => decide (t.length = 0)) :=
    isZero1_test_easy.poly
  have h1 : Poly (fun _ : Tally => (tally 1 : Tally)) := by fun_prop
  have h0 : Poly (fun _ : Tally => ([] : Tally)) := by fun_prop
  exact htest.choose h1 h0

theorem isZero1_length (t : Tally) :
    (isZero1 t).length = if t.length = 0 then 1 else 0 := by
  by_cases h : t.length = 0 <;> simp [isZero1, h]

/-- `1` if the tally is nonempty, else `0`. -/
def nzOne (t : Tally) : Tally :=
  bif decide (t.length = 0) then [] else tally 1

@[fun_prop]
theorem nzOne_poly : Poly nzOne := by
  have htest : Poly (fun t : Tally => decide (t.length = 0)) :=
    isZero1_test_easy.poly
  have h1 : Poly (fun _ : Tally => ([] : Tally)) := by fun_prop
  have h0 : Poly (fun _ : Tally => (tally 1 : Tally)) := by fun_prop
  exact htest.choose h1 h0

theorem nzOne_length (t : Tally) :
    (nzOne t).length = if t.length = 0 then 0 else 1 := by
  by_cases h : t.length = 0 <;> simp [nzOne, h]

/-- `1` if two tallies have equal length, else `0`. -/
def eqLenOne (q : Tally × Tally) : Tally :=
  bif decide (q.1.length = q.2.length) then tally 1 else []

@[fun_prop]
theorem eqLenOne_poly : Poly eqLenOne := by
  have htest : Poly (fun q : Tally × Tally => decide (q.1.length = q.2.length)) :=
    Iter.linked.poly
  have h1 : Poly (fun _ : Tally × Tally => (tally 1 : Tally)) := by fun_prop
  have h0 : Poly (fun _ : Tally × Tally => ([] : Tally)) := by fun_prop
  exact htest.choose h1 h0

theorem eqLenOne_length (a b : Tally) :
    (eqLenOne (a, b)).length = if a.length = b.length then 1 else 0 := by
  by_cases h : a.length = b.length <;> simp [eqLenOne, h]

/-- `1` if two tallies have different lengths, else `0`. -/
def neLenOne (q : Tally × Tally) : Tally :=
  bif decide (q.1.length = q.2.length) then [] else tally 1

@[fun_prop]
theorem neLenOne_poly : Poly neLenOne := by
  have htest : Poly (fun q : Tally × Tally => decide (q.1.length = q.2.length)) :=
    Iter.linked.poly
  have h1 : Poly (fun _ : Tally × Tally => ([] : Tally)) := by fun_prop
  have h0 : Poly (fun _ : Tally × Tally => (tally 1 : Tally)) := by fun_prop
  exact htest.choose h1 h0

theorem neLenOne_length (a b : Tally) :
    (neLenOne (a, b)).length = if a.length = b.length then 0 else 1 := by
  by_cases h : a.length = b.length <;> simp [neLenOne, h]

/-! ## Summing a list of indicator tallies (a `trek` fold) -/

/-- Fold step prepending the new indicator tally to the accumulator. -/
def indStepE (p : Unit × Tally × Tally) : Tally :=
  p.2.2 ++ p.2.1

@[fun_prop]
theorem indStepE_poly : Poly indStepE := by
  unfold indStepE
  fun_prop

/-- Sum of a list of tallies by lengths (append fold). -/
def sumTalliesE (xs : List Tally) : Tally :=
  trek indStepE (xs, (), ([] : Tally))

theorem sumTalliesE_poly : Poly sumTalliesE := by
  have hstart : Poly (fun xs : List Tally => (xs, (), ([] : Tally))) := by fun_prop
  refine hstart.compose (polyTrek indStepE indStepE_poly 2 ?_)
  intro u s b
  have hu : size u = 1 := by cases u; rfl
  have hb : 1 ≤ size b := size_pos b
  unfold indStepE
  cases s <;> cases b <;> simp only [size_prod, size_tally, List.length_append,
    List.length_nil, List.length_cons, size_cons] <;> omega

theorem sumTalliesE_length (xs : List Tally) :
    (sumTalliesE xs).length = (xs.map List.length).sum := by
  have hgen : ∀ (acc : Tally),
      (trek indStepE (xs, (), acc)).length =
        acc.length + (xs.map List.length).sum := by
    induction xs with
    | nil => intro acc; rfl
    | cons a as ih =>
      intro acc
      change (trek indStepE (as, (), a ++ acc)).length = _
      rw [ih (a ++ acc)]
      simp [List.length_append, indStepE]
      omega
  simpa [sumTalliesE] using hgen ([] : Tally)

/-! ## Inner Hamming distance of two tally rows -/

/-- One inner accumulation step: add the difference indicator of the pair. -/
def innerStepE (q : Unit × Tally × (Tally × Tally)) : Tally :=
  addTally (q.2.1, neLenOne q.2.2)

@[fun_prop]
theorem innerStepE_poly : Poly innerStepE := by
  unfold innerStepE
  fun_prop

theorem innerStepE_length (u : Unit) (acc : Tally) (pr : Tally × Tally) :
    (innerStepE (u, acc, pr)).length =
      acc.length + (if pr.1.length = pr.2.length then 0 else 1) := by
  obtain ⟨a, b⟩ := pr
  simp only [innerStepE, addTally, List.length_append]
  rw [neLenOne_length]

theorem innerStepE_size_le (u : Unit) (acc : Tally) (pr : Tally × Tally) :
    size (innerStepE (u, acc, pr)) ≤
      size acc + 3 * (size u + size pr) := by
  have hu : size u = 1 := by cases u; rfl
  have hpr : 1 ≤ size pr := size_pos pr
  have he : (neLenOne pr).length ≤ 1 := by
    rw [neLenOne_length]
    split <;> omega
  have hlen : (innerStepE (u, acc, pr)).length ≤ acc.length + 1 := by
    rw [innerStepE_length]
    split <;> omega
  have hA : size (innerStepE (u, acc, pr)) = 2 * (innerStepE (u, acc, pr)).length + 1 :=
    size_tally _
  rw [hA, size_tally]
  omega

/-- Inner distance tally of a zipped pair list. -/
def innerDistE (l : List (Tally × Tally)) : Tally :=
  trek innerStepE (l, (), ([] : Tally))

theorem innerDistE_poly : Poly innerDistE := by
  have hstart : Poly (fun l : List (Tally × Tally) => (l, (), ([] : Tally))) := by
    fun_prop
  exact hstart.compose (polyTrek innerStepE innerStepE_poly 3 innerStepE_size_le)

theorem innerDistE_length (l : List (Tally × Tally)) :
    (innerDistE l).length =
      (l.map (fun pr => if pr.1.length = pr.2.length then 0 else 1)).sum := by
  have hgen : ∀ (acc : Tally),
      (trek innerStepE (l, (), acc)).length =
        acc.length +
          (l.map (fun pr => if pr.1.length = pr.2.length then 0 else 1)).sum := by
    induction l with
    | nil => intro acc; rfl
    | cons a as ih =>
      intro acc
      change (trek innerStepE (as, (), innerStepE ((), acc, a))).length = _
      rw [ih (innerStepE ((), acc, a)), innerStepE_length]
      simp
      omega
  simpa [innerDistE] using hgen ([] : Tally)

/-- Inner distance of two tally rows, via the checked truncated zip. -/
def innerDistOf (q : List Tally × List Tally) : Tally :=
  innerDistE (zipTruncT q)

theorem innerDistOf_poly : Poly innerDistOf := by
  have hzip : Poly (fun q : List Tally × List Tally => zipTruncT q) :=
    zipTruncT_poly (show Easy (fun q : List Tally × List Tally => q) from by fun_prop).poly
  exact hzip.compose innerDistE_poly

theorem innerDistOf_length (a b : List Tally) (h : a.length = b.length) :
    (innerDistOf (a, b)).length =
      ((a.zip b).map (fun pr => if pr.1.length = pr.2.length then 0 else 1)).sum := by
  unfold innerDistOf
  rw [zipTruncT_eq_zip_of_length_eq a b h, innerDistE_length]

/-! ## Generic truncated zip of rows (entries are tally rows) -/

/-- Truncated zip of row lists (pad with `[]`, take the first length). -/
def zipTruncG (q : List (List Tally) × List (List Tally)) :
    List (List Tally × List Tally) :=
  (zipSafe ([] : List Tally) ([] : List Tally) q).take q.1.length

theorem zipTruncG_poly : Poly (fun q : List (List Tally) × List (List Tally) =>
    zipTruncG q) := by
  have hg : Poly (fun q : List (List Tally) × List (List Tally) => q) := by fun_prop
  have h1 : Poly (fun q : List (List Tally) × List (List Tally) =>
      zipSafe ([] : List Tally) ([] : List Tally) q) :=
    hg.compose (Easy.zipSafe ([] : List Tally) ([] : List Tally)).poly
  have h2 : Poly (fun q : List (List Tally) × List (List Tally) =>
      ((ruler q.1, zipSafe ([] : List Tally) ([] : List Tally) q) :
        Tally × List (List Tally × List Tally))) :=
    Poly.pair
      ((hg.fstCompose).compose (Poly.maps (fun _ : List Tally => ())
        ((Easy.const (X := List Tally) Unit.unit).poly))) h1
  have h3 : Poly (fun q : List (List Tally) × List (List Tally) =>
      cutLists (ruler q.1, zipSafe ([] : List Tally) ([] : List Tally) q)) :=
    h2.compose (easy_cut Easy.identity).poly
  have h4 : Poly (fun q : List (List Tally) × List (List Tally) =>
      (cutLists (ruler q.1,
        zipSafe ([] : List Tally) ([] : List Tally) q)).1) :=
    h3.compose Easy.fst.poly
  have heq : (fun q : List (List Tally) × List (List Tally) => zipTruncG q) =
      (fun q : List (List Tally) × List (List Tally) =>
        (cutLists (ruler q.1,
          zipSafe ([] : List Tally) ([] : List Tally) q)).1) := by
    funext q
    simp [zipTruncG, cutLists, ruler_length]
  rw [heq]
  exact h4

theorem zipTruncG_eq_zip_of_length_eq (l m : List (List Tally))
    (h : l.length = m.length) :
    zipTruncG (l, m) = l.zip m := by
  unfold zipTruncG zipSafe
  simp only []
  rw [List.zip_append h]
  have hlen : (List.replicate m.length ([] : List Tally)).zip
        (List.replicate l.length ([] : List Tally)) =
      List.replicate (min m.length l.length) (([] : List Tally), ([] : List Tally)) :=
    List.zip_replicate
  rw [hlen, ← h]
  simp [List.length_zip, h]

/-! ## Per-outer-position indicators -/

/-- Outer difference indicator of a row pair: `1` iff the inner distance
is nonzero. -/
def pairDiff (r : List Tally × List Tally) : Tally :=
  nzOne (innerDistOf r)

@[fun_prop]
theorem pairDiff_poly : Poly pairDiff := by
  unfold pairDiff
  exact innerDistOf_poly.compose nzOne_poly

theorem pairDiff_length (a b : List Tally) (h : a.length = b.length) :
    (pairDiff (a, b)).length =
      if (innerDistOf (a, b)).length = 0 then 0 else 1 := by
  simp [pairDiff, nzOne_length]

/-- Bad-entry indicator at one outer position, given the prime tally `p`:
`1` iff the inner words differ and their Hamming distance is not `p`. -/
def pairBad (q : Tally × (List Tally × List Tally)) : Tally :=
  mulTally (nzOne (innerDistOf q.2), neLenOne (innerDistOf q.2, q.1))

theorem pairBad_poly : Poly pairBad := by
  have hsnd : Poly (fun q : Tally × (List Tally × List Tally) => q.2) := by fun_prop
  have hinner : Poly (fun q : Tally × (List Tally × List Tally) =>
      innerDistOf q.2) :=
    hsnd.compose innerDistOf_poly
  have h1 : Poly (fun q : Tally × (List Tally × List Tally) =>
      nzOne (innerDistOf q.2)) :=
    hinner.compose nzOne_poly
  have hfst : Poly (fun q : Tally × (List Tally × List Tally) => q.1) := by fun_prop
  have hpair : Poly (fun q : Tally × (List Tally × List Tally) =>
      ((innerDistOf q.2, q.1) : Tally × Tally)) :=
    hinner.pair hfst
  have h2 : Poly (fun q : Tally × (List Tally × List Tally) =>
      neLenOne (innerDistOf q.2, q.1)) :=
    hpair.compose neLenOne_poly
  exact (h1.pair h2).compose mulTally_poly

theorem pairBad_length (pT : Tally) (a b : List Tally) (h : a.length = b.length) :
    (pairBad (pT, (a, b))).length =
      (if (innerDistOf (a, b)).length = 0 then 0 else 1) *
        (if (innerDistOf (a, b)).length = pT.length then 0 else 1) := by
  have e : pairBad (pT, (a, b)) =
      mulTally (nzOne (innerDistOf (a, b)), neLenOne (innerDistOf (a, b), pT)) := rfl
  rw [e]
  have hm := mulTally_length' (nzOne (innerDistOf (a, b)))
    (neLenOne (innerDistOf (a, b), pT))
  rw [hm, nzOne_length, neLenOne_length]

/-! ## The full entry wire on `Tally × List (List Tally) × List (List Tally)` -/

/-- The zipped outer row pairs. -/
def outerPairs (q : Tally × List (List Tally) × List (List Tally)) :
    List (List Tally × List Tally) :=
  zipTruncG (q.2.1, q.2.2)

theorem outerPairs_poly : Poly outerPairs := by
  have hpair : Poly (fun q : Tally × List (List Tally) × List (List Tally) =>
      ((q.2.1, q.2.2) : List (List Tally) × List (List Tally))) := by
    have h : Easy (fun q : Tally × List (List Tally) × List (List Tally) =>
        ((q.2.1, q.2.2) : List (List Tally) × List (List Tally))) := by fun_prop
    exact h.poly
  exact hpair.compose zipTruncG_poly

/-- Per-position bad indicators, with the common prime tally pushed in. -/
def badListE (q : Tally × List (List Tally) × List (List Tally)) : List Tally :=
  (outerPairs q).map (fun r => pairBad (q.1, r))

theorem badListE_poly : Poly badListE := by
  have hprep : Poly (fun q : Tally × List (List Tally) × List (List Tally) =>
      ((q.1, outerPairs q) : Tally × List (List Tally × List Tally))) := by
    have hfst : Poly (fun q : Tally × List (List Tally) × List (List Tally) =>
        q.1) := by fun_prop
    exact hfst.pair outerPairs_poly
  have hpush : Poly (polyPush pairBad) :=
    Poly.push ([] : Tally) (([] : List Tally), ([] : List Tally)) pairBad_poly
  have heq : badListE =
      fun q : Tally × List (List Tally) × List (List Tally) =>
        polyPush pairBad (q.1, outerPairs q) := by
    funext q
    rfl
  rw [heq]
  exact hprep.compose hpush

/-- Per-position outer difference indicators. -/
def outerDiffListE (q : Tally × List (List Tally) × List (List Tally)) :
    List Tally :=
  (outerPairs q).map pairDiff

theorem outerDiffListE_poly : Poly outerDiffListE := by
  unfold outerDiffListE
  exact outerPairs_poly.compose (Poly.maps pairDiff pairDiff_poly)

/-- Number of bad outer positions. -/
def badCountE (q : Tally × List (List Tally) × List (List Tally)) : Tally :=
  sumTalliesE (badListE q)

theorem badCountE_poly : Poly badCountE :=
  badListE_poly.compose sumTalliesE_poly

/-- Outer Hamming distance tally. -/
def outerDistE (q : Tally × List (List Tally) × List (List Tally)) : Tally :=
  sumTalliesE (outerDiffListE q)

theorem outerDistE_poly : Poly outerDistE :=
  outerDiffListE_poly.compose sumTalliesE_poly

/-- Good indicator: no bad position. -/
def good1E (q : Tally × List (List Tally) × List (List Tally)) : Tally :=
  isZero1 (badCountE q)

theorem good1E_poly : Poly good1E := badCountE_poly.compose isZero1_poly

/-- Outer indicator: outer distance `0` or `p` (disjoint for `p > 0`). -/
def good2E (q : Tally × List (List Tally) × List (List Tally)) : Tally :=
  addTally (isZero1 (outerDistE q), eqLenOne (outerDistE q, q.1))

theorem good2E_poly : Poly good2E := by
  have hfst : Poly (fun q : Tally × List (List Tally) × List (List Tally) =>
      q.1) := by fun_prop
  have h1 : Poly (fun q : Tally × List (List Tally) × List (List Tally) =>
      isZero1 (outerDistE q)) :=
    outerDistE_poly.compose isZero1_poly
  have hpair : Poly (fun q : Tally × List (List Tally) × List (List Tally) =>
      ((outerDistE q, q.1) : Tally × Tally)) :=
    outerDistE_poly.pair hfst
  have h2 : Poly (fun q : Tally × List (List Tally) × List (List Tally) =>
      eqLenOne (outerDistE q, q.1)) :=
    hpair.compose eqLenOne_poly
  exact (h1.pair h2).compose addTally_poly

/-- **`entryWire`**: the explicit Hamming entry test on tally-encoded labels.
Output length is `1` iff no outer position is bad and the outer distance is
`0` or `p`. -/
def entryWire (q : Tally × List (List Tally) × List (List Tally)) : Tally :=
  mulTally (good1E q, good2E q)

/-- **`entryWire` is `Poly`**, uniformly in the prime tally and both label
encodings (all parameters vary). -/
theorem entryWire_poly : Poly entryWire :=
  (good1E_poly.pair good2E_poly).compose mulTally_poly

theorem entryWire_length (q : Tally × List (List Tally) × List (List Tally)) :
    (entryWire q).length = (good1E q).length * (good2E q).length :=
  mulTally_length' _ _

theorem good1E_length (q : Tally × List (List Tally) × List (List Tally)) :
    (good1E q).length = if (badCountE q).length = 0 then 1 else 0 :=
  isZero1_length _

theorem good2E_length (q : Tally × List (List Tally) × List (List Tally)) :
    (good2E q).length =
      (if (outerDistE q).length = 0 then 1 else 0) +
        (if (outerDistE q).length = q.1.length then 1 else 0) := by
  simp [good2E, addTally, isZero1_length, eqLenOne_length]

/-! ## Encodings and semantics -/

open OAI.Computability.NearSquareRoot.Interchange

variable {p q : ℕ}

/-- Tally encoding of an inner word. -/
def encWord (x : Word p q) : List Tally :=
  List.ofFn (fun j => tally (x j).val)

/-- Tally encoding of a label: nested `List.ofFn` of entry tallies. -/
def encLabel (v : Label p q) : List (List Tally) :=
  List.ofFn (fun i => encWord (v i))

theorem encWord_length (x : Word p q) : (encWord x).length = 2 * p - 1 := by
  simp [encWord]

theorem encLabel_length (v : Label p q) : (encLabel v).length = 2 * p - 1 := by
  simp [encLabel]

theorem zip_ofFn_pairs {n : ℕ} {α β : Type} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn (fun i => (f i, g i)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_ofFn]

/-- Inner distance readback: the tally inner distance of the encodings is
exactly `hammingDist x y`, counted coordinatewise by tally-length equality. -/
theorem innerDistOf_encWord_length (x y : Word p q) :
    (innerDistOf (encWord x, encWord y)).length = hammingDist x y := by
  rw [innerDistOf_length _ _ (by simp [encWord_length])]
  simp only [encWord]
  rw [zip_ofFn_pairs]
  rw [List.map_ofFn, List.sum_ofFn]
  unfold hammingDist
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply, tally_length]
  by_cases h : x j = y j
  · simp [h, Fin.val_inj.mpr h]
  · have hv : (x j).val ≠ (y j).val := fun hv => h (Fin.ext hv)
    simp [h, hv]

theorem pairDiff_encWord_length (x y : Word p q) :
    (pairDiff (encWord x, encWord y)).length =
      if x = y then 0 else 1 := by
  rw [pairDiff_length _ _ (by simp [encWord_length]),
    innerDistOf_encWord_length]
  by_cases h : x = y
  · simp [h]
  · simp [h, hammingDist_eq_zero.not.mpr h]

theorem pairBad_encWord_length (x y : Word p q) :
    (pairBad (tally p, (encWord x, encWord y))).length =
      if x ≠ y ∧ hammingDist x y ≠ p then 1 else 0 := by
  rw [pairBad_length _ _ _ (by simp [encWord_length]),
    innerDistOf_encWord_length]
  simp only [tally_length]
  by_cases hxy : x = y
  · simp [hxy]
  · by_cases hd : hammingDist x y = p
    · simp [hxy, hd]
    · simp [hxy, hd, hammingDist_eq_zero.not.mpr hxy]

theorem badCountE_encLabel_length (v w : Label p q) :
    (badCountE (tally p, encLabel v, encLabel w)).length =
      ∑ i : Fin (2 * p - 1),
        (if v i ≠ w i ∧ hammingDist (v i) (w i) ≠ p then 1 else 0) := by
  have hlen : (encLabel v).length = (encLabel w).length := by
    simp [encLabel_length]
  have hzip : outerPairs (tally p, encLabel v, encLabel w) =
      List.ofFn (fun i => (encWord (v i), encWord (w i))) := by
    unfold outerPairs
    rw [zipTruncG_eq_zip_of_length_eq _ _ hlen]
    simp only [encLabel]
    rw [zip_ofFn_pairs]
  unfold badCountE
  rw [sumTalliesE_length]
  unfold badListE
  rw [hzip, List.map_map, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  exact pairBad_encWord_length (v i) (w i)

theorem outerDistE_encLabel_length (v w : Label p q) :
    (outerDistE (tally p, encLabel v, encLabel w)).length = hammingDist v w := by
  have hlen : (encLabel v).length = (encLabel w).length := by
    simp [encLabel_length]
  have hzip : outerPairs (tally p, encLabel v, encLabel w) =
      List.ofFn (fun i => (encWord (v i), encWord (w i))) := by
    unfold outerPairs
    rw [zipTruncG_eq_zip_of_length_eq _ _ hlen]
    simp only [encLabel]
    rw [zip_ofFn_pairs]
  unfold outerDistE outerDiffListE
  rw [sumTalliesE_length, hzip, List.map_map, List.map_ofFn, List.sum_ofFn]
  unfold hammingDist
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  rw [pairDiff_encWord_length (v i) (w i)]
  by_cases h : v i = w i <;> simp [h]

/-- **Semantics of the wire.** For prime `p`, arbitrary `q` and labels
`v w`, `entryWire` on the nested tally encodings is exactly
`tally (hammingLabelMatrix p q v w).val`, and its length cast back to
`ZMod p` is the matrix entry.  Proved by the explicit Hamming test above:
no bad outer position and outer distance `0` or `p`. -/
theorem entryWire_tally [Fact p.Prime] (v w : Label p q) :
    entryWire (tally p, encLabel v, encLabel w) =
        tally (hammingLabelMatrix p q v w).val ∧
      (entryWire (tally p, encLabel v, encLabel w)).length =
        (hammingLabelMatrix p q v w).val ∧
      ((entryWire (tally p, encLabel v, encLabel w)).length : ZMod p) =
        hammingLabelMatrix p q v w := by
  have hp : p.Prime := Fact.out
  have hp0 : 0 < p := hp.pos
  haveI : Fact (1 < p) := ⟨hp.one_lt⟩
  set Q : Tally × List (List Tally) × List (List Tally) :=
    (tally p, encLabel v, encLabel w) with hQ
  have hbad := badCountE_encLabel_length v w
  have hout := outerDistE_encLabel_length v w
  rw [← hQ] at hbad hout
  -- the good condition
  set good : Prop := (badCountE Q).length = 0 ∧
    ((outerDistE Q).length = 0 ∨ (outerDistE Q).length = p) with hgood
  have hgood_iff : good ↔
      (v = w ∨ (hammingDist v w = p ∧
        ∀ i, v i ≠ w i → hammingDist (v i) (w i) = p)) := by
    constructor
    · rintro ⟨hb, ho⟩
      rw [hbad] at hb
      have hall : ∀ i : Fin (2 * p - 1),
          ¬ (v i ≠ w i ∧ hammingDist (v i) (w i) ≠ p) := by
        intro i hi
        have hle : (if v i ≠ w i ∧ hammingDist (v i) (w i) ≠ p then 1 else 0) ≤
            ∑ j : Fin (2 * p - 1),
              (if v j ≠ w j ∧ hammingDist (v j) (w j) ≠ p then 1 else 0) :=
          Finset.single_le_sum (f := fun j : Fin (2 * p - 1) =>
            if v j ≠ w j ∧ hammingDist (v j) (w j) ≠ p then 1 else 0)
            (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [if_pos hi, hb] at hle
        omega
      rw [hout] at ho
      rcases ho with h0 | hp'
      · left
        exact hammingDist_eq_zero.mp h0
      · right
        refine ⟨hp', fun i hi => ?_⟩
        have := hall i
        by_contra hne
        exact this ⟨hi, hne⟩
    · rintro (rfl | ⟨hd, hall⟩)
      · constructor
        · rw [hbad]
          apply Finset.sum_eq_zero
          intro i _
          simp
        · rw [hout]
          left
          simp
      · constructor
        · rw [hbad]
          apply Finset.sum_eq_zero
          intro i _
          by_cases hi : v i ≠ w i
          · simp [hi, hall i hi]
          · simp [hi]
        · rw [hout]
          right
          exact hd
  have hlen_eq : (entryWire Q).length = if good then 1 else 0 := by
    rw [entryWire_length, good1E_length, good2E_length]
    simp only [hQ, tally_length, hgood]
    split_ifs with hb ho h0 hp' <;> omega
  have hval : (hammingLabelMatrix p q v w).val = if good then 1 else 0 := by
    have hcond : (v = w ∨ (hammingDist v w = p ∧
        ∀ i, v i ≠ w i → hammingDist (v i) (w i) = p)) ↔ good := hgood_iff.symm
    by_cases hg : good
    · have hc : v = w ∨ (hammingDist v w = p ∧
          ∀ i, v i ≠ w i → hammingDist (v i) (w i) = p) := hgood_iff.mp hg
      simp [hammingLabelMatrix, hc, hg, ZMod.val_one]
    · have hc : ¬ (v = w ∨ (hammingDist v w = p ∧
          ∀ i, v i ≠ w i → hammingDist (v i) (w i) = p)) :=
        fun hc => hg (hgood_iff.mpr hc)
      simp [hammingLabelMatrix, hc, hg]
  have hlen := hlen_eq.trans hval.symm
  refine ⟨?_, hlen, ?_⟩
  · apply tally_eq_of_length
    rw [hlen, tally_length]
  · rw [hlen]
    simp

#print axioms entryWire_poly
#print axioms badCountE_encLabel_length
#print axioms outerDistE_encLabel_length
#print axioms entryWire_tally

end AdaptiveTape.StrokeMinor.EntryWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
