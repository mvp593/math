/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyMul
import OAI.Computability.NearSquareRoot.InterchangeFar

/-!
# Poly tester for `FarRectangles.Incident` on `Fin h` (`innerTest`)

Per chapters 03–04 of `intmult-handoff/completion-proof`, this file builds,
for arbitrary `h p k hp side r x` (nothing is hardcoded), a `Code.Poly`
tester

`innerTest : Bool × Enc × List (List Bool) → Bool`

for `FarRectangles.Incident side r x` (`InterchangeFar`), where the far
rectangle `r` is encoded as

`(tally (anchor hp r.1).val.val, List.ofFn r.2.1.1, List.ofFn r.2.1.2,
   act, inact)`

with `act : List (Tally × Kcode)` and `inact : List (Tally × List Bool)`
*any covering lists* of the active indices in
`r.1.val.erase (anchor hp r.1)` resp. the inactive indices
`{i : Fin h // i ∉ r.1.val}` (tally index, encoded `LetterRectangles.Key`
resp. `List.ofFn` of the fixed letter), and `x` is encoded as the nested
`List.ofFn fun i => List.ofFn (x i)`.

The tester is assembled only from the assumed `Poly` leaves (no new
dependence on other workers):
* a `Poly` test `testLetter : Bool × Kcode × List Bool → Bool` for
  `LetterRectangles.Incident`, correct on `(side, encK key, List.ofFn y)`;
* a `Poly` equality test `eqT : List Bool × List Bool → Bool` for `List Bool`
  equality;
* the checked tally primitives (`Iter.pick`, `Carry.trek` folds, `Poly`
  pairing/choice) of `AdaptiveNativePolyMul`/`Code`.

Theorem `innerTest_iff` proves the tester returns `true` iff
`FarRectangles.Incident side r x`, for any covering lists above.
Namespace `AdaptiveTape.StrokeMinor.InnerTest`.
No placeholders or extra axioms.  Axioms printed at the end.
-/

namespace AdaptiveTape.StrokeMinor.InnerTest

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.NearSquareRoot

variable {Kc : Type} [Codec Kc] [Inhabited Kc]

/-- Encoding of a far rectangle: anchor tally, the two anchor letters as
bit lists, the active list `Tally × Kcode`, the inactive list
`Tally × List Bool`. -/
abbrev Enc (Kc : Type) := Tally × List Bool × List Bool ×
  List (Tally × Kc) × List (Tally × List Bool)

/-- Full query: side, rectangle encoding, nested bit encoding of `x`. -/
abbrev Query (Kc : Type) := Bool × Enc Kc × List (List Bool)

/-! ## Boolean conjunction leaf -/

theorem boolAnd_poly {X : Type*} [Codec X] {f g : X → Bool}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => f x && g x) := by
  have hAnd : Poly (fun p : Bool × Bool => p.1 && p.2) := (Easy.finite _).poly
  exact (hf.pair hg).compose hAnd

/-! ## Fold steps over the active / inactive lists -/

/-- Active step: common data `(side, xEnc)`, accumulator `Bool`, entry
`(index tally, letter-key code)`. -/
def actStep (testLetter : Bool × Kc × List Bool → Bool) :
    ((Bool × List (List Bool)) × Bool × (Tally × Kc)) → Bool :=
  fun q => q.2.1 &&
    testLetter (q.1.1, q.2.2.2, Iter.pick ([] : List Bool) (q.1.2, q.2.2.1))

theorem actStep_poly (testLetter : Bool × Kc × List Bool → Bool)
    (hLetter : Poly testLetter) : Poly (actStep testLetter) := by
  have hPick : Poly (fun q : ((Bool × List (List Bool)) × Bool × (Tally × Kc)) =>
      Iter.pick ([] : List Bool) (q.1.2, q.2.2.1)) := by
    have hprep : Poly (fun q : ((Bool × List (List Bool)) × Bool × (Tally × Kc)) =>
        ((q.1.2, q.2.2.1) : List (List Bool) × Tally)) := by fun_prop
    exact hprep.compose (Iter.facile ([] : List Bool)).poly
  have hSide : Poly (fun q : ((Bool × List (List Bool)) × Bool × (Tally × Kc)) =>
      q.1.1) := by fun_prop
  have hCode : Poly (fun q : ((Bool × List (List Bool)) × Bool × (Tally × Kc)) =>
      q.2.2.2) := by fun_prop
  have hAcc : Poly (fun q : ((Bool × List (List Bool)) × Bool × (Tally × Kc)) =>
      q.2.1) := by fun_prop
  have hTrip : Poly (fun q : ((Bool × List (List Bool)) × Bool × (Tally × Kc)) =>
      ((q.1.1, q.2.2.2,
        Iter.pick ([] : List Bool) (q.1.2, q.2.2.1)) : Bool × Kc × List Bool)) :=
    hSide.pair (hCode.pair hPick)
  have hTest : Poly (fun q : ((Bool × List (List Bool)) × Bool × (Tally × Kc)) =>
      testLetter (q.1.1, q.2.2.2,
        Iter.pick ([] : List Bool) (q.1.2, q.2.2.1))) :=
    hTrip.compose hLetter
  exact boolAnd_poly hAcc hTest

theorem actStep_size_le (testLetter : Bool × Kc × List Bool → Bool)
    (p : Bool × List (List Bool)) (a : Bool) (e : Tally × Kc) :
    size (actStep testLetter (p, a, e)) ≤ size a + 1 * (size p + size e) := by
  have ha : 0 < size a := size_pos a
  have h1 : size (actStep testLetter (p, a, e)) = 1 := by
    simp [actStep, size_bit]
  omega

/-- Inactive step: common data `xEnc`, accumulator `Bool`, entry
`(index tally, fixed letter bits)`, tested by list equality. -/
def inactStep (eqT : List Bool × List Bool → Bool) :
    (List (List Bool) × Bool × (Tally × List Bool)) → Bool :=
  fun q => q.2.1 && eqT (q.2.2.2, Iter.pick ([] : List Bool) (q.1, q.2.2.1))

theorem inactStep_poly (eqT : List Bool × List Bool → Bool)
    (hEq : Poly eqT) : Poly (inactStep eqT) := by
  have hPick : Poly (fun q : (List (List Bool) × Bool × (Tally × List Bool)) =>
      Iter.pick ([] : List Bool) (q.1, q.2.2.1)) := by
    have hprep : Poly (fun q : (List (List Bool) × Bool × (Tally × List Bool)) =>
        ((q.1, q.2.2.1) : List (List Bool) × Tally)) := by fun_prop
    exact hprep.compose (Iter.facile ([] : List Bool)).poly
  have hFixed : Poly (fun q : (List (List Bool) × Bool × (Tally × List Bool)) =>
      q.2.2.2) := by fun_prop
  have hAcc : Poly (fun q : (List (List Bool) × Bool × (Tally × List Bool)) =>
      q.2.1) := by fun_prop
  have hPair : Poly (fun q : (List (List Bool) × Bool × (Tally × List Bool)) =>
      ((q.2.2.2, Iter.pick ([] : List Bool) (q.1, q.2.2.1)) :
        List Bool × List Bool)) :=
    hFixed.pair hPick
  have hTest : Poly (fun q : (List (List Bool) × Bool × (Tally × List Bool)) =>
      eqT (q.2.2.2, Iter.pick ([] : List Bool) (q.1, q.2.2.1))) :=
    hPair.compose hEq
  exact boolAnd_poly hAcc hTest

theorem inactStep_size_le (eqT : List Bool × List Bool → Bool)
    (p : List (List Bool)) (a : Bool) (e : Tally × List Bool) :
    size (inactStep eqT (p, a, e)) ≤ size a + 1 * (size p + size e) := by
  have ha : 0 < size a := size_pos a
  have h1 : size (inactStep eqT (p, a, e)) = 1 := by
    simp [inactStep, size_bit]
  omega

/-! ## The full tester -/

/-- Anchor letters differ (negated equality test). -/
def firstNe (eqT : List Bool × List Bool → Bool) (q : Query Kc) : Bool :=
  !(eqT (q.2.1.2.1, q.2.1.2.2.1))

theorem firstNe_poly (eqT : List Bool × List Bool → Bool) (hEq : Poly eqT) :
    Poly (firstNe (Kc := Kc) eqT) := by
  have hPair : Poly (fun q : Query Kc =>
      ((q.2.1.2.1, q.2.1.2.2.1) : List Bool × List Bool)) := by fun_prop
  have hNeg : Poly (fun b : Bool => !b) := Iter.negate.poly
  exact (hPair.compose hEq).compose hNeg

/-- The selected anchor letter matches `x` at the anchor index. -/
def anchorEq (eqT : List Bool × List Bool → Bool) (q : Query Kc) : Bool :=
  eqT ((bif q.1 then q.2.1.2.2.1 else q.2.1.2.1),
    Iter.pick ([] : List Bool) (q.2.2, q.2.1.1))

theorem anchorEq_poly (eqT : List Bool × List Bool → Bool) (hEq : Poly eqT) :
    Poly (anchorEq (Kc := Kc) eqT) := by
  unfold anchorEq
  have hSel : Poly (fun q : Query Kc =>
      (bif q.1 then q.2.1.2.2.1 else q.2.1.2.1 : List Bool)) := by
    have h1 : Poly (fun q : Query Kc => q.1) := by fun_prop
    have h2 : Poly (fun q : Query Kc => q.2.1.2.2.1) := by fun_prop
    have h3 : Poly (fun q : Query Kc => q.2.1.2.1) := by fun_prop
    exact h1.choose h2 h3
  have hPick : Poly (fun q : Query Kc =>
      Iter.pick ([] : List Bool) (q.2.2, q.2.1.1)) := by
    have hprep : Poly (fun q : Query Kc =>
        ((q.2.2, q.2.1.1) : List (List Bool) × Tally)) := by fun_prop
    exact hprep.compose (Iter.facile ([] : List Bool)).poly
  exact (hSel.pair hPick).compose hEq

/-- All active entries pass the letter test. -/
def activeAll (testLetter : Bool × Kc × List Bool → Bool) (q : Query Kc) : Bool :=
  trek (actStep testLetter) (q.2.1.2.2.2.1, (q.1, q.2.2), true)

theorem activeAll_poly (testLetter : Bool × Kc × List Bool → Bool)
    (hLetter : Poly testLetter) : Poly (activeAll testLetter) := by
  have hprep : Poly (fun q : Query Kc =>
      ((q.2.1.2.2.2.1, (q.1, q.2.2), true) :
        List (Tally × Kc) × (Bool × List (List Bool)) × Bool)) := by fun_prop
  have hTrek : Poly (trek (actStep testLetter)) :=
    polyTrek _ (actStep_poly testLetter hLetter) 1
      (actStep_size_le testLetter)
  exact hprep.compose hTrek

/-- All inactive entries match `x` at their index. -/
def inactiveAll (eqT : List Bool × List Bool → Bool) (q : Query Kc) : Bool :=
  trek (inactStep eqT) (q.2.1.2.2.2.2, q.2.2, true)

theorem inactiveAll_poly (eqT : List Bool × List Bool → Bool)
    (hEq : Poly eqT) : Poly (inactiveAll (Kc := Kc) eqT) := by
  have hprep : Poly (fun q : Query Kc =>
      ((q.2.1.2.2.2.2, q.2.2, true) :
        List (Tally × List Bool) × List (List Bool) × Bool)) := by fun_prop
  have hTrek : Poly (trek (inactStep eqT)) :=
    polyTrek _ (inactStep_poly eqT hEq) 1 (inactStep_size_le eqT)
  exact hprep.compose hTrek

/-- **`innerTest`**: conjunction of the four components. -/
def innerTest (testLetter : Bool × Kc × List Bool → Bool)
    (eqT : List Bool × List Bool → Bool) (q : Query Kc) : Bool :=
  (firstNe eqT q && anchorEq eqT q) && activeAll testLetter q &&
    inactiveAll eqT q

/-- **`innerTest` is `Poly`**, from the assumed `Poly` letter test and
`Poly` list-equality test, uniformly in all parameters. -/
theorem innerTest_poly (testLetter : Bool × Kc × List Bool → Bool)
    (eqT : List Bool × List Bool → Bool)
    (hLetter : Poly testLetter) (hEq : Poly eqT) :
    Poly (innerTest testLetter eqT) := by
  unfold innerTest
  exact boolAnd_poly
    (boolAnd_poly
      (boolAnd_poly (firstNe_poly eqT hEq) (anchorEq_poly eqT hEq))
      (activeAll_poly testLetter hLetter))
    (inactiveAll_poly eqT hEq)

/-! ## Fold-`&&` readback lemmas -/

theorem foldl_and_true_iff {α : Type*} {f : α → Bool} {l : List α} {init : Bool} :
    (l.foldl (fun acc e => acc && f e) init) = true ↔
      init = true ∧ ∀ e ∈ l, f e = true := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [ih]
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩

theorem activeAll_true_iff (testLetter : Bool × Kc × List Bool → Bool)
    (side : Bool) (xEnc : List (List Bool)) (act : List (Tally × Kc)) :
    trek (actStep testLetter) (act, (side, xEnc), true) = true ↔
      ∀ e ∈ act,
        testLetter (side, e.2, Iter.pick ([] : List Bool) (xEnc, e.1)) = true := by
  have h : ∀ (acc : Bool),
      (act.foldl (fun x y => actStep testLetter ((side, xEnc), x, y)) acc) = true ↔
        acc = true ∧ ∀ e ∈ act,
          testLetter (side, e.2, Iter.pick ([] : List Bool) (xEnc, e.1)) = true := by
    intro acc
    have := foldl_and_true_iff (α := Tally × Kc)
      (f := fun e => testLetter (side, e.2,
        Iter.pick ([] : List Bool) (xEnc, e.1))) (l := act) (init := acc)
    simpa [actStep] using this
  simpa [trek] using h true

theorem inactiveAll_true_iff (eqT : List Bool × List Bool → Bool)
    (xEnc : List (List Bool)) (inact : List (Tally × List Bool)) :
    trek (inactStep eqT) (inact, xEnc, true) = true ↔
      ∀ e ∈ inact,
        eqT (e.2, Iter.pick ([] : List Bool) (xEnc, e.1)) = true := by
  have h : ∀ (acc : Bool),
      (inact.foldl (fun x y => inactStep eqT (xEnc, x, y)) acc) = true ↔
        acc = true ∧ ∀ e ∈ inact,
          eqT (e.2, Iter.pick ([] : List Bool) (xEnc, e.1)) = true := by
    intro acc
    have := foldl_and_true_iff (α := Tally × List Bool)
      (f := fun e => eqT (e.2, Iter.pick ([] : List Bool) (xEnc, e.1)))
      (l := inact) (init := acc)
    simpa [inactStep] using this
  simpa [trek] using h true

/-! ## Encoding readback -/

theorem ofFn_bool_inj {k : ℕ} {a b : Fin k → Bool} :
    List.ofFn a = List.ofFn b ↔ a = b := by
  constructor
  · intro h
    funext i
    have h2 := congrArg (fun l : List Bool => l[i.val]?) h
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte] at h2
    exact Option.some.inj h2
  · intro h
    rw [h]

theorem pick_ofFn_tally {h k : ℕ} (x : FarRectangles.Word h k) (i : Fin h) :
    Iter.pick ([] : List Bool)
        (List.ofFn (fun j => List.ofFn (x j)), tally i.val) =
      List.ofFn (x i) :=
  Iter.entry _ i _

/-! ## Semantics: `innerTest` iff `FarRectangles.Incident` -/

variable {h p k : ℕ} {hp : 0 < p}
  {testLetter : Bool × Kc × List Bool → Bool}
  {eqT : List Bool × List Bool → Bool}
  {encK : LetterRectangles.Key k → Kc}

/-- **Semantics of `innerTest`.** For arbitrary `h p k hp side r x`, any
covering active/inactive lists (every required entry present, and every
entry a genuine encoded active/inactive entry), the tester on
`(tally anchor, List.ofFn first, List.ofFn second, act, inact)` and the
nested `List.ofFn` encoding of `x` returns `true` iff
`FarRectangles.Incident side r x`.

Assumed leaves (supplied by the caller, no other-worker dependence):
`hLetter` correctness of `testLetter` for `LetterRectangles.Incident` on
`(side, encK key, List.ofFn y)`, and `hEq` correctness of `eqT` for
`List Bool` equality. -/
theorem innerTest_iff
    (hLetter : ∀ (side : Bool) (key : LetterRectangles.Key k)
      (y : LetterRectangles.Letter k),
      testLetter (side, encK key, List.ofFn y) = true ↔
        LetterRectangles.Incident side key y)
    (hEq : ∀ a b : List Bool, eqT (a, b) = true ↔ a = b)
    (side : Bool) (r : FarRectangles.Key h p k hp) (x : FarRectangles.Word h k)
    (act : List (Tally × Kc)) (inact : List (Tally × List Bool))
    (hActCover : ∀ j : r.1.val.erase (FarRectangles.anchor hp r.1),
      (tally j.val.val, encK (r.2.2.1 j)) ∈ act)
    (hActMem : ∀ e ∈ act, ∃ j : r.1.val.erase (FarRectangles.anchor hp r.1),
      e = (tally j.val.val, encK (r.2.2.1 j)))
    (hInactCover : ∀ j : {i : Fin h // i ∉ r.1.val},
      (tally j.val.val, List.ofFn (r.2.2.2 j)) ∈ inact)
    (hInactMem : ∀ e ∈ inact, ∃ j : {i : Fin h // i ∉ r.1.val},
      e = (tally j.val.val, List.ofFn (r.2.2.2 j))) :
    innerTest testLetter eqT
        (side,
          (tally (FarRectangles.anchor hp r.1).val.val,
            List.ofFn r.2.1.1, List.ofFn r.2.1.2, act, inact),
          List.ofFn (fun i => List.ofFn (x i))) = true ↔
      FarRectangles.Incident side r x := by
  -- abbreviations for the picked words
  set aFin : Fin h := (FarRectangles.anchor hp r.1).val with haFin
  set xEnc : List (List Bool) := List.ofFn (fun i => List.ofFn (x i)) with hxEnc
  have hAnchPick : Iter.pick ([] : List Bool)
        (xEnc, tally (FarRectangles.anchor hp r.1).val.val) =
      List.ofFn (x aFin) := pick_ofFn_tally x aFin
  have hActEq : ∀ j : r.1.val.erase (FarRectangles.anchor hp r.1),
      testLetter (side, encK (r.2.2.1 j),
          Iter.pick ([] : List Bool) (xEnc, tally j.val.val)) = true ↔
        LetterRectangles.Incident side (r.2.2.1 j) (x j.val) := by
    intro j
    rw [hxEnc, pick_ofFn_tally x j.val]
    exact hLetter side (r.2.2.1 j) (x j.val)
  have hInactEq : ∀ j : {i : Fin h // i ∉ r.1.val},
      eqT (List.ofFn (r.2.2.2 j),
          Iter.pick ([] : List Bool) (xEnc, tally j.val.val)) = true ↔
        r.2.2.2 j = x j.val := by
    intro j
    rw [hEq, hxEnc, pick_ofFn_tally x j.val, ofFn_bool_inj]
  unfold innerTest firstNe anchorEq activeAll inactiveAll
  rw [hAnchPick]
  simp only [Bool.and_eq_true]
  have hteq : eqT (List.ofFn r.2.1.1, List.ofFn r.2.1.2) = true ↔
      r.2.1.1 = r.2.1.2 := by
    rw [hEq]
    exact ofFn_bool_inj
  have h1 : (!eqT (List.ofFn r.2.1.1, List.ofFn r.2.1.2)) = true ↔
      r.2.1.1 ≠ r.2.1.2 := by
    cases ht : eqT (List.ofFn r.2.1.1, List.ofFn r.2.1.2)
    · simp [ht]
      intro heq
      exact Bool.false_ne_true (hteq.mpr heq ▸ ht.symm)
    · simp [ht]
      simp [hteq.mp ht]
  have h2 : eqT ((bif side then List.ofFn r.2.1.2 else List.ofFn r.2.1.1),
        List.ofFn (x aFin)) = true ↔
      (if side then r.2.1.2 else r.2.1.1) = x (FarRectangles.anchor hp r.1) := by
    rw [hEq]
    cases side <;> simp [haFin]
  rw [activeAll_true_iff, inactiveAll_true_iff]
  constructor
  · rintro ⟨⟨⟨hne, hanch⟩, hact⟩, hinact⟩
    rw [h1] at hne
    rw [h2] at hanch
    refine ⟨hne, hanch, fun j => ?_, fun j => ?_⟩
    · exact (hActEq j).mp (hact _ (hActCover j))
    · exact (hInactEq j).mp (hinact _ (hInactCover j))
  · rintro ⟨hne, hanch, hactI, hinactI⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [h1]; exact hne
    · rw [h2]; exact hanch
    · intro e he
      obtain ⟨j, rfl⟩ := hActMem e he
      exact (hActEq j).mpr (hactI j)
    · intro e he
      obtain ⟨j, rfl⟩ := hInactMem e he
      exact (hInactEq j).mpr (hinactI j)

#print axioms innerTest_poly
#print axioms innerTest_iff
#print axioms activeAll_true_iff
#print axioms inactiveAll_true_iff

end AdaptiveTape.StrokeMinor.InnerTest
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
