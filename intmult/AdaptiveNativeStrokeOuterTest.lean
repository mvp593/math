/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyAt
import OAI.Computability.NearSquareRoot.InterchangeFarOuter
import OAI.Computability.IntegerMultiplication.Code.Pace
import OAI.Computability.IntegerMultiplication.Code.Iter
import OAI.Computability.IntegerMultiplication.Code.Finite
import OAI.Computability.IntegerMultiplication.Code.Loop

/-!
# Compact Poly tester for `OuterRectangles.Incident` (`Fin h`)

Per chapters 03–04 of `intmult-handoff/completion-proof`, this file builds
the deterministic compact control tester for one outer rectangle key when
the coordinate index is `Fin h`, assembled from the tally primitives of
`AdaptiveNativePolyAt` / `AdaptiveNativePriceStep` (`Code.Iter.pick` lookup
by a tally index, cf. `atT`) and the `Poly` combinators `Poly.push` (map
with common data) and `Poly.fold_left` (fold `&&`).

Encoding (all parameters vary; nothing is specialised to a concrete
`h`, `p`, `m`):

* a key `r : OuterRectangles.Key (Fin h) A K p` is encoded by a pair of
  lists `(act, inact)` where `act : List (Tally × Kcode)` lists, for each
  active coordinate `i ∈ r.1.val`, the pair `(tally i.val, encK (r.2.1 ..))`,
  and `inact : List (Tally × Acode)` lists, for each inactive coordinate
  `i ∉ r.1.val`, the pair `(tally i.val, encA (r.2.2 ..))`.  *Any* two
  lists with exactly these entries (covering and sound, the hypotheses of
  `outerTest_iff_incident`) may be used.
* a point `x : Fin h → A` is encoded by `List.ofFn (fun i => encA (x i))`.

Given a `Poly` test `testI : Bool × Kcode × Acode → Bool` for the inner
incidence `I` and a `Poly` equality test `testEq : Acode × Acode → Bool`,
`outerTest testI testEq` is `Poly` and

`outerTest testI testEq (side, act, inact, List.ofFn (fun i => encA (x i))) = true
  ↔ OuterRectangles.Incident I side r x`.

Defaults `[Inhabited]` are used only for the out-of-range `pick` default,
which the covering lists and the `List.ofFn` length `h` never reach on
encoded inputs.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.OuterTest

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot

variable {Kcode Acode : Type} [Codec Kcode] [Codec Acode]
  [Inhabited Kcode] [Inhabited Acode]

/-- Encoded input: side, active entries, inactive entries, encoded point. -/
abbrev OuterInput (Kcode Acode : Type) :=
  Bool × List (Tally × Kcode) × List (Tally × Acode) × List Acode

/-! ## Boolean AND fold -/

/-- Uniform conjunction (including the empty conjunction). -/
def outerEvery (l : List Bool) : Bool := l.foldl (fun b c => b && c) true

theorem outerEvery_poly : Poly outerEvery := by
  have f : Poly (fun p : Bool × Bool => p.1 && p.2) := (Easy.finite _).poly
  have h := Poly.fold_left f 1 0 (by
    intro s l _
    simp only [pow_zero, one_mul]
    exact le_of_eq (show size (_ : Bool) = 1 from rfl))
  exact (show Poly (fun l : List Bool => (l, true)) by fun_prop).compose h

theorem outerEvery_eq (l : List Bool) :
    outerEvery l = true ↔ ∀ b ∈ l, b = true := by
  have h (c : Bool) :
      l.foldl (fun b c => b && c) c = true ↔ c = true ∧ ∀ b ∈ l, b = true := by
    induction l generalizing c with
    | nil => simp
    | cons x l ih => simp [ih, and_assoc]
  simpa [outerEvery] using h true

theorem outerAnd_poly : Poly (fun p : Bool × Bool => p.1 && p.2) :=
  (Easy.finite _).poly

/-! ## Per-entry checks -/

/-- Active entry check: look up the encoded point value at the tally index
(`Iter.pick`, the `atT` lookup of `AdaptiveNativePolyAt`) and run the
inner incidence test. -/
def actCheck (testI : Bool × Kcode × Acode → Bool)
    (q : (Bool × List Acode) × (Tally × Kcode)) : Bool :=
  testI (q.1.1, q.2.2, Iter.pick (default : Acode) (q.1.2, q.2.1))

/-- Inactive entry check: the stored value must equal the encoded point
value at the tally index. -/
def inactCheck (testEq : Acode × Acode → Bool)
    (q : List Acode × (Tally × Acode)) : Bool :=
  testEq (Iter.pick (default : Acode) (q.1, q.2.1), q.2.2)

theorem actCheck_poly {testI : Bool × Kcode × Acode → Bool}
    (hI : Poly testI) : Poly (actCheck testI) := by
  have hpick : Poly (fun q : (Bool × List Acode) × (Tally × Kcode) =>
      Iter.pick (default : Acode) (q.1.2, q.2.1)) :=
    (show Poly (fun q : (Bool × List Acode) × (Tally × Kcode) =>
      ((q.1.2, q.2.1) : List Acode × Tally)) by fun_prop).compose
      ((Iter.facile (default : Acode)).poly)
  have hside : Poly (fun q : (Bool × List Acode) × (Tally × Kcode) => q.1.1) := by
    fun_prop
  have hk : Poly (fun q : (Bool × List Acode) × (Tally × Kcode) => q.2.2) := by
    fun_prop
  have hprep : Poly (fun q : (Bool × List Acode) × (Tally × Kcode) =>
      ((q.1.1, q.2.2, Iter.pick (default : Acode) (q.1.2, q.2.1)) :
        Bool × Kcode × Acode)) :=
    hside.pair (hk.pair hpick)
  exact hprep.compose hI

theorem inactCheck_poly {testEq : Acode × Acode → Bool}
    (hEq : Poly testEq) : Poly (inactCheck testEq) := by
  have hpick : Poly (fun q : List Acode × (Tally × Acode) =>
      Iter.pick (default : Acode) (q.1, q.2.1)) :=
    (show Poly (fun q : List Acode × (Tally × Acode) =>
      ((q.1, q.2.1) : List Acode × Tally)) by fun_prop).compose
      ((Iter.facile (default : Acode)).poly)
  have hv : Poly (fun q : List Acode × (Tally × Acode) => q.2.2) := by fun_prop
  have hprep : Poly (fun q : List Acode × (Tally × Acode) =>
      ((Iter.pick (default : Acode) (q.1, q.2.1), q.2.2) :
        Acode × Acode)) :=
    hpick.pair hv
  exact hprep.compose hEq

/-! ## The tester on the encoded input -/

/-- Active part: every active entry passes the inner incidence test. -/
def actAll (testI : Bool × Kcode × Acode → Bool)
    (q : OuterInput Kcode Acode) : Bool :=
  outerEvery (polyPush (actCheck testI) ((q.1, q.2.2.2), q.2.1))

/-- Inactive part: every inactive entry equals the encoded point value. -/
def inactAll (testEq : Acode × Acode → Bool)
    (q : OuterInput Kcode Acode) : Bool :=
  outerEvery (polyPush (inactCheck testEq) (q.2.2.2, q.2.2.1))

/-- The outer incidence tester on encoded inputs. -/
def outerTest (testI : Bool × Kcode × Acode → Bool)
    (testEq : Acode × Acode → Bool) (q : OuterInput Kcode Acode) : Bool :=
  actAll testI q && inactAll testEq q

theorem actAll_poly {testI : Bool × Kcode × Acode → Bool}
    (hI : Poly testI) : Poly (actAll testI (Kcode := Kcode) (Acode := Acode)) := by
  have hprep : Poly (fun q : OuterInput Kcode Acode =>
      (((q.1, q.2.2.2), q.2.1) :
        (Bool × List Acode) × List (Tally × Kcode))) := by fun_prop
  have hpush : Poly (polyPush (actCheck testI)) :=
    Poly.push (false, ([] : List Acode)) (tally 0, (default : Kcode))
      (actCheck_poly hI)
  exact (hprep.compose hpush).compose outerEvery_poly

theorem inactAll_poly {testEq : Acode × Acode → Bool}
    (hEq : Poly testEq) :
    Poly (inactAll testEq (Kcode := Kcode) (Acode := Acode)) := by
  have hprep : Poly (fun q : OuterInput Kcode Acode =>
      ((q.2.2.2, q.2.2.1) : List Acode × List (Tally × Acode))) := by fun_prop
  have hpush : Poly (polyPush (inactCheck testEq)) :=
    Poly.push ([] : List Acode) (tally 0, (default : Acode))
      (inactCheck_poly hEq)
  exact (hprep.compose hpush).compose outerEvery_poly

/-- **`outerTest` is `Poly`** from a `Poly` inner-incidence test and a
`Poly` equality test, uniformly in `h`, the lists, and all code values. -/
theorem outerTest_poly {testI : Bool × Kcode × Acode → Bool}
    {testEq : Acode × Acode → Bool}
    (hI : Poly testI) (hEq : Poly testEq) :
    Poly (outerTest testI testEq (Kcode := Kcode) (Acode := Acode)) := by
  unfold outerTest
  exact ((actAll_poly hI).pair (inactAll_poly hEq)).compose outerAnd_poly

/-! ## The iff with `OuterRectangles.Incident` -/

variable {h p : ℕ} {A K : Type} [DecidableEq A]
variable {I : Bool → K → A → Prop}
variable {encK : K → Kcode} {encA : A → Acode}
variable {testI : Bool × Kcode × Acode → Bool}
variable {testEq : Acode × Acode → Bool}

/-- **Main theorem**: on the encoded key lists `(act, inact)` (any lists
covering exactly the active/inactive entries of `r`, with `tally i.val`
and the encoded inner key / fixed value) and the encoded point
`List.ofFn (fun i => encA (x i))`, the tester accepts iff
`OuterRectangles.Incident I side r x`, assuming `testI` decides `I` on
encoded values and `testEq` decides equality on encoded values. -/
theorem outerTest_iff_incident
    {r : OuterRectangles.Key (Fin h) A K p} {x : Fin h → A} {side : Bool}
    {act : List (Tally × Kcode)} {inact : List (Tally × Acode)}
    (hIeq : ∀ (side : Bool) (k : K) (a : A),
      testI (side, encK k, encA a) = true ↔ I side k a)
    (hEq : ∀ a b : A, testEq (encA a, encA b) = true ↔ a = b)
    (hactCover : ∀ (i : Fin h) (hi : i ∈ r.1.val),
      (tally i.val, encK (r.2.1 ⟨i, hi⟩)) ∈ act)
    (hinactCover : ∀ (i : Fin h) (hi : i ∉ r.1.val),
      (tally i.val, encA (r.2.2 ⟨i, hi⟩)) ∈ inact)
    (hactSound : ∀ e ∈ act, ∃ (i : Fin h) (hi : i ∈ r.1.val),
      e = (tally i.val, encK (r.2.1 ⟨i, hi⟩)))
    (hinactSound : ∀ e ∈ inact, ∃ (i : Fin h) (hi : i ∉ r.1.val),
      e = (tally i.val, encA (r.2.2 ⟨i, hi⟩))) :
    outerTest testI testEq
        (side, act, inact, List.ofFn (fun i => encA (x i))) = true ↔
      OuterRectangles.Incident I side r x := by
  have hpick : ∀ i : Fin h,
      Iter.pick (default : Acode)
          (List.ofFn (fun j => encA (x j)), tally i.val) = encA (x i) :=
    fun i => Iter.entry (fun j => encA (x j)) i (default : Acode)
  have hact : actAll testI
        (side, act, inact, List.ofFn (fun i => encA (x i))) = true ↔
      ∀ e ∈ act, actCheck testI
        ((side, List.ofFn (fun i => encA (x i))), e) = true := by
    unfold actAll polyPush
    rw [outerEvery_eq]
    constructor
    · intro hh e he; exact hh _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    · intro hh b hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact hh e he
  have hinact : inactAll testEq
        (side, act, inact, List.ofFn (fun i => encA (x i))) = true ↔
      ∀ e ∈ inact, inactCheck testEq
        (List.ofFn (fun i => encA (x i)), e) = true := by
    unfold inactAll polyPush
    rw [outerEvery_eq]
    constructor
    · intro hh e he; exact hh _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    · intro hh b hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact hh e he
  unfold outerTest
  rw [Bool.and_eq_true, hact, hinact]
  constructor
  · rintro ⟨hactT, hinactT⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hh := hactT (tally i.1.val, encK (r.2.1 i)) (hactCover i.1 i.2)
      unfold actCheck at hh
      rw [hpick i.1] at hh
      exact (hIeq side (r.2.1 i) (x i.1)).mp hh
    · have hh := hinactT (tally i.1.val, encA (r.2.2 i)) (hinactCover i.1 i.2)
      unfold inactCheck at hh
      rw [hpick i.1] at hh
      have hh' : testEq (encA (x i.1), encA (r.2.2 i)) = true := hh
      exact ((hEq (x i.1) (r.2.2 i)).mp hh').symm
  · rintro ⟨hactInc, hinactInc⟩
    constructor
    · intro e he
      obtain ⟨i, hi, rfl⟩ := hactSound e he
      unfold actCheck
      rw [hpick i]
      exact (hIeq side (r.2.1 ⟨i, hi⟩) (x i)).mpr (hactInc ⟨i, hi⟩)
    · intro e he
      obtain ⟨i, hi, rfl⟩ := hinactSound e he
      unfold inactCheck
      rw [hpick i]
      show testEq (encA (x i), encA (r.2.2 ⟨i, hi⟩)) = true
      exact (hEq (x i) (r.2.2 ⟨i, hi⟩)).mpr (hinactInc ⟨i, hi⟩).symm

#print axioms outerEvery_poly
#print axioms actCheck_poly
#print axioms inactCheck_poly
#print axioms outerTest_poly
#print axioms outerTest_iff_incident

end AdaptiveTape.StrokeMinor.OuterTest
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
