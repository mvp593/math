/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotPin
import AdaptiveNativeAstraPivotPosition

/-! Deterministic anchor selection (`03` §3, `04` §1).

Algorithm (all of `p k` and the key `r` vary; nothing is specialised):

1. Enumerate every `(side, label) : Bool × Lbl p k` in `labelIndex p k`
order: labels by `(labelIndex p k).symm` over `List.finRange`, and for
each label the two sides `false`, then `true`.
2. Keep exactly the pairs that are points of `hammingRectangle r`
(`pointsList r`, in that order).  This is a plain `filterMap` over the
explicit list; no `Finset.toList`, no `Classical.choose`.
3. `ref` is the head of `pointsList r` (first reference).
4. `alt` is the first point of `pointsList r` on the opposite side, or
`ref` itself when there is none (`find?` over the explicit list).
5. `index` is the first `a : Fin (2*p-1)` in `List.finRange` with
`hammingDist (alt.lab a) (ref.lab a) = p`, or `0` when there is no
opposite point (then `visible` is vacuous).

Semantic decidability vs. machine lowering: the *selection steps* above
(head / `find?` / `finRange`) are ordinary computable list operations on
explicit lists.  Two ingredients are only semantic at this level:
(a) membership `u ∈ (hammingRectangle r).sources/destinations` is used
through its `Decidable` instance, and (b) `(labelIndex p k).symm` is the
inverse of the `packEquiv`-based equivalence `labelIndex`.  Lowering to
a tape program must replace (a) by a Boolean incidence test for the
actual rectangle key (the `labelsOn` matching of `03`/`04`) and (b) by
the explicit recursive `Digits.pack` inverse; neither replacement is
needed for, or hidden inside, the deterministic selection proved here.
No `Classical.choose`/`choice` and no `Finset.toList` occur in the
algorithm; proofs below use only the listed lemmas. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeAnchor
open NativeSite.AstraMint
open AdaptiveTape.AstraPivot
open OAI.Computability.NearSquareRoot.Interchange
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 512
variable {p k : ℕ} {hp : 0 < p} {r : Key k hp}

/-- All labels, in `labelIndex p k` order. -/
def allLabels : List (Lbl p k) :=
  (List.finRange (Fintype.card (Lbl p k))).map (labelIndex p k).symm

theorem mem_allLabels (u : Lbl p k) : u ∈ allLabels (p := p) (k := k) := by
  apply List.mem_map.mpr
  exact ⟨labelIndex p k u, List.mem_finRange _, by simp⟩

/-- All `(Bool, Lbl)` pairs: labels in `labelIndex` order, side
`false` before `true` for each label. -/
def allPairs : List (Bool × Lbl p k) :=
  allLabels.flatMap fun u => [(false, u), (true, u)]

theorem mem_allPairs (x : Bool × Lbl p k) : x ∈ allPairs (p := p) (k := k) := by
  obtain ⟨b, u⟩ := x
  apply List.mem_flatMap.mpr
  refine ⟨u, mem_allLabels u, ?_⟩
  cases b <;> simp

/-- The point check for one pair against `hammingRectangle r`. -/
def toPt? (r : Key k hp) (x : Bool × Lbl p k) : Option (Pt r) :=
  if h : x.2 ∈ (if x.1 then (hammingRectangle r).destinations
      else (hammingRectangle r).sources) then some ⟨x, h⟩ else none

/-- Exactly the points of `Pt r`, in `labelIndex` order. -/
def pointsList (r : Key k hp) : List (Pt r) := allPairs.filterMap (toPt? r)

theorem mem_pointsList {r : Key k hp} (i : Pt r) : i ∈ pointsList r := by
  rcases i with ⟨x, hx⟩
  apply List.mem_filterMap.mpr
  refine ⟨x, mem_allPairs x, ?_⟩
  simp [toPt?, hx]

theorem pointsList_eq_nil_iff (r : Key k hp) :
    pointsList r = [] ↔ ¬ Nonempty (Pt r) := by
  constructor
  · intro h ⟨i⟩
    have := mem_pointsList i
    rw [h] at this
    simp at this
  · intro h
    cases hlist : pointsList r with
    | nil => rfl
    | cons j _ =>
      exfalso
      exact h ⟨j⟩

/-- Step 3: the first reference, when the rectangle is nonempty. -/
def refOf (r : Key k hp) : Option (Pt r) := (pointsList r).head?

/-- Step 4: first opposite-side point, defaulting to `ref`. -/
def altOf (r : Key k hp) (ref : Pt r) : Pt r :=
  ((pointsList r).find? fun i => decide (i.side ≠ ref.side)).getD ref

theorem altOf_side_ne (r : Key k hp) (ref : Pt r)
    (hopp : ∃ j : Pt r, j.side ≠ ref.side) :
    (altOf r ref).side ≠ ref.side := by
  obtain ⟨j, hj⟩ := hopp
  have hsome : ((pointsList r).find? fun i => decide (i.side ≠ ref.side)).isSome :=
    List.find?_isSome.mpr ⟨j, mem_pointsList j, by simp [hj]⟩
  obtain ⟨a, ha⟩ : ∃ a, (pointsList r).find? (fun i => decide (i.side ≠ ref.side)) = some a :=
    Option.isSome_iff_exists.mp hsome
  unfold altOf
  rw [ha]
  simp only [Option.getD_some]
  have hdec := List.find?_some ha
  simpa using hdec

/-- A coordinate where opposite points are at Hamming distance `p`
exists whenever the sides differ (counting, via `Pt.inner`). -/
theorem exists_valid (r : Key k hp) {alt ref : Pt r}
    (h : alt.side ≠ ref.side) :
    ∃ a : Fin (2 * p - 1), hammingDist (alt.lab a) (ref.lab a) = p := by
  have he := Pt.inner (R := ℤ) alt ref
  rw [weight_mark, ite_eq_right h] at he
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show
      0 < (Finset.univ.filter fun a =>
        hammingDist (alt.lab a) (ref.lab a) = p).card by
    have : ((Finset.univ.filter fun a =>
        hammingDist (alt.lab a) (ref.lab a) = p).card : ℤ) = p := he
    omega)
  exact ⟨a, (Finset.mem_filter.mp ha).2⟩

/-- Step 5: first valid index in `List.finRange`, default `0`. -/
def indexOf (r : Key k hp) (ref alt : Pt r) : Fin (2 * p - 1) :=
  ((List.finRange (2 * p - 1)).find? fun a =>
    decide (hammingDist (alt.lab a) (ref.lab a) = p)).getD ⟨0, by omega⟩

theorem indexOf_valid (r : Key k hp) (ref alt : Pt r)
    (h : alt.side ≠ ref.side) :
    hammingDist (alt.lab (indexOf r ref alt)) (ref.lab (indexOf r ref alt)) = p := by
  obtain ⟨a₀, ha₀⟩ := exists_valid r h
  have hsome : ((List.finRange (2 * p - 1)).find? fun a =>
      decide (hammingDist (alt.lab a) (ref.lab a) = p)).isSome :=
    List.find?_isSome.mpr ⟨a₀, List.mem_finRange a₀, by simp [ha₀]⟩
  obtain ⟨a, ha⟩ : ∃ a, (List.finRange (2 * p - 1)).find?
      (fun a => decide (hammingDist (alt.lab a) (ref.lab a) = p)) = some a :=
    Option.isSome_iff_exists.mp hsome
  unfold indexOf
  rw [ha]
  simp only [Option.getD_some]
  have hdec := List.find?_some ha
  simpa using hdec

/-- The deterministically assembled candidate (proof field proved
below, before this definition is used). -/
def pinOf (r : Key k hp) (ref : Pt r) : Pin r where
  ref := ref
  alt := altOf r ref
  index := indexOf r ref (altOf r ref)
  visible := by
    intro i hi
    by_cases hopp : ∃ j : Pt r, j.side ≠ ref.side
    · have halt := altOf_side_ne r ref hopp
      have hside : (altOf r ref).side = i.side := by
        cases h1 : (altOf r ref).side <;> cases h2 : i.side <;>
          cases h3 : ref.side <;> simp_all
      exact ⟨hside, indexOf_valid r ref (altOf r ref) halt⟩
    · exact (hopp ⟨i, hi⟩).elim

theorem pinOf_ref (r : Key k hp) (ref : Pt r) : (pinOf r ref).ref = ref := rfl

theorem pinOf_visible (r : Key k hp) (ref : Pt r) (i : Pt r)
    (hi : i.side ≠ ref.side) :
    (pinOf r ref).alt.side = i.side ∧
      hammingDist ((pinOf r ref).alt.lab (pinOf r ref).index)
        ((pinOf r ref).ref.lab (pinOf r ref).index) = p :=
  (pinOf r ref).visible i hi

theorem pinOf_alt_side (r : Key k hp) (ref : Pt r) (i : Pt r)
    (hi : i.side ≠ ref.side) (_hopp : ∃ j : Pt r, j.side ≠ ref.side) :
    (pinOf r ref).alt.side = i.side ∧
      hammingDist ((pinOf r ref).alt.lab (pinOf r ref).index)
        (ref.lab (pinOf r ref).index) = p :=
  (pinOf r ref).visible i hi

/-- The deterministic selection itself. -/
def pick (r : Key k hp) : Option (Pin r) :=
  (pointsList r).head?.map (pinOf r)

theorem pick_eq_head_map (r : Key k hp) :
    pick r = (pointsList r).head?.map (pinOf r) := rfl

theorem pick_some_of_head {r : Key k hp} {ref : Pt r}
    (h : (pointsList r).head? = some ref) : pick r = some (pinOf r ref) := by
  rw [pick_eq_head_map, h]
  rfl

theorem pick_eq_none_iff (r : Key k hp) :
    pick r = none ↔ ¬ Nonempty (Pt r) := by
  rw [pick_eq_head_map, Option.map_eq_none_iff, List.head?_eq_none_iff,
    pointsList_eq_nil_iff]

theorem pick_some_iff (r : Key k hp) :
    (∃ b : Pin r, pick r = some b) ↔ Nonempty (Pt r) := by
  constructor
  · rintro ⟨b, hb⟩
    by_contra hne
    have hnone := (pick_eq_none_iff r).mpr hne
    rw [hb] at hnone
    simp at hnone
  · rintro ⟨i⟩
    have hne : pointsList r ≠ [] := by
      intro hnil
      rw [pointsList_eq_nil_iff] at hnil
      exact hnil ⟨i⟩
    cases hlist : pointsList r with
    | nil => exact (hne hlist).elim
    | cons ref _ =>
      exact ⟨pinOf r ref, pick_some_of_head (by simp [hlist])⟩

/-- A successful deterministic pick is a `Pin` usable directly for
mask emission: its `visible` field is exactly `Pin.visible`. -/
theorem pick_visible {r : Key k hp} {b : Pin r} (_h : pick r = some b)
    (i : Pt r) (hi : i.side ≠ b.ref.side) :
    b.alt.side = i.side ∧
      hammingDist (b.alt.lab b.index) (b.ref.lab b.index) = p :=
  b.visible i hi

/-- Head reference of a successful pick is the first point in
`labelIndex` order. -/
theorem pick_ref_head {r : Key k hp} {b : Pin r} (h : pick r = some b) :
    ∃ ref, (pointsList r).head? = some ref ∧ b = pinOf r ref := by
  rw [pick_eq_head_map] at h
  cases hhead : (pointsList r).head? with
  | none => simp [hhead] at h
  | some ref =>
    rw [hhead] at h
    simp only [Option.map_some, Option.some_inj] at h
    exact ⟨ref, rfl, h.symm⟩

#print axioms pointsList_eq_nil_iff
#print axioms altOf_side_ne
#print axioms indexOf_valid
#print axioms pinOf_visible
#print axioms pick_eq_none_iff
#print axioms pick_some_iff
#print axioms pick_visible
end
end AdaptiveTape.NativeSite.AstraMint.StrokeAnchor
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
