/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeDigitOrdinal

/-!
# Clock wrap as an exact cyclic permutation, and full `b²` digit enumeration

Imported semantics (`AdaptiveNativeDigitOrdinal`, chapter 03 N1): a bank is
`Fin P → Fin b → Fin S → K` over a field `K`; `runPairs src dst pairs` folds
`pairedUpdate` in list order, and at every output `(p, h, r)`

  `runPairs src dst pairs p h r = dst p h r + contrib src p h r pairs`,

where `contrib` sums `c * src p h1 r` over the pairs whose output digit is `h`
(`runPairs_apply`, `contrib_eq_sum`).

This file proves, with initial destination `0`:

* `runPairs_clockWrap_zero`: the clock-wrap list `clockWrap`, which enumerates
  every digit `i : Fin b` (explicit `List.finRange b`) paired with
  `(i, clockAdvance i, 1)`, realizes the exact cyclic permutation
  `h ↦ src p (clockPred h) r` at *every* output digit `h`, where
  `clockPred h = clockAfter h (b-1)` is the unique digit with
  `clockAdvance (clockPred h) = h`.  In particular at output `0` the value is
  `src p ⟨b-1, _⟩ r`: the wrap `b-1 ↦ 0` is exact.
* `runPairs_matrixPairs`: the full enumeration `matrixPairs M` of all input/output
  digit pairs `(i, o)` (`b²` pairs, `i` outer from `finRange b`, `o` inner),
  with coefficient `M i o : K`, realizes at output `h` the arbitrary-basis
  matrix action `∑ i, M i h * src p i r`.
* `runPairs_diagPairs`: specialization to the controlled diagonal mask
  `M i o = if o = i then d i else 0`, giving `d h * src p h r` at output `h`
  (a clock test / diagonal phase mask on the source digit).

All statements are over an arbitrary field `K` (the lemmas only use the ring
structure); a `ZMod p` specialization for prime `p` is included.  No tape or
`BoundedTask` statement is made here: this is the pure digit-action semantics.
-/

namespace AdaptiveNativeClockWrap

open AdaptiveNativeDigitOrdinal

variable {K : Type*} [Field K] {P b S : ℕ}

/-! ## §1 Small list-sum collapse lemmas -/

/-- If `q` holds nowhere on `l`, the filtered mapped sum is `0`. -/
private theorem sum_map_filter_eq_zero {α : Type*} (l : List α) (q : α → Prop)
    [DecidablePred q] (f : α → K) (h : ∀ x ∈ l, ¬q x) :
    (((l.filter q).map f).sum) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hx : ¬q x := h x List.mem_cons_self
      have hxs : ∀ y ∈ xs, ¬q y := fun y hy => h y (List.mem_cons_of_mem x hy)
      simp [List.filter_cons, hx, ih hxs]

/-- A filtered mapped sum equals the sum of the `if`-mapped list. -/
private theorem sum_filter_map_eq {α : Type*} (l : List α) (q : α → Prop)
    [DecidablePred q] (f : α → K) :
    (((l.filter q).map f).sum) = ((l.map fun x => if q x then f x else 0).sum) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      by_cases hx : q x <;> simp [List.filter_cons, hx, ih]

/-- Filtering after mapping, then mapping again, commutes (sum form). -/
private theorem sum_filter_map_map {α β : Type*} (l : List α) (g : α → β)
    (q : β → Prop) [DecidablePred q] (f : β → K) :
    ((((l.map g).filter q).map f).sum)
      = (((l.filter fun x => q (g x)).map fun x => f (g x)).sum) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      by_cases hx : q (g x) <;> simp [List.filter_cons, hx, ih]

/-- A nodup list sum of `if q x then g x else 0` collapses to `g a` when `q`
holds at the unique member `a`. -/
private theorem sum_map_if_eq_single {α : Type*} {l : List α} {a : α}
    (hl : l.Nodup) (ha : a ∈ l) (q : α → Prop) [DecidablePred q] (g : α → K)
    (hq : q a) (huniq : ∀ x ∈ l, x ≠ a → ¬q x) :
    ((l.map fun x => if q x then g x else 0).sum) = g a := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
      rw [List.nodup_cons] at hl
      by_cases hxa : x = a
      · subst hxa
        have hxs : ∀ y ∈ xs, ¬q y := by
          intro y hy hqy
          exact huniq y (List.mem_cons_of_mem _ hy) (fun hyy => hl.1 (hyy ▸ hy)) hqy
        have hz : ((xs.map fun x => if q x then g x else 0).sum) = 0 := by
          rw [← sum_filter_map_eq xs q g]
          exact sum_map_filter_eq_zero xs q g hxs
        simp [List.sum_cons, hq, hz]
      · have hqx : ¬q x := huniq x List.mem_cons_self hxa
        have haxs : a ∈ xs := by
          rcases List.mem_cons.mp ha with h | h
          · exact absurd h.symm hxa
          · exact h
        have huniq' : ∀ y ∈ xs, y ≠ a → ¬q y :=
          fun y hy hyy => huniq y (List.mem_cons_of_mem _ hy) hyy
        simp [List.sum_cons, hqx, ih hl.2 haxs huniq']

/-- Inner column collapse: filtering `(a, o)` pairs on `o = h` leaves one term. -/
private theorem sum_map_filter_map_eq {α : Type*} {L2 : List (Fin b)}
    (hL2 : L2.Nodup) {h : Fin b} (hh : h ∈ L2) (c : α → Fin b → K) (v : α → K) (a : α) :
    ((((L2.map fun o => (a, o)).filter fun p => p.2 = h).map
      fun p => c p.1 p.2 * v p.1).sum) = c a h * v a := by
  induction L2 with
  | nil => simp at hh
  | cons o os ih =>
      rw [List.nodup_cons] at hL2
      by_cases hoh : o = h
      · subst hoh
        have hmem : ∀ y ∈ os, y ≠ o := fun y hy hhy => hL2.1 (hhy ▸ hy)
        have hz : ((((os.map fun y => (a, y)).filter fun p => p.2 = o).map
            fun p => c p.1 p.2 * v p.1).sum) = 0 := by
          apply sum_map_filter_eq_zero
          intro p hp hp2
          rw [List.mem_map] at hp
          obtain ⟨y, hy, rfl⟩ := hp
          exact hmem y hy hp2
        simp [hz]
      · have hhos : h ∈ os := by
          rcases List.mem_cons.mp hh with hh1 | hh1
          · exact absurd hh1.symm hoh
          · exact hh1
        simp [hoh, ih hL2.2 hhos]

/-- The filtered mapped product sum collapses over the output digit: for a
nodup inner list containing `h`, only the `o = h` column survives. -/
private theorem sum_product_filter_eq {α : Type*} {L1 : List α} {L2 : List (Fin b)}
    (hL2 : L2.Nodup) {h : Fin b} (hh : h ∈ L2) (M : α → Fin b → K) (srcb : α → K) :
    ((((L1 ×ˢ L2).filter fun p => p.2 = h).map fun p => M p.1 p.2 * srcb p.1).sum)
      = ((L1.map fun i => M i h * srcb i).sum) := by
  induction L1 with
  | nil => simp
  | cons a xs ih =>
      have hinner := sum_map_filter_map_eq hL2 hh M srcb a
      simp only [List.product_cons, List.filter_append, List.map_append, List.sum_append,
        hinner, ih, List.map_cons, List.sum_cons]

/-! ## §2 The clock predecessor and its uniqueness -/

/-- The predecessor of `h` under one clock advance: `h - 1 mod b`. -/
def clockPred [NeZero b] (h : Fin b) : Fin b :=
  clockAfter h (b - 1)

theorem clockPred_val [NeZero b] (h : Fin b) :
    (clockPred h).val = (h.val + (b - 1)) % b := rfl

/-- Advancing the predecessor returns `h` (one full `b`-cycle). -/
theorem clockAdvance_clockPred [NeZero b] (h : Fin b) :
    clockAdvance (clockPred h) = h := by
  have hb : 0 < b := NeZero.pos b
  have h1 : b - 1 + 1 = b := by omega
  unfold clockPred
  rw [← clockAfter_succ, h1]
  exact clockAfter_b h

/-- The predecessor is unique: if `clockAdvance i = h` then `i = clockPred h`. -/
theorem eq_clockPred_of_clockAdvance_eq [NeZero b] {i h : Fin b}
    (hca : clockAdvance i = h) : i = clockPred h := by
  have hb : 0 < b := NeZero.pos b
  have heq : (i.val + 1) % b = h.val := by
    have := congrArg Fin.val hca
    simpa [clockAdvance_val] using this
  apply Fin.ext
  rw [clockPred_val]
  by_cases hi : i.val = b - 1
  · have hc : h.val = 0 := by
      rw [hi] at heq
      have h2 : b - 1 + 1 = b := by omega
      rw [h2, Nat.mod_self] at heq
      exact heq.symm
    rw [hc, hi]
    simp [Nat.mod_eq_of_lt (show b - 1 < b by omega)]
  · have hilt : i.val < b - 1 := by
      have := i.isLt
      omega
    have hc : h.val = i.val + 1 := by
      rw [Nat.mod_eq_of_lt (show i.val + 1 < b by omega)] at heq
      exact heq.symm
    have h3 : h.val + (b - 1) = i.val + b := by omega
    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- The predecessor of `0` is the last digit `b - 1` (the wrap). -/
theorem clockPred_zero [NeZero b] :
    clockPred (0 : Fin b) = ⟨b - 1, by have hb := NeZero.pos b; omega⟩ := by
  have hb : 0 < b := NeZero.pos b
  apply Fin.ext
  simp only [clockPred_val, Fin.val_mk, Fin.val_zero, zero_add]
  exact Nat.mod_eq_of_lt (by omega)

/-! ## §3 The clock-wrap list: exact cyclic permutation from zero -/

/-- The clock-wrap pair list: every digit `i` (explicit `List.finRange b`)
paired with its successor `clockAdvance i` at coefficient `1`.  Length `b`. -/
def clockWrap [NeZero b] : List (Pair b K) :=
  (List.finRange b).map fun i => (i, clockAdvance i, 1)

theorem clockWrap_length [NeZero b] : (clockWrap (K := K) (b := b)).length = b := by
  simp [clockWrap]

/-- **Main wrap theorem.**  From a zero destination, `runPairs` on `clockWrap`
is the exact cyclic permutation `h ↦ clockPred h` at every output digit:
`runPairs src 0 clockWrap p h r = src p (clockPred h) r`, for all `p, h, r`. -/
theorem runPairs_clockWrap_zero [NeZero b] (src : TBank P b S K)
    (p : Fin P) (h : Fin b) (r : Fin S) :
    runPairs src (fun _ _ _ => 0) (clockWrap (K := K) (b := b)) p h r
      = src p (clockPred h) r := by
  rw [runPairs_apply, contrib_eq_sum]
  simp only [zero_add]
  unfold clockWrap
  rw [sum_filter_map_map, sum_filter_map_eq]
  have hsingle :
      (((List.finRange b).map fun i =>
        if clockAdvance i = h then (1 : K) * src p i r else 0).sum)
        = (1 : K) * src p (clockPred h) r := by
    apply sum_map_if_eq_single (List.nodup_finRange b) (List.mem_finRange (clockPred h))
    · exact clockAdvance_clockPred h
    · intro i _ hi hca
      exact hi (eq_clockPred_of_clockAdvance_eq hca)
  rw [hsingle, one_mul]

/-- Wrap at output digit `0`: the value comes from the last digit `b - 1`. -/
theorem runPairs_clockWrap_zero_output_zero [NeZero b] (hb : 0 < b)
    (src : TBank P b S K) (p : Fin P) (r : Fin S) :
    runPairs src (fun _ _ _ => 0) (clockWrap (K := K) (b := b)) p 0 r
      = src p ⟨b - 1, by omega⟩ r := by
  rw [runPairs_clockWrap_zero, clockPred_zero]

/-- Flat (ordinal) form of the wrap: at ordinal `(p*b + h)*S + r` the flat
output is `src p (clockPred h) r`. -/
theorem runPairs_clockWrap_flat [NeZero b] (src : TBank P b S K)
    (p : Fin P) (h : Fin b) (r : Fin S) :
    toFlat (runPairs src (fun _ _ _ => 0) (clockWrap (K := K) (b := b))) (idx p h r)
      = src p (clockPred h) r := by
  rw [toFlat_idx, runPairs_clockWrap_zero]

/-- `ZMod p` (prime `p`) field specialization of the wrap theorem. -/
theorem runPairs_clockWrap_zmod {p : ℕ} [Fact p.Prime] [NeZero b]
    (src : TBank P b S (ZMod p)) (h : Fin b) (r : Fin S) (pp : Fin P) :
    runPairs src (fun _ _ _ => 0) (clockWrap (K := ZMod p) (b := b)) pp h r
      = src pp (clockPred h) r :=
  runPairs_clockWrap_zero src pp h r

/-! ## §4 Full `b²` enumeration: arbitrary-basis matrix and diagonal mask -/

/-- The full enumeration of input/output digit pairs with coefficient matrix
`M : Fin b → Fin b → K`: `(i, o, M i o)` for `i` outer, `o` inner, both over
the explicit `List.finRange b`.  Length `b * b`. -/
def matrixPairs (M : Fin b → Fin b → K) : List (Pair b K) :=
  ((List.finRange b) ×ˢ (List.finRange b)).map fun q => (q.1, q.2, M q.1 q.2)

theorem matrixPairs_length (M : Fin b → Fin b → K) :
    (matrixPairs M).length = b * b := by
  simp [matrixPairs, List.length_product]

/-- **Arbitrary-basis matrix.**  From a zero destination, `runPairs` on the
full `b²` enumeration `matrixPairs M` realizes at output `h` the matrix action
`∑ i, M i h * src p i r`. -/
theorem runPairs_matrixPairs_zero (M : Fin b → Fin b → K) (src : TBank P b S K)
    (p : Fin P) (h : Fin b) (r : Fin S) :
    runPairs src (fun _ _ _ => 0) (matrixPairs M) p h r
      = ∑ i : Fin b, M i h * src p i r := by
  rw [runPairs_apply, contrib_eq_sum]
  simp only [zero_add]
  unfold matrixPairs
  rw [sum_filter_map_map, Fin.sum_univ_def]
  exact sum_product_filter_eq (List.nodup_finRange b) (List.mem_finRange h)
    M (fun i => src p i r)

/-- **Controlled diagonal mask.**  With `M i o = if o = i then d i else 0`, the
full enumeration from zero realizes at output `h` exactly `d h * src p h r`:
a diagonal phase/mask test on the source digit `h`, same `(p, r)`. -/
theorem runPairs_diagPairs_zero (d : Fin b → K) (src : TBank P b S K)
    (p : Fin P) (h : Fin b) (r : Fin S) :
    runPairs src (fun _ _ _ => 0)
        (matrixPairs (fun i o => if o = i then d i else 0)) p h r
      = d h * src p h r := by
  rw [runPairs_matrixPairs_zero]
  have hsingle : (∑ i : Fin b, (if h = i then d i else 0) * src p i r)
      = (if h = h then d h else 0) * src p h r := by
    apply Finset.sum_eq_single_of_mem h (Finset.mem_univ h)
    intro i _ hi
    have hne : h ≠ i := fun hh => hi hh.symm
    simp [hne]
  rw [hsingle]
  simp

end AdaptiveNativeClockWrap

#print axioms AdaptiveNativeClockWrap.runPairs_clockWrap_zero
#print axioms AdaptiveNativeClockWrap.runPairs_clockWrap_flat
#print axioms AdaptiveNativeClockWrap.runPairs_matrixPairs_zero
#print axioms AdaptiveNativeClockWrap.runPairs_diagPairs_zero
#print axioms AdaptiveNativeClockWrap.runPairs_clockWrap_zmod
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
