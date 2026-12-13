/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPieceRoute
import OAI.Computability.IntegerMultiplication.Code.Slice

/-! # The routing scan as one bounded tape task

`AdaptiveWalshPieceRoute` defines the addressed coefficient row of a Walsh piece
(`walshPieceRecordCoeff`): record `r` carries the emitted word of the routed
visit at address `r`, and every record past the routed row carries the explicit
zero spectator word.  This file is the *tape* step that materialises that row:

input:  the bank-word list `Q` of the actual visits, together with the unary
        record count `m`;
output: the pair `(input, row)` where `row` has length exactly `m` and consists
        of `Q` truncated at `m`, followed by explicit zero spectator words.

The scan is realised with proved traversals only: `cutLists` takes the prefix of
the bank words at the unary count, and `fill` expands the residual unary count
(the same count cut against `ruler Q`) into copies of the padding word.  Hence

* `walshCoeffRow_eq`, `walshCoeffRow_ofFn` — exact shape of the emitted row;
* `walshCoeffRow_spec` — for `Q = walshPieceBank k e` and `m` the record count,
  the emitted row is **exactly** `List.ofFn (walshPieceRecordCoeff k e m)`;
* `walshCoeffRow_value_sum` — the values of the emitted row sum to the identity
  kernel `if e.1 = e.2 then 1 else 0` (spectators contribute exactly nothing);
* `walshCoeffRow_easy`, `walshCoeffRow_bounded` — one `Easy` command, i.e. a
  single bounded tape task with time `2 * (size input + 1)` and space
  `size input + 2 * (size input + 1)`, which returns the input bank unchanged as
  the left component;
* `walshCoeffRow_size_le` — the emitted row costs one rectangle word per record.

**What this file does *not* produce.** The bank-word list `Q = walshPieceBank k e`
is the *input*: it is the output of the separate addressed selection of the
descriptor film (the spectral routing scan).  No coefficient list is assumed to
be already present on the tape, and the producer of the visit row is a distinct
obligation. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space

/-- The explicit zero spectator word of the packed rectangle width of `k`. -/
abbrev walshPieceSpectator (k : ℕ) : HermiteFraction :=
  walshSpectatorCoefficient (walshRectangleWordWidth (walshHalfLabels k))

/-- The bank-word list of the actual routed visits of the piece: the words of
the visited rectangles in routed order.  This list is produced by the spectral
addressed selection; it is an input of the scan below. -/
abbrev walshPieceBank (k : ℕ) (e : WalshPieceEndpoints k) : List HermiteFraction :=
  (walshPieceVisitRow k e).map (walshRectangleAtCoefficientWord k)

/-- The routing scan output, built from proved traversals: the bank words cut at
the unary record count, followed by the residual unary count expanded into
padding words. -/
def walshCoeffRow (pad : HermiteFraction) (i : Tally × List HermiteFraction) :
    List HermiteFraction :=
  (cutLists (i.1, i.2)).1 ++ fill pad (cutLists (ruler i.2, i.1)).2

/-- Explicit prefix form of the emitted row. -/
theorem walshCoeffRow_eq (pad : HermiteFraction) (i : Tally × List HermiteFraction) :
    walshCoeffRow pad i =
      i.2.take i.1.length ++ List.replicate (i.1.length - i.2.length) pad := by
  simp [walshCoeffRow, cutLists, fill, ruler]

/-- Padding a list to a length with a filler is the corresponding addressed
read with the filler off the end of the list. -/
theorem take_append_replicate_ofFn {α : Type*} (pad : α) (n : ℕ) (l : List α) :
    l.take n ++ List.replicate (n - l.length) pad =
      List.ofFn (fun r : Fin n =>
        if h : r.val < l.length then l.get ⟨r.val, h⟩ else pad) := by
  apply List.ext_get
  · rw [List.length_append, List.length_take, List.length_replicate, List.length_ofFn]
    omega
  · intro i hi1 hi2
    have hi2n : i < n := by simpa using hi2
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    have htake := List.length_take (l := l) (i := n)
    by_cases hmin : i < (l.take n).length
    · have hil : i < l.length := by
        rcases Nat.lt_or_ge n l.length with hn | hn
        · rw [Nat.min_eq_left (le_of_lt hn)] at htake; omega
        · rw [Nat.min_eq_right hn] at htake; omega
      rw [List.getElem_append_left hmin, List.getElem_take, dif_pos hil]
    · have hge : (l.take n).length ≤ i := by omega
      have hbl : l.length ≤ i := by
        rcases Nat.lt_or_ge n l.length with hn | hn
        · rw [Nat.min_eq_left (le_of_lt hn)] at htake; omega
        · rw [Nat.min_eq_right hn] at htake; omega
      rw [List.getElem_append_right hge, List.getElem_replicate, dif_neg (by omega)]

/-- The emitted row is the addressed read of the bank row, with the padding word
at every record past the bank. -/
theorem walshCoeffRow_ofFn (pad : HermiteFraction) (i : Tally × List HermiteFraction) :
    walshCoeffRow pad i = List.ofFn (fun r : Fin i.1.length =>
      if h : r.val < i.2.length then i.2.get ⟨r.val, h⟩ else pad) := by
  rw [walshCoeffRow_eq, take_append_replicate_ofFn]

/-- The emitted row has exactly the unary record count as length. -/
theorem walshCoeffRow_length (pad : HermiteFraction) (i : Tally × List HermiteFraction) :
    (walshCoeffRow pad i).length = i.1.length := by
  rw [walshCoeffRow_eq, List.length_append, List.length_take, List.length_replicate]
  omega

/-- One `Easy` command: the scan reads the bank words and writes the row. -/
theorem walshCoeffRow_easy (pad : HermiteFraction) :
    Easy (walshCoeffRow pad) := by
  have hidX : Easy (cutLists (X := HermiteFraction)) :=
    easy_cut (X := HermiteFraction) (Easy.identity (X := Tally × List HermiteFraction))
  have hcut₁ : Easy (fun i : Tally × List HermiteFraction => cutLists (i.1, i.2)) := by
    simpa using hidX
  have hp : Easy (fun i : Tally × List HermiteFraction => (ruler i.2, i.1)) :=
    Easy.pair (Easy.ruler (Easy.snd (X := Tally) (Y := List HermiteFraction)))
      (Easy.fst (X := Tally) (Y := List HermiteFraction))
  have hidT : Easy (cutLists (X := Unit)) :=
    easy_cut (X := Unit) (Easy.identity (X := Tally × Tally))
  have hcut₂ : Easy (fun i : Tally × List HermiteFraction =>
      cutLists (ruler i.2, i.1)) :=
    hp.compose hidT
  exact easy_append (hcut₁.compose Easy.fst)
    (easy_fill pad (hcut₂.compose Easy.snd))

/-- The same command with the input preserved as the left component. -/
theorem walshCoeffRow_easy_preserving (pad : HermiteFraction) :
    Easy (fun i : Tally × List HermiteFraction => (i, walshCoeffRow pad i)) :=
  Easy.compose Easy.clone (Easy.right (walshCoeffRow_easy pad))

/-- A single `Easy` command reindexed along a family of inputs, at the linear
resource bounds used by the piece wire stage. -/
theorem easy_boundedTask {I X Y : Type*} [Codec X] [Codec Y] {f : X → Y}
    (h : Easy f) (g : I → X) :
    BoundedTask (fun z => 2 * (size (g z) + 1))
      (fun z => size (g z) + 2 * (size (g z) + 1)) (fun z => send (g z))
      (fun z => send (f (g z))) := by
  have ht : BoundedTask (fun z : I => size (g z))
      (fun z : I => (send (g z)).count + size (g z))
      (fun z => send (g z)) (fun z => send (f (g z))) := BoundedTask.of_time (h.on g)
  refine ht.mono (fun z => by omega) (fun z => by
    show (send (g z)).count + (send (g z)).count ≤
      (send (g z)).count + 2 * ((send (g z)).count + 1)
    omega)

/-- **The routing scan is one bounded task.** At time `2 * (size input + 1)` and
space `size input + 2 * (size input + 1)` (absolute constant `2`, no input
dependence), it emits the addressed coefficient row and returns the input bank
unchanged. -/
theorem walshCoeffRow_bounded (pad : HermiteFraction) :
    BoundedTask (fun i : Tally × List HermiteFraction => 2 * (size i + 1))
      (fun i => size i + 2 * (size i + 1)) (fun i => send i)
      (fun i => send (i, walshCoeffRow pad i)) :=
  easy_boundedTask (walshCoeffRow_easy_preserving pad) id

/-- **Exact output.** For the bank words of the actual visits of the piece and
the unary record count, the emitted row is exactly the addressed coefficient row
of `AdaptiveWalshPieceRoute`, spectators included. -/
theorem walshPieceRecordAddress_some (k : ℕ) (e : WalshPieceEndpoints k) (m : ℕ)
    {r : Fin m} (h : r.val < (walshPieceVisitRow k e).length) :
    walshPieceRecordAddress k e m r = some ⟨r.val, h⟩ := by
  unfold walshPieceRecordAddress
  rw [dif_pos h]

/-- The bank-word address read, in the shape produced by the padding scan. -/
theorem walshPieceRecordCoeff_eq (k : ℕ) (e : WalshPieceEndpoints k) (m : ℕ)
    (r : Fin m) :
    walshPieceRecordCoeff k e m r =
      if h : r.val < (walshPieceBank k e).length then
        (walshPieceBank k e).get ⟨r.val, h⟩
      else walshPieceSpectator k := by
  by_cases hb : r.val < (walshPieceBank k e).length
  · have hrow : r.val < (walshPieceVisitRow k e).length := by
      simpa [walshPieceBank] using hb
    rw [dif_pos hb,
      walshPieceRecordCoeff_address k e m (walshPieceRecordAddress_some k e m hrow)]
    simp only [walshPieceAddressWord, walshPieceBank, List.get_eq_getElem, List.getElem_map]
  · have hrow : ¬ r.val < (walshPieceVisitRow k e).length := by
      simpa [walshPieceBank] using hb
    rw [dif_neg hb,
      walshPieceRecordCoeff_spectator k e m (by
        rw [walshPieceRecordAddress_eq_none_iff]; omega)]

/-- **Exact output.** For the bank words of the actual visits of the piece and
the unary record count, the emitted row is exactly the addressed coefficient row
of `AdaptiveWalshPieceRoute`, spectators included. -/
theorem walshCoeffRow_spec (k : ℕ) (e : WalshPieceEndpoints k) (m : ℕ) :
    walshCoeffRow (walshPieceSpectator k) (tally m, walshPieceBank k e) =
      List.ofFn (walshPieceRecordCoeff k e m) := by
  rw [walshCoeffRow_eq, show (tally m).length = m from List.length_replicate]
  rw [take_append_replicate_ofFn, List.ofFn_inj]
  funext r
  exact (walshPieceRecordCoeff_eq k e m r).symm

/-- **Value semantics of the emitted row.** When the record count covers the
routed row, the values of the emitted tape list sum to the identity kernel of the
piece endpoints. -/
theorem walshCoeffRow_value_sum (k : ℕ) (e : WalshPieceEndpoints k) (m : ℕ)
    (h : (walshPieceVisitRow k e).length ≤ m) :
    ((walshCoeffRow (walshPieceSpectator k) (tally m, walshPieceBank k e)).map
        hermiteFractionValue).sum = if e.1 = e.2 then 1 else 0 := by
  rw [walshCoeffRow_spec k e m, List.map_ofFn, List.sum_ofFn]
  simpa [Function.comp_def] using walshPieceRecord_value_sum k e m h

/-- **Cost of the emitted row.** Every entry has the packed rectangle width, so
the row costs one record word per record slot. -/
theorem walshCoeffRow_size_le (k : ℕ) (e : WalshPieceEndpoints k) (m : ℕ) :
    size (walshCoeffRow (walshPieceSpectator k) (tally m, walshPieceBank k e)) ≤
      m * (4 * walshRectangleWordWidth (walshHalfLabels k) + 6) + 1 := by
  rw [walshCoeffRow_spec k e m]
  exact walshPieceRecordCoeff_size_le k e m

/-- The preserved-output size: the task returns the whole input plus the row, so
the piece wire stage pays the input bank plus one record word per slot; the extra
unit over `walshCoeffRow_size_le` is the outer pair constructor. -/
theorem walshCoeffRow_preserving_size_le (k : ℕ) (e : WalshPieceEndpoints k) (m : ℕ) :
    size ((tally m, walshPieceBank k e),
        walshCoeffRow (walshPieceSpectator k) (tally m, walshPieceBank k e)) ≤
      size (tally m, walshPieceBank k e) +
        (m * (4 * walshRectangleWordWidth (walshHalfLabels k) + 6) + 2) := by
  rw [size_prod]
  change size (tally m, walshPieceBank k e) +
      size (walshCoeffRow (walshPieceSpectator k) (tally m, walshPieceBank k e)) + 1 ≤
    size (tally m, walshPieceBank k e) +
      (m * (4 * walshRectangleWordWidth (walshHalfLabels k) + 6) + 2)
  have := walshCoeffRow_size_le k e m
  omega

#print axioms walshPieceRecordAddress_some
#print axioms walshPieceRecordCoeff_eq
#print axioms walshCoeffRow_eq
#print axioms take_append_replicate_ofFn
#print axioms walshCoeffRow_ofFn
#print axioms walshCoeffRow_length
#print axioms walshCoeffRow_easy
#print axioms walshCoeffRow_easy_preserving
#print axioms easy_boundedTask
#print axioms walshCoeffRow_bounded
#print axioms walshCoeffRow_spec
#print axioms walshCoeffRow_value_sum
#print axioms walshCoeffRow_size_le
#print axioms walshCoeffRow_preserving_size_le

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
