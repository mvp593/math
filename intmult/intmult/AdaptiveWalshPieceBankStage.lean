/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPieceRouteTask
import AdaptiveWalshChargedWireCommand

/-! # The visit bank: generated-and-selected rows, and one scan to the routed row

`AdaptiveWalshPieceRouteTask.walshPieceBank` is the word list of the actual routed
visits of a piece.  This file pins down *where those words come from* and closes
the last pure-tape step in front of the piece coefficient row.

**Provenance of the bank (no hypotheses).**

* `walshPieceChargedStage` is the charged stage of the bank, and
  `walshPieceChargedStage_eq_rows` proves it is *literally* the coefficient image
  of the runtime row stream `walshChargedWireRows` (the generated charged table,
  `AdaptiveWalshChargedWire`) filtered by the two actual endpoint tests
  `walshChargedEndpointTest · e.1` and `walshChargedEndpointTest · e.2`, decoded
  row by row.  Both the generator and the selector are the existing ones; the
  filtered stream is definitionally the adapter's `walshChargedRouteWireRows`.
* `walshPieceFreeStage_eq_generated` proves the free stage is exactly the free
  incidence list of the first endpoint (`walshFreeRectangleIncidence false e.1`,
  the generator) filtered by the target test at the second endpoint
  (`walshFreeEndpointTest true · e.2`, the selector), mapped into the packed
  free rectangle words.
* `walshPieceBank_eq_stage` / `walshPieceBank_eq_generated` combine the two, so
  the bank is the generated-and-selected film in routed order: charged visits
  first, then free visits.  No prefix, padding or spectator word of
  `walshRectangleDescriptorFilm` is ever substituted for a routed coefficient;
  `walshPieceBank_width` shows every bank word is a full packed rectangle word.

**The tape step (`walshPieceBankStage`).**

`walshPieceBankStage` is a *single* tape command

```
input:  the unary record count `m`, the charged stage words, the free stage words
        (two separate lists, in routed order, as produced by the two generators)
hold:   the joined bank `charged ++ free`
output: exactly `List.ofFn (walshPieceRecordCoeff k e m)`,
        i.e. the addressed coefficient row with the explicit spectator words
```

It is realised by `walshPieceBankWords` (join of the two stages) followed by the
proved traversal `walshCoeffRow` of `AdaptiveWalshPieceRouteTask`
(`cutLists` + `fill` + `ruler`).  Hence

* `walshPieceBankStage_spec` — exact output for the actual endpoint pair, for the
  record count `m`, with no coefficient list assumed present on the tape;
* `walshPieceBankStage_value_sum` — when `m` covers the routed row the values of
  the emitted row sum to the identity kernel of the endpoints;
* `walshPieceBankStage_bounded` — one bounded task with absolute-constant time
  `2 * (size input + 1)` and space `size input + 2 * (size input + 1)`; the bank
  is returned unchanged inside the output pair (`walshPieceBankStage_fst`);
* `walshPieceBankStage_compose` — plugging in any bounded producer of the two
  stage lists yields one bounded task straight from the live header to the
  routed coefficient row.

**What is still an obligation elsewhere.**  The two stage word lists are *not*
produced here.  Producing them needs (a) the byte-level route of each selected
runtime row (the endpoint tests of `AdaptiveWalshRectangleRouting`, i.e. the
`Poly`-level selector over the generator output `walshChargedWireRows`, resp. the
free incidence scan) and (b) the `phrase`/numerator-table step that turns a
selected descriptor into its packed rectangle word — the coefficient word of a
charged record depends only on the support cardinality and that of a free record
only on the cut distance, but neither `Bits.phrase` nor the
`walshRectangleNumerators` lookup has a polynomial tape bound in the library yet.
`walshPieceBankStage_compose` isolates exactly that hypothesis. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.LinearAlgebra.FiniteFourier
open scoped BigOperators

/-! ## Provenance of the bank: the two generated-and-selected stages -/

/-- The two stage word lists of a piece: charged routed visits, then free routed
visits, each in generated order. -/
abbrev WalshPieceStages := List HermiteFraction × List HermiteFraction

/-- Charged stage of the visit bank: the words of the charged rectangles routed
by the two endpoints, in table order. -/
def walshPieceChargedStage (k : ℕ)
    (v w : BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k)) :
    List HermiteFraction :=
  (walshChargedRoutes v w).map fun c => walshRectangleAtCoefficientWord k (Sum.inl c)

/-- Free stage of the visit bank: the words of the free rectangles routed by the
two endpoints, in table order. -/
def walshPieceFreeStage (k : ℕ)
    (v w : BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k)) :
    List HermiteFraction :=
  (walshFreeRoutes v w).map fun f => walshRectangleAtCoefficientWord k (Sum.inr f)

/-- The bank splits into its charged and free stages, with no reordering. -/
theorem walshPieceBank_eq_stage (k : ℕ) (e : WalshPieceEndpoints k) :
    walshPieceBank k e =
      walshPieceChargedStage k e.1 e.2 ++ walshPieceFreeStage k e.1 e.2 := by
  simp [walshPieceBank, walshPieceVisitRow_def, walshPieceChargedStage,
    walshPieceFreeStage, List.map_append, List.map_map, Function.comp_def]

/-- The selector of the charged route: the two actual endpoint tests, as one
predicate on charged rectangles. -/
def walshPieceRouteTest {m b : ℕ} (v w : BitLabel (2 * m) b)
    (R : ChargedRectangle (2 * m) b m) : Bool :=
  walshChargedEndpointTest R v && walshChargedEndpointTest R w

/-- The runtime row stream of the piece: the generated charged wire rows of the
table, selected by the two actual endpoint tests.  This is the adapter's
`walshChargedRouteWireRows`, restated against the generator so that it can be
recorded without the adapter's import closure. -/
def walshPieceRouteRows (k : ℕ)
    (v w : BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k)) :
    List (WalshChargedWireRow (2 * walshHalfLabels k)
      (walshAlphabetExponent k) (walshHalfLabels k)) :=
  (walshChargedWireRows (2 * walshHalfLabels k)
      (walshAlphabetExponent k) (walshHalfLabels k)).filter fun row =>
    walshPieceRouteTest v w (walshChargedWireDecode row)

private theorem map_filter_apply {α β : Type} (xs : List α)
    (f : α → β) (p : β → Bool) :
    ((xs.filter fun x => p (f x)).map f) = (xs.map f).filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p (f x) <;> simp [List.filter, List.map, h, ih]

/-- **Charged stage from the verified generator and selector.**  The charged
bank words are the coefficient image of the generated charged row stream
`walshChargedWireRows`, filtered by the two endpoint tests and decoded row by
row — the same list, in the same occurrence order. -/
theorem walshPieceChargedStage_eq_rows (k : ℕ)
    (v w : BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k)) :
    walshPieceChargedStage k v w =
      (walshPieceRouteRows k v w).map (fun row =>
        walshRectangleAtCoefficientWord k (Sum.inl (walshChargedWireDecode row))) := by
  have hmap : (walshPieceRouteRows k v w).map (fun row =>
        walshRectangleAtCoefficientWord k (Sum.inl (walshChargedWireDecode row))) =
      ((walshPieceRouteRows k v w).map walshChargedWireDecode).map
        (fun c => walshRectangleAtCoefficientWord k (Sum.inl c)) := by
    rw [List.map_map]
    rfl
  rw [hmap]
  unfold walshPieceRouteRows
  rw [map_filter_apply]
  rw [walshChargedWireRows_decode]
  rfl

/-- **Free stage from the verified generator and selector.**  The free bank words
are the free incidence list of the first endpoint, filtered by the target test at
the second endpoint, mapped into the packed free rectangle words. -/
theorem walshPieceFreeStage_eq_generated (k : ℕ)
    (v w : BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k)) :
    walshPieceFreeStage k v w =
      ((walshFreeRectangleIncidence false v).filter
        (fun R => walshFreeEndpointTest true R w)).map
        (fun f => walshRectangleAtCoefficientWord k (Sum.inr f)) := by
  simp [walshPieceFreeStage, walshFreeRoutes]

/-- **Provenance of the bank.**  The routed bank is exactly the generated and
selected film in routed order: the charged row stream selected by both endpoint
tests, followed by the free incidence stream selected by the target test. -/
theorem walshPieceBank_eq_generated (k : ℕ) (e : WalshPieceEndpoints k) :
    walshPieceBank k e =
      (walshPieceRouteRows k e.1 e.2).map (fun row =>
          walshRectangleAtCoefficientWord k (Sum.inl (walshChargedWireDecode row))) ++
        ((walshFreeRectangleIncidence false e.1).filter
          (fun R => walshFreeEndpointTest true R e.2)).map
          (fun f => walshRectangleAtCoefficientWord k (Sum.inr f)) := by
  rw [walshPieceBank_eq_stage, walshPieceChargedStage_eq_rows,
    walshPieceFreeStage_eq_generated]

/-- The bank has exactly one word per routed visit: no spectator word is
inserted into it, and no visit is dropped. -/
theorem walshPieceBank_length (k : ℕ) (e : WalshPieceEndpoints k) :
    (walshPieceBank k e).length =
      (walshChargedRoutes e.1 e.2).length + (walshFreeRoutes e.1 e.2).length := by
  rw [walshPieceBank_eq_stage]
  simp [walshPieceChargedStage, walshPieceFreeStage]

/-- Every bank word is the emitted word of an actual routed visit, and hence an
entry of the descriptor film. -/
theorem walshPieceBank_mem_film (k : ℕ) (e : WalshPieceEndpoints k)
    {x : HermiteFraction} (hx : x ∈ walshPieceBank k e) :
    ∃ r ∈ walshPieceVisitRow k e,
      x = walshRectangleAtCoefficientWord k r ∧
        (r, x) ∈ walshRectangleDescriptorFilm k := by
  rw [walshPieceBank, List.mem_map] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  exact ⟨r, hr, rfl, walshPieceVisitRow_descriptor k e hr⟩

/-- Every bank word has the full packed rectangle width of the piece: the bank
carries no short, padded or spectator word. -/
theorem walshPieceBank_width (k : ℕ) (e : WalshPieceEndpoints k)
    {x : HermiteFraction} (hx : x ∈ walshPieceBank k e) :
    x.1.2.length + x.2.length + 1 =
      2 * walshRectangleWordWidth (walshHalfLabels k) + 1 := by
  obtain ⟨r, -, rfl, -⟩ := walshPieceBank_mem_film k e hx
  exact walshRectangleAtCoefficientWord_width k r

/-! ## The tape step: join the stages and emit the routed coefficient row -/

/-- Join the two stage word lists in routed order (charged, then free). -/
def walshPieceBankWords (p : WalshPieceStages) : List HermiteFraction :=
  p.1 ++ p.2

theorem walshPieceBankWords_easy : Easy walshPieceBankWords := by
  unfold walshPieceBankWords
  exact easy_append (Easy.fst (X := List HermiteFraction) (Y := List HermiteFraction))
    (Easy.snd (X := List HermiteFraction) (Y := List HermiteFraction))

/-- The join of the two stages is exactly the routed bank. -/
theorem walshPieceBankWords_bank (k : ℕ) (e : WalshPieceEndpoints k) :
    walshPieceBankWords (walshPieceChargedStage k e.1 e.2,
      walshPieceFreeStage k e.1 e.2) = walshPieceBank k e := by
  simp [walshPieceBankWords, walshPieceBank_eq_stage]

/-- The tape command: from the unary record count and the two stage word lists,
hold the joined bank and emit the addressed coefficient row. -/
def walshPieceBankStage (pad : HermiteFraction) (i : Tally × WalshPieceStages) :
    (Tally × List HermiteFraction) × List HermiteFraction :=
  ((i.1, walshPieceBankWords i.2),
    walshCoeffRow pad (i.1, walshPieceBankWords i.2))

/-- The bank the command holds is returned unchanged as the left component. -/
theorem walshPieceBankStage_fst (pad : HermiteFraction) (i : Tally × WalshPieceStages) :
    (walshPieceBankStage pad i).1 = (i.1, walshPieceBankWords i.2) := rfl

/-- The right component is the proved routing scan applied to the joined bank. -/
theorem walshPieceBankStage_snd (pad : HermiteFraction) (i : Tally × WalshPieceStages) :
    (walshPieceBankStage pad i).2 =
      walshCoeffRow pad (i.1, walshPieceBankWords i.2) := rfl

theorem walshPieceBankStage_prepare_easy :
    Easy (fun i : Tally × WalshPieceStages => (i.1, walshPieceBankWords i.2)) :=
  Easy.pair (f := fun i : Tally × WalshPieceStages => i.1)
    (j := fun i => walshPieceBankWords i.2)
    (Easy.fst (X := Tally) (Y := WalshPieceStages))
    ((Easy.snd (X := Tally) (Y := WalshPieceStages)).compose walshPieceBankWords_easy)

/-- One `Easy` command: join the stages and scan the bank once. -/
theorem walshPieceBankStage_easy (pad : HermiteFraction) :
    Easy (walshPieceBankStage pad) := by
  unfold walshPieceBankStage
  exact Easy.pair (f := fun i : Tally × WalshPieceStages => (i.1, walshPieceBankWords i.2))
    (j := fun i => walshCoeffRow pad (i.1, walshPieceBankWords i.2))
    walshPieceBankStage_prepare_easy
    (walshPieceBankStage_prepare_easy.compose (walshCoeffRow_easy pad))

/-- **The whole step is one bounded task.**  Time `2 * (size input + 1)`, space
`size input + 2 * (size input + 1)`, both with absolute constants: joining the
two stages and scanning the bank are a single linear pass. -/
theorem walshPieceBankStage_bounded (pad : HermiteFraction) :
    BoundedTask (fun i : Tally × WalshPieceStages => 2 * (size i + 1))
      (fun i => size i + 2 * (size i + 1))
      (fun i => send i) (fun i => send (walshPieceBankStage pad i)) :=
  easy_boundedTask (walshPieceBankStage_easy pad) id

/-- **Exact output.**  For the two generated-and-selected stage word lists and the
unary record count, the command emits the addressed coefficient row of the
`AdaptiveWalshPieceRoute` model, spectators included, and nothing else. -/
theorem walshPieceBankStage_spec (k : ℕ) (e : WalshPieceEndpoints k) (m : ℕ) :
    walshPieceBankStage (walshPieceSpectator k)
        (tally m, (walshPieceChargedStage k e.1 e.2,
          walshPieceFreeStage k e.1 e.2)) =
      ((tally m, walshPieceBank k e), List.ofFn (walshPieceRecordCoeff k e m)) := by
  unfold walshPieceBankStage
  rw [walshPieceBankWords_bank]
  rw [walshCoeffRow_spec k e m]

/-- **Value semantics.**  When the record count covers the routed row, the values
of the emitted row sum to the identity kernel of the piece endpoints: the scan
neither invents nor loses a coefficient. -/
theorem walshPieceBankStage_value_sum (k : ℕ) (e : WalshPieceEndpoints k) (m : ℕ)
    (h : (walshPieceVisitRow k e).length ≤ m) :
    (((walshPieceBankStage (walshPieceSpectator k)
        (tally m, (walshPieceChargedStage k e.1 e.2,
          walshPieceFreeStage k e.1 e.2))).2.map hermiteFractionValue).sum) =
      if e.1 = e.2 then 1 else 0 := by
  rw [walshPieceBankStage_spec, ← walshCoeffRow_spec k e m]
  exact walshCoeffRow_value_sum k e m h

/-- The emitted row costs one record word per record slot. -/
theorem walshPieceBankStage_size_le (k : ℕ) (e : WalshPieceEndpoints k) (m : ℕ) :
    size ((walshPieceBankStage (walshPieceSpectator k)
        (tally m, (walshPieceChargedStage k e.1 e.2,
          walshPieceFreeStage k e.1 e.2))).2) ≤
      m * (4 * walshRectangleWordWidth (walshHalfLabels k) + 6) + 1 := by
  rw [walshPieceBankStage_spec, ← walshCoeffRow_spec k e m]
  exact walshCoeffRow_size_le k e m

/-- **Plug-in interface.**  Any bounded producer of the two stage word lists from
the live header composes with this scan into one bounded task straight from the
header to the addressed coefficient row.  This is the exact remaining
obligation: producing `charged` and `free` at the word level. -/
theorem walshPieceBankStage_compose {I : Type*} {time space : I → ℕ} {m : I → ℕ}
    {charged free : I → List HermiteFraction} (pad : HermiteFraction)
    (hstage : BoundedTask time space (fun i => send (tally (m i)))
      (fun i => send (tally (m i), (charged i, free i)))) :
    BoundedTask
      (fun i => time i + 2 * (size (tally (m i), (charged i, free i)) + 1))
      (fun i => max (space i)
        (size (tally (m i), (charged i, free i)) +
          2 * (size (tally (m i), (charged i, free i)) + 1)))
      (fun i => send (tally (m i)))
      (fun i => send (walshPieceBankStage pad
        (tally (m i), (charged i, free i)))) :=
  hstage.compose
    ((walshPieceBankStage_bounded pad).on fun i =>
      (tally (m i), (charged i, free i)))

#print axioms walshPieceBank_eq_stage
#print axioms walshPieceChargedStage_eq_rows
#print axioms walshPieceFreeStage_eq_generated
#print axioms walshPieceBank_eq_generated
#print axioms walshPieceBank_length
#print axioms walshPieceBank_mem_film
#print axioms walshPieceBank_width
#print axioms walshPieceBankWords_easy
#print axioms walshPieceBankWords_bank
#print axioms walshPieceBankStage_easy
#print axioms walshPieceBankStage_bounded
#print axioms walshPieceBankStage_spec
#print axioms walshPieceBankStage_value_sum
#print axioms walshPieceBankStage_size_le
#print axioms walshPieceBankStage_compose

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
