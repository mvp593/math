/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScheduledRepairedCore
import AdaptiveWalshChargedRequests

/-! Lengths and exact ordered forms of the actual scheduled request ledgers.

These are identities about the explicit lists `scheduledFilmRequests`,
`scheduledPredictorLedger`, `scheduledPredictorChildLedger` and the
pre-erasure list `scheduledOrderedRectangleRequests` below, already defined
from the chronological descriptor film (in
`AdaptiveWalshScheduledDescriptorFilm`, `AdaptiveWalshScheduledRepairedCore`
and `AdaptiveWalshRectangleDescriptors`).  They preserve duplicate visits
and order by counting / rewriting the defined `flatMap`s rather than any set
of covered labels: every statement here is an equality of lists (or of
lengths of those lists), in film order, with multiplicity.  No claim is made
here that an arbitrary `BoundedTask` structurally exposes this ledger when
only its visit list is known; the existing
`scheduledPredictorChildLedger_visits` in `AdaptiveWalshScheduledRepairedCore`
is the statement connecting actual branch visits to this explicit ledger, and
the results below only measure that explicit ledger (and, through
`scheduledFilmRequests`, the free and charged request lists it concatenates).

This file is independent of any free-requests candidate: it uses only
`scheduledFreeRequests` as it occurs inside `scheduledDescriptorRequests`
and never restates or recounts its elements.
-/

namespace AdaptiveTape.SharedExecution

open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode FixedPoint Space
open OAI.Computability.IntegerMultiplication Code PhysicalWalsh WalshGeneratedPhysical
open OAI.LinearAlgebra.FiniteFourier Matrix
open scoped Classical
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm

/-- The descending coefficient list used by the predictor has exactly one
entry per window degree: it is `(List.range d).reverse`, whose length is `d`
(this is the checked `scheduledDescending_eq`, not a recount of its entries). -/
theorem scheduledDescending_length (d : ℕ) :
    (scheduledDescending d).length = d := by
  rw [scheduledDescending_eq, List.length_reverse, List.length_range]

/-- One charged descriptor contributes exactly the charged request list at the
fixed scratch label, regardless of its rational coefficient word. -/
theorem scheduledDescriptorRequests_length_inl (k : ℕ)
    (c : ChargedRectangle (2 * walshHalfLabels k) (walshAlphabetExponent k)
      (walshHalfLabels k))
    (w : HermiteFraction) :
    (scheduledDescriptorRequests (Sum.inl c, w)).length =
      (scheduledChargedRequests (scratchLabel k)).length :=
  rfl

/-- One free descriptor contributes exactly its own free request list,
regardless of its rational coefficient word. -/
theorem scheduledDescriptorRequests_length_inr (k : ℕ)
    (f : FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k))
    (w : HermiteFraction) :
    (scheduledDescriptorRequests (Sum.inr f, w)).length =
      (scheduledFreeRequests f).length :=
  rfl

/-- The checked charged length, specialised to the scratch label used by the
film: every charged rectangle repeats the same number of requests. -/
theorem scheduledChargedRequests_scratchLabel_length (k : ℕ) :
    (scheduledChargedRequests (scratchLabel k)).length =
      walshQueryCount k * walshShiftCount k *
        (2 * (walshRoutingGeometry (walshHalfLabels k) (walshAlphabetExponent k)).D) :=
  scheduledChargedRequests_length k _

/-- Number of generated charged rectangles in the schedule (each emitted
once, before the free rectangles). -/
def chargedRectCount (k : ℕ) : ℕ :=
  (walshChargedRectangles (2 * walshHalfLabels k) (walshAlphabetExponent k)
    (walshHalfLabels k)).length

/-- Length of the whole film request list: the sum of the actual free request
lengths over the generated free rectangles, plus one charged request list at
the scratch label per generated charged rectangle.  Duplicate descriptors are
counted with multiplicity, in film order.  The constant charged summand is
collapsed by `List.map_const'` / `List.sum_replicate_nat`, not by a bespoke
induction. -/
theorem scheduledFilmRequests_length_decomp (k : ℕ) :
    (scheduledFilmRequests k).length =
      ((walshFreeRectangles (2 * walshHalfLabels k) (walshAlphabetExponent k)).map
        fun f => (scheduledFreeRequests f).length).sum +
        chargedRectCount k * (scheduledChargedRequests (scratchLabel k)).length := by
  have hcharged : ∀ c : ChargedRectangle (2 * walshHalfLabels k)
        (walshAlphabetExponent k) (walshHalfLabels k),
      (scheduledDescriptorRequests
        (Sum.inl c, walshRectangleAtCoefficientWord k (Sum.inl c))).length =
        (scheduledChargedRequests (scratchLabel k)).length :=
    fun _ => rfl
  have hfree : ∀ f : FreeBitRectangle 2 (2 * walshHalfLabels k)
        (walshAlphabetExponent k),
      (scheduledDescriptorRequests
        (Sum.inr f, walshRectangleAtCoefficientWord k (Sum.inr f))).length =
        (scheduledFreeRequests f).length :=
    fun _ => rfl
  unfold scheduledFilmRequests walshRectangleDescriptorFilm walshRectangleSchedule
    chargedRectCount
  simp only [List.map_append, List.map_map, Function.comp_def, List.flatMap_append,
    List.length_append, List.length_flatMap, hcharged, hfree]
  rw [List.map_const', List.sum_replicate_nat]
  ring

/-- The film length with the charged contribution expanded by the checked
charged length lemma. -/
theorem scheduledFilmRequests_length_expanded (k : ℕ) :
    (scheduledFilmRequests k).length =
      ((walshFreeRectangles (2 * walshHalfLabels k) (walshAlphabetExponent k)).map
        fun f => (scheduledFreeRequests f).length).sum +
        chargedRectCount k *
          (walshQueryCount k * walshShiftCount k *
            (2 * (walshRoutingGeometry (walshHalfLabels k)
              (walshAlphabetExponent k)).D)) := by
  rw [scheduledFilmRequests_length_decomp, scheduledChargedRequests_scratchLabel_length]

/-- Pre-erasure ordered rectangle requests of the whole predictor loop:
for each descending coefficient index, the descriptor film in order, and for
each descriptor its ordered (`Fin (A k) × Fin (W k)`) requests, duplicates
retained.  This is exactly the list that `scheduledPredictorChildLedger`
erases to rank pairs `(1, 0)`; nothing is deduplicated or reordered. -/
noncomputable def scheduledOrderedRectangleRequests (k : ℕ) : List (Fin (A k) × Fin (W k)) :=
  (scheduledPredictorLedger k).flatMap fun entry => entry.2.flatMap Prod.snd

/-- The pre-erasure list is the film request list repeated once per
descending coefficient index (the descriptor word attached to each film
entry is discarded by `Prod.snd`, as in `scheduledPredictorLedger`). -/
theorem scheduledOrderedRectangleRequests_eq (k : ℕ) :
    scheduledOrderedRectangleRequests k =
      (scheduledDescending (walshWindowDegree k)).flatMap
        (fun _ => scheduledFilmRequests k) := by
  have hinner :
      ((walshRectangleDescriptorFilm k).map
        fun d => (d, scheduledDescriptorRequests d)).flatMap Prod.snd =
        (walshRectangleDescriptorFilm k).flatMap scheduledDescriptorRequests := by
    simp only [List.flatMap_map]
  unfold scheduledOrderedRectangleRequests scheduledPredictorLedger scheduledFilmRequests
  simp only [List.flatMap_map, hinner]

/-- The same list, with the descending index list replaced by its checked
closed form `(List.range d).reverse` (`scheduledDescending_eq`). -/
theorem scheduledOrderedRectangleRequests_eq_range_reverse (k : ℕ) :
    scheduledOrderedRectangleRequests k =
      ((List.range (walshWindowDegree k)).reverse).flatMap
        (fun _ => scheduledFilmRequests k) := by
  rw [scheduledOrderedRectangleRequests_eq, scheduledDescending_eq]

/-- Length of the pre-erasure list: one film per descending coefficient
index.  The constant summand is collapsed by `List.map_const'` /
`List.sum_replicate_nat` and the index count by `scheduledDescending_length`
(via `scheduledDescending_eq`). -/
theorem scheduledOrderedRectangleRequests_length (k : ℕ) :
    (scheduledOrderedRectangleRequests k).length =
      walshWindowDegree k * (scheduledFilmRequests k).length := by
  rw [scheduledOrderedRectangleRequests_eq]
  simp only [List.length_flatMap, List.map_const',
    List.sum_replicate_nat, scheduledDescending_length]

/-- Rank erasure of the pre-erasure ordered requests is exactly the
predictor child ledger `scheduledPredictorChildLedger` (whose definition is
this map applied to the `scheduledPredictorLedger` flatMap).  The map
preserves order and duplicates; only the request labels are erased. -/
theorem scheduledOrderedRectangleRequests_map_rank (k : ℕ) :
    (scheduledOrderedRectangleRequests k).map (fun _ => (1, 0)) =
      scheduledPredictorChildLedger k := by
  simp only [scheduledOrderedRectangleRequests, scheduledPredictorChildLedger]

/-- Hence the child ledger is the constant rank pair replicated once per
pre-erasure request, by `List.map_const'`. -/
theorem scheduledPredictorChildLedger_eq_replicate (k : ℕ) :
    scheduledPredictorChildLedger k =
      List.replicate (scheduledOrderedRectangleRequests k).length (1, 0) := by
  rw [← scheduledOrderedRectangleRequests_map_rank, List.map_const']

/-- Erasing the predictor ledger to rank pairs preserves length, and the
ledger repeats the film once per descending coefficient index.  Hence the
child ledger length is the window degree times the film request length. -/
theorem scheduledPredictorChildLedger_length (k : ℕ) :
    (scheduledPredictorChildLedger k).length =
      walshWindowDegree k * (scheduledFilmRequests k).length := by
  rw [← scheduledOrderedRectangleRequests_map_rank, List.length_map]
  exact scheduledOrderedRectangleRequests_length k

/-- The predictor child-ledger length fully expanded into the free-request
sum and the numeric charged contribution, for assembly into the total charge. -/
theorem scheduledPredictorChildLedger_length_expanded (k : ℕ) :
    (scheduledPredictorChildLedger k).length =
      walshWindowDegree k *
        (((walshFreeRectangles (2 * walshHalfLabels k) (walshAlphabetExponent k)).map
          fun f => (scheduledFreeRequests f).length).sum +
          chargedRectCount k *
            (walshQueryCount k * walshShiftCount k *
              (2 * (walshRoutingGeometry (walshHalfLabels k)
                (walshAlphabetExponent k)).D))) := by
  rw [scheduledPredictorChildLedger_length, scheduledFilmRequests_length_expanded]

/-- Length of the repaired-core child ledger: four predictor child ledgers
and four copies of the (already rank-erased) check ledger, concatenated in
core order.  This only measures the explicit ledger lists. -/
theorem scheduledCoreChildLedger_length (k : ℕ) :
    (scheduledCoreChildLedger k).length =
      4 * (scheduledPredictorChildLedger k).length +
        4 * (scheduledCheckLedger k).length := by
  unfold scheduledCoreChildLedger
  simp only [List.length_append, List.length_map]
  ring

#print axioms scheduledFilmRequests_length_expanded
#print axioms scheduledOrderedRectangleRequests_eq
#print axioms scheduledOrderedRectangleRequests_map_rank
#print axioms scheduledCoreChildLedger_length

end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
