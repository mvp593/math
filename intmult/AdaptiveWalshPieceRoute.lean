/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRectangleSchedule
import AdaptiveWalshCoeffRouting

/-! # Record-addressed routing of the Walsh piece coefficient row

One Walsh piece executes one packed multiply-add over its record array: record
`r` is multiplied by the coefficient word routed to it and the product is added
to the routed intermediate state.  This file defines that routing as an
explicit *address assignment* into the piece's routed coefficient row

`walshPieceVisitRow k e = walshChargedRoutes e.1 e.2 ++ walshFreeRoutes e.1 e.2`

(the actual endpoint-filtered rectangle visits of the piece, charged
occurrences first and free occurrences second, in generated order), and proves:

* `walshPieceRecordCoeff_address`, `walshPieceRecordCoeff_correct`: the
  addressed read of record `r` returns exactly the emitted coefficient word of
  the addressed visit, so its value is exactly that rectangle's routed weight;
* `walshPieceRecordCoeff_spectator`, `_spectator_value`: every unaddressed
  record carries the explicit zero word, whose value is exactly `0`;
* `walshPieceRecordCoeff_width`: all records have the uniform packed width
  `2 * walshRectangleWordWidth (walshHalfLabels k) + 1`, so the routed array
  meets the `WalshPieceNodeInput` width and validity contracts record by record;
* `walshPieceRecord_value_sum`: the routed values of all records sum to the
  identity kernel `if e.1 = e.2 then 1 else 0`, i.e. the addressed visits
  account for the kernel exactly and spectator records contribute nothing;
* `walshPieceVisitRow_descriptor`: the routed row is exactly the routed subrow
  of the generated descriptor table, so no coefficient is invented locally.

The tape step modelled here is the addressed selection `(row, address) ↦ word`
(`walshPieceAddressWord`); the visit row is the payload of the piece's emitted
coefficient table.  The time/space accounting of that scan is the separate
producer obligation, not claimed here. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.LinearAlgebra.FiniteFourier
open scoped BigOperators

/-- The two Walsh endpoints addressed by one piece. -/
abbrev WalshPieceEndpoints (k : ℕ) :=
  BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k) ×
    BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k)

/-- The actual routed visits of a piece: the generated charged rectangles
incident to both endpoints, followed by the generated free rectangles whose
source is the first endpoint and whose target is the second. -/
def walshPieceVisitRow (k : ℕ) (e : WalshPieceEndpoints k) :
    List (WalshRectangleAt k) :=
  walshRectangleRouteSchedule k e.1 e.2

theorem walshPieceVisitRow_def (k : ℕ) (e : WalshPieceEndpoints k) :
    walshPieceVisitRow k e =
      (walshChargedRoutes e.1 e.2).map Sum.inl ++
        (walshFreeRoutes e.1 e.2).map Sum.inr := rfl

/-- The routed row consists of actual table entries: each visit is a generated
rectangle of the descriptor table, carried with its exact emitted word. -/
theorem walshPieceVisitRow_descriptor (k : ℕ) (e : WalshPieceEndpoints k)
    {r : WalshRectangleAt k} (hr : r ∈ walshPieceVisitRow k e) :
    (r, walshRectangleAtCoefficientWord k r) ∈ walshRectangleDescriptorFilm k := by
  rw [walshRectangleDescriptorFilm]
  refine List.mem_map.mpr ⟨r, ?_, rfl⟩
  rw [walshPieceVisitRow_def] at hr
  rw [walshRectangleSchedule]
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact List.mem_append_left _
      (List.mem_map.mpr ⟨c, (List.mem_filter.mp hc).1, rfl⟩)
  · obtain ⟨f, _, rfl⟩ := List.mem_map.mp h
    exact List.mem_append_right _
      (List.mem_map.mpr ⟨f, walshFreeRectangles_mem f, rfl⟩)

/-- Address of each record slot of the piece array: slots below the routed row
length carry the address of their visit, all remaining slots are spectators. -/
def walshPieceRecordAddress (k : ℕ) (e : WalshPieceEndpoints k) (m : ℕ)
    (r : Fin m) : Option (Fin (walshPieceVisitRow k e).length) :=
  if h : r.val < (walshPieceVisitRow k e).length then some ⟨r.val, h⟩ else none

/-- The addressed tape read: select the routed coefficient word stored at the
visit address. -/
def walshPieceAddressWord (k : ℕ) (e : WalshPieceEndpoints k)
    (i : Fin (walshPieceVisitRow k e).length) : HermiteFraction :=
  walshRectangleAtCoefficientWord k ((walshPieceVisitRow k e).get i)

/-- The exact zero coefficient word of packed rectangle width: zero numerator
and unit denominator, both padded to the common magnitude width.  Its value is
exactly `0`, so a record carrying it contributes nothing to the packed
multiply-add. -/
def walshSpectatorCoefficient (W : ℕ) : HermiteFraction :=
  ((false, Bits.phrase W 0), Bits.phrase W 1)

theorem one_lt_two_pow {W : ℕ} (hW : 0 < W) : (1 : ℕ) < 2 ^ W := by
  have h2 : 2 ≤ 2 ^ W := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hW
  omega

theorem walshSpectatorCoefficient_value {W : ℕ} (hW : 0 < W) :
    hermiteFractionValue (walshSpectatorCoefficient W) = 0 := by
  have h0 : Bits.value (Bits.phrase W 0) = 0 :=
    Bits.value_phrase (by positivity)
  have h1 : Bits.value (Bits.phrase W 1) = 1 := Bits.value_phrase (one_lt_two_pow hW)
  simp only [walshSpectatorCoefficient, hermiteFractionValue, Grid.whole, Grid.tag,
    h0, h1]
  simp

theorem walshSpectatorCoefficient_valid {W : ℕ} (hW : 0 < W) :
    hermiteFractionValid (walshSpectatorCoefficient W) := by
  have h1 : Bits.value (Bits.phrase W 1) = 1 := Bits.value_phrase (one_lt_two_pow hW)
  simp only [hermiteFractionValid, walshSpectatorCoefficient, h1]
  exact Nat.one_pos

theorem walshSpectatorCoefficient_width (W : ℕ) :
    (walshSpectatorCoefficient W).1.2.length +
      (walshSpectatorCoefficient W).2.length + 1 = 2 * W + 1 := by
  simp only [walshSpectatorCoefficient, Bits.phrase_length]
  omega

theorem walshRectangleWordWidth_pos (m : ℕ) : 0 < walshRectangleWordWidth m := by
  unfold walshRectangleWordWidth
  omega

/-- The per-record coefficient produced by the routed addressed read: the
addressed visit's coefficient word, or the explicit spectator word. -/
def walshPieceRecordCoeff (k : ℕ) (e : WalshPieceEndpoints k) (m : ℕ) :
    Fin m → HermiteFraction :=
  fun r => (walshPieceRecordAddress k e m r).elim
    (walshSpectatorCoefficient (walshRectangleWordWidth (walshHalfLabels k)))
    (walshPieceAddressWord k e)

/-- The routed value of every record, as a total function of the record index.
Records past the routed row have value exactly zero. -/
def walshPieceRecordValue (k : ℕ) (e : WalshPieceEndpoints k) (j : ℕ) : ℚ :=
  if h : j < (walshPieceVisitRow k e).length then
    walshRectangleAtWeight k ((walshPieceVisitRow k e).get ⟨j, h⟩)
  else 0

theorem walshPieceRecordAddress_isSome_iff (k : ℕ) (e : WalshPieceEndpoints k)
    (m : ℕ) (r : Fin m) :
    (walshPieceRecordAddress k e m r).isSome ↔ r.val < (walshPieceVisitRow k e).length := by
  unfold walshPieceRecordAddress
  by_cases h : r.val < (walshPieceVisitRow k e).length <;> simp [h]

theorem walshPieceRecordAddress_eq_none_iff (k : ℕ) (e : WalshPieceEndpoints k)
    (m : ℕ) (r : Fin m) :
    walshPieceRecordAddress k e m r = none ↔ (walshPieceVisitRow k e).length ≤ r.val := by
  unfold walshPieceRecordAddress
  by_cases h : r.val < (walshPieceVisitRow k e).length
  · simp only [dif_pos h, Option.some_ne_none, false_iff, Nat.not_le]
    exact h
  · simp only [dif_neg h, true_iff]
    omega

/-- Exact coefficient semantics of the addressed read: when record `r` carries
the address of visit `i`, its coefficient is exactly the emitted word of that
visit. -/
theorem walshPieceRecordCoeff_address (k : ℕ) (e : WalshPieceEndpoints k)
    (m : ℕ) {r : Fin m} {i : Fin (walshPieceVisitRow k e).length}
    (h : walshPieceRecordAddress k e m r = some i) :
    walshPieceRecordCoeff k e m r = walshPieceAddressWord k e i := by
  unfold walshPieceRecordCoeff
  rw [h]
  rfl

/-- Exact value semantics of the addressed read: the record coefficient has the
routed rational weight of the addressed rectangle. -/
theorem walshPieceRecordCoeff_correct (k : ℕ) (e : WalshPieceEndpoints k)
    (m : ℕ) {r : Fin m} {i : Fin (walshPieceVisitRow k e).length}
    (h : walshPieceRecordAddress k e m r = some i) :
    hermiteFractionValue (walshPieceRecordCoeff k e m r) =
        walshRectangleAtWeight k ((walshPieceVisitRow k e).get i) ∧
      hermiteFractionValid (walshPieceRecordCoeff k e m r) := by
  rw [walshPieceRecordCoeff_address k e m h]
  exact walshRectangleAtCoefficientWord_spec k _

/-- Spectator semantics: an unaddressed record carries the explicit zero word. -/
theorem walshPieceRecordCoeff_spectator (k : ℕ) (e : WalshPieceEndpoints k)
    (m : ℕ) {r : Fin m} (h : walshPieceRecordAddress k e m r = none) :
    walshPieceRecordCoeff k e m r =
      walshSpectatorCoefficient (walshRectangleWordWidth (walshHalfLabels k)) := by
  unfold walshPieceRecordCoeff
  rw [h]
  rfl

theorem walshPieceRecordCoeff_spectator_value (k : ℕ) (e : WalshPieceEndpoints k)
    (m : ℕ) {r : Fin m} (h : walshPieceRecordAddress k e m r = none) :
    hermiteFractionValue (walshPieceRecordCoeff k e m r) = 0 := by
  rw [walshPieceRecordCoeff_spectator k e m h]
  exact walshSpectatorCoefficient_value (walshRectangleWordWidth_pos _)

theorem walshPieceRecordCoeff_spectator_valid (k : ℕ) (e : WalshPieceEndpoints k)
    (m : ℕ) {r : Fin m} (h : walshPieceRecordAddress k e m r = none) :
    hermiteFractionValid (walshPieceRecordCoeff k e m r) := by
  rw [walshPieceRecordCoeff_spectator k e m h]
  exact walshSpectatorCoefficient_valid (walshRectangleWordWidth_pos _)

/-- Every record of the routed array is a valid packed fraction. -/
theorem walshPieceRecordCoeff_valid (k : ℕ) (e : WalshPieceEndpoints k)
    (m : ℕ) (r : Fin m) : hermiteFractionValid (walshPieceRecordCoeff k e m r) := by
  unfold walshPieceRecordCoeff walshPieceRecordAddress
  by_cases h : r.val < (walshPieceVisitRow k e).length
  · rw [dif_pos h]
    exact (walshRectangleAtCoefficientWord_spec k _).2
  · rw [dif_neg h]
    exact walshSpectatorCoefficient_valid (walshRectangleWordWidth_pos _)

/-- Every record of the routed array has the uniform packed rectangle width. -/
theorem walshPieceRecordCoeff_width (k : ℕ) (e : WalshPieceEndpoints k)
    (m : ℕ) (r : Fin m) :
    (walshPieceRecordCoeff k e m r).1.2.length +
      (walshPieceRecordCoeff k e m r).2.length + 1 =
      2 * walshRectangleWordWidth (walshHalfLabels k) + 1 := by
  unfold walshPieceRecordCoeff walshPieceRecordAddress
  by_cases h : r.val < (walshPieceVisitRow k e).length
  · rw [dif_pos h]
    exact walshRectangleAtCoefficientWord_width k _
  · rw [dif_neg h]
    exact walshSpectatorCoefficient_width _

/-- The routed value of a record is its coefficient's value. -/
theorem walshPieceRecordCoeff_value (k : ℕ) (e : WalshPieceEndpoints k)
    (m : ℕ) (r : Fin m) :
    hermiteFractionValue (walshPieceRecordCoeff k e m r) =
      walshPieceRecordValue k e r.val := by
  unfold walshPieceRecordCoeff walshPieceRecordAddress walshPieceRecordValue
  by_cases h : r.val < (walshPieceVisitRow k e).length
  · rw [dif_pos h, dif_pos h]
    exact (walshRectangleAtCoefficientWord_spec k _).1
  · rw [dif_neg h, dif_neg h]
    exact walshSpectatorCoefficient_value (walshRectangleWordWidth_pos _)

private theorem walshSum_get {α : Type*} (l : List α) (f : α → ℚ) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  conv_rhs => rw [← List.ofFn_get (l := l)]
  rw [List.map_ofFn, Function.comp_def]

/-- The spectator records contribute exactly nothing, so the routed values of
the whole array sum to the identity kernel of the piece endpoints. -/
theorem walshPieceRecord_sum (k : ℕ) (e : WalshPieceEndpoints k) (m : ℕ)
    (h : (walshPieceVisitRow k e).length ≤ m) :
    (∑ r : Fin m, walshPieceRecordValue k e r.val) =
      if e.1 = e.2 then 1 else 0 := by
  have hconn : (∑ r : Fin m, walshPieceRecordValue k e r.val) =
      ((walshPieceVisitRow k e).map (walshRectangleAtWeight k)).sum := by
    rw [Fin.sum_univ_eq_sum_range]
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr h)]
    · rw [← Fin.sum_univ_eq_sum_range (fun j => walshPieceRecordValue k e j)]
      rw [show (∑ i : Fin (walshPieceVisitRow k e).length,
            walshPieceRecordValue k e i.val) =
          ∑ i : Fin (walshPieceVisitRow k e).length,
            walshRectangleAtWeight k ((walshPieceVisitRow k e).get i) from
        Finset.sum_congr rfl fun i _ => by
          unfold walshPieceRecordValue
          rw [dif_pos i.isLt]]
      exact walshSum_get (walshPieceVisitRow k e) (walshRectangleAtWeight k)
    · intro j _ hj
      unfold walshPieceRecordValue
      rw [dif_neg (by simpa only [Finset.mem_range, not_lt] using hj)]
  rw [hconn]
  exact walshRectangleRouteSchedule_cover e.1 e.2

/-- The routed coefficients of the whole record array sum to the identity
kernel of the piece endpoints: addressed visits supply the kernel and no
spectator record contributes anything. -/
theorem walshPieceRecord_value_sum (k : ℕ) (e : WalshPieceEndpoints k) (m : ℕ)
    (h : (walshPieceVisitRow k e).length ≤ m) :
    (∑ r : Fin m, hermiteFractionValue (walshPieceRecordCoeff k e m r)) =
      if e.1 = e.2 then 1 else 0 := by
  rw [Finset.sum_congr rfl fun r _ => walshPieceRecordCoeff_value k e m r]
  exact walshPieceRecord_sum k e m h

/-- Every free rectangle's cut distance lies in the routed bank of cuts. -/
theorem walshCutDistance_le (k : ℕ)
    (f : FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k)) :
    bitCutDistance f.val.1 ≤ 2 * walshHalfLabels k := by
  unfold bitCutDistance
  calc _ ≤ ∑ _ : Fin (2 * walshHalfLabels k), 1 :=
        Finset.sum_le_sum fun i _ => by split <;> decide
    _ = 2 * walshHalfLabels k := by simp

/-- The routed bank slot of a visited rectangle: the charged index, or the cut
distance of the free rectangle. These are the coordinates of the shared routed
coefficient bank `WalshRoutedSlot`. -/
def walshRectangleAtSlot (k : ℕ) :
    WalshRectangleAt k → WalshRoutedSlot (walshHalfLabels k)
  | .inl c => .inl c.1
  | .inr f => .inr ⟨bitCutDistance f.val.1, by have := walshCutDistance_le k f; omega⟩

/-- The emitted word of a visited rectangle is exactly the bank word of its
routed slot: the concrete addressed read goes through the same bank as
`WalshPieceCoeffRouting`. -/
theorem walshRectangleAtCoefficientWord_eq_routed (k : ℕ) (r : WalshRectangleAt k) :
    walshRectangleAtCoefficientWord k r =
      walshRoutedCoefficientWord (walshHalfLabels k) (walshRectangleAtSlot k r) := by
  cases r with
  | inl c => rfl
  | inr f => rfl

/-- The routed bank slot read at each record: `none` exactly at the spectator
slots past the routed row. -/
def walshPieceRecordSlot (k : ℕ) (e : WalshPieceEndpoints k) (m : ℕ)
    (r : Fin m) : Option (WalshRoutedSlot (walshHalfLabels k)) :=
  (walshPieceRecordAddress k e m r).map fun i =>
    walshRectangleAtSlot k ((walshPieceVisitRow k e).get i)

/-- An addressed record carries exactly the bank word of its routed slot. -/
theorem walshPieceRecordCoeff_slot (k : ℕ) (e : WalshPieceEndpoints k) (m : ℕ)
    {r : Fin m} {s : WalshRoutedSlot (walshHalfLabels k)}
    (h : walshPieceRecordSlot k e m r = some s) :
    walshPieceRecordCoeff k e m r =
      walshRoutedCoefficientWord (walshHalfLabels k) s := by
  unfold walshPieceRecordSlot at h
  rcases hx : walshPieceRecordAddress k e m r with _ | i
  · rw [hx] at h
    exact absurd h (by simp)
  · rw [hx] at h
    obtain rfl := Option.some.inj h
    rw [walshPieceRecordCoeff_address k e m hx]
    exact walshRectangleAtCoefficientWord_eq_routed k _

/-- The routed slot read of an addressed record decodes to the bank weight. -/
theorem walshPieceRecordCoeff_slot_value (k : ℕ) (e : WalshPieceEndpoints k)
    (m : ℕ) {r : Fin m} {s : WalshRoutedSlot (walshHalfLabels k)}
    (h : walshPieceRecordSlot k e m r = some s) :
    hermiteFractionValue (walshPieceRecordCoeff k e m r) =
      (match s with
        | .inl c => walshRectangleWeight (walshHalfLabels k) c
        | .inr d => walshFreeRectangleWeight (walshHalfLabels k) d.val) := by
  rw [walshPieceRecordCoeff_slot k e m h]
  cases s with
  | inl c => exact walshRoutedCoefficientWord_value (walshHalfLabels k) (.inl c)
  | inr d => exact walshRoutedCoefficientWord_value (walshHalfLabels k) (.inr d)

/-- When the record array is exactly the routed row (`extent` equal to the visit
count), no record is a spectator: the addressed read then indexes the routed
bank surjectively. This equality of counts is the precise premise that links the
addressed-read array to the bank-indexed premise `WalshPieceCoeffRouting`; it is
*not* proved here, because `extent` counts record slots of the multiply-add scan
while `walshPieceVisitRow` counts routed visits of the descriptor table. -/
theorem walshPieceRecord_no_spectator (k : ℕ) (e : WalshPieceEndpoints k)
    (m : ℕ) (h : (walshPieceVisitRow k e).length = m) (r : Fin m) :
    (walshPieceRecordAddress k e m r).isSome := by
  rw [walshPieceRecordAddress_isSome_iff]
  omega

/-- The per-piece routed coefficient table costs one rectangle word per record
slot: `m * (4 * W + 6) + 1` tape cells for the uniform width
`W = walshRectangleWordWidth (walshHalfLabels k)`. -/
theorem walshPieceRecordCoeff_size_le (k : ℕ) (e : WalshPieceEndpoints k) (m : ℕ) :
    size (List.ofFn (walshPieceRecordCoeff k e m)) ≤
      m * (4 * walshRectangleWordWidth (walshHalfLabels k) + 6) + 1 := by
  have key := list_hermiteFraction_size_le_of_width
    (W := walshRectangleWordWidth (walshHalfLabels k))
    (List.ofFn (walshPieceRecordCoeff k e m)) (fun q hq => by
      rw [List.mem_ofFn] at hq
      obtain ⟨r, rfl⟩ := hq
      exact walshPieceRecordCoeff_width k e m r)
  simpa using key

#print axioms walshPieceVisitRow_descriptor
#print axioms walshSpectatorCoefficient_value
#print axioms walshSpectatorCoefficient_valid
#print axioms walshSpectatorCoefficient_width
#print axioms walshPieceRecordAddress_isSome_iff
#print axioms walshPieceRecordAddress_eq_none_iff
#print axioms walshPieceRecordCoeff_address
#print axioms walshPieceRecordCoeff_correct
#print axioms walshPieceRecordCoeff_spectator
#print axioms walshPieceRecordCoeff_spectator_value
#print axioms walshPieceRecordCoeff_valid
#print axioms walshPieceRecordCoeff_width
#print axioms walshPieceRecord_value_sum
#print axioms walshCutDistance_le
#print axioms walshRectangleAtCoefficientWord_eq_routed
#print axioms walshPieceRecordCoeff_slot
#print axioms walshPieceRecordCoeff_slot_value
#print axioms walshPieceRecord_no_spectator
#print axioms walshPieceRecordCoeff_size_le

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
