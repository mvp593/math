/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRectangleCoefficientWords

/-! # The routed per-record coefficient premise for the Walsh piece

The packed multiply-add scan of a Walsh piece consumes `coeff z j` for every
record slot `j : Fin (extent (walshArity k) (walshBatchWidth k) k s)` of piece
`z`, and `WalshPieceNodeInput` records the two contracts `coeffValid` and
`coeffWidth` for those entries. The coefficient *words* are generated: the
charged table is `walshChargedCoeffTable` and the free weights are
`walshFreeCoefficientWord`. What sits between the generators and `coeff` is the
**routing**: the committed schedule `walshRectangleSchedule k` has only
`length ≤ walshBatchWidth k` entries, whereas the record array has
`extent (walshArity k) (walshBatchWidth k) k s` slots, and each slot must carry
the weight of the rectangle actually routed into it, with the free rectangles
and the spectator slots included.

This file states that premise exactly (`WalshPieceCoeffRouting`, at the level of
the coefficient words, which are the values of `walshRectangleAtCoefficientWord`
from `AdaptiveWalshRectanglePieceUpdate` on the two alternatives of
`WalshRectangleAt`) and
derives the two contracts from it. It proves no producer for `coeff`: the
absence of an address/slot semantics for the committed schedule is the missing
ingredient, and no prefix, padding or reordering of the charged coefficient
table may stand in for the routed reading. -/

set_option maxHeartbeats 400000

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space

/-- A routed slot of the rectangle bank of half-label count `m`: a charged
rectangle index, or the cut distance of a free rectangle. These are the two
alternatives of `WalshRectangleAt k` read through
`walshRectangleAtCoefficientWord k` (whose charged index is `c.1` and whose free
argument is `bitCutDistance f.val.1 ≤ 2 * walshHalfLabels k`). -/
abbrev WalshRoutedSlot (m : ℕ) := Fin (m + 1) ⊕ Fin (2 * m + 1)

/-- The packed coefficient word of a routed slot. -/
def walshRoutedCoefficientWord (m : ℕ) : WalshRoutedSlot m → HermiteFraction
  | .inl c => walshChargedCoefficientWord m c
  | .inr d => walshFreeCoefficientWord m d.val

/-- Every routed coefficient word is a valid packed rational. -/
theorem walshRoutedCoefficientWord_valid (m : ℕ) (r : WalshRoutedSlot m) :
    hermiteFractionValid (walshRoutedCoefficientWord m r) := by
  cases r with
  | inl c => exact (walshChargedCoefficientWord_spec m c).2
  | inr d => exact (walshFreeCoefficientWord_spec m d.val (by omega)).2

/-- Every routed coefficient word has exactly the rectangle word width. -/
theorem walshRoutedCoefficientWord_width (m : ℕ) (r : WalshRoutedSlot m) :
    (walshRoutedCoefficientWord m r).1.2.length +
        (walshRoutedCoefficientWord m r).2.length + 1 =
      2 * walshRectangleWordWidth m + 1 := by
  cases r with
  | inl c => exact walshChargedCoefficientWord_width m c
  | inr d => exact walshFreeCoefficientWord_width m d.val

/-- The routed coefficient word decodes to the weight of its routed rectangle. -/
theorem walshRoutedCoefficientWord_value (m : ℕ) (r : WalshRoutedSlot m) :
    hermiteFractionValue (walshRoutedCoefficientWord m r) =
      (match r with
        | .inl c => walshRectangleWeight m c
        | .inr d => walshFreeRectangleWeight m d.val) := by
  cases r with
  | inl c => exact (walshChargedCoefficientWord_spec m c).1
  | inr d => exact (walshFreeCoefficientWord_spec m d.val (by omega)).1

/-- **Routed per-record coefficient premise (missing input, not proved here).**

There is a routing `route` assigning to every record slot `j` of every piece `z`
one routed slot of the rectangle bank of half-label count `m z`, such that the
slot's coefficient is the packed word of that routed weight. Instantiating
`Z := WalshPieceIdx k s` and
`J z := Fin (extent (walshArity (k z)) (walshBatchWidth (k z)) (k z) (s z))`
and `m z := walshHalfLabels (k z)` gives the hypothesis that closes
`coeffValid` and `coeffWidth` of `WalshPieceNodeInput`.

The obstruction this isolates: `(walshRectangleSchedule k).length` counts the
committed rectangles of the address width `k`, while `extent` counts record
slots. A slot map of the correct *arity* is therefore not a table prefix nor a
padding of the charged table; it is a reading of the committed schedule by
address, with the free rectangles and the spectator slots accounted for.
Proving that reading exists — the address/slot semantics of the committed
schedule on the piece record array — is exactly what is not available here. -/
def WalshPieceCoeffRouting {Z : Type} {J : Z → Type} (m : Z → ℕ)
    (coeff : (z : Z) → J z → HermiteFraction) : Prop :=
  ∃ route : (z : Z) → J z → WalshRoutedSlot (m z),
    ∀ (z : Z) (j : J z), coeff z j = walshRoutedCoefficientWord (m z) (route z j)

/-- Routed coefficients are valid packed rationals: this discharges the
`coeffValid` contract of the piece node. -/
theorem walshCoeff_valid_of_routing {Z : Type} {J : Z → Type} {m : Z → ℕ}
    {coeff : (z : Z) → J z → HermiteFraction} (h : WalshPieceCoeffRouting m coeff) :
    ∀ (z : Z) (j : J z), hermiteFractionValid (coeff z j) := by
  obtain ⟨route, hroute⟩ := h
  intro z j
  rw [hroute z j]
  exact walshRoutedCoefficientWord_valid (m z) (route z j)

/-- Routed coefficients have exactly the rectangle word width: this discharges
the `coeffWidth` contract of the piece node. -/
theorem walshCoeff_width_of_routing {Z : Type} {J : Z → Type} {m : Z → ℕ}
    {coeff : (z : Z) → J z → HermiteFraction} (h : WalshPieceCoeffRouting m coeff) :
    ∀ (z : Z) (j : J z),
      (coeff z j).1.2.length + (coeff z j).2.length + 1 =
        2 * walshRectangleWordWidth (m z) + 1 := by
  obtain ⟨route, hroute⟩ := h
  intro z j
  rw [hroute z j]
  exact walshRoutedCoefficientWord_width (m z) (route z j)

/-- A routed coefficient list is the list of routed words; this is the shape in
which the packed multiply-add scan consumes it (`List.ofFn (coeff z)`). -/
theorem walshCoeff_list_eq_of_routing {Z : Type} {J : Z → Type} {m : Z → ℕ}
    {coeff : (z : Z) → J z → HermiteFraction} (h : WalshPieceCoeffRouting m coeff) :
    ∃ route : (z : Z) → J z → WalshRoutedSlot (m z),
      ∀ z, coeff z = fun j => walshRoutedCoefficientWord (m z) (route z j) := by
  obtain ⟨route, hroute⟩ := h
  exact ⟨route, fun z => funext (hroute z)⟩

open private hermiteFraction_size from AdaptiveHermiteTapeArithmetic

/-- A list of packed fractions whose entries all have the packed rectangle width
pays `4 * W + 6` per entry. -/
theorem list_hermiteFraction_size_le_of_width {W : ℕ} (L : List HermiteFraction)
    (h : ∀ q ∈ L, q.1.2.length + q.2.length + 1 = 2 * W + 1) :
    size L ≤ L.length * (4 * W + 6) + 1 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : size a = 4 * W + 5 := by
      have hs := hermiteFraction_size a
      have hh := h a List.mem_cons_self
      omega
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [size_cons, ha, List.length_cons]
    calc 4 * W + 5 + size t + 1 ≤ 4 * W + 5 + (t.length * (4 * W + 6) + 1) + 1 := by
          omega
      _ = (t.length + 1) * (4 * W + 6) + 1 := by ring

/-- The coefficient list of one piece costs one record word per record slot. -/
theorem walshCoeff_size_le_of_routing {Z : Type} {m : Z → ℕ} {n : Z → ℕ}
    {coeff : (z : Z) → Fin (n z) → HermiteFraction}
    (h : WalshPieceCoeffRouting m coeff) (z : Z) :
    size (List.ofFn (coeff z)) ≤ n z * (4 * walshRectangleWordWidth (m z) + 6) + 1 := by
  have hwidth := walshCoeff_width_of_routing h z
  have key := list_hermiteFraction_size_le_of_width (W := walshRectangleWordWidth (m z))
    (List.ofFn (coeff z)) (fun q hq => by
      rw [List.mem_ofFn] at hq
      obtain ⟨j, rfl⟩ := hq
      exact hwidth j)
  simpa using key

#print axioms walshRoutedCoefficientWord_valid
#print axioms walshRoutedCoefficientWord_width
#print axioms walshRoutedCoefficientWord_value
#print axioms walshCoeff_valid_of_routing
#print axioms walshCoeff_width_of_routing
#print axioms walshCoeff_list_eq_of_routing
#print axioms list_hermiteFraction_size_le_of_width
#print axioms walshCoeff_size_le_of_routing

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
