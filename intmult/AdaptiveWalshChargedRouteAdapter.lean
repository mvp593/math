/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChargedHeaderProducer
import AdaptiveWalshRectangleSchedule

/-! # Runtime charged rows in endpoint-route order

The global wire producer enumerates every charged rectangle in the pinned
support/assignment order.  This adapter filters those emitted rows by the two
actual Walsh endpoints, and records that decoding preserves exactly the
charged sublist used by the formula schedule. -/

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces

private theorem map_filter_apply {α β : Type} (xs : List α)
    (f : α → β) (p : β → Bool) :
    ((xs.filter fun x => p (f x)).map f) = (xs.map f).filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p (f x) <;> simp [List.filter, List.map, h, ih]

def walshChargedRouteWireRows (k : ℕ)
    (v w : BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k)) :
    List (WalshChargedWireRow (2 * walshHalfLabels k)
      (walshAlphabetExponent k) (walshHalfLabels k)) :=
  (walshChargedWireRows (2 * walshHalfLabels k)
      (walshAlphabetExponent k) (walshHalfLabels k)).filter fun row =>
    walshChargedEndpointTest (walshChargedWireDecode row) v &&
      walshChargedEndpointTest (walshChargedWireDecode row) w

theorem walshChargedRouteWireRows_decode (k : ℕ)
    (v w : BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k)) :
    (walshChargedRouteWireRows k v w).map walshChargedWireDecode =
      walshChargedRoutes v w := by
  let p : ChargedRectangle (2 * walshHalfLabels k)
      (walshAlphabetExponent k) (walshHalfLabels k) → Bool := fun R =>
    walshChargedEndpointTest R v && walshChargedEndpointTest R w
  change ((walshChargedWireRows (2 * walshHalfLabels k)
      (walshAlphabetExponent k) (walshHalfLabels k)).filter
        (fun row => p (walshChargedWireDecode row))).map walshChargedWireDecode = _
  rw [map_filter_apply]
  rw [walshChargedWireRows_decode]
  simp [walshChargedRoutes, p]

/-- The emitted packets retain the wire-row order exactly.  Together with
`walshChargedRouteWireRows_decode`, this is the charged substream consumed by
the formula route, with no sorting or reindexing. -/
theorem walshChargedRouteWirePackets_exact (k : ℕ)
    (v w : BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k)) :
    (walshChargedRouteWireRows k v w).map (fun row =>
        walshChargedWireEmit (walshChargedWireRuntimePacket row)) =
      (walshChargedRouteWireRows k v w).map (fun row =>
        ((tally (2 * walshHalfLabels k),
          (tally (walshAlphabetExponent k), tally (walshHalfLabels k))),
          walshChargedWireBits row)) := by
  apply List.map_congr_left
  intro row _
  exact walshChargedWireEmit_runtimePacket row

/-- The coefficient film decoded from the filtered runtime descriptor stream
is the coefficient film used by the charged route, in the same occurrence
order. -/
theorem walshChargedRouteWireCoefficientOrder (k : ℕ)
    (v w : BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k)) :
    ((walshChargedRouteWireRows k v w).map walshChargedWireDecode).map
      (fun c => walshRectangleAtCoefficientWord k (Sum.inl c)) =
      (walshChargedRoutes v w).map
        (fun c => walshRectangleAtCoefficientWord k (Sum.inl c)) := by
  rw [walshChargedRouteWireRows_decode]

/-- Apply the packed rational update to every charged entry in the filtered
route.  The task uses the existing exact per-entry time and space bounds;
the finite index is the route's occurrence order. -/
theorem walshChargedRoutePieceDeliveries_bounded {k n : ℕ}
    (v w : BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k))
    (x a : ℕ → FixedPoint.Record k)
    (fits : 2 * walshRectangleWordWidth (walshHalfLabels k) + 1 ≤ k + 1) :
    let routes := walshChargedRoutes v w
    let rr (i : Fin routes.length) : WalshRectangleAt k :=
      Sum.inl (routes.get i)
    let coeff (i : Fin routes.length) := walshRectangleAtCoefficientWord k (rr i)
    let q (i : Fin routes.length) (_ : Fin n) := coeff i
    let b := 2 * walshRectangleWordWidth (walshHalfLabels k) + 1
    let width := 770 * k + 54
    let vsize := n * (384 * k + 24) + 1
    let usize := (n + 1) * (384 * k + 24) + 1
    BoundedTask
      (fun _ : Fin routes.length =>
        6 * usize + (16 * vsize + n * (16384 * (width * b))))
      (fun _ : Fin routes.length => max (9 * usize)
        (11 * vsize + 16384 * width))
      (fun i => send (coeff i, (words n x, words n a)))
      (fun i => send (words n (walshPieceMultiplyAdd (q i)
        x a))) := by
  intro routes rr coeff q b width vsize usize
  exact walshRectanglePieceDelivery_bounded
    (fun _ : Fin routes.length => k)
    (fun _ : Fin routes.length => n)
    rr (fun _ => x) (fun _ => a) (fun _ => fits)

/-- Turning the finite-index charged updates back into a list reproduces the
charged prefix of `walshRectangleRouteSchedule` occurrence-for-occurrence. -/
theorem walshChargedRoutePieceDeliveries_order {k : ℕ}
    (v w : BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k)) :
    let routes := walshChargedRoutes v w
    (List.ofFn fun i : Fin routes.length => Sum.inl (routes.get i)) =
      (walshRectangleRouteSchedule k v w).take routes.length := by
  intro routes
  simp [walshRectangleRouteSchedule, routes]

/-- At each finite route index the packed update has the proven local
precision against that exact emitted charged coefficient, with the current
destination record allowed as the incoming accumulator. -/
theorem walshChargedRoutePieceDeliveries_accuracy {k n : ℕ}
    (v w : BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k))
    (x a : ℕ → FixedPoint.Record k) :
    let routes := walshChargedRoutes v w
    ∀ i : Fin routes.length, ∀ j : Fin n,
      ‖((walshRectangleAtWeight k (Sum.inl (routes.get i)) : ℝ) : ℂ) *
        FixedPoint.value k (x j) + FixedPoint.value k (a j)‖ ≤ (2 : ℝ)^(24*k) →
      ‖FixedPoint.value k (walshPieceMultiplyAdd
          (fun _ : Fin n => walshRectangleAtCoefficientWord k (Sum.inl (routes.get i)))
          x a j) -
        (((walshRectangleAtWeight k (Sum.inl (routes.get i)) : ℝ) : ℂ) *
          FixedPoint.value k (x j) + FixedPoint.value k (a j))‖ ≤
        1 / (2 : ℝ) ^ (70 * k) := by
  intro routes i j headroom
  exact walshRectanglePieceUpdate_accuracy (Sum.inl (routes.get i)) x a j headroom

#print axioms walshChargedRouteWireRows_decode
#print axioms walshChargedRouteWirePackets_exact
#print axioms walshChargedRouteWireCoefficientOrder
#print axioms walshChargedRoutePieceDeliveries_bounded
#print axioms walshChargedRoutePieceDeliveries_order
#print axioms walshChargedRoutePieceDeliveries_accuracy

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
