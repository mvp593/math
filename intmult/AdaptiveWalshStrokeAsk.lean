/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChosenCircuit
import AdaptiveWalshAstraWeightedPrepare

/-! Route-ask order conversion for the chosen circuit (chapters 03-05).

`Circuit.ask` is `(wire, words x, words px)`, whereas the weighted
preparation `prepare` consumes `pair px x = (wire, words px, words x)`.
The conversion is the triple swap `(a,b,c) ↦ (a,c,b)`, an `Easy`
function; here it is recorded as a `BoundedTask` on the actual
chosen-circuit ask family (wire bounded by `WireReady` through
`Minted.sizes`, both rows by `words_le`), and then precomposed with
`prepare` so the result feeds both pair legs (`checkPX`/`checkX`)
through `pairInput px x`.  All parents, wirings, banks and clocks vary. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeAsk
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open AdaptiveTape.SharedExecution.VisitSplice WalshGeneratedPhysical Filter
open AdaptiveTape.SharedExecution.AstraWeighted
open AdaptiveTape.SharedExecution.AstraPredict
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {I : Type} {cut : ℕ} (P : I → Parent)
  (W : (i : I) → Wiring (P i)) (X : (i : I) → (P i).Bank)

/-- The actual chosen-circuit ask, in `(wire, x, px)` order. -/
def circuitAsk {J : Type} (Q : J → Parent) (V : (j : J) → Wiring (Q j))
    (Y : (j : J) → (Q j).Bank) (j : J) : Route.Path.CheckInput :=
  ((V j).circuit (Y j)).ask (Y j)

/-- Flipping the two rows of the ask gives exactly `pair px x`, the
input order of weighted preparation.  (Both wires are
`Header.wire (A p.k) p.s`.) -/
theorem flip_ask (i : I) :
    ((circuitAsk P W X i).1, (circuitAsk P W X i).2.2, (circuitAsk P W X i).2.1) =
      pair ((W i).forecast (X i)) (X i) := rfl

/-- Size of the actual ask input, in volume units. -/
theorem ask_size (m : Minted cut) (hP : ∀ i, WireReady cut (P i)) (i : I) : size (circuitAsk P W X i) ≤ 3 * (P i).volume + 2 := by
  have hw := (m.sizes _ (hP i)).1
  have hx := (P i).words_le (X i)
  have hp := (P i).words_le ((W i).forecast (X i))
  have hweq : Mint.wire (P i) = wire (P i) := rfl
  have he : size (circuitAsk P W X i) = size (Mint.wire (P i)) +
      (size ((P i).words (X i)) + size ((P i).words ((W i).forecast (X i))) + 1) + 1 := rfl
  rw [hweq] at he
  omega

/-- The flip is a bounded task on the actual ask family, at volume clocks. -/
theorem ask_to_pair (m : Minted cut) (hP : ∀ i, WireReady cut (P i)) :
    BoundedTask (fun i => (P i).volume) (fun i => (P i).volume)
      (fun i => send (circuitAsk P W X i))
      (fun i => send (pair ((W i).forecast (X i)) (X i))) := by
  have hf : Easy (fun z : Route.Path.CheckInput => (z.1, z.2.2, z.2.1)) := by fun_prop
  have run := (BoundedTask.of_time hf).on (circuitAsk P W X)
  refine (run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg send (flip_ask P W X i))).bound 8 8 ?_ ?_ <;> intro i
  · have hs := ask_size P W X m hP i
    have hv := (vol_dims (P i)).2.1
    change size (circuitAsk P W X i) + 1 ≤ _
    omega
  · have hs := ask_size P W X m hP i
    have hv := (vol_dims (P i)).2.1
    change size (circuitAsk P W X i) + size (circuitAsk P W X i) + 1 ≤ _
    omega

/-- Precomposition: from the actual chosen-circuit ask (in
`(wire, x, px)` order) directly to the weighted preparation output
`pairInput px x` with the saved wire, at the preparation clocks up to
the constant factor from the flip. -/
theorem ask_prepare (m : Minted cut) (hP : ∀ i, WireReady cut (P i)) (hlog : ∀ i, 4076863488 ≤ Nat.clog 2 (2 + (P i).k)) :
    ∃ z : SweepRate,
      BoundedTask (fun i => routePrice (P i) + (z.budget (P i)).1)
        (fun i => (P i).volume + (z.budget (P i)).2)
        (fun i => send (circuitAsk P W X i))
        (fun i => send (pairInput ((W i).forecast (X i)) (X i), wire (P i))) := by
  obtain ⟨z, prep⟩ := prepare m P hP (fun i => (W i).forecast (X i)) X hlog
  refine ⟨z, ?_⟩
  have flip := ask_to_pair P W X m hP
  refine ((flip.compose prep).bound 16 16 ?_ ?_) <;> intro i
  · have hs := ask_size P W X m hP i
    have hv := (vol_dims (P i)).2.1
    have hr := (seed_controls (P i)).2.2.2
    change (P i).volume + (routePrice (P i) + (z.budget (P i)).1) + 1 ≤ _
    omega
  · have hs := ask_size P W X m hP i
    have hv := (vol_dims (P i)).2.1
    change max ((P i).volume) ((P i).volume + (z.budget (P i)).2) + 1 ≤ _
    omega

#print axioms flip_ask
#print axioms ask_size
#print axioms ask_to_pair
#print axioms ask_prepare
end
end AdaptiveTape.NativeSite.AstraMint.StrokeAsk
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
