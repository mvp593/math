/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLabelControls
import AdaptiveNativeLinearMulTally

/-!
# Compact native label geometry — runtime command for `q` and `J`

`AdaptiveNativeLabelControls` specifies `q = B*N` and `J = R*C` as
*values* (`labelHeaderControls`, `labelStrideTally`) but gives no
bounded command producing them: the tallies are simply written down.
This file gives the checked bounded command.

The command input is exactly the four compact header *factor* tallies
`(B, N, R, C)` — nominal `q` and `J` are **not** supplied.  The command
applies the new sharp leaf `linearMulTally` twice:

* `q = linearMulTally (tally B, tally N) = tally (B*N)`,
* `J = linearMulTally (tally R, tally C) = tally (R*C)`,

priced by `linearMulTime_le` (`≤ 16 * (size input + size output + 1)`
per leaf).  Reindexed along `compactLabelFactors`, the command starts
at `send ((tally B, tally N), (tally R, tally C))` for a
`RectStageInput` and ends at
`send ((labelHeaderControls i).1, labelStrideTally i)`: the exact
bytes `AdaptiveNativeLabelControls` had only specified.

`u = J * S0` and the zero join are deliberately left alone (the parent
integrates those); only `q` and `J` are produced here.
-/

set_option maxHeartbeats 1000000

namespace AdaptiveTape.NativeCompactLabelGeometry

open AdaptiveTape.NativeLabelControls
open AdaptiveTape.NativeLinearMul
open AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

variable {cutoff parameter : ℕ}

/-- The compact header factor tallies of a rectangular stage input:
`((tally B, tally N), (tally R, tally C))` read off its exact geometry
fields.  Nominal `q = B*N` and `J = R*C` are not included. -/
def compactLabelFactors (i : RectStageInput cutoff parameter) :
    (Tally × Tally) × (Tally × Tally) :=
  ((tally i.geometry.batches, tally i.geometry.labels),
    (tally i.geometry.shifts, tally i.geometry.clocks))

/-- The factor fields are the stage's own template/header fields:
labels from `params`, shifts/clocks from `coefficients`; batches is the
`Geometry.live` derived field (`ceil` of width over `N*(R*C)` at
`2^fragment`). -/
theorem compactLabelFactors_eq_fields (i : RectStageInput cutoff parameter) :
    compactLabelFactors i =
      ((tally i.geometry.batches, tally i.params.2.2.2.2.2.1.length),
        (tally i.coefficients.2.2.2.1.length,
          tally i.coefficients.2.2.2.2.length)) := rfl

/-- The two-leaf command on factor tallies: `(q, J)`. -/
def compactLabelPair (h : (Tally × Tally) × (Tally × Tally)) : Tally × Tally :=
  (linearMulTally h.1, linearMulTally h.2)

/-- Value on tally factors: exactly `(tally (B*N), tally (R*C))`. -/
theorem compactLabelPair_tally (B N R C : ℕ) :
    compactLabelPair ((tally B, tally N), (tally R, tally C)) =
      (tally (B * N), tally (R * C)) := by
  simp [compactLabelPair, linearMulTally_tally]

/-- The produced bytes are exactly the specified `q` byte of
`labelHeaderControls` and the specified stride tally `labelStrideTally`
(length `J = R*C`). -/
theorem compactLabelPair_fst (i : RectStageInput cutoff parameter) :
    (compactLabelPair (compactLabelFactors i)).1 =
      (labelHeaderControls i).1 := by
  simp [compactLabelPair, compactLabelFactors, linearMulTally_tally,
    labelHeaderControls]

theorem compactLabelPair_snd (i : RectStageInput cutoff parameter) :
    (compactLabelPair (compactLabelFactors i)).2 =
      labelStrideTally i := by
  simp [compactLabelPair, compactLabelFactors, linearMulTally_tally,
    labelStrideTally, Geometry.stride]

theorem compactLabelPair_eq (i : RectStageInput cutoff parameter) :
    compactLabelPair (compactLabelFactors i) =
      ((labelHeaderControls i).1, labelStrideTally i) := by
  rw [Prod.ext_iff]
  exact ⟨compactLabelPair_fst i, compactLabelPair_snd i⟩

/-- **Price of the two leaves** (the new `linearMulTally` rate applied
to both products): each leaf clock is `≤ 16 * (size leaf input +
size leaf output + 1)`, hence the composed command's leaf part is
linear in the factor sizes plus the materialised `(q, J)` sizes. -/
theorem compactLabelPair_leaf_priced (h : (Tally × Tally) × (Tally × Tally)) :
    linearMulTime h.1 ≤ 16 * (size h.1 + size (linearMulTally h.1) + 1) ∧
    linearMulTime h.2 ≤ 16 * (size h.2 + size (linearMulTally h.2) + 1) :=
  ⟨linearMulTime_le h.1, linearMulTime_le h.2⟩

/-- **The bounded command** (generic header): from `send h` to
`send (compactLabelPair h)`.  Built from the two `linearMulTally`
leaves by `BoundedTask.left` with the untouched factor pair as
spectator, two `BoundedTask.swap`s, and `conform` along `send_prod`. -/
theorem compactLabelPair_bounded :
    ∃ t s, BoundedTask t s (fun h : (Tally × Tally) × (Tally × Tally) => send h)
      (fun h => send (compactLabelPair h)) := by
  -- step 1: multiply the left pair, spectator = right pair
  have step1 := (linearMulTally_bounded.on Prod.fst).left
    (fun h : (Tally × Tally) × (Tally × Tally) => send h.2)
  -- step 2: after swap, multiply the (now left) right pair
  have step2 := (linearMulTally_bounded.on Prod.snd).left
    (fun h : (Tally × Tally) × (Tally × Tally) => send (linearMulTally h.1))
  have hcomb := ((step1.compose
    (BoundedTask.swap (fun h : (Tally × Tally) × (Tally × Tally) =>
        send (linearMulTally h.1)) (fun h => send h.2))).compose
    step2).compose
    (BoundedTask.swap (fun h : (Tally × Tally) × (Tally × Tally) =>
        send (linearMulTally h.2)) (fun h => send (linearMulTally h.1)))
  refine ⟨_, _, hcomb.conform (fun _ => rfl) (fun _ => rfl) (fun h => ?_)
    (fun h => ?_)⟩
  · simp [send_prod]
  · simp [send_prod, compactLabelPair]

/-- **Runtime command for `q` and `J` from a `RectStageInput`**:
reindexing `compactLabelPair_bounded` along `compactLabelFactors`
gives a bounded task from the factor tallies to the exact specified
bytes `(tally q, tally J)` — no nominal `q`/`J` supplied. -/
theorem compactLabel_runtime_bounded (i : RectStageInput cutoff parameter) :
    ∃ t s, BoundedTask t s (fun _ : RectStageInput cutoff parameter =>
        send (compactLabelFactors i))
      (fun _ => send ((labelHeaderControls i).1, labelStrideTally i)) := by
  obtain ⟨t, s, h⟩ := compactLabelPair_bounded
  exact ⟨fun _ => t (compactLabelFactors i), fun _ => s (compactLabelFactors i),
    (h.on (fun _ => compactLabelFactors i)).conform (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => by rw [compactLabelPair_eq])⟩

/-- The same command reindexed over the stage-input index type (the
form the parent composition consumes): input `send (factors i)`,
output the specified `(q, J)` bytes. -/
theorem compactLabel_runtime_bounded_family :
    ∃ t s, BoundedTask t s
      (fun i : RectStageInput cutoff parameter => send (compactLabelFactors i))
      (fun i => send ((labelHeaderControls i).1, labelStrideTally i)) := by
  obtain ⟨t, s, h⟩ := compactLabelPair_bounded
  exact ⟨fun i => t (compactLabelFactors i), fun i => s (compactLabelFactors i),
    (h.on compactLabelFactors).conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun i => by rw [compactLabelPair_eq])⟩

#print axioms compactLabelPair_leaf_priced
#print axioms compactLabelPair_tally
#print axioms compactLabelPair_eq
#print axioms compactLabelPair_bounded
#print axioms compactLabel_runtime_bounded_family

end AdaptiveTape.NativeCompactLabelGeometry
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
