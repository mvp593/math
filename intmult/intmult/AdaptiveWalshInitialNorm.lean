/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFence12k
import AdaptiveWalshPieceNode
import AdaptiveWalshEmittedPrecision
import AdaptiveWalshEmissionError

/-! # Initial-norm transport for the `2^(12k)` fence (Route A, §3)

Discharge of the `InitialNormTransport` residual of
`AdaptiveWalshFence12k` (`AdaptiveTape.Fence12k.InitialNormTransport`):
for the trajectory initial bank at the root seams,

  `initial = fun j => zeroAfter (2^k) (lift (gatherInput (gatherPerm bits) payload)) j.val`

on `Fin m` with `2^k ≤ m`, prove
`‖recordArray initial‖ ≤ ‖recordArray (ι := Fin (2^k)) payload‖`,
hence `‖recordArray initial‖ ≤ 2^(12k)` from the strengthened payload
bound (via `Fence12k.initial_norm_le_of_payload12k`).

## Representations identified

- **Root / payload representation:** `payload : Fin (2^k) → Record k`,
  norm `‖recordArray (ι := Fin (2^k)) payload‖`.
- **Gathered representation:** `gatherInput (gatherPerm bits) payload`
  (`PhysicalWalsh.GatherProgram.gatherInput`, reindexing by
  `(BoxFin.bitAddress (gatherPerm bits)).symm`); norm-preserving by
  `AdaptiveTape.norm_recordArray_gatherInput`
  (`AdaptiveWalshEmittedPrecision`) / `norm_recordArray_gatherInput_perm`
  below (arbitrary permutation form).  The `SavedIdentification` of
  `AdaptiveWalshFence12k` §6 is *not* needed here: it identifies the
  saved bank with a `walshArrayRecords` prefix state, whereas this
  transport only concerns the time-`0` initial bank.  The single
  identification input is the pointwise initial-bank equation above,
  carried explicitly in `InitialNormHyps.init_eq`.
- **Saved / initial representation:** the zero-padded bank
  `fun j : Fin m => zeroAfter (2^k) (lift gathered) j.val`; norm bound by
  `AdaptiveTape.norm_recordArray_zeroAfter` (`AdaptiveWalshPieceNode`,
  stated on `Unit × Fin m`) transported to `Fin m` by
  `norm_recordArray_fin_eq_unitProd` below (the `Unit × Fin m` norm of
  `fun p => y p.2` equals the `Fin m` norm of `y`, by the same
  squared-norm/equivalence argument; `PieceNode.norm_unitProd_eq` is
  `private`, hence reproved here).  Equivalently,
  `AdaptiveTape.EmissionError.norm_recordArray_initial_le` proves the
  `Fin m` statement directly for its `LocalGather` copies, which are
  definitionally identical to the `GatherProgram`/`PhysicalWalsh`
  originals; the arbitrary-permutation theorem below is proved through
  that route as a cross-check, and the `bits` theorem through the
  `PieceNode`/`EmittedPrecision` route actually used at the root seams.

`terminalLane_isometry` (`AdaptiveWalshFreeLiveTransforms`, Horner-film
chain) is not needed: no trajectory step is involved, only the
zero-padding and the gather reindexing at time `0`.

## Residual hypothesis

`InitialNormHyps` packages exactly the two inputs not supplied by the
transport itself: the extent inequality `2^k ≤ m` (at production
parameters `m = Pieces.extent …`, from `Padding.total`, as at the root
seams) and the pointwise identification `init_eq` of the abstract
initial bank with the zero-padded gathered payload.  Modulo those, the
transport is proved unconditionally; for the concrete zero-padded
initial bank no identification hypothesis is needed at all
(`initialNormTransport_zeroAfter_gatherInput`,
`initialNormTransport_zeroAfter_gatherInput_perm`).
-/

namespace AdaptiveTape.Fence12k

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram

open private norm_reindex from OAI.Computability.NearSquareRoot.PhysicalWalshGatherAccuracy

noncomputable section

set_option maxHeartbeats 4000000

/-- The `Fin m` record-array norm equals the `Unit × Fin m` norm of the
constant-in-`Unit` lift.  (Reproof of the `private`
`AdaptiveTape.norm_unitProd_eq` of `AdaptiveWalshPieceNode`, in
`recordArray` form.) -/
theorem norm_recordArray_fin_eq_unitProd {k m : ℕ} (y : Fin m → Record k) :
    ‖recordArray y‖ =
      ‖recordArray (ι := Unit × Fin m) (fun p => y p.2)‖ := by
  apply le_antisymm
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j _
    rfl
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j _
    rfl

/-- Zero-padding (`Fin (2^k)` bank lifted via `lift`, then `zeroAfter`)
to `Fin m`, for `2^k ≤ m`, does not increase the record-array norm:
the `Fin m` form of `AdaptiveTape.norm_recordArray_zeroAfter`. -/
theorem norm_recordArray_zeroAfter_fin {k m : ℕ} (hm : 2 ^ k ≤ m)
    (y : Fin (2 ^ k) → Record k) :
    ‖recordArray (ι := Fin m) (fun j => zeroAfter (2 ^ k) (lift y) j.val)‖ ≤
      ‖recordArray (ι := Fin (2 ^ k)) y‖ := by
  rw [norm_recordArray_fin_eq_unitProd]
  exact AdaptiveTape.norm_recordArray_zeroAfter hm y

/-- Gathering by an arbitrary bit permutation preserves the record-array
norm (arbitrary-permutation form of
`AdaptiveTape.norm_recordArray_gatherInput`). -/
theorem norm_recordArray_gatherInput_perm {k : ℕ} (p : Equiv.Perm (Fin k))
    (payload : Fin (2 ^ k) → Record k) :
    ‖recordArray (ι := Fin (2 ^ k)) (gatherInput p payload)‖ =
      ‖recordArray (ι := Fin (2 ^ k)) payload‖ :=
  norm_reindex (BoxFin.bitAddress p).symm (recordArray payload)

/-- **Initial-norm transport, concrete form (unconditional modulo the
extent inequality).**  The zero-padded gathered payload bank on `Fin m`
satisfies `InitialNormTransport` against the root payload bank on
`Fin (2^k)`: zero-padding preserves (does not increase) the norm, and
gathering is norm-preserving reindexing. -/
theorem initialNormTransport_zeroAfter_gatherInput {k m : ℕ} (hm : 2 ^ k ≤ m)
    (bits : Finset (Fin k)) (payload : Fin (2 ^ k) → Record k) :
    InitialNormTransport
      (fun j : Fin m => zeroAfter (2 ^ k)
        (lift (gatherInput (gatherPerm bits) payload)) j.val)
      payload :=
  ⟨(norm_recordArray_zeroAfter_fin hm
      (gatherInput (gatherPerm bits) payload)).trans_eq
    (AdaptiveTape.norm_recordArray_gatherInput bits payload)⟩

/-- **Initial-norm transport, concrete form, arbitrary permutation.**
Same statement with `gatherInput p` for an arbitrary
`p : Equiv.Perm (Fin k)` in place of `gatherPerm bits`. -/
theorem initialNormTransport_zeroAfter_gatherInput_perm {k m : ℕ}
    (hm : 2 ^ k ≤ m) (p : Equiv.Perm (Fin k))
    (payload : Fin (2 ^ k) → Record k) :
    InitialNormTransport
      (fun j : Fin m => zeroAfter (2 ^ k) (lift (gatherInput p payload)) j.val)
      payload :=
  ⟨(norm_recordArray_zeroAfter_fin hm (gatherInput p payload)).trans_eq
    (norm_recordArray_gatherInput_perm p payload)⟩

/-- Cross-check of the arbitrary-permutation form through the
`Fin m`-native statement `EmissionError.norm_recordArray_initial_le`
(whose `LocalGather` copies are definitionally the
`GatherProgram`/`PhysicalWalsh` originals used here). -/
theorem initialNormTransport_zeroAfter_gatherInput_perm_via_emissionError
    {k m : ℕ} (hm : 2 ^ k ≤ m) (p : Equiv.Perm (Fin k))
    (payload : Fin (2 ^ k) → Record k) :
    InitialNormTransport
      (fun j : Fin m => zeroAfter (2 ^ k) (lift (gatherInput p payload)) j.val)
      payload :=
  ⟨EmissionError.norm_recordArray_initial_le hm p payload⟩

/-- **Hypotheses for the initial-norm transport of an abstract initial
bank.**  Exactly the two inputs the transport itself does not supply:

- `le_extent`: `2^k ≤ m` (at production parameters obtained from
  `Padding.total` for `m = Pieces.extent …`, as at the root seams);
- `init_eq`: the pointwise identification of the abstract initial bank
  with the zero-padded gathered payload — the same hypothesis shape as
  the `hinit` arguments of `walshPieceNode_trajectory_error_eventual` /
  `walshPieceNode_oddFinish_error_eventual`.

`SavedIdentification` is not among the inputs: it is needed only to
pass from the transported initial bound to a saved prefix bank
(`fence_saved_i`), not for the transport at time `0`. -/
structure InitialNormHyps {k m : ℕ} (bits : Finset (Fin k))
    (initial : Fin m → Record k) (payload : Fin (2 ^ k) → Record k) where
  le_extent : 2 ^ k ≤ m
  init_eq : ∀ j : Fin m, initial j =
    zeroAfter (2 ^ k) (lift (gatherInput (gatherPerm bits) payload)) j.val

/-- **Initial-norm transport modulo `InitialNormHyps`.**  Transporting
the concrete zero-padded gathered bank along `init_eq` gives
`InitialNormTransport initial payload` for the abstract initial bank,
in exactly `AdaptiveWalshFence12k`'s vocabulary. -/
theorem initialNormTransport_of_hyps {k m : ℕ} {bits : Finset (Fin k)}
    {initial : Fin m → Record k} {payload : Fin (2 ^ k) → Record k}
    (h : InitialNormHyps bits initial payload) :
    InitialNormTransport initial payload := by
  have heq : initial =
      fun j : Fin m => zeroAfter (2 ^ k)
        (lift (gatherInput (gatherPerm bits) payload)) j.val :=
    funext h.init_eq
  exact heq ▸ initialNormTransport_zeroAfter_gatherInput h.le_extent bits payload

/-- Transport plus the strengthened payload bound: under
`InitialNormHyps`, `‖recordArray payload‖ ≤ 2^(12k)` gives the `12k`
bound on the (abstract) trajectory initial bank — the antecedent shape
consumed by `fence_saved_of_payload12k` / `fence_saved_i`. -/
theorem initial_norm_le_2pow12k_of_hyps {k m : ℕ} {bits : Finset (Fin k)}
    {initial : Fin m → Record k} {payload : Fin (2 ^ k) → Record k}
    (h : InitialNormHyps bits initial payload)
    (hpayload12k : ‖recordArray (ι := Fin (2 ^ k)) payload‖ ≤ (2 : ℝ) ^ (12 * k)) :
    ‖recordArray initial‖ ≤ (2 : ℝ) ^ (12 * k) :=
  initial_norm_le_of_payload12k (initialNormTransport_of_hyps h) hpayload12k

/-- Concrete-form corollary: for the zero-padded gathered initial bank
itself, the payload `12k` bound transports directly, with no
identification hypothesis. -/
theorem initial_norm_le_2pow12k_zeroAfter_gatherInput {k m : ℕ}
    (hm : 2 ^ k ≤ m) (bits : Finset (Fin k)) (payload : Fin (2 ^ k) → Record k)
    (hpayload12k : ‖recordArray (ι := Fin (2 ^ k)) payload‖ ≤ (2 : ℝ) ^ (12 * k)) :
    ‖recordArray (ι := Fin m) (fun j : Fin m => zeroAfter (2 ^ k)
      (lift (gatherInput (gatherPerm bits) payload)) j.val)‖ ≤
      (2 : ℝ) ^ (12 * k) :=
  initial_norm_le_of_payload12k
    (initialNormTransport_zeroAfter_gatherInput hm bits payload) hpayload12k

#print axioms norm_recordArray_fin_eq_unitProd
#print axioms norm_recordArray_zeroAfter_fin
#print axioms norm_recordArray_gatherInput_perm
#print axioms initialNormTransport_zeroAfter_gatherInput
#print axioms initialNormTransport_zeroAfter_gatherInput_perm
#print axioms initialNormTransport_zeroAfter_gatherInput_perm_via_emissionError
#print axioms initialNormTransport_of_hyps
#print axioms initial_norm_le_2pow12k_of_hyps
#print axioms initial_norm_le_2pow12k_zeroAfter_gatherInput

end

end AdaptiveTape.Fence12k
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
