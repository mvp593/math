/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPairedFold
import AdaptiveWalshRowScale

/-! # The paired consume: both components at one address, as one bounded step

`AdaptiveWalshPairedFold` proved *what* the two-leg unit is (`walshRowPairOut`) and that it is
exactly the committed mark on the packet's columns.  This file makes it a **`BoundedTask`**: the
per-address `consume` step of the row fold, with both record programs run at the *same* address.

## The recipe (the same one `walshRowRecordConsume_bounded` uses)

For one address column `q.1`, the parked setup `q.2.1` and the running row `q.2.2`:

1. **prep** (`Easy`, time `size q`, space `2 * size q`): build *both* legs' program inputs from
   the parked setup and the column — `walshRowRecordValue` at `q.1` and at `q.1.map Prod.swap`.
   Both inputs carry the *same* generated header (it is a function of the numeral and the sign
   word only) and the two conversions are the two words of the same cells
   (`walshColumnBankAt_swap`), not two decoders.
2. **real leg** (`boundedTask_left`): run the verified record program on the `.1` input,
   parking the `.2` input and the frame.
3. **permutation** (`Easy`, time/space `size`): move the `.2` input to the front, parking the
   real cell and the frame.  This is the one structural move the step needs (`BoundedTask` has
   `.left` but no `.right`), and it is one linear pass.
4. **imaginary leg** (`boundedTask_left`): run the verified record program on the `.2` input.
5. **finish** (`Easy`): emit `walshPairedMark` of the two cells, prepended to the running row.

Both record programs are charged **separately** (`walshPairLegTime`, `walshPairLegSpace`), and
the three linear passes are charged at their own `size`.  The pairing itself is the structural
`walshPairedMark` of the previous file: `(qR.1, qI.1)`.

## The one term that is not proportional to the address

`walshPairConsumeTime` contains `size (walshRowRecordOut …, (q.2.1, q.2.2))` — the *frame*
containing the running row.  The step re-forms that frame once for the permutation and once for
the emission, so a fold over `M` columns that copies the accumulator at every column pays
`Θ(M² · (384k+24))`, not `O(M · S(k))`.  This is inherited, not introduced, by the paired step:
`walshRowRecordConsume_bounded` has exactly the same frame term.  See §4 for the honest
statement of the partial-row volume; this file does **not** dress it up.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.IntegerMultiplication.Grid
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshContext
open private packedBank from AdaptiveWalshMomentSweep
open private markSlice marked_size from AdaptiveWalshMomentFold
open private asRecord fromRecord record_roundtrip from AdaptiveWalshMomentPacket
open TapeDeck
open scoped BigOperators

/-! ## 1. The named costs of the two legs

The fold's time formula must be readable, so the two legs' budgets are named once, in the exact
shape `walshLiveRecord_bounded` produces them. -/

/-- The step's index: one address column, the parked setup, and the running row. -/
abbrev WalshPairStep : Type := WalshMomentSlice × (WalshLiveProgramInput × WalshMomentSlice)

/-- The real leg's live instance at one address. -/
def walshPairInstR (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) (den : Word)
    (col : WalshMomentSlice) : WalshLiveProgramInput :=
  walshAddressColumnInstance sign d l den col

/-- The imaginary leg's instance at the **same** address: the column read on its other word. -/
def walshPairInstI (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) (den : Word)
    (col : WalshMomentSlice) : WalshLiveProgramInput :=
  walshAddressColumnInstance sign d l den (col.map Prod.swap)

/-- The record program's own input *value* at an instance: the generated header paired with the
instance's plan, the bit and the bank.  (`walshLiveHeader` regenerates the header from the key,
so this is *not* the instance itself.) -/
def walshPairLegVal (inst : WalshLiveProgramInput) :=
  (walshLiveHeader inst, inst.2)

/-- The record program's own input tree at an instance. -/
def walshPairLegIn (inst : WalshLiveProgramInput) : Tree :=
  send (walshPairLegVal inst)

/-- One leg's record-program budget: the live program's own polynomial, its input frame, and the
record assembly's charge. -/
def walshPairLegTime (C e k : ℕ) (inst : WalshLiveProgramInput) : ℕ :=
  C * (walshLivePhase inst + 1) ^ e + size (walshLiveProgram inst) + walshLiveRecordCharge k inst

/-- One leg's record-program space peak. -/
def walshPairLegSpace (C e k : ℕ) (inst : WalshLiveProgramInput) : ℕ :=
  max (size (walshLiveHeader inst, inst.2) + C * (walshLivePhase inst + 1) ^ e)
    (2 * size (walshLiveProgram inst) + walshLiveRecordCharge k inst)

/-- **The paired consume's time**: prep, the real leg, the frame permutation, the imaginary leg,
and the paired emission — each charged exactly once, in the order they run. -/
def walshPairConsumeTime (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (q : WalshPairStep) : ℕ :=
  size q + walshPairLegTime C e k (walshPairInstR k sign d l den q.1)
    + size (walshRowRecordOut sign d l den q.1,
        (walshPairLegVal (walshPairInstI k sign d l den q.1), q.2))
    + walshPairLegTime C e k (walshPairInstI k sign d l den q.1)
    + size (walshRowRecordOut sign d l den (q.1.map Prod.swap),
        (walshRowRecordOut sign d l den q.1, q.2))

/-- **The paired consume's space**, as the sum of the five stages' own peaks (an upper bound of
the composition's nested `max`, so the fold can reason about it linearly): the prep frame, the
real leg's peak with the `.2` input parked, the permutation, the imaginary leg's peak with the
real cell parked, and the emission. -/
def walshPairConsumeSpace (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (q : WalshPairStep) : ℕ :=
  (size q + size q) +
    (walshPairLegSpace C e k (walshPairInstR k sign d l den q.1) +
      (Tree.fork (walshPairLegIn (walshPairInstI k sign d l den q.1)) (send q.2)).count) +
    (2 * size (walshRowRecordOut sign d l den q.1,
      (walshPairLegVal (walshPairInstI k sign d l den q.1), q.2))) +
    (walshPairLegSpace C e k (walshPairInstI k sign d l den q.1) +
      (Tree.fork (send (walshRowRecordOut sign d l den q.1)) (send q.2)).count) +
    (2 * size (walshRowRecordOut sign d l den (q.1.map Prod.swap),
      (walshRowRecordOut sign d l den q.1, q.2)))

/-! ## 2. The prep stage, isolated

The prep value carries **both** legs' program frames *and* the running row, so the `Codec`
instance search for its `Easy` witness walks a deeper product than the single-leg prep of
`walshRowRecordConsume_bounded` and needs more than the default instance budget.  The option is
scoped to this one statement so that the (much more expensive) definitional checks of the
composition keep the default budget. -/

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
/-- **Both legs' program frames, from the one parked setup.**  The `.1` conversion of the column
and the `.2` conversion of the *same* cells, plus the frame. -/
theorem walshPairPrep_easy (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) :
    Easy (fun q : WalshPairStep =>
      (walshRowRecordValue sign d l den q.1,
        (walshRowRecordValue sign d l den (q.1.map Prod.swap), q.2))) := by
  have hvalR : Easy (fun col : WalshMomentSlice => walshRowRecordValue sign d l den col) :=
    walshRowRecordValue_easy sign d l den
  have hswap : Easy (fun col : WalshMomentSlice => col.map Prod.swap) :=
    (Easy.snd.pair Easy.fst).mapping
  have hvalI : Easy (fun col : WalshMomentSlice =>
      walshRowRecordValue sign d l den (col.map Prod.swap)) :=
    hswap.compose hvalR
  have hfst : Easy (fun q : WalshPairStep => q.1) := by fun_prop
  have hsnd : Easy (fun q : WalshPairStep => q.2) := by fun_prop
  exact (hfst.compose hvalR).pair ((hfst.compose hvalI).pair hsnd)

/-! ## 3. The bounded paired consume -/

/-- **The two-leg unit as one bounded step.**  Input: the column, the parked setup and the
running row.  Output: the parked setup and the row with **one** paired cell prepended, whose
real component is the `.1` leg's record and whose imaginary component the `.2` leg's. -/
theorem walshRowPairConsume_bounded (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) :
    ∃ C e : ℕ, BoundedTask (walshPairConsumeTime C e sign d l den)
      (walshPairConsumeSpace C e sign d l den)
      (fun q : WalshPairStep => send q)
      (fun q => send (q.2.1, walshRowPairOut sign d l den q.1 :: q.2.2)) := by
  obtain ⟨C, e, rec⟩ := walshLiveRecord_bounded k
  refine ⟨C, e, ?_⟩
  -- the two legs, each the verified record program at its own instance
  have legR : BoundedTask
      (fun q : WalshPairStep =>
        C * (walshLivePhase (walshPairInstR k sign d l den q.1) + 1) ^ e +
          size (walshLiveProgram (walshPairInstR k sign d l den q.1)) +
          walshLiveRecordCharge k (walshPairInstR k sign d l den q.1))
      (fun q => max
        (size (walshLiveHeader (walshPairInstR k sign d l den q.1),
            (walshPairInstR k sign d l den q.1).2) +
          C * (walshLivePhase (walshPairInstR k sign d l den q.1) + 1) ^ e)
        (2 * size (walshLiveProgram (walshPairInstR k sign d l den q.1)) +
          walshLiveRecordCharge k (walshPairInstR k sign d l den q.1)))
      (fun q => walshPairLegIn (walshPairInstR k sign d l den q.1))
      (fun q => send (walshRowRecordOut sign d l den q.1)) :=
    rec.on (fun q : WalshPairStep => walshPairInstR k sign d l den q.1)
  have legI : BoundedTask
      (fun q : WalshPairStep =>
        C * (walshLivePhase (walshPairInstI k sign d l den q.1) + 1) ^ e +
          size (walshLiveProgram (walshPairInstI k sign d l den q.1)) +
          walshLiveRecordCharge k (walshPairInstI k sign d l den q.1))
      (fun q => max
        (size (walshLiveHeader (walshPairInstI k sign d l den q.1),
            (walshPairInstI k sign d l den q.1).2) +
          C * (walshLivePhase (walshPairInstI k sign d l den q.1) + 1) ^ e)
        (2 * size (walshLiveProgram (walshPairInstI k sign d l den q.1)) +
          walshLiveRecordCharge k (walshPairInstI k sign d l den q.1)))
      (fun q => walshPairLegIn (walshPairInstI k sign d l den q.1))
      (fun q => send (walshRowRecordOut sign d l den (q.1.map Prod.swap))) :=
    rec.on (fun q : WalshPairStep => walshPairInstI k sign d l den q.1)
  -- stage 1: both legs' program inputs, from the one parked setup
  have prepEasy := walshPairPrep_easy k sign d l den
  have prepB : BoundedTask (fun q : WalshPairStep => size q) (fun q => size q + size q)
      (fun q => send q)
      (fun q => Tree.fork (walshPairLegIn (walshPairInstR k sign d l den q.1))
        (Tree.fork (walshPairLegIn (walshPairInstI k sign d l den q.1)) (send q.2))) :=
    (BoundedTask.of_time prepEasy).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun q => by
        change Tree.fork (walshRowRecordInput sign d l den q.1)
            (Tree.fork (walshRowRecordInput sign d l den (q.1.map Prod.swap)) (send q.2)) =
          Tree.fork (send (walshLiveHeader (walshPairInstR k sign d l den q.1),
              (walshPairInstR k sign d l den q.1).2))
            (Tree.fork (send (walshLiveHeader (walshPairInstI k sign d l den q.1),
              (walshPairInstI k sign d l den q.1).2)) (send q.2))
        rw [walshRowRecordInput_eq sign d l den q.1,
          walshRowRecordInput_eq sign d l den (q.1.map Prod.swap)]
        rfl)
  -- stage 2: the real leg, with the imaginary input and the frame parked
  have leftR := boundedTask_left legR
    (fun q : WalshPairStep => Tree.fork (walshPairLegIn (walshPairInstI k sign d l den q.1))
      (send q.2))
  -- stage 3: the frame permutation (the one structural move: `.left` has no `.right`)
  have permEasy (Y : Type) [Codec Y] : Easy (fun z : Dusk.Pair ×
      (Y × (WalshLiveProgramInput × WalshMomentSlice)) => (z.2.1, (z.1, z.2.2))) := by fun_prop
  have permB : BoundedTask
      (fun q : WalshPairStep => size (walshRowRecordOut sign d l den q.1,
        (walshPairLegVal (walshPairInstI k sign d l den q.1), q.2)))
      (fun q => size (walshRowRecordOut sign d l den q.1,
          (walshPairLegVal (walshPairInstI k sign d l den q.1), q.2)) +
        size (walshRowRecordOut sign d l den q.1,
          (walshPairLegVal (walshPairInstI k sign d l den q.1), q.2)))
      (fun q => send (walshRowRecordOut sign d l den q.1,
        (walshPairLegVal (walshPairInstI k sign d l den q.1), q.2)))
      (fun q => send (walshPairLegVal (walshPairInstI k sign d l den q.1),
        (walshRowRecordOut sign d l den q.1, q.2))) :=
    (BoundedTask.of_time (permEasy _)).on (fun q : WalshPairStep =>
      (walshRowRecordOut sign d l den q.1,
        (walshPairLegVal (walshPairInstI k sign d l den q.1), q.2)))
  -- stage 4: the imaginary leg, with the real cell and the frame parked
  have leftI := boundedTask_left legI
    (fun q : WalshPairStep => Tree.fork (send (walshRowRecordOut sign d l den q.1)) (send q.2))
  -- stage 5: the paired emission
  have hz : Easy (fun z : Dusk.Pair ×
      (Dusk.Pair × (WalshLiveProgramInput × WalshMomentSlice)) => (z.2.1, z.1)) := by fun_prop
  have pairEasy : Easy (fun z : Dusk.Pair ×
      (Dusk.Pair × (WalshLiveProgramInput × WalshMomentSlice)) =>
      walshPairedMark z.2.1 z.1) :=
    hz.compose walshPairedMark_easy
  have hframe : Easy (fun z : Dusk.Pair ×
      (Dusk.Pair × (WalshLiveProgramInput × WalshMomentSlice)) => (z.2.2.1, z.2.2.2)) := by fun_prop
  have consEasy : Easy (fun w : Dusk.Pair × (WalshLiveProgramInput × WalshMomentSlice) =>
      (w.2.1, w.1 :: w.2.2)) := by fun_prop
  have finEasy : Easy (fun z : Dusk.Pair ×
      (Dusk.Pair × (WalshLiveProgramInput × WalshMomentSlice)) =>
      (z.2.2.1, walshPairedMark z.2.1 z.1 :: z.2.2.2)) :=
    (pairEasy.pair hframe).compose consEasy
  have finB : BoundedTask
      (fun q : WalshPairStep => size (walshRowRecordOut sign d l den (q.1.map Prod.swap),
        (walshRowRecordOut sign d l den q.1, q.2)))
      (fun q => size (walshRowRecordOut sign d l den (q.1.map Prod.swap),
          (walshRowRecordOut sign d l den q.1, q.2)) +
        size (walshRowRecordOut sign d l den (q.1.map Prod.swap),
          (walshRowRecordOut sign d l den q.1, q.2)))
      (fun q => send (walshRowRecordOut sign d l den (q.1.map Prod.swap),
        (walshRowRecordOut sign d l den q.1, q.2)))
      (fun q => send (q.2.1, walshPairedMark (walshRowRecordOut sign d l den q.1)
        (walshRowRecordOut sign d l den (q.1.map Prod.swap)) :: q.2.2)) :=
    (BoundedTask.of_time finEasy).on (fun q : WalshPairStep =>
      (walshRowRecordOut sign d l den (q.1.map Prod.swap),
        (walshRowRecordOut sign d l den q.1, q.2)))
  refine ((((prepB.compose leftR).compose permB).compose leftI).compose finB).mono
    (fun q => ?_) (fun q => ?_)
  · dsimp only [walshPairConsumeTime, walshPairLegTime, walshPairInstR, walshPairInstI]
    omega
  · dsimp only [walshPairConsumeSpace, walshPairLegSpace, walshPairLegVal, walshPairLegIn,
      walshPairInstR, walshPairInstI]
    omega

/-! ## 4. The honest cost of the running row

The step above is honest about its frame: `walshPairConsumeTime` contains `size (…, (q.2.1,
q.2.2))` twice — once for the permutation of the frame and once to re-form it for the emission —
and `q.2.2` is the **running row**.  So at column `j` of a row of `M` addresses the step pays at
least `2 * size acc_j`, and `size acc_j = j * (384k+24) + 1` for a row of `j` marks
(`marked_size`).  Summed over the row this is

  `Σ_{j<M} 2 * (j * (384k+24) + 1) = M.choose 2 * (2 * (384k+24)) + 2 * M`,

i.e. **`Θ(M² · (384k+24))`** in this implementation, *not* `O(M · S(k))`.

Two honest qualifications, which is why the statement below is what it is.

* This is the charge of **this** step as defined — an upper bound *satisfied* by the program.  It is
  **not** a lower bound over all programs that produce the same emitted row: such a bound would
  have to be proved for every possible program, and nothing here does that.
* It is inherited, not introduced here: the single-leg step `walshRowRecordConsume_bounded` has the
  same frame term, so the committed row program `walshRowPacket_boundedAt` already carries it.

Where the copy comes from, precisely: `walshPairConsumeTime_eq_cell` factors the accumulator out of
the step as the single term `3 * size q.2.2`; everything else is `walshPairCellTime`, which depends
only on the column and the parked instance.  The `3` is one copy for the step's own input frame
plus one per emission stage.

**How to avoid it** (an ABI choice, not a proof trick).  Two routes, both outside
`sharedInterpolationFold_bounded`, whose `consume` step is `Node × (D × A) → D × A` on *values* and
therefore re-encodes `A` at every column:

1. **run the bounded cell per element** — feed each column as its own one-element forest so the
   cell's charge is `walshPairCellTime` with no accumulator, and emit its cell straight out;
2. **park the already-produced output as a deck suffix** — push each produced mark onto the tape's
   own stack (`pile`, which the deck already has) instead of consing it into a value.

Either way the row pays `Σ_{c ∈ row} walshPairCellTime c i`, linear in the address count.  Until
one of them is built, the honest cost of the committed row program is quadratic, and the two facts
below are what a consumer must not paper over. -/

/-- **The accumulator enters the step's time in exactly one place.**  The step's time is the
accumulator-free cell charge of the column plus `3` copies of the running row (`1` for the step's
input frame, `1` per emission stage); see `walshPairConsumeTime_eq_cell`. -/
def walshPairCellTime (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (q : WalshPairStep) : ℕ :=
  size q.1 + 3 * size q.2.1 + 8
    + walshPairLegTime C e k (walshPairInstR k sign d l den q.1)
    + (size (walshRowRecordOut sign d l den q.1)
        + size (walshPairLegVal (walshPairInstI k sign d l den q.1)))
    + walshPairLegTime C e k (walshPairInstI k sign d l den q.1)
    + (size (walshRowRecordOut sign d l den (q.1.map Prod.swap))
        + size (walshRowRecordOut sign d l den q.1))

theorem walshPairConsumeTime_eq_cell (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (q : WalshPairStep) :
    walshPairConsumeTime C e sign d l den q
      = walshPairCellTime C e sign d l den q + 3 * size q.2.2 := by
  rw [walshPairConsumeTime, walshPairCellTime]
  have hA : size (walshRowRecordOut sign d l den q.1,
      (walshPairLegVal (walshPairInstI k sign d l den q.1), q.2))
      = size (walshRowRecordOut sign d l den q.1)
        + size (walshPairLegVal (walshPairInstI k sign d l den q.1)) + size q.2 + 2 := by
    simp only [size_prod]
    omega
  have hB : size (walshRowRecordOut sign d l den (q.1.map Prod.swap),
      (walshRowRecordOut sign d l den q.1, q.2))
      = size (walshRowRecordOut sign d l den (q.1.map Prod.swap))
        + size (walshRowRecordOut sign d l den q.1) + size q.2 + 2 := by
    simp only [size_prod]
    omega
  rw [hA, hB]
  simp only [size_prod]
  omega

/-- **The accumulator-free charge is uniform in the accumulator**: the cell charge of the same
column under the same parked instance is the same whatever row the run happened to be carrying.
This is the statement that lets a per-element (or deck-suffix) implementation pay `O(M · S(k))`
rather than `O(M²)`. -/
theorem walshPairCellTime_indep (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (c : WalshMomentSlice) (i : WalshLiveProgramInput)
    (acc acc' : WalshMomentSlice) :
    walshPairCellTime C e sign d l den (c, (i, acc))
      = walshPairCellTime C e sign d l den (c, (i, acc')) := rfl

/-- **The step really pays the running row.**  Whatever else it charges, the paired consume is at
least the three frame copies of the accumulator. -/
theorem walshPairConsumeTime_frame_le (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (q : WalshPairStep) :
    2 * size q.2.2 ≤ walshPairConsumeTime C e sign d l den q := by
  simp only [walshPairConsumeTime, size_prod]
  omega

/-- **The frame volume over a row of `M` addresses, exactly.**  At column `j` the accumulator
holds `j` marks of `384k+24` symbols (`marked_size`), and the step copies it (at least) twice, so
the total frame charge is `M.choose 2 * (2 * (384k+24)) + 2M` — quadratic in `M`. -/
theorem walshPairFrameVolume (k M : ℕ) :
    (Finset.range M).sum (fun j => 2 * (j * (384 * k + 24) + 1))
      = M.choose 2 * (2 * (384 * k + 24)) + 2 * M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [Nat.succ_eq_add_one]
    ring

/-- The quadratic part of the frame volume, isolated: a row of `M` addresses pays at least
`M.choose 2 * 2 * (384k+24)` symbols in frame copies alone.  (`2 * M.choose 2 = M * (M - 1)`, which
is why this term grows quadratically in the address count and cannot be charged to a per-address
`O(S(k))` unit in *this* state representation.) -/
theorem walshPairFrameVolume_ge (k M : ℕ) :
    M.choose 2 * (2 * (384 * k + 24)) ≤
      (Finset.range M).sum (fun j => 2 * (j * (384 * k + 24) + 1)) := by
  rw [walshPairFrameVolume]
  omega

#print axioms walshPairConsumeTime_eq_cell
#print axioms walshPairCellTime_indep
#print axioms walshPairConsumeTime_frame_le
#print axioms walshPairFrameVolume
#print axioms walshPairFrameVolume_ge

/-! ## 5. The paired row as one fold: exact content and order

The accumulator the fold of section 6 needs is `walshPairRowAcc`: one two-leg cell per visited
column, prepended.  Its **content** is not extra work: `walshPairRowAcc_reverse` says reversing it
gives the columns' own paired cells in ascending address order, so at
`cols = walshRowBank a W width x` the traversal's output *is* the guarded
`walshPairedRowMarks a W s width x sign d l` entry for entry (`walshPairRowBank_marks`, via the seam
`walshPairedRow_pairOut`), and `walshPairRowAcc_size` is the exact symbol count of that row. -/

/-- The paired row accumulator: one two-leg cell per visited column, prepended. -/
def walshPairRowAcc {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) (den : Word)
    (cols : List WalshMomentSlice) (acc : WalshMomentSlice) : WalshMomentSlice :=
  cols.foldl (fun acc c => walshRowPairOut sign d l den c :: acc) acc

theorem walshPairRowAcc_nil {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (acc : WalshMomentSlice) : walshPairRowAcc sign d l den [] acc = acc := rfl

theorem walshPairRowAcc_cons {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (c : WalshMomentSlice) (cs : List WalshMomentSlice) (acc : WalshMomentSlice) :
    walshPairRowAcc sign d l den (c :: cs) acc
      = walshPairRowAcc sign d l den cs (walshRowPairOut sign d l den c :: acc) := rfl

/-- **The accumulator reversed is the columns' paired cells in ascending order.**  This is what
makes the traversal's output the emitted row itself, not a re-derivation of it. -/
theorem walshPairRowAcc_reverse {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (cols : List WalshMomentSlice) (acc : WalshMomentSlice) :
    (walshPairRowAcc sign d l den cols acc).reverse
      = acc.reverse ++ cols.map (walshRowPairOut sign d l den) := by
  induction cols generalizing acc with
  | nil => simp [walshPairRowAcc]
  | cons c cs ih =>
    rw [walshPairRowAcc_cons, ih, List.map_cons, List.reverse_cons, List.append_assoc]
    rfl

/-- The same, from `[]`: reversing the traversal's output is exactly the map of the columns. -/
theorem walshPairRowAcc_ofFn {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) {n : ℕ} (f : Fin n → WalshMomentSlice) :
    (walshPairRowAcc sign d l den (List.ofFn f) []).reverse
      = List.ofFn (fun i => walshRowPairOut sign d l den (f i)) := by
  rw [walshPairRowAcc_reverse, List.map_ofFn]
  rfl

/-- **The exact symbol count of the paired row.**  Each cell is a full record (`384k+23`), so with
its tree tag the row of `j` addresses measures `j * (384k+24) + 1`. -/
theorem walshPairRowAcc_size {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (cols : List WalshMomentSlice) (acc : WalshMomentSlice)
    (hsz : ∀ c ∈ cols, size (walshRowPairOut sign d l den c) = 384 * k + 23) :
    size (walshPairRowAcc sign d l den cols acc)
      = size acc + cols.length * (384 * k + 24) := by
  induction cols generalizing acc with
  | nil => simp [walshPairRowAcc]
  | cons c cs ih =>
    have hc : size (walshRowPairOut sign d l den c) = 384 * k + 23 := hsz c (by simp)
    have hih := ih (walshRowPairOut sign d l den c :: acc) (fun d hd => hsz d (by simp [hd]))
    rw [walshPairRowAcc_cons, hih, List.length_cons, size_cons, hc, Nat.add_mul, one_mul]
    omega

/-- **The traversal's output, on the packet's own columns, is the guarded emitted row.**  Under the
legs' own guards the reversed accumulator of the address bank is `walshPairedRowMarks`, entry for
entry, in ascending order. -/
theorem walshPairRowBank_marks {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (hdenR : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hfitR : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hdenI : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l).2.2)
    (hfitI : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l).2.2) :
    (walshPairRowAcc sign d l (walshAddressDenominator k) (walshRowBank a W width x) []).reverse
      = walshPairedRowMarks a W s width x sign d l := by
  rw [walshPairedRow_pairOut sign d l width x hdenR hfitR hdenI hfitI]
  exact walshPairRowAcc_ofFn sign d l (walshAddressDenominator k)
    (fun c => walshAddressBankMarks width x c)

#print axioms walshPairRowAcc_reverse
#print axioms walshPairRowAcc_ofFn
#print axioms walshPairRowAcc_size
#print axioms walshPairRowBank_marks

/-! ## 6. The one-traversal row: the paired consume inside the shared fold

`walshPairRowAcc` is the fold's own state (`interpolationFoldAcc` / `interpolationFoldState` at
`update = (fun _ c acc => walshRowPairOut … c :: acc)`), so `sharedInterpolationFold_bounded`
runs the paired step **once per column** over the prepared packet's own columns and produces the
row of §5 in one pass, with one transpose.  The volume charges the row's own columns — both legs'
costs, at the column and at its swap — rather than a supplied per-column scale. -/

open private interpolationForestRangeSend interpolationFoldAcc interpolationFoldState
  from AdaptiveInterpolationFold

/-- **The paired per-column cost**: both legs' charges, read off the column and off its swap (one
transpose serves both). -/
def walshPairCostAt (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (col : WalshMomentSlice) : ℕ :=
  walshRowCostAt C e sign d l den col + walshRowCostAt C e sign d l den (col.map Prod.swap)

/-- The paired row's cost sum, over the row's own columns. -/
def walshPairSumAt (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (cols : List WalshMomentSlice) : ℕ :=
  (cols.map (walshPairCostAt C e sign d l den)).sum

theorem walshPairCostAt_le_sum (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) {cols : List WalshMomentSlice} {col : WalshMomentSlice}
    (hc : col ∈ cols) :
    walshPairCostAt C e sign d l den col ≤ walshPairSumAt C e sign d l den cols := by
  unfold walshPairSumAt
  induction cols with
  | nil => simp at hc
  | cons a rest ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Nat.le_add_right _ _
    · exact le_trans (ih hc) (Nat.le_add_left _ _)

theorem walshRowCostAt_le_pairSum (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) {cols : List WalshMomentSlice} {col : WalshMomentSlice}
    (hc : col ∈ cols) :
    walshRowCostAt C e sign d l den col ≤ walshPairSumAt C e sign d l den cols :=
  le_trans (Nat.le_add_right _ _) (walshPairCostAt_le_sum C e sign d l den hc)

theorem walshRowCostAt_swap_le_pairSum (C e : ℕ) {k : ℕ}
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) (den : Word)
    {cols : List WalshMomentSlice} {col : WalshMomentSlice} (hc : col ∈ cols) :
    walshRowCostAt C e sign d l den (col.map Prod.swap) ≤
      walshPairSumAt C e sign d l den cols :=
  le_trans (Nat.le_add_left _ _) (walshPairCostAt_le_sum C e sign d l den hc)

/-- **The paired row peak**: the stored row, both legs' costs on the row's own columns, the exact
size of the paired cells it has already produced, the parked setup, and the address-independent
base. -/
def walshPairVolumeAt (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (p : List WalshMomentSlice × WalshLiveProgramInput) : ℕ :=
  1024 * (size p.1 + walshPairSumAt C e sign d l den p.1 + p.1.length * (384 * k + 24)
    + size p.2 + walshRowBase k d l)

theorem walshFork_count (a b : Tree) : (Tree.fork a b).count = a.count + b.count + 1 := rfl

/-- **The paired step's space, against its own data.**  The five stages cost at most `64` copies of
a bound `B` on: the step's own input frame, each leg's space peak (`3 * B` each), the imaginary
leg's program input, the two emission frames and the parked row.  The hypothesis list is exactly
what a fold's workspace condition can supply from the column's own cost. -/
theorem walshPairStepSpace_le {k : ℕ} (C e : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (q : WalshPairStep) (B : ℕ) (hcolB : size q.1 ≤ B)
    (hlegR : walshPairLegSpace C e k (walshPairInstR k sign d l den q.1) ≤ 3 * B)
    (hlegI : walshPairLegSpace C e k (walshPairInstI k sign d l den q.1) ≤ 3 * B)
    (hcnt1 : (walshPairLegIn (walshPairInstI k sign d l den q.1)).count ≤ B)
    (hfr1 : size (walshRowRecordOut sign d l den q.1,
      (walshPairLegVal (walshPairInstI k sign d l den q.1), q.2)) ≤ 3 * B + 3)
    (hfr2 : size (walshRowRecordOut sign d l den (q.1.map Prod.swap),
      (walshRowRecordOut sign d l den q.1, q.2)) ≤ 3 * B + 2)
    (houtR : size (walshRowRecordOut sign d l den q.1) ≤ B)
    (hs2 : size q.2 ≤ B) (hB : 1 ≤ B) :
    walshPairConsumeSpace C e sign d l den q ≤ 64 * B := by
  have hsq : size q ≤ 3 * B := by
    have h := size_prod q
    omega
  have hm : (send q.2).count = size q.2 := rfl
  have hn : (send (walshRowRecordOut sign d l den q.1)).count
      = size (walshRowRecordOut sign d l den q.1) := rfl
  unfold walshPairConsumeSpace
  rw [walshFork_count, walshFork_count, hm, hn]
  omega

#print axioms walshPairCostAt_le_sum
#print axioms walshRowCostAt_le_pairSum
#print axioms walshRowCostAt_swap_le_pairSum

/-! ## 7. The traversal itself: one column traversal, one transpose, one pass

The fold instantiated at the paired step and the paired accumulator.  The **time** is the genuine
sum over the row's own columns of the step's own charge; the **space** is the paired row peak,
which charges both legs on the row's *own* columns (`walshPairSumAt`) and the exact size of the
paired cells already produced.

The hypothesis `hsz` is the only thing assumed of the addresses: the paired cell is a record there.
On the packet's own columns it is discharged by `walshRowPairOut_addressMarks_size` under the legs'
fit and denominator guards. -/

/-- **The discarded slice's cost**: the part of the row already visited is no more expensive than
the whole row. -/
theorem walshPairSumAt_take (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (cols : List WalshMomentSlice) (j : ℕ) :
    walshPairSumAt C e sign d l den (cols.take j) ≤ walshPairSumAt C e sign d l den cols := by
  unfold walshPairSumAt
  conv_rhs => rw [← List.take_append_drop j cols, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

#print axioms walshPairStepSpace_le
#print axioms walshPairSumAt_take
#print axioms walshRowPairConsume_bounded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
