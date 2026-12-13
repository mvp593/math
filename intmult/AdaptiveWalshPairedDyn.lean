/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPairedChecks

/-! # The paired cell at a **runtime** prescale and degree

The paired unit of `AdaptiveWalshPairedConsume` takes `(d, l)` as fixed numerals outside the
program.  The repair-check bank needs them **inside**: the degree-tally enumeration
`walshDegreeScales` produces each check's prescale tally at run time, and the degree tally is the
check counter.  This file moves `(d, l)` into the program's own input, as the plan's two tallies
`(td, tl)` — the semantically correct runtime data, since `Codec ℕ` does not exist in this lane:

* `WalshPairDyn` = `td × (tl × step)`, where `td` is the **generated prescale tally** (its length
  is the prescale exponent, `walshPairCheckScale`) and `tl` the degree tally;
* `walshPairDynInstance` builds the live instance with the plan's two tallies taken from the
  input, so the record program is charged on the *actual* plan the input carries;
* `walshPairPrepDyn_easy` builds both legs' program frames from the runtime tallies with typed
  `Easy` combinators — no `fun_prop` searching for a decode of a numeral;
* `walshRowPairConsume_dyn` is the two-leg unit as **one** bounded command on the dynamic input,
  with the same five stages and the same one shared budget witness `walshLiveRecord_bounded k`;
* `walshPairDynOut_at_tally` identifies the command's output at the **generated** tallies with the
  bank's row value `walshRowPairOut`, so the static per-check rows of
  `AdaptiveWalshPairedChecks` are exactly what this command emits on the generated schedule.

No padding, no supplied bank, no fit assertion, no `Ready`: the guards stay hypotheses.
-/

open private asRecord from AdaptiveWalshMomentPacket
open private walshPackedRowWidth from AdaptiveWalshTapeRepairRows

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.IntegerMultiplication.Grid
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshContext
open TapeDeck
open scoped BigOperators

/-! ## 1. The dynamic step and the runtime instance -/

/-- The dynamic unit's input: the generated prescale tally, the degree tally, and the parked
cell and running row. -/
abbrev WalshPairDyn : Type := Tally × (Tally × WalshPairStep)

/-- The plan at runtime tallies: the prescale and degree tallies are the input's own words. -/
def walshTallyPlan (td tl : Tally) (k : ℕ) : WalshCenteredPlan :=
  ((td, tl), (tally (walshWindowDegree k), tally (fractionBits k)))

/-- At the generated tallies the runtime plan is the address plan. -/
theorem walshTallyPlan_eq (k d l : ℕ) :
    walshTallyPlan (tally d) (tally l) k = walshAddressPlan k d l := rfl

/-- Every tally is the literal tally of its own length (`tally_length_eq`, from the packet
adapter). -/
theorem walshTally_eq (t : Tally) : tally t.length = t := tally_length_eq t

/-- The generated header: it sees only the numeral and the sign word, never `(d, l)`. -/
abbrev walshPairDynHeader (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) :=
  generatedWalshRepairHeader (k, walshSignWord sign)

/-- **The live instance at runtime tallies**: the plan's two tallies come from the input, the
column is converted at the one parked denominator. -/
def walshPairDynInstance {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (td tl : Tally) (col : WalshMomentSlice) : WalshLiveProgramInput :=
  ((tally k, walshSignWord sign),
    (walshTallyPlan td tl k, (walshCenteringBit (walshSignWord sign), walshColumnBankAt den col)))

/-- At the generated tallies the runtime instance **is** the address instance. -/
theorem walshPairDynInstance_eq {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (col : WalshMomentSlice) :
    walshPairDynInstance sign den (tally d) (tally l) col =
      walshAddressColumnInstance sign d l den col := rfl

/-- The runtime instance's header is the generated one: it is a constant of the command. -/
theorem walshLiveHeader_dyn {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (td tl : Tally) (col : WalshMomentSlice) :
    walshLiveHeader (walshPairDynInstance sign den td tl col) = walshPairDynHeader k sign := by
  unfold walshLiveHeader walshLiveKey walshPairDynInstance walshTallyPlan walshPairDynHeader
  simp [tally_length]

/-- The real leg's runtime instance. -/
def walshPairDynR {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (x : WalshPairDyn) : WalshLiveProgramInput :=
  walshPairDynInstance sign den x.1 x.2.1 x.2.2.1

/-- The imaginary leg's runtime instance: the **same** cell read on its other word. -/
def walshPairDynI {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (x : WalshPairDyn) : WalshLiveProgramInput :=
  walshPairDynInstance sign den x.1 x.2.1 (x.2.2.1.map Prod.swap)

/-- The real leg's record program input tree, with its header in the generated constant form. -/
theorem walshPairLegIn_dynR {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (x : WalshPairDyn) :
    walshPairLegIn (walshPairDynR sign den x) =
      send (walshPairDynHeader k sign, (walshPairDynR sign den x).2) := by
  unfold walshPairLegIn walshPairLegVal walshPairDynR
  rw [walshLiveHeader_dyn]

/-- The imaginary leg's record program input tree, likewise. -/
theorem walshPairLegIn_dynI {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (x : WalshPairDyn) :
    walshPairLegIn (walshPairDynI sign den x) =
      send (walshPairDynHeader k sign, (walshPairDynI sign den x).2) := by
  unfold walshPairLegIn walshPairLegVal walshPairDynI
  rw [walshLiveHeader_dyn]

/-- The real component produced at runtime: the record program on the input's own instance. -/
def walshPairDynCell {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (x : WalshPairDyn) : Dusk.Pair :=
  walshLiveRecord k (walshPairDynR sign den x)

/-- The imaginary component produced at runtime. -/
def walshPairDynCellI {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (x : WalshPairDyn) : Dusk.Pair :=
  walshLiveRecord k (walshPairDynI sign den x)

/-- The paired cell emitted at runtime. -/
def walshPairDynOut {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (x : WalshPairDyn) : Dusk.Pair :=
  walshPairedMark (walshPairDynCell sign den x) (walshPairDynCellI sign den x)

/-! ## 2. The cost of the dynamic unit

Same shape as `walshPairConsumeTime`/`walshPairConsumeSpace`, with the instance at the input's own
tallies: the five stages charged once each, in the order they run. -/

/-- **The dynamic unit's time**. -/
def walshPairConsumeTimeDyn (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (den : Word) (x : WalshPairDyn) : ℕ :=
  size x + walshPairLegTime C e k (walshPairDynR sign den x)
    + size (walshPairDynCell sign den x,
        (walshPairLegVal (walshPairDynI sign den x), x.2.2.2))
    + walshPairLegTime C e k (walshPairDynI sign den x)
    + size (walshPairDynCellI sign den x, (walshPairDynCell sign den x, x.2.2.2))

/-- **The dynamic unit's space**, as the sum of the five stages' own peaks. -/
def walshPairConsumeSpaceDyn (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (den : Word) (x : WalshPairDyn) : ℕ :=
  (size x + size x) +
    (walshPairLegSpace C e k (walshPairDynR sign den x) +
      (Tree.fork (walshPairLegIn (walshPairDynI sign den x)) (send x.2.2.2)).count) +
    (2 * size (walshPairDynCell sign den x,
      (walshPairLegVal (walshPairDynI sign den x), x.2.2.2))) +
    (walshPairLegSpace C e k (walshPairDynI sign den x) +
      (Tree.fork (send (walshPairDynCell sign den x)) (send x.2.2.2)).count) +
    (2 * size (walshPairDynCellI sign den x, (walshPairDynCell sign den x, x.2.2.2)))

/-! ## 3. The prep stage at runtime tallies, by typed combinators

The static prep of `AdaptiveWalshPairedConsume` is `Easy` because its plan is a *constant*.  Here
the plan's two tallies are read off the input, so the value is built from the input's own words:
projections of the tallies, the generated constant header, the centering bit, and the one
conversion pass over the cell — each an `Easy` combinator, composed with `.pair`.

The `Codec` instance search for the dynamic step's `Easy` witness walks a deeper product than the
static one, and the composition's definitional checks are expensive, so both options are scoped
here. -/

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
/-- The plan at runtime tallies is `Easy`: the two tallies are projections of the input. -/
theorem walshTallyPlan_easy (k : ℕ) :
    Easy (fun p : Tally × Tally => walshTallyPlan p.1 p.2 k) := by
  unfold walshTallyPlan
  fun_prop

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
/-- The real leg's instance tail at the runtime tallies is `Easy`. -/
theorem walshPairDynSndR_easy (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word) :
    Easy (fun x : WalshPairDyn => (walshPairDynR sign den x).2) := by
  have hp : Easy (fun x : WalshPairDyn => (x.1, x.2.1)) := by fun_prop
  have hplan : Easy (fun x : WalshPairDyn => walshTallyPlan x.1 x.2.1 k) :=
    hp.compose (walshTallyPlan_easy k)
  have hcol : Easy (fun x : WalshPairDyn => walshColumnBankAt den x.2.2.1) :=
    (by fun_prop : Easy (fun x : WalshPairDyn => x.2.2.1)).compose (walshColumnBankAt_easy den)
  have hbit : Easy (fun _ : WalshPairDyn => walshCenteringBit (walshSignWord sign)) := Easy.const _
  have h := hplan.pair (hbit.pair hcol)
  unfold walshPairDynR walshPairDynInstance
  exact h

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
/-- The imaginary leg's instance tail at the runtime tallies is `Easy`: the same column read on
its other word, one linear pass. -/
theorem walshPairDynSndI_easy (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word) :
    Easy (fun x : WalshPairDyn => (walshPairDynI sign den x).2) := by
  have hp : Easy (fun x : WalshPairDyn => (x.1, x.2.1)) := by fun_prop
  have hplan : Easy (fun x : WalshPairDyn => walshTallyPlan x.1 x.2.1 k) :=
    hp.compose (walshTallyPlan_easy k)
  have hswap : Easy (fun x : WalshPairDyn => x.2.2.1.map Prod.swap) :=
    show Easy ((fun col : WalshMomentSlice => col.map Prod.swap) ∘
      (fun x : WalshPairDyn => x.2.2.1)) from
      (by fun_prop : Easy (fun x : WalshPairDyn => x.2.2.1)).compose
        (Easy.snd.pair Easy.fst).mapping
  have hcol : Easy (fun x : WalshPairDyn => walshColumnBankAt den (x.2.2.1.map Prod.swap)) :=
    hswap.compose (walshColumnBankAt_easy den)
  have hbit : Easy (fun _ : WalshPairDyn => walshCenteringBit (walshSignWord sign)) := Easy.const _
  have h := hplan.pair (hbit.pair hcol)
  unfold walshPairDynI walshPairDynInstance
  exact h

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
/-- **Both legs' program frames at the runtime tallies, from the input's own words.** -/
theorem walshPairPrepDyn_easy (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word) :
    Easy (fun x : WalshPairDyn =>
      ((walshPairDynHeader k sign, (walshPairDynR sign den x).2),
        ((walshPairDynHeader k sign, (walshPairDynI sign den x).2), x.2.2.2))) := by
  have hR := walshPairDynSndR_easy k sign den
  have hI := walshPairDynSndI_easy k sign den
  have hc : Easy (fun _ : WalshPairDyn => walshPairDynHeader k sign) := Easy.const _
  have hf : Easy (fun x : WalshPairDyn => x.2.2.2) := by fun_prop
  exact (hc.pair hR).pair ((hc.pair hI).pair hf)

/-! ## 4. The paired unit on the dynamic input -/

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 2000000 in
/-- **The two-leg unit at a runtime prescale and degree**: one bounded command whose input
carries the generated prescale tally and the degree tally.  Same five stages as the static unit,
the same single budget witness, and the replication of the setup is charged inside the stage that
uses it. -/
theorem walshRowPairConsume_dyn (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word) :
    ∃ C e : ℕ, BoundedTask (walshPairConsumeTimeDyn C e sign den)
      (walshPairConsumeSpaceDyn C e sign den)
      (fun x : WalshPairDyn => send x)
      (fun x => send (x.2.2.2.1, walshPairDynOut sign den x :: x.2.2.2.2)) := by
  obtain ⟨C, e, rec⟩ := walshLiveRecord_bounded k
  refine ⟨C, e, ?_⟩
  have legR : BoundedTask
      (fun x : WalshPairDyn =>
        C * (walshLivePhase (walshPairDynR sign den x) + 1) ^ e +
          size (walshLiveProgram (walshPairDynR sign den x)) +
          walshLiveRecordCharge k (walshPairDynR sign den x))
      (fun x => max
        (size (walshLiveHeader (walshPairDynR sign den x), (walshPairDynR sign den x).2) +
          C * (walshLivePhase (walshPairDynR sign den x) + 1) ^ e)
        (2 * size (walshLiveProgram (walshPairDynR sign den x)) +
          walshLiveRecordCharge k (walshPairDynR sign den x)))
      (fun x => walshPairLegIn (walshPairDynR sign den x))
      (fun x => send (walshPairDynCell sign den x)) :=
    rec.on (fun x : WalshPairDyn => walshPairDynR sign den x)
  have legI : BoundedTask
      (fun x : WalshPairDyn =>
        C * (walshLivePhase (walshPairDynI sign den x) + 1) ^ e +
          size (walshLiveProgram (walshPairDynI sign den x)) +
          walshLiveRecordCharge k (walshPairDynI sign den x))
      (fun x => max
        (size (walshLiveHeader (walshPairDynI sign den x), (walshPairDynI sign den x).2) +
          C * (walshLivePhase (walshPairDynI sign den x) + 1) ^ e)
        (2 * size (walshLiveProgram (walshPairDynI sign den x)) +
          walshLiveRecordCharge k (walshPairDynI sign den x)))
      (fun x => walshPairLegIn (walshPairDynI sign den x))
      (fun x => send (walshPairDynCellI sign den x)) :=
    rec.on (fun x : WalshPairDyn => walshPairDynI sign den x)
  -- stage 1: both legs' program inputs, from the input's own words
  have prepEasy := walshPairPrepDyn_easy k sign den
  have prepB : BoundedTask (fun x : WalshPairDyn => size x)
      (fun x => size x + size x)
      (fun x => send x)
      (fun x => Tree.fork (walshPairLegIn (walshPairDynR sign den x))
        (Tree.fork (walshPairLegIn (walshPairDynI sign den x)) (send x.2.2.2))) :=
    (BoundedTask.of_time prepEasy).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun x => by
        change send ((walshPairDynHeader k sign, (walshPairDynR sign den x).2),
            ((walshPairDynHeader k sign, (walshPairDynI sign den x).2), x.2.2.2)) =
          Tree.fork (walshPairLegIn (walshPairDynR sign den x))
            (Tree.fork (walshPairLegIn (walshPairDynI sign den x)) (send x.2.2.2))
        rw [walshPairLegIn_dynR, walshPairLegIn_dynI]
        rfl)
  -- stage 2: the real leg, with the imaginary input and the frame parked
  have leftR := boundedTask_left legR
    (fun x : WalshPairDyn => Tree.fork (walshPairLegIn (walshPairDynI sign den x))
      (send x.2.2.2))
  -- stage 3: the frame permutation (the one structural move: `.left` has no `.right`)
  have permEasy (Y : Type) [Codec Y] : Easy (fun z : Dusk.Pair ×
      (Y × (WalshLiveProgramInput × WalshMomentSlice)) => (z.2.1, (z.1, z.2.2))) := by fun_prop
  have permB : BoundedTask
      (fun x : WalshPairDyn => size (walshPairDynCell sign den x,
        (walshPairLegVal (walshPairDynI sign den x), x.2.2.2)))
      (fun x => size (walshPairDynCell sign den x,
          (walshPairLegVal (walshPairDynI sign den x), x.2.2.2)) +
        size (walshPairDynCell sign den x,
          (walshPairLegVal (walshPairDynI sign den x), x.2.2.2)))
      (fun x => send (walshPairDynCell sign den x,
        (walshPairLegVal (walshPairDynI sign den x), x.2.2.2)))
      (fun x => send (walshPairLegVal (walshPairDynI sign den x),
        (walshPairDynCell sign den x, x.2.2.2))) :=
    (BoundedTask.of_time (permEasy _)).on (fun x : WalshPairDyn =>
      (walshPairDynCell sign den x,
        (walshPairLegVal (walshPairDynI sign den x), x.2.2.2)))
  -- stage 4: the imaginary leg, with the real cell and the frame parked
  have leftI := boundedTask_left legI
    (fun x : WalshPairDyn => Tree.fork (send (walshPairDynCell sign den x)) (send x.2.2.2))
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
      (fun x : WalshPairDyn => size (walshPairDynCellI sign den x,
        (walshPairDynCell sign den x, x.2.2.2)))
      (fun x => size (walshPairDynCellI sign den x,
          (walshPairDynCell sign den x, x.2.2.2)) +
        size (walshPairDynCellI sign den x,
          (walshPairDynCell sign den x, x.2.2.2)))
      (fun x => send (walshPairDynCellI sign den x,
        (walshPairDynCell sign den x, x.2.2.2)))
      (fun x => send (x.2.2.2.1, walshPairedMark (walshPairDynCell sign den x)
        (walshPairDynCellI sign den x) :: x.2.2.2.2)) :=
    (BoundedTask.of_time finEasy).on (fun x : WalshPairDyn =>
      (walshPairDynCellI sign den x,
        (walshPairDynCell sign den x, x.2.2.2)))
  refine (((((prepB.compose leftR).compose permB).compose leftI).compose finB).mono
    (fun x => ?_) (fun x => ?_)).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun x => by unfold walshPairDynOut; rfl)
  · dsimp only [walshPairConsumeTimeDyn, walshPairLegTime, walshPairDynR, walshPairDynI,
      walshPairDynOut]
    omega
  · dsimp only [walshPairConsumeSpaceDyn, walshPairLegSpace, walshPairLegVal, walshPairLegIn,
      walshPairDynR, walshPairDynI]
    omega

/-! ## 5. The command at the generated tallies is the bank's row

The bank of `AdaptiveWalshPairedChecks` feeds each check's **generated** prescale tally and its
degree tally.  At exactly those tallies the dynamic command's instance is the address instance
and its output is the bank's row value — the link, for an arbitrary step payload. -/

/-- At the generated tallies the dynamic command's cell is the row's stored cell. -/
theorem walshPairDynCell_at {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (x : WalshPairDyn) :
    walshPairDynCell sign den (tally d, (tally l, x.2.2)) =
      walshRowRecordOut sign d l den x.2.2.1 := by
  unfold walshPairDynCell walshPairDynR walshRowRecordOut
  rw [walshPairDynInstance_eq]

/-- At the generated tallies the imaginary component is the row's other stored cell. -/
theorem walshPairDynCellI_at {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (x : WalshPairDyn) :
    walshPairDynCellI sign den (tally d, (tally l, x.2.2)) =
      walshRowRecordOut sign d l den (x.2.2.1.map Prod.swap) := by
  unfold walshPairDynCellI walshPairDynI walshRowRecordOut
  rw [walshPairDynInstance_eq]

/-- **The link**: at the generated tallies the dynamic command emits exactly the bank's row
value `walshRowPairOut`, whatever the step payload is. -/
theorem walshPairDynOut_at_tally {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (x : WalshPairDyn) :
    walshPairDynOut sign den (tally d, (tally l, x.2.2)) =
      walshRowPairOut sign d l den x.2.2.1 := by
  unfold walshPairDynOut walshRowPairOut
  rw [walshPairDynCell_at, walshPairDynCellI_at]

/-- **The per-check degree's row, in terms of the dynamic command**: the check's row is the
ordered map of the dynamic command's output over the packet's columns, each column fed the check's
generated prescale tally and its degree tally.  The generated tally is the literal tally of its
own length (`tally_length_eq`), whose length is the check's prescale exponent
(`walshPairCheckScale`). -/
theorem walshPairCheckRows_dyn (a W : ℕ) {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (i : Fin (walshRepairChecks k)) :
    walshPairCheckRows a W width x sign i
      = (walshRowBank a W width x).map
          (fun col => walshPairDynOut sign (walshAddressDenominator k)
            (tally (walshScaledScale k i.val),
              (tally i.val, (col, (walshRowPark sign (walshScaledScale k i.val) i.val, []))))) := by
  rw [walshPairCheckRows_def]
  refine List.map_congr_left (fun col _ => ?_)
  exact (walshPairDynOut_at_tally sign (walshScaledScale k i.val) i.val
    (walshAddressDenominator k)
    (tally (walshScaledScale k i.val),
      (tally i.val, (col, (walshRowPark sign (walshScaledScale k i.val) i.val, []))))).symm

/-! ## 6. Axiom audit -/

#print axioms walshTally_eq
#print axioms walshTallyPlan
#print axioms walshTallyPlan_eq
#print axioms walshPairDynHeader
#print axioms walshPairDynInstance
#print axioms walshPairDynInstance_eq
#print axioms walshLiveHeader_dyn
#print axioms walshPairLegIn_dynR
#print axioms walshPairLegIn_dynI
#print axioms walshTallyPlan_easy
#print axioms walshPairDynSndR_easy
#print axioms walshPairDynSndI_easy
#print axioms walshPairPrepDyn_easy
#print axioms walshRowPairConsume_dyn
#print axioms walshPairDynCell_at
#print axioms walshPairDynCellI_at
#print axioms walshPairDynOut_at_tally
#print axioms walshPairCheckRows_dyn

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
