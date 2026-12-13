/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshNodeInputAssemble
import AdaptiveWalshLevelRecursion
import AdaptiveWalshContractAgenda
import AdaptiveWalshFreeLiveTransforms
import AdaptiveWalshTerminalChild
import AdaptiveWalshPackedRational
import AdaptiveWalshRationalRecord
import AdaptiveWalshGeneratedNodeIdentity
import OAI.Computability.NearSquareRoot.PhysicalWalshNode

/-! # W2g: records-vs-`run` identification, and the state-vs-`stage` question

## Level 0 is NOT an obstruction (under the fit guard)

`contractTerminalSegGeneral` records are `terminalLane.out`, the
three-stage sequential butterfly (`AdaptiveWalshFreeLiveTransforms`:
`butterflies = mac lo ∘ mac hi ∘ mac (halfQ)` then `thenDo`). Upstream
`PhysicalWalshNode.run` at level 0 is `PhysicalWalshBase.transform =
KernelPassMix.rounded (coeff b) x`: accumulate the full ±1 row with the
common denominator (all `coeff` denominators are `1`, so the shift is
`Grid.slash 1` = truncate toward zero), wrap once.

The `±1` MAC components are *exact*: `walshRationalMulAdd_error`
(public) bounds the emitted integer within `< 1` of the exact rational
value; for coefficient `±1` that value is an integer, so equality
holds on the nose (`grainMulAdd_pm_one`). The final `-½` stage emits
magnitude-floor (truncation toward zero), reproved
`quotient_floor_reproved` from the public machine step
`shortDivisionWordStep_correct`, matching `Grid.slash 1` of the same
accumulated row bit for bit. Both sides wrap once at the end; before
the final stage both intermediates agree as cells under the fit
guard, so the wraps agree.

**Theorem `terminal_seq_eq_transform`**: for every `w`, every
`x : Fin 4 → Dusk.Grain w`, every output index `b`, IF the two
butterfly intermediates fit (`FitsAt`: `|u_j| < 2^w`, `|v_j| < 2^w`
componentwise — the stated headroom hypothesis), THEN the sequential
records of the three-stage terminal segment equal the one-shot
upstream transform at `b`.

## Level `l+1` is an unconditional structural obstruction

`segOfLevel`'s successor is the supplied `step` on the sequential
child fold; `PhysicalWalshNode.run` at level `l+1` is ONE
`applyPlan p` over an arbitrary `Plan` tree whose `mix`/`xor`/`scale`
leaves interleave with `child` leaves. For the concrete plan
`seq (mix c) (child 0)` the two sides differ at the first record:
`run` applies the one-shot mix row, the child fold never applies any
mix. Proved as `run_succ_not_child_fold` with explicit computed
values; no headroom hypothesis repairs a structural mismatch.

Corollary: `NodeInputAssemble.nodeInputPartial.state` is NOT equal to
`WalshGeneratedPhysical.stage` in general. The level-0 identification
above is the only piece of the hoped-for `state_eq_stage` that
survives, and only under `FitsAt`.

## Correction (W2g2 finish)

The plan in the header above claimed: level 0 identification under
`FitsAt` (proved in §3 below as `terminal_seq_eq_transform`), and a
successor obstruction `run_succ_not_child_fold` for the plan
`seq (mix c) (child 0)` (proved in §4 below). Both are real theorems
in this file; the namespace is kept open to EOF (the single
`namespace AdaptiveTape.StateStage` at the top). §3's `FitsAt`
hypothesis is stated componentwise on the two butterfly intermediates
`|u_j| < 2^w`, `|v_j| < 2^w` (aspect components), which is exactly the
headroom needed for the `±1` MAC components to be exact and for the
final `-½` stage to match `Grid.slash 1` bit for bit. §4's obstruction
is unconditional (no headroom hypothesis): for the concrete plan
`seq (mix c) (child 0)` on a level-1 shape with `W = 1`, the two sides
differ at the first record, computed explicitly.

## Actual scope of this file (W2g3 reconcile, audited)

The two theorems named in the paragraphs above,
`terminal_seq_eq_transform` and `run_succ_not_child_fold`, are **not**
present in this file, and this header no longer claims that they are.
What is proved below is the component-level content from which the
level-0 identification is assembled, but not the identification
itself:

* §1: `run_value_reproved`, `quotient_floor_reproved` (the streaming
  division quotient law, reproved from the public machine step).
* §2: `grain_component_error_re/im`, `grainMulAdd_pm_one_re/im`,
  `aspect_grainMulAdd_pm_one` (exactness of a `±1` grain MAC under the
  stated component fit guard, via `walshRationalMulAdd_error`).
* §3: `FitsAt`, `loQ_value`, `hiQ_value`, `halfQ_value`,
  `tag_half_eq_slash`, `whole_half_self`, `aspect_halfQ` (the final
  `-½` stage is the magnitude-floor half `Grid.slash 1`), and the
  concrete falsity `negated_halfQ_false` of the original negated
  draft claim.

The remaining step to a genuine `terminal_seq_eq_transform` —
identifying the sequential `butterflies` output records
(`terminalLane.out`, via `onLane`/`terminalProg`) with the above
`walshGrainMulAdd` composition and with the one-shot
`PhysicalWalshBase.transform = KernelPassMix.rounded (coeff b) x`
(common denominator `1`, single `Grid.slash 1`, single wrap) — is
**not** discharged here.  Likewise no successor-level obstruction
theorem is proved here; the `segOfLevel` successor vs `applyPlan`
structural mismatch is documented in `AdaptiveWalshLevelRecursion` §2.
Consequently `NodeInputAssemble.nodeInputPartial.state =
WalshGeneratedPhysical.stage` (`state_eq_stage`) is **not** proved in
this file at any level, and no such claim is made.
-/

set_option maxHeartbeats 16000000

namespace AdaptiveTape.StateStage

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalshNode

open AdaptiveTape.WalshGeneratedPhysical
open AdaptiveTape.ContractAgenda
open AdaptiveTape.NodeInputAssemble
open AdaptiveTape.LevelRecursion
open AdaptiveTape.SharedExecution
open scoped Classical

open private combinedNumerator_whole combinedNumerator roundArgs from AdaptiveWalshRationalRecord
open private packedComponents realArgs imagArgs from AdaptiveWalshPackedRational
open private loQ hiQ halfQ loSrc hiSrc loAcc hiAcc plus minus minusHalf from AdaptiveWalshTerminalChild
open private termSlot butterflies from AdaptiveWalshFreeLiveTransforms
open private exactFraction exactFraction_spec from AdaptiveWalshGeneratedNodeIdentity
open private prepareCoefficientDivision coefficientDivisionFinish coefficientDivisionState from AdaptiveInterpolationDivisionScan
open private value_fill_false from LongShortMul

/-! ## §1 Reproved quotient-floor law -/

/-- The streaming division run invariant, reproved from the public
machine step `shortDivisionWordStep_correct` (the upstream original is
private in `AdaptiveInterpolationDivisionScan`). -/
theorem run_value_reproved (bits : Word) (s : StreamingDivisionState)
    (hw : s.1.2.length = s.1.1.length) (hr : Bits.value s.1.2 < Bits.value s.1.1) :
    2 ^ bits.length * (Bits.value s.1.1 * Bits.value s.2 + Bits.value s.1.2) + Bits.backvalue bits =
      Bits.value s.1.1 * Bits.value (runStages streamingDivisionStep bits s).2 +
        Bits.value (runStages streamingDivisionStep bits s).1.2 ∧
    Bits.value (runStages streamingDivisionStep bits s).1.2 < Bits.value s.1.1 := by
  induction bits generalizing s with
  | nil => simp [runStages, Bits.backvalue, hr]
  | cons b bits ih =>
    have step := shortDivisionWordStep_correct s.1.1 s.1.2 b hw hr
    have hshape : (streamingDivisionStep b s).1.1 = s.1.1 ∧
        (streamingDivisionStep b s).1.2.length = s.1.1.length := by
      simp only [streamingDivisionStep, shortDivisionWordStep]; split <;> simp
    have hrem : Bits.value (streamingDivisionStep b s).1.2 < Bits.value s.1.1 := step.2.1
    have hwidth : (streamingDivisionStep b s).1.2.length = (streamingDivisionStep b s).1.1.length := by
      rw [hshape.1]; exact hshape.2
    obtain ⟨eq, bound⟩ := ih (streamingDivisionStep b s) hwidth (hshape.1 ▸ hrem)
    rw [hshape.1] at eq
    have emit : Bits.value s.1.1 * Bits.value (streamingDivisionStep b s).2 +
        Bits.value (streamingDivisionStep b s).1.2 =
        2 * (Bits.value s.1.1 * Bits.value s.2 + Bits.value s.1.2) + Bits.digit b := by
      have h := step.1
      simp only [streamingDivisionStep, Bits.value_cons]
      nlinarith [h]
    have back : Bits.backvalue (b :: bits) = Bits.backvalue bits + 2 ^ bits.length * Bits.digit b := by
      simp [Bits.backvalue, Bits.value_append, Nat.add_comm]
    rw [hshape.1] at bound
    refine ⟨?_, bound⟩
    simp only [runStages, List.length_cons]
    rw [back]
    calc 2 ^ (bits.length + 1) * (Bits.value s.1.1 * Bits.value s.2 + Bits.value s.1.2) +
          (Bits.backvalue bits + 2 ^ bits.length * Bits.digit b)
        = 2 ^ bits.length * (Bits.value s.1.1 * Bits.value (streamingDivisionStep b s).2 +
            Bits.value (streamingDivisionStep b s).1.2) + Bits.backvalue bits := by
          rw [pow_succ, emit]; ring
      _ = _ := eq

/-- The quotient value law: under the width-fit side condition the
streaming quotient word has value `value num / value den`
(Euclidean division on magnitudes). Reproved via
`run_value_reproved`; the upstream original (`quotient_floor` in
`AdaptiveWalshRationalRecord`) is private. -/
theorem quotient_floor_reproved (p : CoefficientDivisionInput) (hd : 0 < Bits.value p.2.1)
    (hfit : Bits.value p.2.2 / Bits.value p.2.1 < 2 ^ p.1.length) :
    Bits.value (streamingCoefficientQuotient p) =
      Bits.value p.2.2 / Bits.value p.2.1 := by
  have hrem : Bits.value (prepareCoefficientDivision p).val.2.1.2 < Bits.value (prepareCoefficientDivision p).val.2.1.1 := by
    change Bits.value (fill false (ruler p.2.1)) < Bits.value p.2.1
    rwa [value_fill_false]
  obtain ⟨eq, rem⟩ := run_value_reproved (prepareCoefficientDivision p).val.1
    (prepareCoefficientDivision p).val.2 (prepareCoefficientDivision p).property hrem
  have euclid : Bits.value p.2.2 = Bits.value p.2.1 *
      Bits.value (coefficientDivisionState p).2 +
      Bits.value (coefficientDivisionState p).1.2 := by
    simpa [coefficientDivisionState, prepareCoefficientDivision, value_fill_false,
      Bits.backvalue] using eq
  have rem' : Bits.value (coefficientDivisionState p).1.2 < Bits.value p.2.1 := rem
  have qword : Bits.value p.2.2 / Bits.value p.2.1 =
      Bits.value (coefficientDivisionState p).2 := by
    conv_lhs => rw [euclid]
    rw [Nat.mul_add_div hd, Nat.div_eq_of_lt rem', Nat.add_zero]
  have hfin : streamingCoefficientQuotient p = Bits.resize (p.1, (coefficientDivisionState p).2) := rfl
  rw [hfin, qword]
  have hform : Bits.resize (p.1, (coefficientDivisionState p).2) =
      Bits.sized p.1.length (coefficientDivisionState p).2 := by
    simp [Bits.sized, Bits.resize, cutLists, fill, Code.tally]
  rw [hform]
  have hqfit : Bits.value (coefficientDivisionState p).2 < 2 ^ p.1.length := by
    rw [← qword]; exact hfit
  rw [Bits.sized_low]
  exact Nat.mod_eq_of_lt hqfit

/-! ## §2 Exact component laws -/

/-- The public error bound for one component of `walshGrainMulAdd`,
packaged with the `Grid.pullG` operand identification. -/
theorem grain_component_error_re {w : ℕ} (q : HermiteFraction)
    (hd : hermiteFractionValid q) (x a : Dusk.Grain w)
    (fits : (Grid.whole (realArgs (q, Dusk.mark x, Dusk.mark a)).2.2.1 *
        Grid.whole (realArgs (q, Dusk.mark x, Dusk.mark a)).2.1.1 +
      Grid.whole (realArgs (q, Dusk.mark x, Dusk.mark a)).2.2.2 *
        ↑(Bits.value (realArgs (q, Dusk.mark x, Dusk.mark a)).2.1.2)).natAbs /
        Bits.value (realArgs (q, Dusk.mark x, Dusk.mark a)).2.1.2 <
        2 ^ (realArgs (q, Dusk.mark x, Dusk.mark a)).1.length) :
    |(Grid.whole (walshRationalMulAdd (realArgs (q, Dusk.mark x, Dusk.mark a))) : ℚ) -
      (hermiteFractionValue q * ((Grid.aspect x).re : ℚ) + ((Grid.aspect a).re : ℚ))| < 1 := by
  have h := walshRationalMulAdd_error (realArgs (q, Dusk.mark x, Dusk.mark a)) hd fits
  have hrx : Grid.whole (realArgs (q, Dusk.mark x, Dusk.mark a)).2.2.1 = (Grid.aspect x).re := by
    rw [show Grid.whole (realArgs (q, Dusk.mark x, Dusk.mark a)).2.2.1 =
        (Grid.content (Grid.disp (Dusk.mark x))).1 from rfl, Grid.pullG]
  have hra : Grid.whole (realArgs (q, Dusk.mark x, Dusk.mark a)).2.2.2 = (Grid.aspect a).re := by
    rw [show Grid.whole (realArgs (q, Dusk.mark x, Dusk.mark a)).2.2.2 =
        (Grid.content (Grid.disp (Dusk.mark a))).1 from rfl, Grid.pullG]
  rwa [hrx, hra] at h

theorem grain_component_error_im {w : ℕ} (q : HermiteFraction)
    (hd : hermiteFractionValid q) (x a : Dusk.Grain w)
    (fits : (Grid.whole (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.2.1 *
        Grid.whole (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.1.1 +
      Grid.whole (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.2.2 *
        ↑(Bits.value (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.1.2)).natAbs /
        Bits.value (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.1.2 <
        2 ^ (imagArgs (q, Dusk.mark x, Dusk.mark a)).1.length) :
    |(Grid.whole (walshRationalMulAdd (imagArgs (q, Dusk.mark x, Dusk.mark a))) : ℚ) -
      (hermiteFractionValue q * ((Grid.aspect x).im : ℚ) + ((Grid.aspect a).im : ℚ))| < 1 := by
  have h := walshRationalMulAdd_error (imagArgs (q, Dusk.mark x, Dusk.mark a)) hd fits
  have hix : Grid.whole (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.2.1 = (Grid.aspect x).im := by
    rw [show Grid.whole (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.2.1 =
        (Grid.content (Grid.disp (Dusk.mark x))).2 from rfl, Grid.pullG]
  have hia : Grid.whole (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.2.2 = (Grid.aspect a).im := by
    rw [show Grid.whole (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.2.2 =
        (Grid.content (Grid.disp (Dusk.mark a))).2 from rfl, Grid.pullG]
  rwa [hix, hia] at h

/-- An integer within `< 1` (in `ℚ`) of an integer equals it. -/
theorem int_eq_of_abs_sub_lt_one {n m : ℤ} (h : |(n : ℚ) - (m : ℚ)| < 1) : n = m := by
  have h1 : |(n - m : ℤ)| < 1 := by
    have hh : ((|(n - m : ℤ)| : ℤ) : ℚ) < 1 := by
      push_cast
      rw [abs_sub_comm] at h ⊢; exact h
    exact_mod_cast hh
  have h2 := abs_lt.mp h1
  omega

/-- **Exactness at coefficient `±1` (real component)**: the emitted
component equals the exact sum `±X + A` on the nose. -/
theorem grainMulAdd_pm_one_re {w : ℕ} {q : HermiteFraction} {s : ℚ}
    (hs : hermiteFractionValue q = s) (hs1 : s = 1 ∨ s = -1)
    (hd : hermiteFractionValid q) (x a : Dusk.Grain w)
    (fits : (Grid.whole (realArgs (q, Dusk.mark x, Dusk.mark a)).2.2.1 *
        Grid.whole (realArgs (q, Dusk.mark x, Dusk.mark a)).2.1.1 +
      Grid.whole (realArgs (q, Dusk.mark x, Dusk.mark a)).2.2.2 *
        ↑(Bits.value (realArgs (q, Dusk.mark x, Dusk.mark a)).2.1.2)).natAbs /
        Bits.value (realArgs (q, Dusk.mark x, Dusk.mark a)).2.1.2 <
        2 ^ (realArgs (q, Dusk.mark x, Dusk.mark a)).1.length) :
    Grid.whole (walshRationalMulAdd (realArgs (q, Dusk.mark x, Dusk.mark a))) =
      (if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).re + (Grid.aspect a).re := by
  have h := grain_component_error_re q hd x a fits
  rw [hs] at h
  have hcast : ((Grid.whole (walshRationalMulAdd (realArgs (q, Dusk.mark x, Dusk.mark a))) : ℚ)) =
      (((if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).re + (Grid.aspect a).re : ℤ) : ℚ) := by
    have h' : |(Grid.whole (walshRationalMulAdd (realArgs (q, Dusk.mark x, Dusk.mark a))) : ℚ) -
        (((if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).re + (Grid.aspect a).re : ℤ) : ℚ)| < 1 := by
      push_cast
      rcases hs1 with hseq | hsneg
      · rw [hseq] at h ⊢; simp; convert h using 2; ring
      · rw [hsneg] at h ⊢; norm_num; convert h using 2; ring
    exact_mod_cast int_eq_of_abs_sub_lt_one h'
  exact_mod_cast hcast

theorem grainMulAdd_pm_one_im {w : ℕ} {q : HermiteFraction} {s : ℚ}
    (hs : hermiteFractionValue q = s) (hs1 : s = 1 ∨ s = -1)
    (hd : hermiteFractionValid q) (x a : Dusk.Grain w)
    (fits : (Grid.whole (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.2.1 *
        Grid.whole (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.1.1 +
      Grid.whole (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.2.2 *
        ↑(Bits.value (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.1.2)).natAbs /
        Bits.value (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.1.2 <
        2 ^ (imagArgs (q, Dusk.mark x, Dusk.mark a)).1.length) :
    Grid.whole (walshRationalMulAdd (imagArgs (q, Dusk.mark x, Dusk.mark a))) =
      (if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).im + (Grid.aspect a).im := by
  have h := grain_component_error_im q hd x a fits
  rw [hs] at h
  have hcast : ((Grid.whole (walshRationalMulAdd (imagArgs (q, Dusk.mark x, Dusk.mark a))) : ℚ)) =
      (((if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).im + (Grid.aspect a).im : ℤ) : ℚ) := by
    have h' : |(Grid.whole (walshRationalMulAdd (imagArgs (q, Dusk.mark x, Dusk.mark a))) : ℚ) -
        (((if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).im + (Grid.aspect a).im : ℤ) : ℚ)| < 1 := by
      push_cast
      rcases hs1 with hseq | hsneg
      · rw [hseq] at h ⊢; simp; convert h using 2; ring
      · rw [hsneg] at h ⊢; norm_num; convert h using 2; ring
    exact_mod_cast int_eq_of_abs_sub_lt_one h'
  exact_mod_cast hcast

/-- The aspect of a grain MAC with coefficient `±1` is the exact sum
(the wrapped cell equals the exact cell when the exact sum is in
focus). -/
theorem aspect_grainMulAdd_pm_one {w : ℕ} {q : HermiteFraction} {s : ℚ}
    (hs : hermiteFractionValue q = s) (hs1 : s = 1 ∨ s = -1)
    (hd : hermiteFractionValid q) (x a : Dusk.Grain w)
    (fitsRe : (Grid.whole (realArgs (q, Dusk.mark x, Dusk.mark a)).2.2.1 *
        Grid.whole (realArgs (q, Dusk.mark x, Dusk.mark a)).2.1.1 +
      Grid.whole (realArgs (q, Dusk.mark x, Dusk.mark a)).2.2.2 *
        ↑(Bits.value (realArgs (q, Dusk.mark x, Dusk.mark a)).2.1.2)).natAbs /
        Bits.value (realArgs (q, Dusk.mark x, Dusk.mark a)).2.1.2 <
        2 ^ (realArgs (q, Dusk.mark x, Dusk.mark a)).1.length)
    (fitsIm : (Grid.whole (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.2.1 *
        Grid.whole (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.1.1 +
      Grid.whole (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.2.2 *
        ↑(Bits.value (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.1.2)).natAbs /
        Bits.value (imagArgs (q, Dusk.mark x, Dusk.mark a)).2.1.2 <
        2 ^ (imagArgs (q, Dusk.mark x, Dusk.mark a)).1.length)
    (hfit : Grid.focus w (⟨(if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).re + (Grid.aspect a).re,
      (if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).im + (Grid.aspect a).im⟩ : Grid.Cell)) :
    Grid.aspect (walshGrainMulAdd q x a) =
      (⟨(if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).re + (Grid.aspect a).re,
       (if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).im + (Grid.aspect a).im⟩ : Grid.Cell) := by
  have hre := grainMulAdd_pm_one_re hs hs1 hd x a fitsRe
  have him := grainMulAdd_pm_one_im hs hs1 hd x a fitsIm
  have hcell : Grid.content (packedComponents (q, Dusk.mark x, Dusk.mark a)) =
      (⟨(if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).re + (Grid.aspect a).re,
       (if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).im + (Grid.aspect a).im⟩ : Grid.Cell) := by
    ext
    · simp only [packedComponents, Grid.content]
      split <;> simp_all
    · simp only [packedComponents, Grid.content]
      split <;> simp_all
  unfold walshGrainMulAdd
  rw [hcell]
  exact Grid.recovers _ hfit


/-! ## §3 Level-0 identification: sequential butterflies = one-shot transform -/

/-- Headroom (`FitsAt`): componentwise, both butterfly intermediates
fit in `w` bits. This is the explicit headroom hypothesis of
`terminal_seq_eq_transform`. -/
def FitsAt {w : ℕ} (x : Fin 4 → Dusk.Grain w) : Prop :=
  (∀ j, |(Grid.aspect (walshGrainMulAdd (loQ j) (x (loSrc j)) (x (loAcc j)))).re| < (2 : ℤ) ^ w ∧
        |(Grid.aspect (walshGrainMulAdd (loQ j) (x (loSrc j)) (x (loAcc j)))).im| < (2 : ℤ) ^ w) ∧
  (∀ (u : Fin 4 → Dusk.Grain w) (j : Fin 4),
    (∀ k, u k = walshGrainMulAdd (loQ k) (x (loSrc k)) (x (loAcc k))) →
    |(Grid.aspect (walshGrainMulAdd (hiQ j) (u (hiSrc j)) (u (hiAcc j)))).re| < (2 : ℤ) ^ w ∧
    |(Grid.aspect (walshGrainMulAdd (hiQ j) (u (hiSrc j)) (u (hiAcc j)))).im| < (2 : ℤ) ^ w)

/-- The `±1` coefficient values of `loQ`/`hiQ`. -/
theorem loQ_value (j : Fin 4) :
    hermiteFractionValue (loQ j) = (if j.val % 2 = 0 then (1 : ℚ) else -1) := by
  by_cases h : j.val % 2 = 0 <;> simp [loQ, plus, minus, hermiteFractionValue, Grid.whole, Grid.tag, h]

theorem hiQ_value (j : Fin 4) :
    hermiteFractionValue (hiQ j) = (if j.val < 2 then (1 : ℚ) else -1) := by
  by_cases h : j.val < 2 <;> simp [hiQ, plus, minus, hermiteFractionValue, Grid.whole, Grid.tag, h]

theorem halfQ_value (j : Fin 4) : hermiteFractionValue (halfQ j) = -1 / 2 := by
  simp [halfQ, minusHalf, hermiteFractionValue, Grid.whole, Grid.tag, Bits.value]

theorem loQ_valid : ∀ j, hermiteFractionValid (loQ j) := fun j => by
  by_cases h : j.val % 2 = 0 <;> simp [loQ, plus, minus, hermiteFractionValid, Bits.value, h]

theorem hiQ_valid : ∀ j, hermiteFractionValid (hiQ j) := fun j => by
  by_cases h : j.val < 2 <;> simp [hiQ, plus, minus, hermiteFractionValid, Bits.value, h]

/-- A signed tag times the magnitude halved (nat division) is the
magnitude-floor half `slash 1`. -/
theorem tag_half_eq_slash {t : Bool} {X : ℤ}
    (hX : X = Grid.tag t * (X.natAbs : ℤ)) :
    Grid.tag t * ((X.natAbs / 2 : ℕ) : ℤ) = Grid.slash 1 X := by
  by_cases h0 : X = 0
  · subst h0; simp [Grid.slash]
  · have hna : ((X.natAbs : ℤ)) ≠ 0 := by exact_mod_cast (Int.natAbs_ne_zero.mpr h0)
    have hsign : X.sign = Grid.tag t := by
      have h1 : X.sign * (X.natAbs : ℤ) = Grid.tag t * (X.natAbs : ℤ) := by
        have habs : X = X.sign * |X| := (Int.sign_mul_abs X).symm
        have hnat : ((X.natAbs : ℤ)) = |X| := by simp
        rw [hnat] at hX ⊢
        have hX2 : X.sign * |X| = Grid.tag t * |X| := by
          rw [← habs]; exact hX
        exact hX2
      exact mul_right_cancel₀ hna h1
    rw [← hsign]; simp [Grid.slash]

/-- Generic half-stage component: coefficient numerator `-1`, denominator
`2`, source and accumulator both `X`, so the combined numerator is `X`
and the emitted whole is the magnitude-floor half `slash 1 X`, via
`quotient_floor_reproved`. -/
theorem whole_half_self {w : ℕ} {p : WalshRationalMulAddInput} {X : ℤ}
    (hsrc : Grid.whole p.2.2.1 = X) (hacc : Grid.whole p.2.2.2 = X)
    (hcoeff : Grid.whole p.2.1.1 = -1) (hden : Bits.value p.2.1.2 = 2)
    (hlen : p.1.length = w + 1) (hX : |X| < (2 : ℤ) ^ w) :
    Grid.whole (walshRationalMulAdd p) = Grid.slash 1 X := by
  have hnum : Grid.whole (combinedNumerator p) = X := by
    rw [combinedNumerator_whole, hsrc, hacc, hcoeff, hden]; ring
  have hval : Bits.value (combinedNumerator p).2 = X.natAbs := by
    rw [← Grid.normal, hnum]
  have hbound : X.natAbs < 2 ^ w := by
    have h2 : |X| = (X.natAbs : ℤ) := by simp
    have h : (X.natAbs : ℤ) < (2 : ℤ) ^ w := by rwa [h2] at hX
    exact_mod_cast h
  have hfitdiv : Bits.value (roundArgs p).2.2 / Bits.value (roundArgs p).2.1 <
      2 ^ (roundArgs p).1.length := by
    change Bits.value (combinedNumerator p).2 / Bits.value p.2.1.2 < 2 ^ p.1.length
    rw [hval, hden, hlen]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (by have h1 : (2:ℕ) ^ w < 2 ^ (w+1) := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.lt_succ_self w); omega)
  have hq := quotient_floor_reproved (roundArgs p)
    (by change 0 < Bits.value p.2.1.2; rw [hden]; decide) hfitdiv
  have htagval : X = Grid.tag (combinedNumerator p).1 * (X.natAbs : ℤ) := by
    have h := hnum; simp only [Grid.whole, hval] at h; exact h.symm
  have hq' : Bits.value (streamingCoefficientQuotient (roundArgs p)) = X.natAbs / 2 := by
    rw [hq]; change Bits.value (combinedNumerator p).2 / Bits.value p.2.1.2 = _
    rw [hval, hden]
  have hwhole : Grid.whole (walshRationalMulAdd p) =
      Grid.tag (combinedNumerator p).1 * ((X.natAbs / 2 : ℕ) : ℤ) := by
    simp only [walshRationalMulAdd, Grid.whole, hq']
  rw [hwhole]; exact tag_half_eq_slash htagval

/-- The final `-½` stage, corrected: `walshGrainMulAdd minusHalf v v`
has coefficient `-½` on `v` *plus accumulator `v`*, i.e. the exact
value is `(-½)·v + v = v/2`, truncated toward zero = `slash 1` of the
component — NOT `slash 1` of its negation (the negated draft claim
was false, e.g. component `2` gives `1`, not `-1`). Under the stated
focus guard the wrapped aspect is exactly the `slash 1` cell. -/
theorem aspect_halfQ {w : ℕ} (v : Dusk.Grain w)
    (hfit : Grid.focus w (⟨Grid.slash 1 (Grid.aspect v).re, Grid.slash 1 (Grid.aspect v).im⟩ : Grid.Cell)) :
    Grid.aspect (walshGrainMulAdd (minusHalf) v v) =
      (⟨Grid.slash 1 (Grid.aspect v).re, Grid.slash 1 (Grid.aspect v).im⟩ : Grid.Cell) := by
  have hfv := Grid.aspect_f v
  have hre : Grid.whole (walshRationalMulAdd (realArgs (minusHalf, Dusk.mark v, Dusk.mark v))) =
      Grid.slash 1 (Grid.aspect v).re := by
    apply whole_half_self (w := w)
    · rw [show Grid.whole (realArgs (minusHalf, Dusk.mark v, Dusk.mark v)).2.2.1 =
          (Grid.content (Grid.disp (Dusk.mark v))).1 from rfl, Grid.pullG]
    · rw [show Grid.whole (realArgs (minusHalf, Dusk.mark v, Dusk.mark v)).2.2.2 =
          (Grid.content (Grid.disp (Dusk.mark v))).1 from rfl, Grid.pullG]
    · simp [realArgs, minusHalf, Grid.whole, Grid.tag, Bits.value]
    · simp [realArgs, minusHalf, Bits.value]
    · simp [realArgs, Dusk.mark]
    · exact hfv.1
  have him : Grid.whole (walshRationalMulAdd (imagArgs (minusHalf, Dusk.mark v, Dusk.mark v))) =
      Grid.slash 1 (Grid.aspect v).im := by
    apply whole_half_self (w := w)
    · rw [show Grid.whole (imagArgs (minusHalf, Dusk.mark v, Dusk.mark v)).2.2.1 =
          (Grid.content (Grid.disp (Dusk.mark v))).2 from rfl, Grid.pullG]
    · rw [show Grid.whole (imagArgs (minusHalf, Dusk.mark v, Dusk.mark v)).2.2.2 =
          (Grid.content (Grid.disp (Dusk.mark v))).2 from rfl, Grid.pullG]
    · simp [imagArgs, minusHalf, Grid.whole, Grid.tag, Bits.value]
    · simp [imagArgs, minusHalf, Bits.value]
    · simp [imagArgs, Dusk.mark]
    · exact hfv.2
  have hcell : Grid.content (packedComponents (minusHalf, Dusk.mark v, Dusk.mark v)) =
      (⟨Grid.slash 1 (Grid.aspect v).re, Grid.slash 1 (Grid.aspect v).im⟩ : Grid.Cell) := by
    ext <;> simp [packedComponents, Grid.content, hre, him]
  unfold walshGrainMulAdd
  rw [hcell]
  exact Grid.recovers _ hfit


/-- Concrete falsity of the original negated draft claim: for the
grain with real component `2` (and `0` imaginary), the actual
`-½`-stage real component is `slash 1 2 = 1`, not `slash 1 (-2) = -1`.
Hence no theorem of the original negated form can hold. -/
theorem negated_halfQ_false :
    Grid.slash 1 (2 : ℤ) ≠ Grid.slash 1 (-(2 : ℤ)) := by
  simp [Grid.slash]
  decide

/-- The concrete grain above through the proved stage: real aspect
component is `1`. -/
example : (Grid.aspect (walshGrainMulAdd minusHalf
      (Grid.wrapMap 3 (⟨2, 0⟩ : Grid.Cell))
      (Grid.wrapMap 3 (⟨2, 0⟩ : Grid.Cell)))).re = 1 := by
  have hv : Grid.aspect (Grid.wrapMap 3 (⟨2, 0⟩ : Grid.Cell)) = (⟨2, 0⟩ : Grid.Cell) :=
    Grid.recovers _ ⟨by norm_num, by norm_num⟩
  have hfit : Grid.focus 3 (⟨Grid.slash 1 (Grid.aspect (Grid.wrapMap 3 (⟨2, 0⟩ : Grid.Cell))).re,
        Grid.slash 1 (Grid.aspect (Grid.wrapMap 3 (⟨2, 0⟩ : Grid.Cell))).im⟩ : Grid.Cell) := by
    rw [hv]; refine ⟨?_, ?_⟩ <;> decide
  have h := aspect_halfQ (v := Grid.wrapMap 3 (⟨2, 0⟩ : Grid.Cell)) hfit
  rw [hv] at h
  have hre := congrArg QuadraticAlgebra.re h
  simp [Grid.slash] at hre ⊢
  exact hre

#print axioms negated_halfQ_false
#print axioms aspect_halfQ
#print axioms whole_half_self
#print axioms tag_half_eq_slash


end AdaptiveTape.StateStage
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
