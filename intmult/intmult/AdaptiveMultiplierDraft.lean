/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveAssembly
import AdaptiveRawAssembly
import SharpComparison

/-!
# Adaptive multiplier integration draft

The types below are the open proof obligations for the final assembly. The
draft connects the pinned raw row dispatcher to the sample reduction, carry
output, fixed-machine compiler, and worst-case comparison. All obligations
are explicit arguments to the assembly lemmas.

The forward and inverse route commands need the checked CRT layouts. The
permutation dispatcher needs the generated interchange frames and their actual
child ledgers. The Walsh dispatcher needs the generated predictor and repair
passes, the chronological row layout, and the rounding bound for that same
command. The reconstruction task needs the generated signed interpolation
and exact division on the sample bank accepted by the raw command.
-/

namespace AdaptiveTape.MultiplierDraft

open Filter Asymptotics
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open FixedCandidate FixedLayer FixedPoint DigitPacking ShortFourier.BatchWord Space

/-- The admitted widths and resource functions used by every raw stage. -/
structure RawParameters where
  cutoff : ℕ
  cutoff_ge : 2 ≤ cutoff
  directory : ∀ i : LargeInput cutoff, Directory i.val.width
  box_ge : ∀ i : LargeInput cutoff, 4 ≤ (box i.val.width).length
  address_ge : ∀ i : LargeInput cutoff, 1024 ≤ addressBits i.val.width
  arena : ℕ → ℕ
  crtTick : ℕ → ℕ
  rowTick : ℕ → ℕ
  inputFits : ∀ w, w ≤ arena w
  parkFits : ∀ i : LargeInput cutoff, arena i.val.width ≤ rowTick i.val.width
  phaseFits : ∀ i : LargeInput cutoff, phaseClock i.val.width ≤ rowTick i.val.width

def rawClock (p : RawParameters) (n : ℕ) : ℕ :=
  n + productClock n + p.crtTick n + 2 * wordClock p.rowTick n + p.arena n

/-- The route tasks must execute the directory attached to the actual input
width. Both directions use the arena and clock whose bounds are below. -/
structure RawCRT (p : RawParameters) : Prop where
  forward : EffectiveCRTAt (fun _ : Unit => p.cutoff) (fun _ => p.arena)
    (fun _ => p.crtTick) (fun _ i => route (p.directory i))
  inverse : EffectiveCRTAt (fun _ : Unit => p.cutoff) (fun _ => p.arena)
    (fun _ => p.crtTick) (fun _ i => afterInverseCRT (p.directory i))

/-- Each field includes the runtime command, its time and space certificates,
and its numerical row accuracy on all admitted inputs. -/
structure RawRowDispatch (p : RawParameters) : Prop where
  permutation : ∀ dir : Bool,
    EffectiveImplementsAt (P := Unit) (fun _ (i : LargeInput p.cutoff) => i.val.width)
      (fun _ => p.directory) (fun _ _ => dir) (fun _ => p.box_ge)
      (fun _ => p.arena) (fun _ => p.rowTick) .permutation
  walsh : ∀ dir : Bool,
    EffectiveImplementsAt (P := Unit) (fun _ (i : LargeInput p.cutoff) => i.val.width)
      (fun _ => p.directory) (fun _ _ => dir) (fun _ => p.box_ge)
      (fun _ => p.arena) (fun _ => p.rowTick) .walsh

structure RawRates (p : RawParameters) : Prop where
  time : ∃ C : ℝ, 0 < C ∧
    (∀ᶠ n in atTop, (p.crtTick n : ℝ) ≤ sharpTime C n) ∧
    (∀ᶠ n in atTop, (p.rowTick n : ℝ) ≤ sharpTime C n) ∧
    (∀ᶠ n in atTop, (p.arena n : ℝ) ≤ sharpTime C n)
  space : ∃ K : ℝ, 0 ≤ K ∧
    ∀ᶠ n in atTop, (p.arena n : ℝ) ≤ K * n * (sampleLogWidth n : ℝ) ^ (1 / 6 : ℝ)

/-- One call on the actual sample stream must produce a binary word for the
product. The outer command supplies the final padding to twice the width. -/
structure Reconstruction where
  ticks : ℕ → ℕ
  arena : ℕ → ℕ
  result : MultiplicationInput → Word
  task : BoundedTask (fun i : MultiplicationInput => ticks i.width)
    (fun i => arena i.width)
    (fun i => send (tally i.width,
      (sampleWidthWords i.width, selectedSampleStream i.width i.operands.1 i.operands.2)))
    (fun i => send (tally i.width, result i))
  length : ∀ i, (result i).length ≤ 2 * (sampleSplitCount i.width * sampleLimbWidth i.width)
  value : ∀ i, Bits.value (result i) = bitValue i.operands.1 * bitValue i.operands.2
  time : ∃ H : ℝ, 0 ≤ H ∧
    ∀ᶠ n in atTop, (ticks n : ℝ) ≤ H * n * (1 + Real.log n) ^ (1 / 2 : ℝ)
  space : ∃ J : ℝ, 0 ≤ J ∧ ∀ᶠ n in atTop, (arena n : ℝ) ≤ J * (n + 1)

theorem rawTask (p : RawParameters) (crt : RawCRT p) (rows : RawRowDispatch p) :
    BoundedTask (fun i : LargeInput p.cutoff => rawClock p i.val.width)
      (fun i => p.arena i.val.width) (fun i => send i.val.operands)
      (fun i => send (Lea.answer i.val.operands)) := by
  obtain ⟨cmd, registers, emit, positive, run⟩ :=
    RawPipeline.effectiveRawOfRows (P := Unit) (fun _ => p.cutoff) (fun _ => p.cutoff_ge)
      (fun _ => p.directory) (fun _ => p.box_ge) (fun _ => p.address_ge)
      (fun _ => p.arena) (fun _ => p.crtTick) (fun _ => p.rowTick)
      (fun _ => p.inputFits) (fun _ => p.parkFits) (fun _ => p.phaseFits)
      crt.forward crt.inverse rows.permutation rows.walsh
  exact (run ()).2.task

/-- Once the typed obligations hold, the compiler supplies one machine on
every positive width, with exact output, sharp time, and linear visited space. -/
theorem adaptiveMultiplier_sharp_of_draft (p : RawParameters) (crt : RawCRT p)
    (rows : RawRowDispatch p) (rates : RawRates p) (reconstruct : Reconstruction) :
    SharpWorstCaseSpec := by
  obtain ⟨C, hC, hcrt, hrow, harena⟩ := rates.time
  obtain ⟨D, hD, htime⟩ :=
    RawPipeline.rawClockOfRows_sharp p.crtTick p.rowTick p.arena hC hcrt hrow harena
  obtain ⟨K, hK, hrawSpace⟩ := rates.space
  obtain ⟨H, hH, hrecTime⟩ := reconstruct.time
  obtain ⟨J, hJ, hrecSpace⟩ := reconstruct.space
  exact sharp_of_large_raw_and_reconstruction p.cutoff (rawClock p) p.arena
    reconstruct.ticks reconstruct.arena reconstruct.result (rawTask p crt rows)
    reconstruct.task reconstruct.length reconstruct.value hD hK hH hJ
    htime hrawSpace hrecTime hrecSpace

theorem adaptiveMultiplier_comparison_of_draft (p : RawParameters) (crt : RawCRT p)
    (rows : RawRowDispatch p) (rates : RawRates p) (reconstruct : Reconstruction) :
    ∃ (A Q I : Type) (_ : Finite A) (_ : Finite Q) (_ : Finite I)
      (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
      (m : TM.Rule A Q I) (W : ℕ → ℕ) (S : ℕ),
      Function.Injective bit ∧ (∀ b, bit b ≠ sep ∧ bit b ≠ blank) ∧ sep ≠ blank ∧
      (∀ ε : ℝ, 0 < ε → (fun n => (W n : ℝ)) =o[atTop] fixedExponentTime ε) ∧
      (∀ n : ℕ, 0 < n → IsGreatest
        (haltingTimes m (initialConfig start inp bit sep blank) n) (W n)) ∧
      ∀ n : ℕ, 0 < n → ∀ x y : List Bool, x.length = n → y.length = n →
        let init := initialConfig start inp bit sep blank x y
        ∃ (t : ℕ) (finish : TM.Config A Q I) (z : List Bool),
          Trace (TM.advance m) init t finish ∧ TM.advance m finish = none ∧
          TM.whole blank (z.map bit) (finish.tape out) ∧ z.length = 2 * n ∧
          bitValue z = bitValue x * bitValue y ∧ VisitsAtMost m init t (S * n) :=
  (adaptiveMultiplier_sharp_of_draft p crt rows rates reconstruct).exists_machine_beats_fixedExponentBounds

#print axioms rawTask
#print axioms adaptiveMultiplier_sharp_of_draft
#print axioms adaptiveMultiplier_comparison_of_draft

end AdaptiveTape.MultiplierDraft
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
