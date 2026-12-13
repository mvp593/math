/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.PrecisionRecovery
import OAI.Computability.NearSquareRoot.PrecisionCarryConvolution
import OAI.Computability.NearSquareRoot.SynchronizedShortAxis
import OAI.Computability.NearSquareRoot.SynchronizedRecovery
import OAI.Computability.NearSquareRoot.SynchronizedProductWord
import OAI.Computability.NearSquareRoot.BoundedProgram
import OAI.Computability.NearSquareRoot.PrecisionProductPass
import WordHorner
import AdaptiveWalshRoot
import AdaptiveWalshSweep
import AdaptiveWalshSelected
import AdaptiveWalshSelectedSweep
import OAI.Computability.NearSquareRoot.PhysicalWalshCompileSelected
import OAI.Computability.NearSquareRoot.PhysicalWalshCompileNodeRoutedTotal
import OAI.Computability.NearSquareRoot.PhysicalWalshGrouped
import OAI.Computability.NearSquareRoot.FixedCandidate
import OAI.Computability.NearSquareRoot.FixedCandidateGuard
import OAI.Computability.NearSquareRoot.ProductCanonical

set_option maxHeartbeats 1000000

/-! # Raw integer multiplication: numerical exit contract

This module records the checked numerical recovery boundary and the raw
caller’s padded output ABI. It reuses the pinned convolution and exact-recovery
results and gives a generic fixed-tape composition lemma for the six physical
stages. The instantiated Walsh/layout stages and their generated raw task are
still required to close the full raw-multiplier contract.
-/

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Code

namespace RawPipeline

variable {ι : Type*} [Fintype ι]

open OAI.Computability.NearSquareRoot.Space
open private tag_task short_task input_count from OAI.Computability.NearSquareRoot.FixedCandidateGuard

/-- Canonical fixed-width output encoding used by the interpolation caller. -/
def paddedProductWord (w : ℕ) (x y : Bits.Word) : Bits.Word :=
  Bits.short (2*w) (Bits.value x * Bits.value y)

/-- The canonical output has exactly twice the input width and retains the
ordinary product value when both inputs fit that width. This covers leading
zeroes and zero operands without a special output branch. -/
theorem paddedProductWord_exact (w : ℕ) (x y : Bits.Word)
    (hx : x.length = w) (hy : y.length = w) :
    (paddedProductWord w x y).length = 2*w ∧
      Bits.value (paddedProductWord w x y) = Bits.value x * Bits.value y := by
  have hxf := Bits.value_lt x
  have hyf := Bits.value_lt y
  rw [hx] at hxf
  rw [hy] at hyf
  have hprod : Bits.value x * Bits.value y < 2^(2*w) := by
    calc
      Bits.value x * Bits.value y < 2^w * 2^w :=
        Nat.mul_lt_mul_of_lt_of_le hxf hyf.le (by positivity)
      _ = 2^(2*w) := by rw [← pow_add]; congr 1; omega
  constructor
  · simp [paddedProductWord]
  · simp [paddedProductWord, Nat.mod_eq_of_lt hprod]

/-- Use the pinned finite-prefix product branch below the adaptive cutoff.
The width test retains both operands and charges its full linear overhead. -/
theorem rawTask_allWidths (K : ℕ) (T A : ℕ → ℕ)
    (large : BoundedTask (fun i : FixedCandidate.LargeInput K => T i.val.width)
      (fun i => A i.val.width) (fun i => send i.val.operands)
      (fun i => send (Lea.answer i.val.operands))) :
    BoundedTask (fun i : MultiplicationInput => i.width + T i.width)
      (fun i => 21 * i.width + A i.width)
      (fun i => send i.operands) (fun i => send (Lea.answer i.operands)) := by
  let cap (i : MultiplicationInput) := A i.width + 8 * i.width
  have above := large.on fun i : longS K =>
    (⟨i.val, Nat.le_of_not_gt (of_decide_eq_false i.property)⟩ : FixedCandidate.LargeInput K)
  have branches := BoundedTask.control
    (t := fun i : MultiplicationInput => T i.width) (s := cap)
    (src := fun i : MultiplicationInput => send i.operands)
    (dst := fun i : MultiplicationInput => send (Lea.answer i.operands))
    (fun i : MultiplicationInput => tags K i)
    (above.mono (fun _ => le_rfl) (fun _ => Nat.le_add_right _ _))
    ((short_task K).mono (fun _ => Nat.zero_le _) (fun _ => Nat.le_add_left _ _))
  apply ((BoundedTask.of_time (tag_task K)).compose branches).mono (fun _ => le_rfl)
  intro i
  rw [input_count]
  have hn : 1 ≤ i.width := i.property
  dsimp only [cap]
  omega

/-- The word required by the interpolation row caller is exactly the canonical
fixed-width raw output above, at the operand width selected by that caller. -/
theorem sampleCallWord_paddedProduct (u r : ℕ) (p : SamplePairInput u r) :
    sampleCallWord p = paddedProductWord (interpolationOperandWidth u r)
      (sampleOperandWord p.val.1) (sampleOperandWord p.val.2) := rfl

theorem sampleCallWord_exact (u r : ℕ) (p : SamplePairInput u r) :
    (sampleCallWord p).length = 2 * interpolationOperandWidth u r ∧
      Bits.value (sampleCallWord p) =
        Bits.value (sampleOperandWord p.val.1) * Bits.value (sampleOperandWord p.val.2) := by
  have widths := sampleOperandPair_widths u r p
  have h := paddedProductWord_exact (interpolationOperandWidth u r)
    (sampleOperandWord p.val.1) (sampleOperandWord p.val.2) widths.1 widths.2
  simpa only [sampleCallWord_paddedProduct] using h

/-- Adapt a fixed-width product task directly to the raw ABI consumed by the
interpolation caller. This keeps the physical executor's output expression in
the canonical padded-product form while exposing `sampleCallWord` to the
shared sample-bank composition. -/
theorem paddedRawTask_to_sampleCall (u r t v : ℕ)
    (raw : BoundedTask (fun _ : SamplePairInput u r => t) (fun _ => v)
      (fun p => send (sampleOperandWord p.val.1, sampleOperandWord p.val.2))
      (fun p => send (paddedProductWord (interpolationOperandWidth u r)
        (sampleOperandWord p.val.1) (sampleOperandWord p.val.2)))) :
    BoundedTask (fun _ : SamplePairInput u r => t) (fun _ => v)
      (fun p => send (sampleOperandWord p.val.1, sampleOperandWord p.val.2))
      (fun p => send (sampleCallWord p)) := by
  exact raw.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => congrArg send (sampleCallWord_paddedProduct u r p).symm)

/-- Compose the padded raw executor with the actual interpolation operand
preparation. This gives the sample-call task consumed by the serial bank/fold
interfaces while preserving the raw executor's time and visited-space bounds. -/
theorem interpolationCall_of_paddedRawTask (u r t v : ℕ)
    (raw : BoundedTask (fun _ : SamplePairInput u r => t) (fun _ => v)
      (fun p => send (sampleOperandWord p.val.1, sampleOperandWord p.val.2))
      (fun p => send (paddedProductWord (interpolationOperandWidth u r)
        (sampleOperandWord p.val.1) (sampleOperandWord p.val.2)))) :
    BoundedTask
      (fun p : SamplePairInput u r => sampleOperandTime p.val.1 +
        (size (sampleOperandWord p.val.1) + sampleOperandTime p.val.2) + t)
      (fun p => max (max (sampleOperandSpace p.val.1 +
        size (sampleOperandPacked p.val.2))
        (sampleOperandSpace p.val.2 + size (sampleOperandWord p.val.1))) v)
      (fun p => send (sampleOperandPacked p.val.1, sampleOperandPacked p.val.2))
      (fun p => send (paddedProductWord (interpolationOperandWidth u r)
        (sampleOperandWord p.val.1) (sampleOperandWord p.val.2))) := by
  exact interpolationSampleCall_bounded u r t v
    (paddedRawTask_to_sampleCall u r t v raw)

/-- Use a single MSB-first raw multiplication command at varying sample
widths. Reversing both operands and the padded result has linear cost and
requires space for only the current sample. -/
theorem msbRawTask_to_sampleCalls {I : Type} (u r t s : I → ℕ)
    (p : (i : I) → SamplePairInput (u i) (r i)) :
    let pair i := (sampleOperandWord (p i).val.1, sampleOperandWord (p i).val.2)
    let reversed i := ((pair i).1.reverse, (pair i).2.reverse)
    let answer i := OAI.Computability.IntegerMultiplication.Lea.answer (reversed i)
    BoundedTask t s (fun i => send (reversed i)) (fun i => send (answer i)) →
      BoundedTask
        (fun i => size (pair i) + t i + size (answer i))
        (fun i => max ((send (pair i)).count + size (pair i))
          (max (s i) ((send (answer i)).count + size (answer i))))
        (fun i => send (pair i))
        (fun i => send (sampleCallWord (p i))) := by
  intro pair reversed answer core
  let w i := interpolationOperandWidth (u i) (r i)
  have widths (i : I) : (pair i).1.length = w i ∧ (pair i).2.length = w i :=
    sampleOperandPair_widths (u i) (r i) (p i)
  have revWidths (i : I) : (reversed i).1.length = w i ∧ (reversed i).2.length = w i := by
    simpa only [reversed, List.length_reverse] using widths i
  have inReverse : BoundedTask
      (fun p => size (pair p))
      (fun p => (send (pair p)).count + size (pair p))
      (fun p => send (pair p)) (fun p => send (reversed p)) := by
    have reversePair : Easy (fun xy : Bits.Word × Bits.Word => (xy.1.reverse, xy.2.reverse)) :=
      (Easy.fst.compose Easy.reverse).pair (Easy.snd.compose Easy.reverse)
    exact Space.BoundedTask.of_time (reversePair.on pair)
  have outReverse : BoundedTask
      (fun p => size (OAI.Computability.IntegerMultiplication.Lea.answer (reversed p)))
      (fun p => (send (OAI.Computability.IntegerMultiplication.Lea.answer (reversed p))).count +
        size (OAI.Computability.IntegerMultiplication.Lea.answer (reversed p)))
      (fun p => send (OAI.Computability.IntegerMultiplication.Lea.answer (reversed p)))
      (fun p => send ((OAI.Computability.IntegerMultiplication.Lea.answer (reversed p)).reverse)) := by
    exact Space.BoundedTask.of_time
      (Easy.reverse.on (fun p => OAI.Computability.IntegerMultiplication.Lea.answer (reversed p)))
  have answerEq (i : I) :
      (OAI.Computability.IntegerMultiplication.Lea.answer (reversed i)).reverse =
        sampleCallWord (p i) := by
    have h := ProductRecovery.product_postcondition_iff
      (reversed i).1 (reversed i).2 (sampleCallWord (p i)).reverse
      (revWidths i).1 (revWidths i).2
    obtain ⟨hlen, hvalue⟩ := sampleCallWord_exact (u i) (r i) (p i)
    have canonical := h.mp ⟨by simpa only [List.length_reverse] using hlen,
      by simpa only [reversed, pair, endianness, List.reverse_reverse] using hvalue⟩
    simpa only [List.reverse_reverse] using congrArg List.reverse canonical.symm
  have composed := inReverse.compose (core.compose outReverse)
  exact composed.conform (fun i => (Nat.add_assoc (size (pair i)) (t i) (size (answer i))).symm)
    (fun _ => rfl)
    (fun _ => rfl) (fun p => congrArg send (answerEq p))

/-- The pinned fixed-candidate assembly supplies the MSB-first task when its
guarded layout and forward/adjoint commands have been certified. -/
theorem fixedCandidateSampleRawTask_uniform {I : Type} (u r : I → ℕ)
    (p : (i : I) → SamplePairInput (u i) (r i))
    (hw : ∀ i, 2 ≤ interpolationOperandWidth (u i) (r i))
    (directory : ∀ i, FixedCandidate.Directory (interpolationOperandWidth (u i) (r i)))
    (plan : ∀ i, FixedCandidate.Plan (directory i))
    (clocks : FixedCandidate.Clocks)
    (transports : FixedCandidate.Transports
      (fun i => interpolationOperandWidth (u i) (r i)) directory plan clocks) :
    let w i := interpolationOperandWidth (u i) (r i)
    let pair i := (sampleOperandWord (p i).val.1, sampleOperandWord (p i).val.2)
    let answer i := Lea.answer ((pair i).1.reverse, (pair i).2.reverse)
    BoundedTask
      (fun i => size (pair i) + clocks.total (w i) + size (answer i))
      (fun i => max ((send (pair i)).count + size (pair i))
        (max (w i) ((send (answer i)).count + size (answer i))))
      (fun i => send (pair i))
      (fun i => send (sampleCallWord (p i))) := by
  intro w pair answer
  let reversed i := ((pair i).1.reverse, (pair i).2.reverse)
  have widths (i : I) : (reversed i).1.length = w i ∧ (reversed i).2.length = w i := by
    simpa only [reversed, List.length_reverse] using sampleOperandPair_widths (u i) (r i) (p i)
  have core := FixedCandidate.assemble
    (n := w) hw directory plan clocks transports
    reversed (fun i => (widths i).1) (fun i => (widths i).2)
  exact msbRawTask_to_sampleCalls u r (clocks.total ∘ w) w p core

theorem fixedCandidateSampleRawTask (u r : ℕ)
    (hw : 2 ≤ interpolationOperandWidth u r)
    (directory : ∀ _p : SamplePairInput u r,
      OAI.Computability.NearSquareRoot.FixedCandidate.Directory
        (interpolationOperandWidth u r))
    (plan : ∀ p, OAI.Computability.NearSquareRoot.FixedCandidate.Plan (directory p))
    (clocks : OAI.Computability.NearSquareRoot.FixedCandidate.Clocks)
    (transports : OAI.Computability.NearSquareRoot.FixedCandidate.Transports
      (fun _ : SamplePairInput u r => interpolationOperandWidth u r)
      directory plan clocks) :
    BoundedTask
      (fun p : SamplePairInput u r =>
        size (sampleOperandWord p.val.1, sampleOperandWord p.val.2) +
          clocks.total (interpolationOperandWidth u r) +
          size (OAI.Computability.IntegerMultiplication.Lea.answer
            ((sampleOperandWord p.val.1).reverse,
              (sampleOperandWord p.val.2).reverse)))
      (fun p => max
        ((send (sampleOperandWord p.val.1, sampleOperandWord p.val.2)).count +
          size (sampleOperandWord p.val.1, sampleOperandWord p.val.2))
        (max (interpolationOperandWidth u r)
          ((send (OAI.Computability.IntegerMultiplication.Lea.answer
            ((sampleOperandWord p.val.1).reverse,
              (sampleOperandWord p.val.2).reverse))).count +
            size (OAI.Computability.IntegerMultiplication.Lea.answer
              ((sampleOperandWord p.val.1).reverse,
                (sampleOperandWord p.val.2).reverse)))))
      (fun p => send (sampleOperandWord p.val.1, sampleOperandWord p.val.2))
      (fun p => send (sampleCallWord p)) :=
  fixedCandidateSampleRawTask_uniform (fun _ => u) (fun _ => r) id
    (fun _ => hw) directory plan clocks transports

/-- The completed forward, pointwise, inverse, and scale stages at a padded
box. Exact coefficient semantics are supplied separately by the synchronized
short-axis/CRT theorem at the target coordinates; they are not part of the
numerical execution certificate. -/
structure NumericalCertificate (k : ℕ)
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (a b : EuclideanSpace ℂ ι) where
  forwardLeft : ι → FixedPoint.Record k
  forwardRight : ι → FixedPoint.Record k
  inverseResult : ι → FixedPoint.Record k
  scaleRecord : FixedPoint.Record k
  idealScale : ℝ
  roundedScale : ℝ
  roundedScale_value : FixedPoint.value k scaleRecord = (roundedScale : ℂ)
  scale_bound : |idealScale| ≤ (2 : ℝ)^k
  scale_error : |roundedScale - idealScale| ≤ 1 / (2 : ℝ)^(70*k)
  left_norm : ‖a‖ ≤ (2 : ℝ)^(4*k)
  right_norm : ‖b‖ ≤ (2 : ℝ)^(4*k)
  left_accuracy : ‖FixedPoint.recordArray forwardLeft - U a‖ ≤
    1 / (2 : ℝ)^(40*k)
  right_accuracy : ‖FixedPoint.recordArray forwardRight - U b‖ ≤
    1 / (2 : ℝ)^(40*k)
  inverse_accuracy :
    let p := FixedPoint.recordArray (FixedPoint.productArray forwardLeft forwardRight)
    ‖p‖ ≤ (2 : ℝ)^(12*k) →
      ‖FixedPoint.recordArray inverseResult - U.symm p‖ ≤
        1 / (2 : ℝ)^(40*k)

/-- Applying the pinned pointwise/inverse/scale error estimate to a certified
forward/inverse execution leaves every target coefficient within one quarter
of its exact integer. -/
theorem scaledCoefficient_within_quarter {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card ι ≤ 2^k)
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (a b : EuclideanSpace ℂ ι) (cert : NumericalCertificate k U a b) :
    ‖FixedPoint.recordArray
        (fun i => FixedPoint.multiply k cert.scaleRecord (cert.inverseResult i)) -
      cert.idealScale • U.symm (pointwiseProduct (U a) (U b))‖ ≤ 1 / 4 := by
  exact FixedPoint.recordConvolution_error hk hcard U a b
    cert.forwardLeft cert.forwardRight cert.inverseResult cert.scaleRecord
    cert.idealScale cert.roundedScale cert.roundedScale_value cert.scale_bound
    cert.scale_error cert.left_norm cert.right_norm cert.left_accuracy
    cert.right_accuracy cert.inverse_accuracy

/-- Every coordinate of the actual recovered word is the exact coefficient
from the Fourier/CRT certificate. -/
theorem recoveredCoefficient_exact {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card ι ≤ 2^k)
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (a b : EuclideanSpace ℂ ι) (cert : NumericalCertificate k U a b)
    (i : ι) (c : ℕ)
    (hc : ((cert.idealScale : ℂ) • U.symm
      (pointwiseProduct (U a) (U b))) i = (c : ℂ)) :
    Bits.value (FixedPoint.recoverWord
      (FixedPoint.multiply k cert.scaleRecord (cert.inverseResult i))) = c := by
  exact FixedPoint.recoverWord_correct hk hcard U a b cert.forwardLeft
    cert.forwardRight cert.inverseResult cert.scaleRecord cert.idealScale
    cert.roundedScale cert.roundedScale_value cert.scale_bound cert.scale_error
    cert.left_norm cert.right_norm cert.left_accuracy cert.right_accuracy
    cert.inverse_accuracy i c hc

/-- Given the selected Fourier/CRT transform's exact-integrality theorem,
recover every coefficient entrywise through the physical P192 word
conversion. -/
theorem recoverAllCoefficients {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card ι ≤ 2^k)
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (a b : EuclideanSpace ℂ ι) (cert : NumericalCertificate k U a b)
    (idealCoeff : ∀ i, ∃ c : ℕ,
      ((cert.idealScale : ℂ) • U.symm
        (pointwiseProduct (U a) (U b))) i = (c : ℂ)) :
    ∀ i, ∃ c : ℕ,
      Bits.value (FixedPoint.recoverWord
        (FixedPoint.multiply k cert.scaleRecord (cert.inverseResult i))) = c ∧
      ((cert.idealScale : ℂ) • U.symm
        (pointwiseProduct (U a) (U b))) i = (c : ℂ) := by
  intro i
  obtain ⟨c, hc⟩ := idealCoeff i
  exact ⟨c, recoveredCoefficient_exact hk hcard U a b cert i c hc, hc⟩

/-- Exact coefficient recovery after the pinned cyclic-convolution identity.
The premise `spectral` is the forward/pointwise/inverse Fourier identity for
the selected synchronized transform; the cyclic-to-ordinary equality is
reused from `PrecisionCarryConvolution.cyclicDigit_convolution`. -/
theorem recoveredCyclicCoefficient_exact {S h k : ℕ} [NeZero S]
    (hk : 1 ≤ k) (hcard : Fintype.card (ZMod S) ≤ 2^k)
    (U : EuclideanSpace ℂ (ZMod S) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod S))
    (a b : EuclideanSpace ℂ (ZMod S))
    (cert : NumericalCertificate (ι := ZMod S) k U a b)
    (x y : Fin S → ℕ)
    (hx : ∀ i, h ≤ i.val → x i = 0)
    (hy : ∀ i, h ≤ i.val → y i = 0)
    (hpad : 2*h ≤ S) (t : Fin S)
    (spectral : ((cert.idealScale : ℂ) • U.symm
      (pointwiseProduct (U a) (U b))) (ZMod.finEquiv S t) =
        ∑ u : ZMod S, cyclicDigit x u *
          cyclicDigit y (ZMod.finEquiv S t - u)) :
    Bits.value (FixedPoint.recoverWord
      (FixedPoint.multiply k cert.scaleRecord
        (cert.inverseResult (ZMod.finEquiv S t)))) = ordinaryCoefficient x y t := by
  apply recoveredCoefficient_exact hk hcard U a b cert (ZMod.finEquiv S t)
  rw [spectral]
  exact cyclicDigit_convolution x y hx hy hpad t

/-- The pinned synchronized padded Fourier/CRT transform specializes the
generic recovery theorem to ordinary radix-digit coefficients.  This is the
actual residue-box transform from `SynchronizedRecovery`, rather than an
assumed spectral identity. -/
theorem recoveredPaddedCRT_coefficient_exact
    {S h k : ℕ} [NeZero S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (axis boxWidth : ι → ℕ) [∀ i, NeZero (axis i)]
    (e : ZMod S ≃+ ResidueFourier.Box axis)
    (hk : 1 ≤ k)
    (hcard : Fintype.card (ResidueFourier.PaddedBox axis boxWidth) ≤ 2^k)
    (f g : Fin S → ℕ)
    (hf : ∀ i, h ≤ i.val → f i = 0)
    (hg : ∀ i, h ≤ i.val → g i = 0)
    (hS : 2*h ≤ S) (t : Fin S)
    (cert : NumericalCertificate k
      (ResidueFourier.paddedIsometry axis boxWidth)
      (ResidueFourier.paddedArray axis boxWidth
        (cyclicDigit f ∘ e.symm))
      (ResidueFourier.paddedArray axis boxWidth
        (cyclicDigit g ∘ e.symm)))
    (hscale : cert.idealScale =
      Real.sqrt (Fintype.card (ResidueFourier.Box axis))) :
    Bits.value (FixedPoint.recoverWord
      (FixedPoint.multiply k cert.scaleRecord
        (cert.inverseResult
          (SynchronizedPadding.occupied (fun j => Fin (boxWidth j))
            (e (ZMod.finEquiv S t)))))) = ordinaryCoefficient f g t := by
  apply recoveredCoefficient_exact hk hcard _ _ _ cert
    (SynchronizedPadding.occupied (fun j => Fin (boxWidth j))
      (e (ZMod.finEquiv S t)))
  rw [hscale]
  exact ResidueFourier.paddedIsometry_ordinary axis boxWidth e f g hf hg hS t

/-- The pinned padded-CRT product-word theorem discharges the whole exact
fixed-width output contract once the forward records and adjoint records meet
the certified numerical accuracy bounds. It supplies its pinned square-root
scale and reuses the exact CRT coefficient identity and final carry pass rather
than reproving them here. -/
theorem numericalCertificate_paddedCRT_productWord
    {d n : ℕ} [NeZero n]
    (axis boxWidth : Fin d → ℕ) [∀ i, NeZero (axis i)]
    [NeZero (∏ i, axis i)]
    (cop : Pairwise fun i j => (axis i).Coprime (axis j))
    (hn : 2 ≤ n)
    (hcard : Fintype.card (ResidueFourier.PaddedBox axis boxWidth) =
      DigitPacking.capacity n)
    (hvol : 2 * DigitPacking.count n ≤ ∏ i, axis i)
    (x y : Bits.Word) (hx : x.length = n) (hy : y.length = n)
    (cert : NumericalCertificate (DigitPacking.addressBits n)
      (ResidueFourier.paddedIsometry axis boxWidth)
      (ResidueFourier.residueOperand axis boxWidth cop n x)
      (ResidueFourier.residueOperand axis boxWidth cop n y)) :
    let z := ResidueFourier.productWord axis boxWidth cop n cert.inverseResult
    z.length = 2*n ∧ bitValue z = bitValue x * bitValue y := by
  let k := DigitPacking.addressBits n
  have hfx : ‖FixedPoint.recordArray cert.forwardLeft -
      ResidueFourier.paddedIsometry axis boxWidth
        (ResidueFourier.residueOperand axis boxWidth cop n x)‖ ≤
        1 / (2:ℝ)^(40*k) := cert.left_accuracy
  have hfy : ‖FixedPoint.recordArray cert.forwardRight -
      ResidueFourier.paddedIsometry axis boxWidth
        (ResidueFourier.residueOperand axis boxWidth cop n y)‖ ≤
        1 / (2:ℝ)^(40*k) := cert.right_accuracy
  have hinv :
      (let p := FixedPoint.recordArray
        (FixedPoint.productArray cert.forwardLeft cert.forwardRight)
       ‖p‖ ≤ (2:ℝ)^(12*k) →
        ‖FixedPoint.recordArray cert.inverseResult -
          (ResidueFourier.paddedIsometry axis boxWidth).symm p‖ ≤
            1 / (2:ℝ)^(40*k)) := cert.inverse_accuracy
  have hout := ResidueFourier.productWord_correct axis boxWidth cop hn hcard hvol
    x y hx hy cert.forwardLeft cert.forwardRight cert.inverseResult hfx hfy hinv
  simpa only [k] using hout

/-- The pinned product word is MSB-first; reversing it gives the raw pipeline's
fixed-width `Bits.short` output.  With input words interpreted by `Bits.value`,
the synchronized CRT operand is formed from their reversals, matching the
pinned `bitValue` convention. -/
theorem numericalCertificate_paddedCRT_output
    {d n : ℕ} [NeZero n]
    (axis boxWidth : Fin d → ℕ) [∀ i, NeZero (axis i)]
    [NeZero (∏ i, axis i)]
    (cop : Pairwise fun i j => (axis i).Coprime (axis j))
    (hn : 2 ≤ n)
    (hcard : Fintype.card (ResidueFourier.PaddedBox axis boxWidth) =
      DigitPacking.capacity n)
    (hvol : 2 * DigitPacking.count n ≤ ∏ i, axis i)
    (x y : Bits.Word) (hx : x.length = n) (hy : y.length = n)
    (cert : NumericalCertificate (DigitPacking.addressBits n)
      (ResidueFourier.paddedIsometry axis boxWidth)
      (ResidueFourier.residueOperand axis boxWidth cop n x.reverse)
      (ResidueFourier.residueOperand axis boxWidth cop n y.reverse)) :
    (ResidueFourier.productWord axis boxWidth cop n cert.inverseResult).reverse =
      paddedProductWord n x y := by
  let z := ResidueFourier.productWord axis boxWidth cop n cert.inverseResult
  let k := DigitPacking.addressBits n
  have hfx : ‖FixedPoint.recordArray cert.forwardLeft -
      ResidueFourier.paddedIsometry axis boxWidth
        (ResidueFourier.residueOperand axis boxWidth cop n x.reverse)‖ ≤
        1 / (2:ℝ)^(40*k) := cert.left_accuracy
  have hfy : ‖FixedPoint.recordArray cert.forwardRight -
      ResidueFourier.paddedIsometry axis boxWidth
        (ResidueFourier.residueOperand axis boxWidth cop n y.reverse)‖ ≤
        1 / (2:ℝ)^(40*k) := cert.right_accuracy
  have hinv :
      (let p := FixedPoint.recordArray
        (FixedPoint.productArray cert.forwardLeft cert.forwardRight)
       ‖p‖ ≤ (2:ℝ)^(12*k) →
        ‖FixedPoint.recordArray cert.inverseResult -
          (ResidueFourier.paddedIsometry axis boxWidth).symm p‖ ≤
            1 / (2:ℝ)^(40*k)) := cert.inverse_accuracy
  have hout := ResidueFourier.productWord_correct axis boxWidth cop hn hcard hvol
    x.reverse y.reverse (by simp [hx]) (by simp [hy])
    cert.forwardLeft cert.forwardRight cert.inverseResult hfx hfy hinv
  have hzlen : z.length = 2*n := by
    simpa only [z] using hout.1
  have hxf := Bits.value_lt x
  have hyf := Bits.value_lt y
  rw [hx] at hxf
  rw [hy] at hyf
  have hprod : Bits.value x * Bits.value y < 2^(2*n) := by
    calc
      Bits.value x * Bits.value y < 2^n * 2^n :=
        Nat.mul_lt_mul_of_lt_of_le hxf hyf.le (by positivity)
      _ = 2^(2*n) := by rw [← pow_add]; congr 1; omega
  have hzvalue : Bits.value z.reverse = Bits.value x * Bits.value y := by
    rw [← endianness z]
    rw [hout.2]
    rw [endianness x.reverse, endianness y.reverse]
    simp
  apply Bits.word_inject
  · rw [List.length_reverse, hzlen]
    simp [paddedProductWord]
  · simpa [paddedProductWord, Nat.mod_eq_of_lt hprod] using hzvalue

/-- Consumer-facing form of the numerical CRT theorem: at the interpolation
operand width, reversing the pinned product word yields precisely the padded
sample word sent by `WordHorner`. This is a semantic contract for a future
physical raw task, not a bounded executor claim. -/
theorem numericalCertificate_sampleCall
    {u r : ℕ} [NeZero (interpolationOperandWidth u r)]
    (p : SamplePairInput u r)
    {d : ℕ}
    (axis boxWidth : Fin d → ℕ) [∀ i, NeZero (axis i)]
    [NeZero (∏ i, axis i)]
    (cop : Pairwise fun i j => (axis i).Coprime (axis j))
    (hwidth : 2 ≤ interpolationOperandWidth u r)
    (hcard : Fintype.card (ResidueFourier.PaddedBox axis boxWidth) =
      DigitPacking.capacity (interpolationOperandWidth u r))
    (hvol : 2 * DigitPacking.count (interpolationOperandWidth u r) ≤ ∏ i, axis i)
    (cert : NumericalCertificate (DigitPacking.addressBits (interpolationOperandWidth u r))
      (ResidueFourier.paddedIsometry axis boxWidth)
      (ResidueFourier.residueOperand axis boxWidth cop (interpolationOperandWidth u r)
        (sampleOperandWord p.val.1).reverse)
      (ResidueFourier.residueOperand axis boxWidth cop (interpolationOperandWidth u r)
        (sampleOperandWord p.val.2).reverse)) :
    (ResidueFourier.productWord axis boxWidth cop (interpolationOperandWidth u r)
      cert.inverseResult).reverse = sampleCallWord p := by
  simpa only [sampleCallWord_paddedProduct] using
    (numericalCertificate_paddedCRT_output
      (n := interpolationOperandWidth u r) axis boxWidth cop hwidth hcard hvol
      (sampleOperandWord p.val.1) (sampleOperandWord p.val.2)
      (sampleOperandPair_widths u r p).1 (sampleOperandPair_widths u r p).2 cert)

/-- Pinned P192 carry execution with the exact raw padded-output convention.
The coefficient stream is supplied in ordinary radix order; the coefficient
identity is the semantic postcondition provided by the CRT recovery stage. The
physical task itself charges the compact carry preparation, three carry passes,
and final reversal, with additive time and peak visited-space bounds. -/
theorem carryRecovery_paddedBoundedTask
    {I : Type}
    (n b h m N k : I → ℕ)
    (x y : I → Bits.Word)
    (hx : ∀ i, (x i).length = n i) (hy : ∀ i, (y i).length = n i)
    (hn : ∀ i, n i ≤ b i*h i) (hm : ∀ i, 2*h i ≤ m i)
    (words : (i : I) → Fin (m i) → Bits.Word)
    (hwidth : ∀ i j, (words i j).length ≤ 3*b i)
    (hcoeff : ∀ i j, Bits.value (words i j) =
      ordinaryCoefficient (unpackDigits (b i) (m i) (x i).reverse)
        (unpackDigits (b i) (m i) (y i).reverse) j)
    (hmN : ∀ i, m i ≤ N i) (hb : ∀ i, b i ≤ 2*k i)
    (hnNk : ∀ i, n i ≤ N i*k i)
    (hN : ∀ i, 1 ≤ N i) (hk : ∀ i, 1 ≤ k i) :
    BoundedTask
      (fun i => N i*k i +
        size (finishCarry (carryPacket (n i) (b i) (words i))))
      (fun i => max
        ((send (tally (n i), tally (b i), List.ofFn (words i))).count + N i*k i)
        ((send (finishCarry (carryPacket (n i) (b i) (words i)))).count +
          size (finishCarry (carryPacket (n i) (b i) (words i)))))
      (fun i => send (tally (n i), tally (b i), List.ofFn (words i)))
      (fun i => send (paddedProductWord (n i) (x i) (y i))) := by
  let carryWord i := finishCarry (carryPacket (n i) (b i) (words i))
  have hcanonical (i : I) : (carryWord i).reverse = paddedProductWord (n i) (x i) (y i) := by
    have hcarry := finishCarry_product (x i).reverse (y i).reverse
      (by simpa using hx i) (by simpa using hy i) (hn i) (hm i) (words i)
      (hwidth i) (hcoeff i)
    have hlen : (carryWord i).length = 2*n i := by simpa [carryWord] using hcarry.1
    have hbits : bitValue (carryWord i) =
        bitValue (x i).reverse * bitValue (y i).reverse := by
      simpa [carryWord] using hcarry.2
    have hxf := Bits.value_lt (x i)
    have hyf := Bits.value_lt (y i)
    rw [hx i] at hxf
    rw [hy i] at hyf
    have hprod : Bits.value (x i) * Bits.value (y i) < 2^(2*n i) := by
      calc
        Bits.value (x i) * Bits.value (y i) < 2^(n i) * 2^(n i) :=
          Nat.mul_lt_mul_of_lt_of_le hxf hyf.le (by positivity)
        _ = 2^(2*n i) := by rw [← pow_add]; congr 1; omega
    apply Bits.word_inject
    · simp [paddedProductWord, hlen]
    · simpa [paddedProductWord, Nat.mod_eq_of_lt hprod] using
        (calc
          Bits.value (carryWord i).reverse = bitValue (carryWord i) :=
            (endianness (carryWord i)).symm
          _ = bitValue (x i).reverse * bitValue (y i).reverse := hbits
          _ = Bits.value (x i) * Bits.value (y i) := by
            rw [endianness (x i).reverse, endianness (y i).reverse]
            simp)
  have carryRun := finishCarry_compact n b m N k words hwidth hmN hb hnNk hN hk
  have carryTask : BoundedTask (fun i => N i*k i)
      (fun i => (send (tally (n i), tally (b i), List.ofFn (words i))).count + N i*k i)
      (fun i => send (tally (n i), tally (b i), List.ofFn (words i)))
      (fun i => send (carryWord i)) := by
    exact Space.BoundedTask.of_time (carryRun.conform (fun _ => rfl)
      (fun _ => rfl) (fun _ => by simp [carryWord]))
  have reverseTask : BoundedTask (fun i => size (carryWord i))
      (fun i => (send (carryWord i)).count + size (carryWord i))
      (fun i => send (carryWord i)) (fun i => send ((carryWord i).reverse)) := by
    exact Space.BoundedTask.of_time (Easy.reverse.on carryWord)
  exact (carryTask.compose reverseTask).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg send (hcanonical i))

/-- Pinned physical pointwise multiplication for the transform records. The
serialized input/output and its local time/space charge are exactly those used
by the six-stage raw ledger below. -/
theorem pointwiseRecords_bounded {I : Type} (N k : I → ℕ)
    (x y : (i : I) → Fin (N i) → FixedPoint.Record (k i))
    (hN : ∀ i, N i = 2^(k i)) :
    BoundedTask (fun i => (N i+1) * GridTask.recordCost (k i))
      (fun i => (N i+1) * (k i+1))
      (fun i => send
        (List.ofFn (fun j => Dusk.mark (x i j)),
          List.ofFn (fun j => Dusk.mark (y i j))))
      (fun i => send
        (List.ofFn fun j => Dusk.mark (FixedPoint.multiply (k i) (x i j) (y i j)))) := by
  exact ProductPass.pointwiseSeparate N k x y hN

private def recoverMarkedPair (k : ℕ) (p : Dusk.Pair) : Bits.Word :=
  Birch.roundedG (Code.tally (70*k), p)

private theorem recoverMarkedPair_easy (k : ℕ) :
    Easy (recoverMarkedPair k) := by
  unfold recoverMarkedPair
  fun_prop

/-- After the inverse transform, multiply each rounded record by the pinned
square-root scale, then recover its integer coefficient word. The first pass
is the pinned physical pointwise task; mapping P192's finite signed-word
recovery over its output is a bounded Easy task. This exposes the exact
coefficient-word bank consumed by `carryRecovery_paddedBoundedTask`. -/
theorem numericalScaleAndRecover_bounded {I : Type}
    (N : I → ℕ) (k : ℕ)
    (inverse : (i : I) → Fin (N i) → FixedPoint.Record k)
    (scale : (i : I) → FixedPoint.Record k)
    (hN : ∀ i, N i = 2^k) :
    BoundedTask
      (fun i => (N i+1) * GridTask.recordCost k +
        size (List.ofFn (fun j : Fin (N i) =>
          Dusk.mark (FixedPoint.multiply k (scale i) (inverse i j)))))
      (fun i => max ((N i+1)*(k+1))
        ((send (List.ofFn (fun j : Fin (N i) =>
          Dusk.mark (FixedPoint.multiply k (scale i) (inverse i j))))).count +
            size (List.ofFn (fun j : Fin (N i) =>
              Dusk.mark (FixedPoint.multiply k (scale i) (inverse i j))))))
      (fun i => send
        (List.ofFn fun _ : Fin (N i) => Dusk.mark (scale i),
          List.ofFn (fun j : Fin (N i) => Dusk.mark (inverse i j))))
      (fun i => send (List.ofFn fun j : Fin (N i) =>
        FixedPoint.recoverWord (FixedPoint.multiply k (scale i) (inverse i j)))) := by
  let pointWords i := List.ofFn (fun j : Fin (N i) =>
    Dusk.mark (FixedPoint.multiply k (scale i) (inverse i j)))
  let recoverWords i := List.ofFn (fun j : Fin (N i) =>
    FixedPoint.recoverWord (FixedPoint.multiply k (scale i) (inverse i j)))
  have pointwise := pointwiseRecords_bounded N (fun _ => k)
    (fun i _ => scale i) inverse hN
  have recovery : BoundedTask (fun i => size (pointWords i))
      (fun i => (send (pointWords i)).count + size (pointWords i))
      (fun i => send (pointWords i)) (fun i => send (recoverWords i)) := by
    have h := Space.BoundedTask.of_time
      ((recoverMarkedPair_easy k).mapping.on pointWords)
    exact h.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by
      intro i
      simp [pointWords, recoverWords, recoverMarkedPair, FixedPoint.recoverWord,
        Function.comp_def])
  have pointwise' : BoundedTask
      (fun i => (N i+1)*GridTask.recordCost k)
      (fun i => (N i+1)*(k+1))
      (fun i => send
        (List.ofFn fun _ : Fin (N i) => Dusk.mark (scale i),
          List.ofFn (fun j : Fin (N i) => Dusk.mark (inverse i j))))
      (fun i => send (pointWords i)) := by
    exact pointwise.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
  exact (pointwise'.compose recovery).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => by simp)
    (fun _ => by simp [recoverWords])

/-- The pointwise pass on the exact finite cyclic record array carried by a
`NumericalCertificate`. Its output is the same array consumed by the pinned
inverse accuracy hypothesis. -/
theorem numericalPointwise_bounded {k : ℕ} {ι : Type*} [Fintype ι]
    {U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι}
    {a b : EuclideanSpace ℂ ι}
    (cert : NumericalCertificate (ι := ι) k U a b)
    (hcard : Fintype.card ι = 2^k) :
    BoundedTask (fun _ : Unit => (Fintype.card ι+1) * GridTask.recordCost k)
      (fun _ => (Fintype.card ι+1) * (k+1))
      (fun _ => send
        (List.ofFn (fun j : Fin (Fintype.card ι) =>
            Dusk.mark (cert.forwardLeft ((Fintype.equivFin ι).symm j))),
          List.ofFn (fun j : Fin (Fintype.card ι) =>
            Dusk.mark (cert.forwardRight ((Fintype.equivFin ι).symm j)))))
      (fun _ => send (List.ofFn fun j : Fin (Fintype.card ι) => Dusk.mark
        (FixedPoint.productArray cert.forwardLeft cert.forwardRight
          ((Fintype.equivFin ι).symm j)))) := by
  have h := pointwiseRecords_bounded (fun _ : Unit => Fintype.card ι)
    (fun _ => k) (fun _ j => cert.forwardLeft ((Fintype.equivFin ι).symm j))
    (fun _ j => cert.forwardRight ((Fintype.equivFin ι).symm j)) (fun _ => hcard)
  simpa only [FixedPoint.productArray] using h

/-- Feed two physically emitted Walsh record lists directly into the pinned
pointwise multiplication pass. `Odd.words` is the exact marked-list format
produced by the selected root boundary; this composes its local ledger with
the pointwise pass without a separately materialized transform table. -/
theorem pointwiseAfterWalshRecords {I : Type}
    (k : I → ℕ)
    (x y : (i : I) → Fin (2^(k i)) → FixedPoint.Record (k i))
    {t s : I → ℕ} {input : I → Tree}
    (walsh : BoundedTask t s input
      (fun i => send (PhysicalWalsh.Odd.words (x i),
        PhysicalWalsh.Odd.words (y i)))) :
    BoundedTask
      (fun i => t i + (2^(k i)+1) * GridTask.recordCost (k i))
      (fun i => max (s i) ((2^(k i)+1) * (k i+1))) input
      (fun i => send
        (List.ofFn (fun j => Dusk.mark (FixedPoint.multiply (k i) (x i j) (y i j))))) := by
  have pointwise := pointwiseRecords_bounded (fun i => 2^(k i)) k x y (fun _ => rfl)
  have pointwise' : BoundedTask
      (fun i => (2^(k i)+1) * GridTask.recordCost (k i))
      (fun i => (2^(k i)+1) * (k i+1))
      (fun i => send (PhysicalWalsh.Odd.words (x i),
        PhysicalWalsh.Odd.words (y i)))
      (fun i => send
        (List.ofFn (fun j => Dusk.mark (FixedPoint.multiply (k i) (x i j) (y i j))))) := by
    exact pointwise.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => by simp [PhysicalWalsh.Odd.words, List.map_ofFn, Function.comp_def])
      (fun _ => rfl)
  exact walsh.compose pointwise'

/-- Execute two Walsh record tasks with one operand parked during each scan,
then run the pinned pointwise multiply. The ledger charges the parked input
and retained output rows explicitly, so the second operand is not hidden in a
free pair conversion. -/
theorem twoWalshPointwise {I : Type}
    (k : I → ℕ)
    (x y : (i : I) → Fin (2^(k i)) → FixedPoint.Record (k i))
    {tl sl tr sr : I → ℕ} {inputLeft inputRight : I → Tree}
    (left : BoundedTask tl sl inputLeft
      (fun i => send (PhysicalWalsh.Odd.words (x i))))
    (right : BoundedTask tr sr inputRight
      (fun i => send (PhysicalWalsh.Odd.words (y i)))) :
    BoundedTask
      (fun i => tl i + ((send (PhysicalWalsh.Odd.words (x i))).count + tr i) +
        (2^(k i)+1) * GridTask.recordCost (k i))
      (fun i => max (max (sl i + (send (inputRight i)).count)
          (sr i + (send (PhysicalWalsh.Odd.words (x i))).count))
        ((2^(k i)+1) * (k i+1)))
      (fun i => Tree.fork (inputLeft i) (inputRight i))
      (fun i => send
        (List.ofFn (fun j => Dusk.mark (FixedPoint.multiply (k i) (x i j) (y i j))))) := by
  have paired := (left.left (fun i => send (inputRight i))).compose
    (right.right (fun i => send (PhysicalWalsh.Odd.words (x i))))
  have paired' : BoundedTask
      (fun i => tl i + ((send (PhysicalWalsh.Odd.words (x i))).count + tr i))
      (fun i => max (sl i + (send (inputRight i)).count)
        (sr i + (send (PhysicalWalsh.Odd.words (x i))).count))
      (fun i => Tree.fork (inputLeft i) (inputRight i))
      (fun i => send (PhysicalWalsh.Odd.words (x i),
        PhysicalWalsh.Odd.words (y i))) := by
    exact paired.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => by simp [send_prod])
  exact pointwiseAfterWalshRecords k x y paired'

/-- The pinned pointwise multiply also proves the input-range fence required
by the inverse transform.  This makes the norm stage explicit in the raw
pipeline instead of leaving it as a premise of the inverse certificate. -/
theorem numericalPointwise_norm {k : ℕ} {ι : Type*} [Fintype ι]
    {U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι}
    {a b : EuclideanSpace ℂ ι}
    (cert : NumericalCertificate (ι := ι) k U a b)
    (hk : 1 ≤ k) (hcard : Fintype.card ι ≤ 2^k) :
    ‖FixedPoint.recordArray
      (FixedPoint.productArray cert.forwardLeft cert.forwardRight)‖ ≤
        (2:ℝ)^(12*k) := by
  exact FixedPoint.productArray_input_bound hk hcard U a b
    cert.forwardLeft cert.forwardRight cert.left_norm cert.right_norm
    cert.left_accuracy cert.right_accuracy

/-- Once the preceding pointwise norm fence is charged, the certificate's
inverse-stage accuracy is unconditional for the actual pointwise array. -/
theorem numericalInverse_accuracy {k : ℕ} {ι : Type*} [Fintype ι]
    {U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι}
    {a b : EuclideanSpace ℂ ι}
    (cert : NumericalCertificate (ι := ι) k U a b)
    (hk : 1 ≤ k) (hcard : Fintype.card ι ≤ 2^k) :
    ‖FixedPoint.recordArray cert.inverseResult -
      U.symm (FixedPoint.recordArray
        (FixedPoint.productArray cert.forwardLeft cert.forwardRight))‖ ≤
          1 / (2:ℝ)^(40*k) := by
  have hnorm := numericalPointwise_norm cert hk hcard
  exact cert.inverse_accuracy hnorm

/-- Couple the selected plan's certified grouped precision with its physical
piece-sweep task. Both conclusions use the exact same `s.plan`: precision is
the selected `2^k`-record Walsh estimate, while the executable root task is
the pinned rounded sweep fed by one admissible recursive physical invocation.
The remaining recursive task and its per-piece ledger are explicit inputs. -/
theorem selectedWalshRootStage {num den : ℕ}
    {r : KernelPass.ComputableSyntax.Raw}
    (s : PhysicalWalshCompile.Dispatch.Selected num den r)
    (k : ℕ) (hk : KernelPass.ComputableSyntax.rawPrecisionCutoff r ≤ k)
    {I : Type} (b : I → PhysicalWalsh.Pieces.Root)
    (ha : 1 < (PhysicalWalshCompile.Dispatch.dimensions r).1 + 1)
    (capacity : ∀ i, (b i).size
      (a := (PhysicalWalshCompile.Dispatch.dimensions r).1)
      (W := (PhysicalWalshCompile.Dispatch.dimensions r).2) ≤
        2^((b i).w+1))
    (fits : ∀ i, (b i).Feasible
      (by exact Nat.lt_of_lt_of_le (by decide : 0 < 2) s.wide) s.plan ha)
    (T S : PhysicalWalshNode.Shape → ℕ)
    (raw : BoundedTask
      (fun v : PhysicalWalsh.Pieces.Admissible
        (by exact Nat.lt_of_lt_of_le (by decide : 0 < 2) s.wide) s.plan => T v.val.shape)
      (fun v => S v.val.shape)
      (fun v => PhysicalWalshNode.buffer
        ((PhysicalWalshCompile.Dispatch.dimensions r).1 + 1)
        v.val.shape v.val.row)
      (fun v => PhysicalWalshNode.buffer
        ((PhysicalWalshCompile.Dispatch.dimensions r).1 + 1)
        v.val.shape (PhysicalWalshNode.run
          (by exact Nat.lt_of_lt_of_le (by decide : 0 < 2) s.wide)
          s.plan v.val.shape v.val.row)))
    (clockAt : I → ℕ → ℕ) (arena : I → ℕ)
    (times : ∀ i (j : Fin ((b i).pieces
      (a := (PhysicalWalshCompile.Dispatch.dimensions r).1)
      (by exact Nat.lt_of_lt_of_le (by decide : 0 < 2) s.wide)).length),
      T (((b i).pieces
        (by exact Nat.lt_of_lt_of_le (by decide : 0 < 2) s.wide)).get j) ≤
        clockAt i (((b i).pieces
          (by exact Nat.lt_of_lt_of_le (by decide : 0 < 2) s.wide)).get j).level)
    (spaces : ∀ i (j : Fin ((b i).pieces
      (a := (PhysicalWalshCompile.Dispatch.dimensions r).1)
      (by exact Nat.lt_of_lt_of_le (by decide : 0 < 2) s.wide)).length),
      S (((b i).pieces
        (by exact Nat.lt_of_lt_of_le (by decide : 0 < 2) s.wide)).get j) ≤ arena i)
    (volume : ∀ i,
      (b i).size (a := (PhysicalWalshCompile.Dispatch.dimensions r).1)
        (W := (PhysicalWalshCompile.Dispatch.dimensions r).2) *
        (4*((b i).w+1)+4)+1 ≤ arena i) :
    PhysicalWalsh.Pieces.GroupedAccurateAt
      (a := (PhysicalWalshCompile.Dispatch.dimensions r).1)
      (by exact Nat.lt_of_lt_of_le (by decide : 1 < 5) s.large)
      (by exact Nat.lt_of_lt_of_le (by decide : 0 < 2) s.wide)
      s.plan k ∧
      ∃ d C : ℕ,
        let G i := C*((b i).k+(b i).s+(b i).w+1)^d+arena i
        let time i := 2*(G i+1) +
          ∑ j : Fin (walshPieceDigits
            ((PhysicalWalshCompile.Dispatch.dimensions r).1+1) (b i).s).length,
            (walshPieceDigits
              ((PhysicalWalshCompile.Dispatch.dimensions r).1+1) (b i).s).get j *
              (clockAt i j+G i+1)
        BoundedTask time G
          (fun i => send (((tally (b i).k,tally (b i).s),tally ((b i).w+1)),
            PhysicalWalsh.Pieces.words
              ((b i).size (a := (PhysicalWalshCompile.Dispatch.dimensions r).1)
                (W := (PhysicalWalshCompile.Dispatch.dimensions r).2)) (b i).row))
          (fun i => send ((b i).stream
            (by exact Nat.lt_of_lt_of_le (by decide : 0 < 2) s.wide) s.plan
            ((b i).pieces (a := (PhysicalWalshCompile.Dispatch.dimensions r).1)
              (by exact Nat.lt_of_lt_of_le (by decide : 0 < 2) s.wide)).length)) := by
  constructor
  · exact s.precision k hk
  · exact roundedWalshRootSweep
      (by exact Nat.lt_of_lt_of_le (by decide : 0 < 2) s.wide) s.plan ha b capacity fits T S raw
      clockAt arena times spaces volume

/-- Run the selected effective node task over a family of actual fixed-point
record arrays. The selected grouped certificate supplies the rounded-piece
feasibility guards, and the pinned sweep returns a bounded physical Walsh
stage with its own stage-clock and sweep-arena ledger. -/
theorem selectedWalshEffectiveRootStage {num den : ℕ}
    {r : KernelPass.ComputableSyntax.Raw}
    (sel : PhysicalWalshCompile.Dispatch.Selected num den r) {I : Type}
    (k stage : I → ℕ) (x : ∀ i, ℕ → FixedPoint.Record (k i))
    (cutoff : ∀ i, KernelPass.ComputableSyntax.rawPrecisionCutoff r ≤ k i)
    (stageLe : ∀ i, stage i ≤ k i)
    (norm : ∀ i, ‖FixedPoint.recordArray
      (fun j : Fin (2^(k i)) => x i j.val)‖ ≤ (2:ℝ)^(13*(k i)))
    (c : ℝ) (L P : ℕ → ℝ) (hP : ∀ w, 0 ≤ P w) (B : ℝ) (cmd : Cmd)
    (raw : EffectiveBoundedTask.Runs cmd
      (fun v : PhysicalWalshNode.Admitted
          (by have := sel.wide; omega) sel.plan =>
        PhysicalWalshNode.pieceTimeBound
          ((PhysicalWalshCompile.Dispatch.dimensions r).1+1) sel.plan.calls
          ((num : ℝ)/den) B L P v.val.shape)
      (fun v => PhysicalWalshNode.pieceSpaceBound
        ((PhysicalWalshCompile.Dispatch.dimensions r).1+1) c P v.val.shape)
      (PhysicalWalshNode.rawInput (by have := sel.wide; omega) sel.plan)
      (PhysicalWalshNode.rawOutput (by have := sel.wide; omega) sel.plan)) :
    (∀ i, PhysicalWalsh.Pieces.GroupedAccurateAt
      (a := (PhysicalWalshCompile.Dispatch.dimensions r).1)
      (by have := sel.large; omega) (by have := sel.wide; omega)
      sel.plan (k i)) ∧
    ∃ d C : ℕ,
      let a := (PhysicalWalshCompile.Dispatch.dimensions r).1
      let W := (PhysicalWalshCompile.Dispatch.dimensions r).2
      let hw : 0 < W := by have := sel.wide; omega
      let b i := PhysicalWalsh.Pieces.root (k i) (stage i) (x i)
      let G i := C*((b i).k+(b i).s+(b i).w+1)^d +
        PhysicalWalsh.Pieces.sweepArena (a+1) W c P (b i).k (b i).s (b i).w
      let time i := 2*(G i+1) +
        ∑ j : Fin (walshPieceDigits (a+1) (b i).s).length,
          (walshPieceDigits (a+1) (b i).s).get j *
            (PhysicalWalsh.Pieces.stageClock (a+1) W sel.plan.calls
              ((num : ℝ)/den) B L P (b i).k (b i).s (b i).w j + G i+1)
      BoundedTask time G
        (fun i => PhysicalWalsh.Pieces.input (a:=a) (W:=W) (b i))
        (fun i => PhysicalWalsh.Pieces.output hw sel.plan (b i)) := by
  constructor
  · intro i
    exact sel.precision (k i) (cutoff i)
  · exact AdaptiveTape.selectedWalshRootSweep sel k stage x cutoff stageLe
      norm c L P hP B cmd raw

/-- The selected root sweep, including its pinned padding and odd-width
boundary passes, is a bounded task on the original finite record array.  The
selected precision cutoff and the sparse layout guard imply the occupancy
bound needed to discard the extra spectator rows. -/
theorem selectedWalshPhysicalRecordsStage {num den : ℕ}
    {r : KernelPass.ComputableSyntax.Raw}
    (sel : PhysicalWalshCompile.Dispatch.Selected num den r) {I : Type}
    (k stage : I → ℕ) (x : ∀ i, ℕ → FixedPoint.Record (k i))
    (cutoff : ∀ i, KernelPass.ComputableSyntax.rawPrecisionCutoff r ≤ k i)
    (stageLe : ∀ i, stage i ≤ k i)
    (stageHalf : ∀ i, stage i ≤ k i/2)
    (norm : ∀ i, ‖FixedPoint.recordArray
      (fun j : Fin (2^(k i)) => x i j.val)‖ ≤ (2:ℝ)^(13*(k i)))
    (c : ℝ) (L P : ℕ → ℝ) (hP : ∀ w, 0 ≤ P w) (B : ℝ) (cmd : Cmd)
    (raw : EffectiveBoundedTask.Runs cmd
      (fun v : PhysicalWalshNode.Admitted
          (by have := sel.wide; omega) sel.plan =>
        PhysicalWalshNode.pieceTimeBound
          ((PhysicalWalshCompile.Dispatch.dimensions r).1+1) sel.plan.calls
          ((num : ℝ)/den) B L P v.val.shape)
      (fun v => PhysicalWalshNode.pieceSpaceBound
        ((PhysicalWalshCompile.Dispatch.dimensions r).1+1) c P v.val.shape)
      (PhysicalWalshNode.rawInput (by have := sel.wide; omega) sel.plan)
      (PhysicalWalshNode.rawOutput (by have := sel.wide; omega) sel.plan)) :
    (∀ i, PhysicalWalsh.Pieces.GroupedAccurateAt
      (a := (PhysicalWalshCompile.Dispatch.dimensions r).1)
      (by have := sel.large; omega) (by have := sel.wide; omega)
      sel.plan (k i)) ∧
    ∃ d C : ℕ,
      let a := (PhysicalWalshCompile.Dispatch.dimensions r).1
      let W := (PhysicalWalshCompile.Dispatch.dimensions r).2
      let hw : 0 < W := by have := sel.wide; omega
      let b i := PhysicalWalsh.Pieces.root (k i) (stage i) (x i)
      let G i := C*((b i).k+(b i).s+(b i).w+1)^d +
        PhysicalWalsh.Pieces.sweepArena (a+1) W c P (b i).k (b i).s (b i).w
      let time i := 2*(G i+1) +
        ∑ j : Fin (walshPieceDigits (a+1) (b i).s).length,
          (walshPieceDigits (a+1) (b i).s).get j *
            (PhysicalWalsh.Pieces.stageClock (a+1) W sel.plan.calls
              ((num : ℝ)/den) B L P (b i).k (b i).s (b i).w j + G i+1)
      BoundedTask (fun i => time i + PhysicalWalsh.Odd.time (k i))
        (fun i => G i + PhysicalWalsh.Odd.volume (k i))
        (fun i => send ((tally (k i),tally (stage i)),
          PhysicalWalsh.Pieces.words (2^(k i)) (x i)))
        (fun i => send (PhysicalWalsh.Odd.words
          (PhysicalWalsh.Pieces.result hw sel.plan (k i) (stage i) (x i)))) := by
  have base := selectedWalshEffectiveRootStage sel k stage x cutoff stageLe norm
    c L P hP B cmd raw
  refine ⟨base.1, ?_⟩
  rcases base.2 with ⟨d,C,task⟩
  refine ⟨d,C,?_⟩
  dsimp only
  let a := (PhysicalWalshCompile.Dispatch.dimensions r).1
  let W := (PhysicalWalshCompile.Dispatch.dimensions r).2
  let hw : 0 < W := by have := sel.wide; omega
  let b i := PhysicalWalsh.Pieces.root (k i) (stage i) (x i)
  let G i := C*((b i).k+(b i).s+(b i).w+1)^d +
    PhysicalWalsh.Pieces.sweepArena (a+1) W c P (b i).k (b i).s (b i).w
  let time i := 2*(G i+1) +
    ∑ j : Fin (walshPieceDigits (a+1) (b i).s).length,
      (walshPieceDigits (a+1) (b i).s).get j *
        (PhysicalWalsh.Pieces.stageClock (a+1) W sel.plan.calls
          ((num : ℝ)/den) B L P (b i).k (b i).s (b i).w j + G i+1)
  have occupancy : ∀ i,
      PhysicalWalsh.PaddingHeader.extra (a+1) W (k i) (stage i) ≤ 2^(k i) := by
    intro i
    exact selectedRootExtraCapacityOfHalfStage sel (k i) (stage i)
      (cutoff i) (stageHalf i)
  have grouped := PhysicalWalsh.Pieces.groupedPass
    (a:=a) (W:=W) hw sel.plan k stage x stageLe occupancy time G task
  simpa only [b, PhysicalWalsh.Pieces.input, PhysicalWalsh.Pieces.output] using grouped

/-- Given the routed compiler's same-command rate certificate, instantiate the
selected record stage. The only layout-specific premise is the guarded
`XorRuns` route and its node-time fence; no independently supplied raw node
`Runs` proof is needed here. -/
theorem routedSelectedWalshPhysicalRecordsStage
    {Z : Type} [Primcodable Z]
    {flat : Z × KernelPass.ComputableSyntax.Raw → KernelPass.ComputableSyntax.Op → Cmd}
    {s : ℕ → KernelPass.ComputableSyntax.Raw}
    {cmd : Z × ℕ → Cmd} {j d K : ℕ}
    (sel : ∀ q, PhysicalWalshCompile.Dispatch.Selected (q+3) (2*(q+2)) (s q))
    (rate :
      ∀ (z : Z) (extra : PhysicalWalshNode.Shape → ℕ),
        let a := (PhysicalWalshCompile.Dispatch.dimensions (s j)).1
        let W := (PhysicalWalshCompile.Dispatch.dimensions (s j)).2
        let ρ := (((j+3 : ℕ) : ℝ) / (2*(j+2) : ℕ))
        PhysicalWalshCompile.Dispatch.XorRuns
          (fun raw => flat (z,raw)) a W (s j).2
          (PhysicalWalshNode.nodeScan a W d extra)
          (PhysicalWalshNode.nodeArena a W d) →
        ∀ (c : ℝ) (L P : ℕ → ℝ), 0 ≤ c → (∀ w, 1 ≤ L w) →
          (∀ w, 0 ≤ P w) →
          (∀ t, PhysicalWalshNode.withinWidth (a+1) t →
            (extra t : ℝ) ≤ PhysicalWalsh.localTime (a+1) ρ c
              (L t.w) (P t.w) t.level (PhysicalWalshNode.bitVolume (a+1) t)) →
            ∃ B : ℝ, 0 ≤ B ∧
              EffectiveBoundedTask.Runs (cmd (z,j))
                (fun v : PhysicalWalshNode.Admitted (by have := (sel j).wide; omega)
                    (sel j).plan =>
                  PhysicalWalshNode.pieceTimeBound (a+1) (sel j).plan.calls ρ B L
                    (PhysicalWalshNode.envelopeSetup K d P) v.val.shape)
                (fun v => PhysicalWalshNode.pieceSpaceBound (a+1) (4*K+c)
                  (PhysicalWalshNode.envelopeSetup K d P) v.val.shape)
                (PhysicalWalshNode.rawInput (by have := (sel j).wide; omega) (sel j).plan)
                (PhysicalWalshNode.rawOutput (by have := (sel j).wide; omega) (sel j).plan))
    (z : Z) (extra : PhysicalWalshNode.Shape → ℕ)
    (route :
      let a := (PhysicalWalshCompile.Dispatch.dimensions (s j)).1
      let W := (PhysicalWalshCompile.Dispatch.dimensions (s j)).2
      PhysicalWalshCompile.Dispatch.XorRuns (fun raw => flat (z,raw)) a W (s j).2
        (PhysicalWalshNode.nodeScan a W d extra) (PhysicalWalshNode.nodeArena a W d))
    (c : ℝ) (L P : ℕ → ℝ) (hc : 0 ≤ c) (hL : ∀ w, 1 ≤ L w)
    (hP : ∀ w, 0 ≤ P w)
    (router :
      let a := (PhysicalWalshCompile.Dispatch.dimensions (s j)).1
      let ρ := (((j+3 : ℕ) : ℝ) / (2*(j+2) : ℕ))
      ∀ t, PhysicalWalshNode.withinWidth (a+1) t →
        (extra t : ℝ) ≤ PhysicalWalsh.localTime (a+1) ρ c
          (L t.w) (P t.w) t.level (PhysicalWalshNode.bitVolume (a+1) t))
    {I : Type} (k stage : I → ℕ) (x : ∀ i, ℕ → FixedPoint.Record (k i))
    (cutoff : ∀ i, KernelPass.ComputableSyntax.rawPrecisionCutoff (s j) ≤ k i)
    (stageLe : ∀ i, stage i ≤ k i) (stageHalf : ∀ i, stage i ≤ k i/2)
    (norm : ∀ i, ‖FixedPoint.recordArray
      (fun u : Fin (2^(k i)) => x i u.val)‖ ≤ (2:ℝ)^(13*(k i))) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ i, PhysicalWalsh.Pieces.GroupedAccurateAt
        (a := (PhysicalWalshCompile.Dispatch.dimensions (s j)).1)
        (by have := (sel j).large; omega) (by have := (sel j).wide; omega)
        (sel j).plan (k i)) ∧
      ∃ e C : ℕ,
        let a := (PhysicalWalshCompile.Dispatch.dimensions (s j)).1
        let W := (PhysicalWalshCompile.Dispatch.dimensions (s j)).2
        let hw : 0 < W := by have := (sel j).wide; omega
        let b i := PhysicalWalsh.Pieces.root (k i) (stage i) (x i)
        let G i := C*((b i).k+(b i).s+(b i).w+1)^e +
          PhysicalWalsh.Pieces.sweepArena (a+1) W (4*K+c)
            (PhysicalWalshNode.envelopeSetup K d P) (b i).k (b i).s (b i).w
        let time i := 2*(G i+1) +
          ∑ u : Fin (walshPieceDigits (a+1) (b i).s).length,
            (walshPieceDigits (a+1) (b i).s).get u *
              (PhysicalWalsh.Pieces.stageClock (a+1) W (sel j).plan.calls
                (((j+3 : ℕ) : ℝ)/(2*(j+2) : ℕ)) B L
                (PhysicalWalshNode.envelopeSetup K d P)
                (b i).k (b i).s (b i).w u + G i+1)
        BoundedTask (fun i => time i + PhysicalWalsh.Odd.time (k i))
          (fun i => G i + PhysicalWalsh.Odd.volume (k i))
          (fun i => send ((tally (k i),tally (stage i)),
            PhysicalWalsh.Pieces.words (2^(k i)) (x i)) )
          (fun i => send (PhysicalWalsh.Odd.words
            (PhysicalWalsh.Pieces.result hw (sel j).plan (k i) (stage i) (x i)))) := by
  obtain ⟨B,hB,raw⟩ := rate z extra route c L P hc hL hP router
  refine ⟨B,hB,?_⟩
  have hP' : ∀ w, 0 ≤ PhysicalWalshNode.envelopeSetup K d P w :=
    PhysicalWalshNode.envelopeSetup_nonneg K d hP
  exact selectedWalshPhysicalRecordsStage (sel j) k stage x cutoff stageLe stageHalf
    norm (4*K+c) L (PhysicalWalshNode.envelopeSetup K d P) hP' B (cmd (z,j)) raw

/-- The six sequential raw stages compose as one bounded fixed-tape task.
This charges time additively and the visited interval by the maximum stage
workspace, matching the physical reuse policy of the raw routine. -/
theorem composeRawStages {I : Type*}
    {t₀ t₁ t₂ t₃ t₄ t₅ s₀ s₁ s₂ s₃ s₄ s₅ : I → ℕ}
    {input layoutBox forwardBox pointwiseBox inverseBox recovered output :
      I → OAI.Computability.IntegerMultiplication.Code.Tree}
    (layout : BoundedTask t₀ s₀ input layoutBox)
    (forward : BoundedTask t₁ s₁ layoutBox forwardBox)
    (pointwise : BoundedTask t₂ s₂ forwardBox pointwiseBox)
    (inverse : BoundedTask t₃ s₃ pointwiseBox inverseBox)
    (recovery : BoundedTask t₄ s₄ inverseBox recovered)
    (emit : BoundedTask t₅ s₅ recovered output) :
    BoundedTask
      (fun i => t₀ i + t₁ i + t₂ i + t₃ i + t₄ i + t₅ i)
      (fun i => max (s₀ i) (max (s₁ i) (max (s₂ i)
        (max (s₃ i) (max (s₄ i) (s₅ i)))))) input output := by
  have tail := forward.compose (pointwise.compose (inverse.compose
    (recovery.compose emit)))
  exact layout.compose tail |>.conform
    (fun i => by simp only [Nat.add_assoc])
    (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

/-- A physical pipeline ledger separates sequential time from reusable
workspace.  Space is the largest simultaneously live stage footprint; each
stage includes its input/output bank and its parked continuation fence. -/
structure StageLedger where
  inputBits : ℕ
  layoutTime : ℕ
  forwardTime : ℕ
  pointwiseTime : ℕ
  inverseTime : ℕ
  recoveryTime : ℕ
  outputTime : ℕ
  layoutSpace : ℕ
  forwardSpace : ℕ
  pointwiseSpace : ℕ
  inverseSpace : ℕ
  recoverySpace : ℕ
  outputSpace : ℕ

def StageLedger.time (L : StageLedger) : ℕ :=
  L.layoutTime + L.forwardTime + L.pointwiseTime + L.inverseTime +
    L.recoveryTime + L.outputTime

def StageLedger.visited (L : StageLedger) : ℕ :=
  max L.inputBits (max L.layoutSpace (max L.forwardSpace
    (max L.pointwiseSpace (max L.inverseSpace (max L.recoverySpace L.outputSpace)))))

/-- If every physical stage fits its named ledger entry, the composed raw task
fits the aggregate time and visited-space ledger. -/
theorem composeRawStages_withLedger {I : Type*} (L : StageLedger)
    {t₀ t₁ t₂ t₃ t₄ t₅ s₀ s₁ s₂ s₃ s₄ s₅ : I → ℕ}
    {input layoutBox forwardBox pointwiseBox inverseBox recovered output :
      I → OAI.Computability.IntegerMultiplication.Code.Tree}
    (layout : BoundedTask t₀ s₀ input layoutBox)
    (forward : BoundedTask t₁ s₁ layoutBox forwardBox)
    (pointwise : BoundedTask t₂ s₂ forwardBox pointwiseBox)
    (inverse : BoundedTask t₃ s₃ pointwiseBox inverseBox)
    (recovery : BoundedTask t₄ s₄ inverseBox recovered)
    (emit : BoundedTask t₅ s₅ recovered output)
    (h₀ : ∀ i, t₀ i ≤ L.layoutTime) (h₁ : ∀ i, t₁ i ≤ L.forwardTime)
    (h₂ : ∀ i, t₂ i ≤ L.pointwiseTime) (h₃ : ∀ i, t₃ i ≤ L.inverseTime)
    (h₄ : ∀ i, t₄ i ≤ L.recoveryTime) (h₅ : ∀ i, t₅ i ≤ L.outputTime)
    (q₀ : ∀ i, s₀ i ≤ L.layoutSpace) (q₁ : ∀ i, s₁ i ≤ L.forwardSpace)
    (q₂ : ∀ i, s₂ i ≤ L.pointwiseSpace) (q₃ : ∀ i, s₃ i ≤ L.inverseSpace)
    (q₄ : ∀ i, s₄ i ≤ L.recoverySpace) (q₅ : ∀ i, s₅ i ≤ L.outputSpace) :
    BoundedTask (fun _ => L.time) (fun _ => L.visited) input output := by
  apply (composeRawStages layout forward pointwise inverse recovery emit).mono
  · intro i
    have := h₀ i
    have := h₁ i
    have := h₂ i
    have := h₃ i
    have := h₄ i
    have := h₅ i
    dsimp [StageLedger.time]
    omega
  · intro i
    dsimp [StageLedger.visited]
    have v₀ : L.layoutSpace ≤ L.visited := by simp [StageLedger.visited]
    have v₁ : L.forwardSpace ≤ L.visited := by simp [StageLedger.visited]
    have v₂ : L.pointwiseSpace ≤ L.visited := by simp [StageLedger.visited]
    have v₃ : L.inverseSpace ≤ L.visited := by simp [StageLedger.visited]
    have v₄ : L.recoverySpace ≤ L.visited := by simp [StageLedger.visited]
    have v₅ : L.outputSpace ≤ L.visited := by simp [StageLedger.visited]
    exact max_le (le_trans (q₀ i) v₀) <| max_le (le_trans (q₁ i) v₁) <|
      max_le (le_trans (q₂ i) v₂) <| max_le (le_trans (q₃ i) v₃) <|
        max_le (le_trans (q₄ i) v₄) (le_trans (q₅ i) v₅)

theorem StageLedger.time_ge_each (L : StageLedger) :
    L.layoutTime ≤ L.time ∧ L.forwardTime ≤ L.time ∧
    L.pointwiseTime ≤ L.time ∧ L.inverseTime ≤ L.time ∧
    L.recoveryTime ≤ L.time ∧ L.outputTime ≤ L.time := by
  unfold time
  omega

theorem StageLedger.visited_ge_each (L : StageLedger) :
    L.inputBits ≤ L.visited ∧ L.layoutSpace ≤ L.visited ∧
    L.forwardSpace ≤ L.visited ∧ L.pointwiseSpace ≤ L.visited ∧
    L.inverseSpace ≤ L.visited ∧ L.recoverySpace ≤ L.visited ∧
    L.outputSpace ≤ L.visited := by
  unfold visited
  omega

end RawPipeline
end AdaptiveTape

#print axioms AdaptiveTape.RawPipeline.scaledCoefficient_within_quarter
#print axioms AdaptiveTape.RawPipeline.paddedProductWord_exact
#print axioms AdaptiveTape.RawPipeline.rawTask_allWidths
#print axioms AdaptiveTape.RawPipeline.sampleCallWord_paddedProduct
#print axioms AdaptiveTape.RawPipeline.sampleCallWord_exact
#print axioms AdaptiveTape.RawPipeline.paddedRawTask_to_sampleCall
#print axioms AdaptiveTape.RawPipeline.interpolationCall_of_paddedRawTask
#print axioms AdaptiveTape.RawPipeline.fixedCandidateSampleRawTask
#print axioms AdaptiveTape.RawPipeline.fixedCandidateSampleRawTask_uniform
#print axioms AdaptiveTape.RawPipeline.msbRawTask_to_sampleCalls
#print axioms AdaptiveTape.RawPipeline.recoveredCoefficient_exact
#print axioms AdaptiveTape.RawPipeline.recoverAllCoefficients
#print axioms AdaptiveTape.RawPipeline.recoveredCyclicCoefficient_exact
#print axioms AdaptiveTape.RawPipeline.recoveredPaddedCRT_coefficient_exact
#print axioms AdaptiveTape.RawPipeline.numericalCertificate_paddedCRT_productWord
#print axioms AdaptiveTape.RawPipeline.numericalCertificate_paddedCRT_output
#print axioms AdaptiveTape.RawPipeline.numericalCertificate_sampleCall
#print axioms AdaptiveTape.RawPipeline.carryRecovery_paddedBoundedTask
#print axioms AdaptiveTape.RawPipeline.pointwiseRecords_bounded
#print axioms AdaptiveTape.RawPipeline.numericalScaleAndRecover_bounded
#print axioms AdaptiveTape.RawPipeline.numericalPointwise_bounded
#print axioms AdaptiveTape.RawPipeline.pointwiseAfterWalshRecords
#print axioms AdaptiveTape.RawPipeline.twoWalshPointwise
#print axioms AdaptiveTape.RawPipeline.numericalPointwise_norm
#print axioms AdaptiveTape.RawPipeline.numericalInverse_accuracy
#print axioms AdaptiveTape.RawPipeline.selectedWalshPhysicalRecordsStage
#print axioms AdaptiveTape.RawPipeline.routedSelectedWalshPhysicalRecordsStage
#print axioms AdaptiveTape.RawPipeline.selectedWalshEffectiveRootStage
#print axioms AdaptiveTape.RawPipeline.selectedWalshRootStage
#print axioms AdaptiveTape.RawPipeline.composeRawStages
#print axioms AdaptiveTape.RawPipeline.composeRawStages_withLedger
#print axioms AdaptiveTape.RawPipeline.StageLedger.time_ge_each
#print axioms AdaptiveTape.RawPipeline.StageLedger.visited_ge_each
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
