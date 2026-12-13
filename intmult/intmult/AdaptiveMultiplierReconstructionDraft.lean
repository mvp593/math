/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveMultiplierDraft
import AdaptiveSignedReconstruct

/-! The signed reconstruction handoff for the adaptive multiplier draft. The
executor must produce the padded radix result from the actual ordered sample
bank. The lemmas here derive the arithmetic specification and the final
time and space envelope from that execution and its scan ledger. -/

namespace AdaptiveTape.MultiplierDraft

open Filter
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space

/-- The coefficient scan computes the common-denominator signed Lagrange sum.
Exact division recovers the coefficients, and the radix carry scan emits
their little-endian value at the padded limb width. -/
noncomputable def signedReconstructionWord (i : MultiplicationInput) : Word :=
  let n := i.width
  let r := sampleSplitCount n
  let u := sampleLimbWidth n
  let xs := (selectedSampleDigits n i.operands.1).map Bits.value
  let ys := (selectedSampleDigits n i.operands.2).map Bits.value
  let coeff := (signedExactQuotient (2 * r - 2).factorial
    (signedLagrangeCoefficientStream (fun j : Fin (2 * r - 2 + 1) =>
      (Bits.value (interpolationSample u r j.val xs ys) : ℤ)))).map Int.toNat ++ [0]
  let coefficientWidth := tally (2 * u + Nat.clog 2 r + 1)
  let words := (binaryCarryScan (tally u) (coeff.map (short coefficientWidth.length)) []).1
  short (2 * (u * r)) (Bits.value words.flatten)

theorem signedReconstructionWord_exact (i : MultiplicationInput) :
    (signedReconstructionWord i).length =
      2 * (sampleSplitCount i.width * sampleLimbWidth i.width) ∧
    Bits.value (signedReconstructionWord i) = bitValue i.operands.1 * bitValue i.operands.2 := by
  let n := i.width
  let r := sampleSplitCount n
  let u := sampleLimbWidth n
  let xs := (selectedSampleDigits n i.operands.1).map Bits.value
  let ys := (selectedSampleDigits n i.operands.2).map Bits.value
  have hn : 0 < n := i.property
  have hr : 0 < r := sampleSplitCount_pos n
  have hu : 0 < u := by
    by_contra! hz
    have hpad := (sampleLimbWidth_padding n).1
    have hu0 : sampleLimbWidth n = 0 := by simpa [u] using hz
    simp [hu0] at hpad
    omega
  have hx := selectedSampleDigits_spec n i.operands.1 rfl
  have hy := selectedSampleDigits_spec n i.operands.2 i.val.property.symm
  have hlenX : xs.length = r := by simpa only [xs, List.length_map] using hx.1
  have hlenY : ys.length = r := by simpa only [ys, List.length_map] using hy.1
  have hfitX : ∀ d ∈ xs, d < 2 ^ u := by
    intro d hd
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
    simpa only [hx.2.1 w hw] using Bits.value_lt w
  have hfitY : ∀ d ∈ ys, d < 2 ^ u := by
    intro d hd
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
    simpa only [hy.2.1 w hw] using Bits.value_lt w
  obtain ⟨_, hlen, hval⟩ :=
    signedProductCarryScan_padded2n xs ys u r hr hu hlenX hlenY hfitX hfitY
  constructor
  · simpa only [signedReconstructionWord, u, r, n, xs, ys, Nat.mul_comm (sampleLimbWidth n)
      (sampleSplitCount n)] using hlen
  · simpa only [signedReconstructionWord, u, r, n, xs, ys, hx.2.2, hy.2.2] using hval

/-- This is the signed interpolation executor contract at the sample
dispatcher's actual input tree. The scan estimate permits a fixed polynomial
in the limb count for generating the small weights. -/
structure SignedReconstructionScan where
  ticks : ℕ → ℕ
  arena : ℕ → ℕ
  task : BoundedTask (fun i : MultiplicationInput => ticks i.width) (fun i => arena i.width)
    (fun i => send (tally i.width,
      (sampleWidthWords i.width, selectedSampleStream i.width i.operands.1 i.operands.2)))
    (fun i => send (tally i.width, signedReconstructionWord i))
  preprocessingDegree : ℕ
  K : ℝ
  K_nonneg : 0 ≤ K
  time : ∀ᶠ n in atTop, (ticks n : ℝ) ≤
    K * ((n + 1) * (((sampleSplitCount n) ^ 2 * Nat.clog 2 (2 * sampleSplitCount n) : ℕ) : ℝ) +
      (((sampleSplitCount n + 1) ^ preprocessingDegree : ℕ) : ℝ))
  space : ∀ᶠ n in atTop, (arena n : ℝ) ≤
    K * (n + 1 + (((sampleSplitCount n + 1) ^ preprocessingDegree : ℕ) : ℝ))

noncomputable def SignedReconstructionScan.toReconstruction (S : SignedReconstructionScan) :
    Reconstruction := by
  obtain ⟨ht, hs⟩ :=
    reconstructionBudget_of_scan S.ticks S.arena S.preprocessingDegree S.K_nonneg S.time S.space
  exact ⟨S.ticks, S.arena, signedReconstructionWord, S.task,
    (fun i => (signedReconstructionWord_exact i).1.le), (fun i => (signedReconstructionWord_exact i).2),
    ⟨10 * S.K, mul_nonneg (by norm_num) S.K_nonneg, ht⟩,
    ⟨2 * S.K, mul_nonneg (by norm_num) S.K_nonneg, hs⟩⟩

theorem adaptiveMultiplier_sharp_of_signed_draft (p : RawParameters) (crt : RawCRT p)
    (rows : RawRowDispatch p) (rates : RawRates p) (scan : SignedReconstructionScan) :
    SharpWorstCaseSpec :=
  adaptiveMultiplier_sharp_of_draft p crt rows rates scan.toReconstruction

#print axioms signedReconstructionWord_exact
#print axioms SignedReconstructionScan.toReconstruction
#print axioms adaptiveMultiplier_sharp_of_signed_draft

end AdaptiveTape.MultiplierDraft
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
