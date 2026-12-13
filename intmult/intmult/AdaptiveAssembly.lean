/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveProductOutput
import AdaptiveSampleBudget
import AdaptiveRelease

/-! The arithmetic and compiler interface for the raw and reconstruction
commands used by the adaptive multiplier. -/

namespace AdaptiveTape

open Filter
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space

theorem adaptiveProductClock_sharp (T R : ℕ → ℕ) {C H : ℝ}
    (hC : 0 < C) (hH : 0 ≤ H)
    (rawTime : ∀ᶠ v in atTop, (T v : ℝ) ≤ sharpTime C v)
    (reconstructionTime : ∀ᶠ n in atTop,
      (R n : ℝ) ≤ H * n * (1 + Real.log n) ^ (1 / 2 : ℝ)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, (adaptiveProductClock T R n : ℝ) ≤ sharpTime D n := by
  let D : ℝ := 14 * C + 121000 + H
  have hD : C ≤ D := by dsimp [D]; linarith
  refine ⟨D, hC.trans_le hD, ?_⟩
  filter_upwards [rawSampleTime_eventually_sharp T hC.le rawTime, reconstructionTime,
    eventually_ge_atTop (1 : ℕ), sharpLogWidth_tendsto.eventually (eventually_ge_atTop (1 : ℝ))]
    with n hraw hrec hn hsharp
  let P : ℝ := (1 + Real.log n) ^ (1 / 2 : ℝ)
  let E : ℝ := Real.exp (C * sharpPenalty (sharpLogWidth n))
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hln : 1 ≤ 1 + Real.log n := by linarith [Real.log_nonneg hn']
  have hp : 1 ≤ P := Real.one_le_rpow hln (by norm_num)
  have hpen : 0 ≤ sharpPenalty (sharpLogWidth n) := by
    unfold sharpPenalty
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hsharp) _)
      (Real.rpow_nonneg (Real.log_nonneg hsharp) _)
  have he : 1 ≤ E := Real.one_le_exp (mul_nonneg hC.le hpen)
  have hpref : (n : ℝ) + 1 ≤ 2 * n := by linarith
  let f := (sampleSplitCount n) ^ 2 * Nat.clog 2 (2 * sampleSplitCount n)
  have hf : (f : ℝ) ≤ 4 * P := sampleHornerFactor_le_logPrefactor hn
  have hwork : ((n : ℝ) + 1) * f ≤ (2 * (n : ℝ)) * (4 * P) :=
    mul_le_mul hpref hf (Nat.cast_nonneg _) (by positivity)
  have hlinear : (n : ℝ) + 1 ≤ 2 * n * P :=
    hpref.trans (le_mul_of_one_le_right (by positivity) hp)
  have hordinary : 15103 * ((n : ℝ) + 1) * f + R n + 12 * ((n : ℝ) + 1) ≤
      (121000 + H) * n * P := by
    change (R n : ℝ) ≤ H * n * P at hrec
    have hnp : 0 ≤ (n : ℝ) * P := by positivity
    nlinarith only [hwork, hlinear, hrec, hnp]
  have hordinary' := hordinary.trans
    (le_mul_of_one_le_right (show 0 ≤ (121000 + H) * (n : ℝ) * P by positivity) he)
  have hraw' : (((2 * sampleSplitCount n - 1) * T (sampleRawWidth n) : ℕ) : ℝ) ≤
      14 * C * n * P * E := by
    unfold sharpTime at hraw
    simpa only [P, E, mul_assoc] using hraw
  have hexp : E ≤ Real.exp (D * sharpPenalty (sharpLogWidth n)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hD hpen)
  simp only [adaptiveProductClock, sharpTime, Nat.cast_add]
  change (((2 * sampleSplitCount n - 1) * T (sampleRawWidth n) : ℕ) : ℝ) +
      ((15103 * (n + 1) * f : ℕ) : ℝ) + R n + ((12 * (n + 1) : ℕ) : ℝ) ≤ _
  rw [show ((15103 * (n + 1) * f : ℕ) : ℝ) = 15103 * ((n : ℝ) + 1) * f by simp,
    show ((12 * (n + 1) : ℕ) : ℝ) = 12 * ((n : ℝ) + 1) by simp]
  change (_ : ℝ) ≤ D * n * P * Real.exp (D * sharpPenalty (sharpLogWidth n))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hexp (by positivity))
  calc
    _ ≤ 14 * C * n * P * E + (121000 + H) * n * P * E := by
      linarith only [hraw', hordinary']
    _ = _ := by dsimp only [D]; ring

private theorem linear_all_positive {a : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ n in atTop, (a n : ℝ) ≤ C * (n + 1)) :
    ∃ L : ℕ, ∀ n, 0 < n → a n ≤ L * n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let S := ∑ j ∈ Finset.range N, a j
  let L := ⌈2 * C⌉₊ + S
  refine ⟨L, fun n hn => ?_⟩
  by_cases hnN : N ≤ n
  · have hTwo : (a n : ℝ) ≤ (2 * C) * n := by
      have hlarge := hN n hnN
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith only [hlarge, mul_le_mul_of_nonneg_left hn' hC]
    have hceil := mul_le_mul_of_nonneg_right (Nat.le_ceil (2 * C)) (Nat.cast_nonneg (α := ℝ) n)
    have hceil' : a n ≤ ⌈2 * C⌉₊ * n := by exact_mod_cast hTwo.trans hceil
    exact hceil'.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · have hm : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hnN)
    have hs : a n ≤ S := Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) hm
    exact hs.trans ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hn))

theorem adaptiveProductArena_linear (A B : ℕ → ℕ) {C H : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H)
    (rawSpace : ∀ᶠ v in atTop, (A v : ℝ) ≤ C * v * (sampleLogWidth v : ℝ) ^ (1 / 6 : ℝ))
    (reconstructionSpace : ∀ᶠ n in atTop, (B n : ℝ) ≤ H * (n + 1)) :
    ∃ L : ℕ, ∀ n, 0 < n → adaptiveProductArena A B n ≤ L * n := by
  apply linear_all_positive (C := 14 * C + 2829 + H) (by positivity)
  filter_upwards [rawSampleSpace_eventually_linear A hC rawSpace, reconstructionSpace] with n ha hb
  unfold adaptiveProductArena
  push_cast
  rw [max_le_iff, max_le_iff]
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [ha, hb, mul_nonneg hC hn, mul_nonneg hH hn]

/-- Compile the checked sample sweep, reconstruction and output passes into
one machine once the two remaining commands have their raw rate and resource
certificates. -/
theorem sharp_of_adaptive_commands (T A R B : ℕ → ℕ) (q : MultiplicationInput → Word)
    (raw : BoundedTask (fun i : MultiplicationInput => T i.width) (fun i => A i.width)
      (fun i => send i.operands) (fun i => send (Lea.answer i.operands)))
    (reconstruct : BoundedTask (fun i : MultiplicationInput => R i.width) (fun i => B i.width)
      (fun i => send (tally i.width,
        (sampleWidthWords i.width, selectedSampleStream i.width i.operands.1 i.operands.2)))
      (fun i => send (tally i.width, q i)))
    (hqlen : ∀ i, (q i).length ≤ 2 * (sampleSplitCount i.width * sampleLimbWidth i.width))
    (hqval : ∀ i, value (q i) = bitValue i.operands.1 * bitValue i.operands.2)
    {C K H J : ℝ} (hC : 0 < C) (hK : 0 ≤ K) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (rawTime : ∀ᶠ v in atTop, (T v : ℝ) ≤ sharpTime C v)
    (rawSpace : ∀ᶠ v in atTop, (A v : ℝ) ≤ K * v * (sampleLogWidth v : ℝ) ^ (1 / 6 : ℝ))
    (reconstructionTime : ∀ᶠ n in atTop,
      (R n : ℝ) ≤ H * n * (1 + Real.log n) ^ (1 / 2 : ℝ))
    (reconstructionSpace : ∀ᶠ n in atTop, (B n : ℝ) ≤ J * (n + 1)) :
    SharpWorstCaseSpec := by
  obtain ⟨D, hD, ht⟩ := adaptiveProductClock_sharp T R hC hH rawTime reconstructionTime
  obtain ⟨L, hs⟩ := adaptiveProductArena_linear A B hK hJ rawSpace reconstructionSpace
  have run := selectedProduct_of_msbRaw_and_reconstruction T A R B q raw reconstruct hqlen hqval
  have task : MultiplicationTask (adaptiveProductClock T R) L (fun i => Lea.answer i.operands) :=
    run.mono (fun _ => le_rfl) (fun i => hs i.width (show 0 < i.width from i.property))
  apply sharpWorstCase_of_multiplicationTask task _ hD ht
  intro i
  exact (ProductRecovery.product_postcondition_iff i.operands.1 i.operands.2
    (Lea.answer i.operands) rfl i.val.property.symm).mpr rfl

/-- The raw command only needs to implement the adaptive route above its
cutoff. The pinned guard supplies the smaller inputs without changing the
claimed asymptotic time or space. -/
theorem sharp_of_large_raw_and_reconstruction (N : ℕ) (T A R B : ℕ → ℕ)
    (q : MultiplicationInput → Word)
    (raw : BoundedTask (fun i : FixedCandidate.LargeInput N => T i.val.width)
      (fun i => A i.val.width) (fun i => send i.val.operands)
      (fun i => send (Lea.answer i.val.operands)))
    (reconstruct : BoundedTask (fun i : MultiplicationInput => R i.width) (fun i => B i.width)
      (fun i => send (tally i.width,
        (sampleWidthWords i.width, selectedSampleStream i.width i.operands.1 i.operands.2)))
      (fun i => send (tally i.width, q i)))
    (hqlen : ∀ i, (q i).length ≤ 2 * (sampleSplitCount i.width * sampleLimbWidth i.width))
    (hqval : ∀ i, value (q i) = bitValue i.operands.1 * bitValue i.operands.2)
    {C K H J : ℝ} (hC : 0 < C) (hK : 0 ≤ K) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (rawTime : ∀ᶠ v in atTop, (T v : ℝ) ≤ sharpTime C v)
    (rawSpace : ∀ᶠ v in atTop, (A v : ℝ) ≤ K * v * (sampleLogWidth v : ℝ) ^ (1 / 6 : ℝ))
    (reconstructionTime : ∀ᶠ n in atTop, (R n : ℝ) ≤ H * n * (1 + Real.log n) ^ (1 / 2 : ℝ))
    (reconstructionSpace : ∀ᶠ n in atTop, (B n : ℝ) ≤ J * (n + 1)) :
    SharpWorstCaseSpec := by
  obtain ⟨D, hD, htime⟩ := sharpTime_affine 1 hC rawTime
  have ht : ∀ᶠ v : ℕ in atTop, ((v + T v : ℕ) : ℝ) ≤ sharpTime D v := by
    filter_upwards [htime] with v hv
    exact (Nat.cast_le.mpr (by omega)).trans hv
  have hs : ∀ᶠ v : ℕ in atTop, ((21 * v + A v : ℕ) : ℝ) ≤
      (K + 21) * v * (sampleLogWidth v : ℝ) ^ (1 / 6 : ℝ) := by
    filter_upwards [rawSpace, sampleLogWidth_tendsto.eventually_ge_atTop 1] with v hv hlog
    have hlog' : (1 : ℝ) ≤ sampleLogWidth v := by exact_mod_cast hlog
    let gain := (sampleLogWidth v : ℝ) ^ (1 / 6 : ℝ)
    have hg : 1 ≤ gain := Real.one_le_rpow hlog' (by norm_num)
    have hvg : (v : ℝ) ≤ v * gain := le_mul_of_one_le_right (by positivity) hg
    change (A v : ℝ) ≤ K * v * gain at hv
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    change 21 * (v : ℝ) + A v ≤ (K + 21) * v * gain
    nlinarith only [hv, hvg]
  exact sharp_of_adaptive_commands _ _ R B q (RawPipeline.rawTask_allWidths N T A raw)
    reconstruct hqlen hqval hD (by positivity) hH hJ ht hs reconstructionTime reconstructionSpace

end AdaptiveTape

#print axioms AdaptiveTape.adaptiveProductClock_sharp
#print axioms AdaptiveTape.adaptiveProductArena_linear
#print axioms AdaptiveTape.sharp_of_adaptive_commands
#print axioms AdaptiveTape.sharp_of_large_raw_and_reconstruction
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
