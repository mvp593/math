/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationSampleHandoff

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open Code Bits Brief Carry Staff Strip
open OAI.Computability.NearSquareRoot.Space
open private sampleSplit_figure sampleLimb_figure sampleNodeHeight_figure
  sampleOperandWidth_figure unary_from_measured_width limbWidth_le operandWidth_le
  from AdaptiveSampleInput
open private sampleInterpolation_degree_add_one from AdaptiveInterpolationSampleHandoff

private def sampleInterpolationHeader (n : ℕ) :
    ((Tally × Tally) × Tally) × ((Tally × Tally) × Tally × Tally) :=
  (sampleInterpolationFactorialInput n, (tally n, tally (sampleLimbWidth n)),
    tally (sampleInterpolationNumeratorWidth n), tally (sampleInterpolationQuotientWidth n))

private theorem sampleInterpolationWeightWidth_le (n : ℕ) :
    sampleInterpolationWeightWidth n ≤ 9 * (n + 1) := by
  let r := sampleSplitCount n
  let h := sampleInterpolationHeight n
  have hr := sampleSplitCount_pos n
  have hrs : r ≤ r ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hr (by decide : 1 ≤ 2)
  have hpad : r ^ 2 * h ≤ 2 + n := sampleSplitCount_padding_le n
  have hlinear := (Nat.mul_le_mul_right h hrs).trans hpad
  have hcount : sampleInterpolationDegree n + 1 ≤ 2 * r := by
    rw [sampleInterpolation_degree_add_one]
    exact Nat.sub_le ..
  change (sampleInterpolationDegree n + 1) * (h + 1) + 1 ≤ _
  have rbound : r ≤ 2 + n := sampleSplitCount_le n
  calc
    _ ≤ (2 * r) * (h + 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right (h + 1) hcount) _
    _ = 2 * (r * h) + 2 * r + 1 := by ring
    _ ≤ _ := by omega

private theorem sampleInterpolationHeight_le (n : ℕ) :
    sampleInterpolationHeight n ≤ n + 2 := by
  have hr := sampleSplitCount_pos n
  have hp : sampleSplitCount n ^ 2 * sampleInterpolationHeight n ≤ 2 + n :=
    sampleSplitCount_padding_le n
  have h := Nat.le_mul_of_pos_left (sampleInterpolationHeight n) (Nat.pow_pos (n := 2) hr)
  omega

private theorem sampleInterpolationCount_le (n : ℕ) :
    sampleInterpolationDegree n + 1 ≤ 4 * (n + 1) := by
  rw [sampleInterpolation_degree_add_one]
  have := sampleSplitCount_le n
  omega

private theorem sampleInterpolationNumeratorWidth_le (n : ℕ) :
    sampleInterpolationNumeratorWidth n ≤ 23 * (n + 1) := by
  have h₁ := operandWidth_le n
  have h₂ := sampleInterpolationWeightWidth_le n
  have h₃ := sampleInterpolationHeight_le n
  unfold sampleInterpolationNumeratorWidth
  omega

private theorem sampleInterpolationQuotientWidth_le (n : ℕ) :
    sampleInterpolationQuotientWidth n ≤ 8 * (n + 1) := by
  have h₁ := limbWidth_le n
  have h₂ := sampleInterpolationHeight_le n
  have h₃ : Nat.clog 2 (sampleSplitCount n) ≤ sampleInterpolationHeight n :=
    Nat.clog_mono_right 2 (by omega)
  unfold sampleInterpolationQuotientWidth
  omega

private theorem sampleInterpolationHeader_size (n : ℕ) :
    size (sampleInterpolationHeader n) ≤ 128 * (n + 1) := by
  have h₁ := sampleInterpolationHeight_le n
  have h₂ := sampleInterpolationCount_le n
  have h₃ := sampleInterpolationWeightWidth_le n
  have h₄ := limbWidth_le n
  have h₅ := sampleInterpolationNumeratorWidth_le n
  have h₆ := sampleInterpolationQuotientWidth_le n
  simp only [sampleInterpolationHeader, sampleInterpolationFactorialInput, size_prod,
    size_tally, tally_length]
  omega

private theorem sampleWidthWords_size (n : ℕ) :
    size (sampleWidthWords n) ≤ 24 * (n + 1) := by
  have h₁ := sampleSplitCount_le n
  have h₂ := operandWidth_le n
  have h₃ := limbWidth_le n
  simp only [sampleWidthWords, size_prod, size_tally, tally_length]
  omega

private theorem sampleInterpolationHeader_from_binary :
    Carries (measure id) (journals id).header (fun n => send (sampleInterpolationHeader n)) := by
  let r : ℕ → ℕ := sampleSplitCount
  let h : ℕ → ℕ := sampleInterpolationHeight
  have split : Figure (city id) r := sampleSplit_figure id
  have limb := sampleLimb_figure id
  have height : Figure (city id) h := sampleNodeHeight_figure id
  have count0 := ((Figure.natural (r := city id) 2).multiplied split).subtracted (Figure.natural 1)
  have hc : (fun n => 2 * r n - 1) = (fun n => sampleInterpolationDegree n + 1) := by
    funext n
    exact (sampleInterpolation_degree_add_one n).symm
  have count : Figure (city id) (fun n => sampleInterpolationDegree n + 1) := hc ▸ count0
  have weight : Figure (city id) sampleInterpolationWeightWidth :=
    (count.multiplied (height.added (Figure.natural 1))).added (Figure.natural 1)
  have width : Figure (city id) sampleInterpolationNumeratorWidth :=
    (((Figure.natural 2).multiplied (sampleOperandWidth_figure id)).added weight |>.added height
      |>.added (Figure.natural 2))
  have qwidth : Figure (city id) sampleInterpolationQuotientWidth :=
    (((Figure.natural 2).multiplied limb).added (Figure.of_spoken split.short_log)).added
      (Figure.natural 1)
  have heightTask := unary_from_measured_width height 2 (fun n => by
    have := sampleInterpolationHeight_le n
    change sampleInterpolationHeight n ≤ 2 * (n + 1)
    omega)
  have countTask := unary_from_measured_width count 4 sampleInterpolationCount_le
  have weightTask := unary_from_measured_width weight 9 sampleInterpolationWeightWidth_le
  have widthTask := unary_from_measured_width width 23 sampleInterpolationNumeratorWidth_le
  have quotientTask := unary_from_measured_width qwidth 8 sampleInterpolationQuotientWidth_le
  have keep := unary_from_measured_width (guide_city id).amount_ 1 (fun n => by dsimp; omega)
  have limbTask := unary_from_measured_width limb 2 limbWidth_le
  exact ((heightTask.twice countTask).twice weightTask).twice
    ((keep.twice limbTask).twice (widthTask.twice quotientTask))

private theorem sampleInterpolationHeader_task :
    Task (fun n => 3 * (n + 1)) (fun n => send (tally n))
      (fun n => send (sampleInterpolationHeader n)) := by
  have chart := (easy_chart.on tally).conform (fun _ => rfl) (fun _ => rfl)
    (fun n => show send (born (tally n).length) = (journals id).header n from by
      rw [tally_length]
      rfl)
  have binary := sampleInterpolationHeader_from_binary.runs.release
  have dimensions := binary.conform (b' := fun n => n + 1)
    (fun n => by
      rw [show Brief.measure id n = ((n + 1 : ℕ) : ℝ) by simp [Brief.measure]]
      exact Nat.ceil_natCast _) (fun _ => rfl) (fun _ => rfl)
  apply (chart.compose dimensions).mono
  intro n
  rw [size_tally, tally_length]
  omega

/-- Generate the complete input-width metadata on the sample bank's
existing tape interface, without reading the sample values. -/
theorem sampleInterpolationHeader_bounded :
    BoundedTask (fun p : ℕ × List Word => 512 * (p.1 + 1 + size p.2))
      (fun p => 512 * (p.1 + 1 + size p.2))
      (fun p => send (tally p.1, sampleWidthWords p.1, p.2))
      (fun p => send (sampleInterpolationFactorialInput p.1,
        (p.2, ((tally p.1, tally (sampleLimbWidth p.1)),
          tally (sampleInterpolationNumeratorWidth p.1),
          tally (sampleInterpolationQuotientWidth p.1))))) := by
  let I := ℕ × List Word
  let Src := Tally × (Tally × Tally × Tally) × List Word
  have prep : Easy (fun p : Src => (p.1,p.2.2)) := by fun_prop
  have start := (BoundedTask.of_time prep).on (fun p : I => (tally p.1,sampleWidthWords p.1,p.2))
  have emit := boundedTask_left ((BoundedTask.of_time sampleInterpolationHeader_task).on
    (fun p : I => p.1)) (fun p => send p.2)
  let insert (p : (((Tally × Tally) × Tally) × ((Tally × Tally) × Tally × Tally)) × List Word) :=
    (p.1.1,p.2,p.1.2)
  have insertEasy : Easy insert := by unfold insert; fun_prop
  have finish := (BoundedTask.of_time insertEasy).on
    (fun p : I => (sampleInterpolationHeader p.1,p.2))
  have run := (start.compose emit).compose finish
  let inputSize (p : I) := size (tally p.1, sampleWidthWords p.1,p.2)
  let finalSize (p : I) := size (sampleInterpolationHeader p.1,p.2)
  have ins (p : I) : inputSize p ≤ 30 * (p.1 + 1) + size p.2 := by
    have h := sampleWidthWords_size p.1
    change size (tally p.1) + (size (sampleWidthWords p.1) + size p.2 + 1) + 1 ≤ _
    rw [size_tally, tally_length]
    omega
  have outs (p : I) : finalSize p ≤ 130 * (p.1 + 1) + size p.2 := by
    have h := sampleInterpolationHeader_size p.1
    change size (sampleInterpolationHeader p.1) + size p.2 + 1 ≤ _
    omega
  apply run.mono
  · intro p
    have h₁ := ins p
    have h₂ := outs p
    change inputSize p + 3 * (p.1 + 1) + finalSize p ≤ _
    omega
  · intro p
    have h₁ := ins p
    have h₂ := outs p
    change max (max (inputSize p + inputSize p)
      (size (tally p.1) + 3 * (p.1 + 1) + size p.2))
      (finalSize p + finalSize p) ≤ _
    simp only [size_tally, tally_length]
    exact max_le (max_le (by omega) (by omega)) (by omega)

theorem sampleInterpolationInput_from_samples :
    BoundedTask
      (fun p : ℕ × List Word => 1300 * (p.1 + 1 + size p.2) +
        8192 * (sampleSplitCount p.1 + 1) ^ 5)
      (fun p => 1300 * (p.1 + 1 + size p.2) + 64 * (sampleSplitCount p.1 + 1) ^ 2)
      (fun p => send (tally p.1, sampleWidthWords p.1, p.2))
      (fun p => send (sampleInterpolationInput p.1 p.2)) := by
  have volume (p : ℕ × List Word) :
      sampleInterpolationSetupVolume p ≤ 130 * (p.1 + 1) + size p.2 := by
    have h := sampleInterpolationHeader_size p.1
    simp only [sampleInterpolationSetupVolume, sampleInterpolationWidthPayload, size_prod]
    simp only [sampleInterpolationHeader, size_prod] at h
    omega
  apply (sampleInterpolationHeader_bounded.compose sampleInterpolationInput_from_widths).mono
  · intro p
    have h := volume p
    change 512 * (p.1 + 1 + size p.2) + (6 * sampleInterpolationSetupVolume p +
      8192 * (sampleSplitCount p.1 + 1) ^ 5) ≤ _
    omega
  · intro p
    have h := volume p
    change max (512 * (p.1 + 1 + size p.2)) (6 * sampleInterpolationSetupVolume p +
      64 * (sampleSplitCount p.1 + 1) ^ 2) ≤ _
    exact max_le (by omega) (by omega)

private theorem selectedSampleStream_size (n : ℕ) (x y : Word) :
    size (selectedSampleStream n x y) ≤ 65 * (n + 1) := by
  let r := sampleSplitCount n
  let w := interpolationOperandWidth (sampleLimbWidth n) r
  have terms : ∀ b ∈ selectedSampleStream n x y, b.length ≤ 2 * w := by
    intro b hb
    rw [selectedSampleStream_eq] at hb
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    exact (short_length _ _).le
  have count : (selectedSampleStream n x y).length ≤ 2 * r := by
    rw [selectedSampleStream_eq, List.length_map, List.length_range]
    exact Nat.sub_le ..
  have hbank := size_wordList_le (2 * w) _ terms
  have hprod := sampleOperandWidth_mul_split_le n
  change r * w ≤ 3 * n + 4 at hprod
  have hr := sampleSplitCount_le n
  change r ≤ 2 + n at hr
  calc
    _ ≤ 2 * r * (2 * (2 * w) + 8) + 1 :=
      hbank.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ count) _)
    _ = 8 * (r * w) + 16 * r + 1 := by ring
    _ ≤ _ := by omega

/-- Preparation and generation of the common denominator on the actual
ordered sample bank, with bounds depending only on the product width. -/
theorem selectedSampleInterpolationInput_bounded :
    let I := ℕ × Word × Word
    BoundedTask
      (fun p : I => 86000 * (p.1 + 1) + 8192 * (sampleSplitCount p.1 + 1) ^ 5)
      (fun p => 86000 * (p.1 + 1) + 64 * (sampleSplitCount p.1 + 1) ^ 2)
      (fun p => send (tally p.1, sampleWidthWords p.1, selectedSampleStream p.1 p.2.1 p.2.2))
      (fun p => send (sampleInterpolationInput p.1 (selectedSampleStream p.1 p.2.1 p.2.2))) := by
  intro I
  let args (p : I) := (p.1, selectedSampleStream p.1 p.2.1 p.2.2)
  apply (sampleInterpolationInput_from_samples.on args).mono
  · intro p
    have h := selectedSampleStream_size p.1 p.2.1 p.2.2
    dsimp only [args]
    omega
  · intro p
    have h := selectedSampleStream_size p.1 p.2.1 p.2.2
    dsimp only [args]
    omega

/-- Run the prepared interpolation command on the sample dispatcher's tape
input, returning its padded output with the original input width. -/
theorem sampleInterpolationReconstruction_bounded :
    ∃ time room : ℕ × List Word → ℕ, BoundedTask time room
      (fun p => send (tally p.1, sampleWidthWords p.1, p.2))
      (fun p => send (tally p.1, runtimeInterpolationBankCarryOutput
        (sampleInterpolationInput p.1 p.2))) := by
  let I := ℕ × List Word
  let Src := Tally × (Tally × Tally × Tally) × List Word
  let source (p : I) : Src := (tally p.1, sampleWidthWords p.1, p.2)
  let prepared (p : I) := sampleInterpolationInput p.1 p.2
  let result (p : I) := runtimeInterpolationBankCarryOutput (prepared p)
  have park : Easy (fun p : Src => (p, p.1)) := by fun_prop
  have unpark : Easy (fun p : Word × Tally => (p.2,p.1)) := Easy.exchange
  have setup := sampleInterpolationInput_from_samples
  obtain ⟨_,_,reconstruct⟩ := generatedLagrangeRuntimeBankCarryOutput_bounded
  have start := (BoundedTask.of_time park).on source
  have prepare := boundedTask_left setup (fun p : I => send (tally p.1))
  have scan := boundedTask_left (reconstruct.on prepared) (fun p : I => send (tally p.1))
  have finish := (BoundedTask.of_time unpark).on (fun p : I => (result p, tally p.1))
  exact ⟨_,_,((start.compose prepare).compose scan).compose finish⟩

#print axioms sampleInterpolationInput_from_samples
#print axioms selectedSampleInterpolationInput_bounded
#print axioms sampleInterpolationReconstruction_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
