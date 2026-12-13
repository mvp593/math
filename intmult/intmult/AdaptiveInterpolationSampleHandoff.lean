/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationFactorialBudget
import AdaptiveInterpolationRuntimeCarrySemantics
import AdaptiveSampleSweep

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

def sampleInterpolationDegree (n : ℕ) : ℕ := 2 * sampleSplitCount n - 2

def sampleInterpolationHeight (n : ℕ) : ℕ := Nat.clog 2 (2 * sampleSplitCount n)

def sampleInterpolationWeightWidth (n : ℕ) : ℕ :=
  (sampleInterpolationDegree n + 1) * (sampleInterpolationHeight n + 1) + 1

def sampleInterpolationNumeratorWidth (n : ℕ) : ℕ :=
  2 * interpolationOperandWidth (sampleLimbWidth n) (sampleSplitCount n) +
    sampleInterpolationWeightWidth n + sampleInterpolationHeight n + 2

def sampleInterpolationQuotientWidth (n : ℕ) : ℕ :=
  2 * sampleLimbWidth n + Nat.clog 2 (sampleSplitCount n) + 1

def sampleInterpolationFactorialInput (n : ℕ) : (Tally × Tally) × Tally :=
  ((tally (sampleInterpolationHeight n), tally (sampleInterpolationDegree n + 1)),
    tally (sampleInterpolationWeightWidth n))

private theorem sampleInterpolation_degree_add_one (n : ℕ) :
    sampleInterpolationDegree n + 1 = 2 * sampleSplitCount n - 1 := by
  unfold sampleInterpolationDegree
  have := sampleSplitCount_pos n
  omega

theorem sampleInterpolationNodeCount_fits (n : ℕ) :
    sampleInterpolationDegree n + 1 ≤ 2 ^ sampleInterpolationHeight n :=
  (by rw [sampleInterpolation_degree_add_one]; exact Nat.sub_le .. : _ ≤ 2 * sampleSplitCount n)
    |>.trans (Nat.le_pow_clog (by decide) _)

theorem sampleInterpolationFactorial_exact (n : ℕ) :
    interpolationFactorialWord (sampleInterpolationFactorialInput n) =
      short (sampleInterpolationWeightWidth n) (sampleInterpolationDegree n).factorial :=
  interpolationFactorialWord_exact _ _ _ (sampleInterpolationNodeCount_fits n)
    (by unfold sampleInterpolationWeightWidth; omega)

theorem sampleInterpolationFactorial_budget (n : ℕ) :
    interpolationFactorialClock (sampleInterpolationFactorialInput n) ≤
        8192 * (sampleSplitCount n + 1) ^ 5 ∧
      interpolationFactorialRoom (sampleInterpolationFactorialInput n) ≤
        64 * (sampleSplitCount n + 1) ^ 2 := by
  apply interpolationFactorial_budget_of_geometry (sampleSplitCount n)
  · exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  · rw [sampleInterpolation_degree_add_one]
    exact Nat.sub_le ..
  · exact (sharedSampleNodeCandidateCount_lt _ (sampleSplitCount_pos n)).le
  · rfl

def sampleInterpolationInput (n : ℕ) (bank : List Word) :
    RuntimeInterpolationBankCarryInput :=
  (((sampleInterpolationFactorialInput n, bank),
    ((tally n, tally (sampleLimbWidth n)),
      short (sampleInterpolationWeightWidth n) (sampleInterpolationDegree n).factorial)),
    (tally (sampleInterpolationNumeratorWidth n), tally (sampleInterpolationQuotientWidth n)))

def sampleInterpolationWidthPayload (n : ℕ) (bank : List Word) :
    List Word × ((Tally × Tally) × Tally × Tally) :=
  (bank, ((tally n, tally (sampleLimbWidth n)), tally (sampleInterpolationNumeratorWidth n),
    tally (sampleInterpolationQuotientWidth n)))

def sampleInterpolationSetupVolume (p : ℕ × List Word) : ℕ :=
  size (sampleInterpolationFactorialInput p.1, sampleInterpolationWidthPayload p.1 p.2) + 1

/-- Install the generated factorial word in the actual signed scan's
division metadata, with the ordered sample bank parked during generation. -/
theorem sampleInterpolationInput_from_widths :
    BoundedTask
      (fun p => 6 * sampleInterpolationSetupVolume p + 8192 * (sampleSplitCount p.1 + 1) ^ 5)
      (fun p => 6 * sampleInterpolationSetupVolume p + 64 * (sampleSplitCount p.1 + 1) ^ 2)
      (fun p => send (sampleInterpolationFactorialInput p.1, sampleInterpolationWidthPayload p.1 p.2))
      (fun p => send (sampleInterpolationInput p.1 p.2)) := by
  let I := ℕ × List Word
  let header (p : I) := sampleInterpolationFactorialInput p.1
  let side (p : I) := sampleInterpolationWidthPayload p.1 p.2
  let args (p : I) := ((header p, interpolationFactorialWord (header p)), side p)
  have prepare : Easy (fun q : ((Tally × Tally) × Tally) ×
      (List Word × ((Tally × Tally) × Tally × Tally)) => (q.1, q)) := by fun_prop
  have package : Easy (fun q : (((Tally × Tally) × Tally) × Word) ×
      (List Word × ((Tally × Tally) × Tally × Tally)) =>
        (((q.1.1, q.2.1), (q.2.2.1, q.1.2)), q.2.2.2)) := by fun_prop
  have factorial := interpolationFactorialWord_budget
  have prep := (BoundedTask.of_time prepare).on (fun p : I => (header p, side p))
  have run := (factorial.on header).left (fun p => send (header p, side p))
  let reorder (q : Word × (((Tally × Tally) × Tally) ×
      (List Word × ((Tally × Tally) × Tally × Tally)))) := ((q.2.1,q.1),q.2.2)
  have reorderEasy : Easy reorder := by unfold reorder; fun_prop
  have rotated := (BoundedTask.of_time reorderEasy).on
    (fun p : I => (interpolationFactorialWord (header p), header p, side p))
  have done := (BoundedTask.of_time package).on args
  let postInput (p : I) := (interpolationFactorialWord (header p), header p, side p)
  have complete := (((prep.compose run).compose rotated).compose done).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => show _ = send (sampleInterpolationInput p.1 p.2) from by
      change send (((header p, p.2), ((tally p.1, tally (sampleLimbWidth p.1)),
          interpolationFactorialWord (header p))), (tally (sampleInterpolationNumeratorWidth p.1),
            tally (sampleInterpolationQuotientWidth p.1))) = _
      dsimp only [header]
      rw [sampleInterpolationFactorial_exact]
      rfl)
  have small (p : I) : size (interpolationFactorialWord (header p)) ≤ size (header p) := by
    change size (interpolationFactorialWord (sampleInterpolationFactorialInput p.1)) ≤ _
    rw [sampleInterpolationFactorial_exact, size_word, short_length]
    simp only [header, sampleInterpolationFactorialInput, size_prod, size_tally, tally_length]
    omega
  have moved (p : I) :
      size (postInput p) ≤ 2 * sampleInterpolationSetupVolume p ∧
        size (args p) ≤ 2 * sampleInterpolationSetupVolume p := by
    have hs := small p
    change _ ≤ 2 * (size (header p,side p) + 1) ∧ _ ≤ 2 * (size (header p,side p) + 1)
    simp only [postInput, args, size_prod] at *
    omega
  refine complete.mono ?_ ?_
  · intro p
    have bound := (sampleInterpolationFactorial_budget p.1).1
    change interpolationFactorialClock (header p) ≤ _ at bound
    obtain ⟨h₁,h₂⟩ := moved p
    have input : size (header p,side p) ≤ sampleInterpolationSetupVolume p := Nat.le_succ _
    change size (header p,side p) + interpolationFactorialClock (header p) +
      size (postInput p) + size (args p) ≤ _
    omega
  · intro p
    have bound := (sampleInterpolationFactorial_budget p.1).2
    change interpolationFactorialRoom (header p) ≤ _ at bound
    obtain ⟨h₁,h₂⟩ := moved p
    have input : size (header p,side p) ≤ sampleInterpolationSetupVolume p := Nat.le_succ _
    change max (max (max (size (header p,side p) + size (header p,side p))
      (interpolationFactorialRoom (header p) + size (header p,side p)))
      (size (postInput p) + size (postInput p))) (size (args p) + size (args p)) ≤ _
    exact max_le (max_le (max_le (by omega) (by omega)) (by omega)) (by omega)

theorem sampleInterpolationInput_nodeCount (n : ℕ) (bank : List Word) :
    runtimeLagrangeNodeCount (runtimeInterpolationBankPrepared (sampleInterpolationInput n bank)).1 =
      tally (sampleInterpolationDegree n + 1) := rfl

noncomputable def sampleInterpolationWord (n : ℕ) (x y : Word) (j : ℕ) : Word :=
  interpolationSample (sampleLimbWidth n) (sampleSplitCount n) j
    ((selectedSampleDigits n x).map value) ((selectedSampleDigits n y).map value)

/-- The runtime prefix scan's node lookup reads the dispatcher sample at
the same ordinal and at its exact padded width. -/
theorem sampleInterpolationInput_ordered_sample (n : ℕ) (x y : Word)
    (j : Fin (sampleInterpolationDegree n + 1)) (coefficient : Tally) :
    let p := sampleInterpolationInput n (selectedSampleStream n x y)
    let seed := (runtimeInterpolationBankPrepared p).1
    let data := runtimeLagrangeDataAt (Iter.lineup (runtimeLagrangeNodeCount seed), seed) coefficient
    let sample := Iter.pick (default : Word) (data.2, tally j.val)
    (value sample : ℤ) = value (sampleInterpolationWord n x y j.val) ∧
      sample.length = 2 * interpolationOperandWidth (sampleLimbWidth n) (sampleSplitCount n) := by
  dsimp only
  change (value (Iter.pick (default : Word) (selectedSampleStream n x y, tally j.val)) : ℤ) = _ ∧
    (Iter.pick (default : Word) (selectedSampleStream n x y, tally j.val)).length = _
  have stream : selectedSampleStream n x y =
      (List.range (sampleInterpolationDegree n + 1)).map (sampleInterpolationWord n x y) := by
    rw [sampleInterpolation_degree_add_one]
    exact selectedSampleStream_eq n x y
  rw [stream]
  have atNode : Iter.pick (default : Word)
      ((List.range (sampleInterpolationDegree n + 1)).map (sampleInterpolationWord n x y), tally j.val) =
      sampleInterpolationWord n x y j.val := by
    simp [Iter.pick, List.headD_eq_head?_getD, List.head?_drop, j.isLt]
  rw [atNode]
  exact ⟨rfl, short_length _ _⟩

#print axioms sampleInterpolationInput_from_widths
#print axioms sampleInterpolationInput_ordered_sample

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
