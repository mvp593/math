/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSampleInput
import AdaptiveInterpolationBank
import OAI.Computability.NearSquareRoot.BoundedIndexedSweep

/-! The sample sweep takes its common width and digit lists from the actual
input and evaluates one node at a time. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

private abbrev SampleSweepHeader := Tally × (Tally × Tally)
private abbrev SampleSweepData := SampleSweepHeader × (List Word × List Word)

private def sampleSweepArgument (p : Word × SampleSweepData) :
    Tally × Word × List Word × List Word :=
  (p.2.1.2.2, p.1, p.2.2)

private def sampleSweepRowInput (n : ℕ)
    (p : SharedSampleInput (sampleLimbWidth n) (sampleSplitCount n)) :
    Word × SampleSweepData :=
  (p.val.1, sampleWidthWords n, p.val.2)

def sampleSweepRowTime (n t : ℕ)
    (p : SharedSampleInput (sampleLimbWidth n) (sampleSplitCount n)) : ℕ :=
  let input := sampleSweepRowInput n p
  let args := sharedSamplePair p
  size input + (size (sampleSweepArgument input) + (sampleOperandTime args.val.1 +
    (size (sampleOperandWord args.val.1) + sampleOperandTime args.val.2) + t))

def sampleSweepRowSpace (n s : ℕ)
    (p : SharedSampleInput (sampleLimbWidth n) (sampleSplitCount n)) : ℕ :=
  let input := sampleSweepRowInput n p
  let args := sharedSamplePair p
  let pack := sampleSweepArgument input
  max (size input + size input)
    (max (size pack + size pack)
      (max (max (sampleOperandSpace args.val.1 + size (sampleOperandPacked args.val.2))
        (sampleOperandSpace args.val.2 + size (sampleOperandWord args.val.1))) s))

/-- Call the evaluator at a node of a runtime bank. The common width is read
from the header, and the input has just one copy of either digit list. -/
private theorem sampleSweepRow_bounded {I : Type} (n t s : I → ℕ)
    (p : (i : I) → SharedSampleInput (sampleLimbWidth (n i)) (sampleSplitCount (n i)))
    (raw : BoundedTask t s
      (fun i => send (sampleOperandWord (sharedSamplePair (p i)).val.1,
        sampleOperandWord (sharedSamplePair (p i)).val.2))
      (fun i => send (sampleCallWord (sharedSamplePair (p i))))) :
    BoundedTask
      (fun i => sampleSweepRowTime (n i) (t i) (p i))
      (fun i => sampleSweepRowSpace (n i) (s i) (p i))
      (fun i => send (sampleSweepRowInput (n i) (p i)))
      (fun i => send (interpolationSample (sampleLimbWidth (n i)) (sampleSplitCount (n i))
        (value (p i).val.1) ((p i).val.2.1.map value) ((p i).val.2.2.map value))) := by
  have prepare : Easy sampleSweepArgument := by
    unfold sampleSweepArgument
    fun_prop
  have call := sharedSampleCall_uniform_bounded (sampleLimbWidth ∘ n) (sampleSplitCount ∘ n)
    t s p raw
  exact ((BoundedTask.of_time prepare).on (fun i => sampleSweepRowInput (n i) (p i))).compose call

noncomputable def selectedSampleRow (n : ℕ) (x y : Word)
    (hx : x.length = n) (hy : y.length = n)
    (j : Fin (selectedSampleNodes n).length) :
    SharedSampleInput (sampleLimbWidth n) (sampleSplitCount n) := by
  let nodes := selectedSampleNodes n
  have hval : value nodes[j.val] < 2 * sampleSplitCount n := by
    have hmem := List.getElem_mem (l := nodes) j.isLt
    apply sharedSampleCandidatePrefix_value_lt _ (sampleSplitCount_pos n)
    simpa only [nodes, selectedSampleNodes_eq_prefix] using hmem
  have xspec := selectedSampleDigits_spec n x hx
  have yspec := selectedSampleDigits_spec n y hy
  exact ⟨(nodes[j.val], selectedSampleDigits n x, selectedSampleDigits n y), hval,
    xspec.1.le, yspec.1.le, fun w hw => (xspec.2.1 w hw).le,
    fun w hw => (yspec.2.1 w hw).le⟩

noncomputable def selectedSampleStream (n : ℕ) (x y : Word) : List Word :=
  (selectedSampleNodes n).map (fun w =>
    interpolationSample (sampleLimbWidth n) (sampleSplitCount n) (value w)
      ((selectedSampleDigits n x).map value) ((selectedSampleDigits n y).map value))

private noncomputable def sampleSweepState (n : ℕ) (x y : Word) (j : ℕ) :
    SampleSweepData × List Word :=
  ((sampleWidthWords n, selectedSampleDigits n x, selectedSampleDigits n y),
    ((selectedSampleStream n x y).take j).reverse)

theorem selectedSampleStream_eq (n : ℕ) (x y : Word) :
    selectedSampleStream n x y =
      (List.range (2 * sampleSplitCount n - 1)).map
        (fun j => interpolationSample (sampleLimbWidth n) (sampleSplitCount n) j
          ((selectedSampleDigits n x).map value) ((selectedSampleDigits n y).map value)) := by
  rw [← selectedSampleNodes_values n, List.map_map]
  rfl

private theorem sampleSweepNodeForest (nodes : List Word) :
    Task.forest (fun j => send (nodes[j]?.getD [])) (List.range nodes.length) = send nodes := by
  rw [← Task.forest_map, Task.forest_send]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp [h₂]

private theorem selectedSampleSweepStep_bounded {I : Type} (n t s : I → ℕ) (x y : I → Word)
    (hx : ∀ i, (x i).length = n i) (hy : ∀ i, (y i).length = n i) :
    let J := (i : I) × Fin (selectedSampleNodes (n i)).length
    let row := fun p : J => selectedSampleRow (n p.1) (x p.1) (y p.1) (hx p.1) (hy p.1) p.2
    let state := fun p : J => sampleSweepState (n p.1) (x p.1) (y p.1) p.2
    let node := fun p : J => (selectedSampleNodes (n p.1))[p.2.val]?.getD []
    let sample := fun p : J => interpolationSample (sampleLimbWidth (n p.1))
      (sampleSplitCount (n p.1)) (value (node p))
      ((selectedSampleDigits (n p.1) (x p.1)).map value)
      ((selectedSampleDigits (n p.1) (y p.1)).map value)
    BoundedTask (t ∘ Sigma.fst) (s ∘ Sigma.fst)
        (fun p => send (sampleOperandWord (sharedSamplePair (row p)).val.1,
          sampleOperandWord (sharedSamplePair (row p)).val.2))
        (fun p => send (sampleCallWord (sharedSamplePair (row p)))) →
      BoundedTask
        (fun p => size (node p, state p) + sampleSweepRowTime (n p.1) (t p.1) (row p) +
          size (sample p, state p))
        (fun p => max (2 * size (node p, state p))
          (max (sampleSweepRowSpace (n p.1) (s p.1) (row p) + size (state p))
            (2 * size (sample p, state p))))
        (fun p => .fork (send (node p)) (send (state p)))
        (fun p => send (sampleSweepState (n p.1) (x p.1) (y p.1) (p.2.val + 1))) := by
  intro J row state node sample raw
  have call := sampleSweepRow_bounded (n ∘ Sigma.fst) (t ∘ Sigma.fst) (s ∘ Sigma.fst) row raw
  have nodes (p : J) : node p = (row p).val.1 := by
    simp [node, row, selectedSampleRow]
  have call' : BoundedTask
      (fun p => sampleSweepRowTime (n p.1) (t p.1) (row p))
      (fun p => sampleSweepRowSpace (n p.1) (s p.1) (row p))
      (fun p => send (node p, (state p).1))
      (fun p => send (sample p)) := by
    refine call.conform (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · intro p
      simp only [nodes, state]
      rfl
    · intro p
      simp only [sample, nodes]
      rfl
  have step := sharedIndexedStep_uniform_bounded node (fun p => (state p).1) (fun p => (state p).2)
    sample _ _ call'
  refine step.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  intro ⟨i, j⟩
  have h : j.val < (selectedSampleStream (n i) (x i) (y i)).length := by
    simpa only [selectedSampleStream, List.length_map] using j.isLt
  simp only [sampleSweepState, state, List.take_succ_eq_append_getElem h,
    List.reverse_append, List.reverse_singleton, List.singleton_append]
  simp [sample, node, selectedSampleStream]

noncomputable def selectedSampleSweepVolume (n : ℕ) (x y : Word) : ℕ :=
  size (selectedSampleNodes n) +
    size ((sampleWidthWords n, selectedSampleDigits n x, selectedSampleDigits n y),
      selectedSampleStream n x y)

private theorem sampleSweepState_size_le (n : ℕ) (x y : Word) (j : ℕ) :
    size (sampleSweepState n x y j) ≤
      size ((sampleWidthWords n, selectedSampleDigits n x, selectedSampleDigits n y),
        selectedSampleStream n x y) := by
  simp only [sampleSweepState, size_prod, size_reverse_list_bank]
  apply Nat.add_le_add_right (Nat.add_le_add_left _ _) _
  unfold selectedSampleStream
  rw [← List.map_take]
  exact size_prefix_map_bank _ _ _

theorem selectedSampleSweepVolume_le (n : ℕ) (x y : Word)
    (hx : x.length = n) (hy : y.length = n) :
    selectedSampleSweepVolume n x y ≤ 180 * (n + 1) := by
  let r := sampleSplitCount n
  let u := sampleLimbWidth n
  let h := Nat.clog 2 (2 * r)
  let w := interpolationOperandWidth u r
  have hr := sampleSplitCount_le n
  have hrPos := sampleSplitCount_pos n
  have hru := (sampleLimbWidth_padding n).2.le
  have hrw := sampleOperandWidth_mul_split_le n
  change r ≤ 2 + n at hr
  change 0 < r at hrPos
  change r * u ≤ n + r at hru
  change r * w ≤ 3 * n + 4 at hrw
  have hu := Nat.le_mul_of_pos_left u hrPos
  have hw := Nat.le_mul_of_pos_left w hrPos
  have hrh : r * h ≤ 2 + n := by
    have hp : r ^ 2 * h ≤ 2 + n := sampleSplitCount_padding_le n
    have hrs : r ≤ r ^ 2 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hrPos (show (1 : ℕ) ≤ 2 by decide)
    exact (Nat.mul_le_mul_right h hrs).trans hp
  have hnodesLength : (selectedSampleNodes n).length ≤ 2 * r := by
    rw [selectedSampleNodes_eq_prefix, sharedSampleCandidatePrefix_length r hrPos]
    exact Nat.sub_le _ _
  have hNodeWidth : ∀ z ∈ selectedSampleNodes n, z.length ≤ h := by
    intro z hz
    rw [selectedSampleNodes_eq_prefix, sharedSampleCandidatePrefix_eq_range r hrPos] at hz
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
    exact (phrase_length _ _).le
  have hnodes : size (selectedSampleNodes n) ≤ 4 * (r * h) + 16 * r + 1 := by
    calc
      _ ≤ (selectedSampleNodes n).length * (2 * h + 8) + 1 := size_wordList_le h _ hNodeWidth
      _ ≤ 2 * r * (2 * h + 8) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hnodesLength) 1
      _ = _ := by ring
  have hdigit (z : Word) (hz : z.length = n) :
      size (selectedSampleDigits n z) ≤ 2 * (r * u) + 8 * r + 1 := by
    obtain ⟨count, widths, _⟩ := selectedSampleDigits_spec n z hz
    have hsize := size_wordList_le u (selectedSampleDigits n z) (fun d hd => (widths d hd).le)
    rw [count] at hsize
    calc
      _ ≤ r * (2 * u + 8) + 1 := hsize
      _ = _ := by ring
  have hsamples : size (selectedSampleStream n x y) ≤ 8 * (r * w) + 16 * r + 1 := by
    have hsize := size_wordList_le (2 * w) (selectedSampleStream n x y) (by
      intro z hz
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
      simp [interpolationSample, w, u, r])
    rw [show (selectedSampleStream n x y).length = (selectedSampleNodes n).length by
      simp [selectedSampleStream]] at hsize
    calc
      _ ≤ (selectedSampleNodes n).length * (2 * (2 * w) + 8) + 1 := hsize
      _ ≤ 2 * r * (2 * (2 * w) + 8) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hnodesLength) 1
      _ = _ := by ring
  have hxs := hdigit x hx
  have hys := hdigit y hy
  simp only [selectedSampleSweepVolume, sampleWidthWords, size_prod, size_tally, tally_length]
  change size (selectedSampleNodes n) +
    (((2 * r + 1) + ((2 * u + 1) + (2 * w + 1) + 1) + 1) +
      (size (selectedSampleDigits n x) + size (selectedSampleDigits n y) + 1) + 1 +
      size (selectedSampleStream n x y) + 1) ≤ 180 * (n + 1)
  omega

/-- Width-weighted Horner work for one node and one operand. -/
def sampleHornerWork (n : ℕ) : ℕ :=
  let r := sampleSplitCount n
  let w := interpolationOperandWidth (sampleLimbWidth n) r
  let h := Nat.clog 2 (2 * r)
  r * (w + 1) * (h + 1)

/-- The sweep's clock charges each raw multiplication once. Its other work
has the logarithmic factor already bounded by
`sampleLinearScanFactor_squared_le`. -/
theorem selectedSampleSweep_overhead_le (n t : ℕ) :
    (2 * sampleSplitCount n - 1) *
        (t + 602 * sampleHornerWork n + 1200 * (n + 1)) + 541 * (n + 1) ≤
      (2 * sampleSplitCount n - 1) * t +
        15000 * (n + 1) * ((sampleSplitCount n) ^ 2 * Nat.clog 2 (2 * sampleSplitCount n)) := by
  let r := sampleSplitCount n
  let w := interpolationOperandWidth (sampleLimbWidth n) r
  let h := Nat.clog 2 (2 * r)
  let f := r ^ 2 * h
  let d := 2 * r - 1
  have hr : 0 < r := sampleSplitCount_pos n
  have hh : 0 < h := Nat.clog_pos (by decide) (by omega)
  have hw : w + 1 ≤ 5 * (n + 1) := by
    have hraw : w ≤ 3 * n + 4 :=
      (Nat.le_mul_of_pos_left w hr).trans (sampleOperandWidth_mul_split_le n)
    omega
  have hf : r ≤ f := by
    have hr2 : r ≤ r ^ 2 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hr (show (1 : ℕ) ≤ 2 by decide)
    exact hr2.trans (Nat.le_mul_of_pos_right _ hh)
  have hpos : 1 ≤ f := hr.trans_le hf
  have hhorner : d * sampleHornerWork n ≤ 20 * (n + 1) * f := by
    change d * (r * (w + 1) * (h + 1)) ≤ _
    calc
      _ ≤ (2 * r) * (r * (5 * (n + 1)) * (2 * h)) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.mul_le_mul (Nat.mul_le_mul_left r hw) (by omega))
      _ = 20 * (n + 1) * f := by dsimp only [f]; ring
  have hscan : d * (n + 1) ≤ 2 * ((n + 1) * f) := by
    have hd : d ≤ 2 * f := by dsimp only [d]; omega
    calc
      _ ≤ (2 * f) * (n + 1) := Nat.mul_le_mul_right _ hd
      _ = _ := by ring
  have hlinear : n + 1 ≤ (n + 1) * f := Nat.le_mul_of_pos_right _ hpos
  change d * (t + 602 * sampleHornerWork n + 1200 * (n + 1)) + 541 * (n + 1) ≤
    d * t + 15000 * (n + 1) * f
  rw [show d * (t + 602 * sampleHornerWork n + 1200 * (n + 1)) =
    d * t + 602 * (d * sampleHornerWork n) + 1200 * (d * (n + 1)) by ring,
    Nat.mul_assoc 15000]
  rw [Nat.mul_assoc 20] at hhorner
  omega

private theorem selectedSampleOperand_bounds (n : ℕ)
    (p : SampleOperandInput (sampleLimbWidth n) (sampleSplitCount n))
    (hn : p.val.2.length ≤ Nat.clog 2 (2 * sampleSplitCount n)) :
    sampleOperandTime p ≤ 301 * sampleHornerWork n + 150 * (n + 1) ∧
    sampleOperandSpace p ≤ 1800 * (n + 1) ∧
    size (sampleOperandPacked p) ≤ 65 * (n + 1) ∧
    size (sampleOperandWord p) ≤ 9 * (n + 1) := by
  let r := sampleSplitCount n
  let u := sampleLimbWidth n
  let h := Nat.clog 2 (2 * r)
  let w := interpolationOperandWidth u r
  have hcount : r ≤ n + 2 := by simpa [r, Nat.add_comm] using sampleSplitCount_le n
  have hcountPos : 0 < r := sampleSplitCount_pos n
  have hwidthProd : r * w ≤ 3 * n + 4 := sampleOperandWidth_mul_split_le n
  have hwidth := (Nat.le_mul_of_pos_left w hcountPos).trans hwidthProd
  have hpadding : r * u ≤ n + r := (sampleLimbWidth_padding n).2.le
  have hu : u ≤ w := Nat.le_add_right _ _
  have hh : h ≤ w := by
    have := Nat.le_mul_of_pos_left h hcountPos
    change h ≤ u + r * h
    omega
  change p.val.2.length ≤ h at hn
  have hcap : sampleOperandCap p ≤ 300 * (w + 1) := by
    unfold sampleOperandCap
    change 10 * (6 * u + 14 * w + 8 * p.val.2.length + 25) ≤ _
    omega
  have hout : sampleOperandOutSize p ≤ 6 * (w + 1) := by
    unfold sampleOperandOutSize
    change 4 * w + 2 * p.val.2.length + 5 ≤ _
    omega
  have hlen : p.val.1.length ≤ r := p.property.1
  have hdigits : size p.val.1 ≤ 26 * (n + 1) := by
    have hsize := size_wordList_le u p.val.1 p.property.2.2
    calc
      _ ≤ p.val.1.length * (2 * u + 8) + 1 := hsize
      _ ≤ r * (2 * u + 8) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1
      _ = 2 * (r * u) + 8 * r + 1 := by ring
      _ ≤ _ := by omega
  have hpacked : size (sampleOperandPacked p) ≤ 65 * (n + 1) := by
    simp only [sampleOperandPacked, size_prod, size_word, size_tally, tally_length]
    change size p.val.1 + ((2 * w + 1) + (2 * p.val.2.length + 1) + 1) + 1 ≤ _
    omega
  have hword : size (sampleOperandWord p) ≤ 9 * (n + 1) := by
    rw [size_word]
    have hwordLength : (sampleOperandWord p).length = w := by simp [sampleOperandWord, interpolationOperand, w, u, r]
    rw [hwordLength]
    omega
  have hinner : sampleOperandCap p * (p.val.2.length + 1) + 1 ≤
      301 * ((w + 1) * (h + 1)) := by
    have hp : 1 ≤ (w + 1) * (h + 1) := Nat.mul_pos (by omega) (by omega)
    have hm := Nat.mul_le_mul hcap (Nat.add_le_add_right hn 1)
    rw [Nat.mul_assoc] at hm
    omega
  have hloop : (sampleOperandCap p * (p.val.2.length + 1) + 1) * p.val.1.length ≤
      301 * sampleHornerWork n := by
    refine (Nat.mul_le_mul hinner hlen).trans_eq ?_
    change 301 * ((w + 1) * (h + 1)) * r = 301 * (r * (w + 1) * (h + 1))
    ring
  refine ⟨?_, ?_, hpacked, hword⟩
  · unfold sampleOperandTime
    omega
  · unfold sampleOperandSpace
    omega

private theorem selectedSampleSweepStep_bounds (n t s : ℕ) (x y : Word)
    (hx : x.length = n) (hy : y.length = n) (j : Fin (selectedSampleNodes n).length) :
    let row := selectedSampleRow n x y hx hy j
    let node := (selectedSampleNodes n)[j.val]?.getD []
    let state := sampleSweepState n x y j
    let sample := interpolationSample (sampleLimbWidth n) (sampleSplitCount n) (value node)
      ((selectedSampleDigits n x).map value) ((selectedSampleDigits n y).map value)
    size (node, state) + sampleSweepRowTime n t row + size (sample, state) ≤
        t + 602 * sampleHornerWork n + 1200 * (n + 1) ∧
      max (2 * size (node, state))
        (max (sampleSweepRowSpace n s row + size state) (2 * size (sample, state))) ≤
        s + 2400 * (n + 1) := by
  intro row node state sample
  let r := sampleSplitCount n
  let u := sampleLimbWidth n
  let h := Nat.clog 2 (2 * r)
  let w := interpolationOperandWidth u r
  have hwidth : w ≤ 3 * n + 4 :=
    (Nat.le_mul_of_pos_left w (sampleSplitCount_pos n)).trans (sampleOperandWidth_mul_split_le n)
  have hh : h ≤ w := by
    have hrh : h ≤ r * h := Nat.le_mul_of_pos_left h (sampleSplitCount_pos n)
    change h ≤ u + r * h
    omega
  have hed : node = row.val.1 := by simp [node, row, selectedSampleRow]
  have hnode : node.length ≤ h := by
    have hmem : node ∈ selectedSampleNodes n := by
      rw [hed]
      exact List.getElem_mem j.isLt
    rw [selectedSampleNodes_eq_prefix,
      sharedSampleCandidatePrefix_eq_range r (sampleSplitCount_pos n)] at hmem
    obtain ⟨k, _, hk⟩ := List.mem_map.mp hmem
    rw [← hk, phrase_length]
  have hnodeSize : size node ≤ 9 * (n + 1) := by
    rw [size_word]
    omega
  have hsampSize : size sample ≤ 17 * (n + 1) := by
    rw [size_word]
    have eq : sample.length = 2 * w := by simp [sample, interpolationSample, w, u, r]
    omega
  have hstate := (sampleSweepState_size_le n x y j).trans
    (Nat.le_add_left _ (size (selectedSampleNodes n)))
  have hstateSize : size state ≤ 180 * (n + 1) :=
    hstate.trans (selectedSampleSweepVolume_le n x y hx hy)
  let input := sampleSweepRowInput n row
  have hinput : size input ≤ 190 * (n + 1) := by
    have heq : input = (node, state.1) := by
      dsimp only [input, sampleSweepRowInput, state, sampleSweepState, row, selectedSampleRow]
      rw [hed]
      rfl
    rw [heq, size_prod]
    change size node + size state.1 + 1 ≤ _
    have hprod : size state = size state.1 + size state.2 + 1 := size_prod _
    omega
  have hpack : size (sampleSweepArgument input) ≤ size input := by
    simp only [sampleSweepArgument, input, sampleSweepRowInput, sampleWidthWords, size_prod]
    omega
  let args := sharedSamplePair row
  have hn1 : args.val.1.val.2.length ≤ h := by
    change row.val.1.length ≤ h
    rw [← hed]
    exact hnode
  have hn2 : args.val.2.val.2.length ≤ h := by
    change row.val.1.length ≤ h
    rw [← hed]
    exact hnode
  obtain ⟨ht1, hs1, _, hz1⟩ := selectedSampleOperand_bounds n args.val.1 hn1
  obtain ⟨ht2, hs2, hp2, _⟩ := selectedSampleOperand_bounds n args.val.2 hn2
  have hnodeState : size (node, state) = size node + size state + 1 := size_prod _
  have hsampleState : size (sample, state) = size sample + size state + 1 := size_prod _
  constructor
  · change size (node, state) +
      (size input + (size (sampleSweepArgument input) +
        (sampleOperandTime args.val.1 + (size (sampleOperandWord args.val.1) +
          sampleOperandTime args.val.2) + t))) + size (sample, state) ≤ _
    rw [hnodeState, hsampleState]
    omega
  · change max (2 * size (node, state))
      (max (max (size input + size input)
        (max (size (sampleSweepArgument input) + size (sampleSweepArgument input))
          (max (max (sampleOperandSpace args.val.1 + size (sampleOperandPacked args.val.2))
            (sampleOperandSpace args.val.2 + size (sampleOperandWord args.val.1))) s)) + size state)
        (2 * size (sample, state))) ≤ _
    simp only [hnodeState, hsampleState, ← max_add_add_right, max_le_iff]
    omega

/-- If one raw command handles all evaluated operand widths, the front-end
and the serial row command produce the ordered sample bank from the operands.
The row bounds are for one call with its retained state. -/
theorem selectedSampleSweep_bounded {I : Type} (n t s a work : I → ℕ) (x y : I → Word)
    (hx : ∀ i, (x i).length = n i) (hy : ∀ i, (y i).length = n i) :
    let d i := (selectedSampleNodes (n i)).length
    let J := (i : I) × Fin (d i)
    let row := fun p : J => selectedSampleRow (n p.1) (x p.1) (y p.1) (hx p.1) (hy p.1) p.2
    let node := fun p : J => (selectedSampleNodes (n p.1))[p.2.val]?.getD []
    let state := fun p : J => sampleSweepState (n p.1) (x p.1) (y p.1) p.2
    let sample := fun p : J => interpolationSample (sampleLimbWidth (n p.1))
      (sampleSplitCount (n p.1)) (value (node p))
      ((selectedSampleDigits (n p.1) (x p.1)).map value)
      ((selectedSampleDigits (n p.1) (y p.1)).map value)
    let V i := selectedSampleSweepVolume (n i) (x i) (y i)
    BoundedTask (t ∘ Sigma.fst) (s ∘ Sigma.fst)
      (fun p => send (sampleOperandWord (sharedSamplePair (row p)).val.1,
        sampleOperandWord (sharedSamplePair (row p)).val.2))
      (fun p => send (sampleCallWord (sharedSamplePair (row p)))) →
    (∀ p : J, size (node p, state p) + sampleSweepRowTime (n p.1) (t p.1) (row p) +
      size (sample p, state p) ≤ a p.1) →
    (∀ p : J, max (2 * size (node p, state p))
      (max (sampleSweepRowSpace (n p.1) (s p.1) (row p) + size (state p))
        (2 * size (sample p, state p))) ≤ work p.1) →
    BoundedTask (fun i => n i + 1 + d i * a i + 3 * V i)
      (fun i => 5 * (n i + 1) + 2 * V i + work i)
      (fun i => send (x i, y i))
      (fun i => send (sampleWidthWords (n i), selectedSampleStream (n i) (x i) (y i))) := by
  intro d J row node state sample V raw ha hw
  let nodes i := selectedSampleNodes (n i)
  let table (i : I) (j : ℕ) := send ((nodes i)[j]?.getD [])
  let retained (i : I) (j : ℕ) := sampleSweepState (n i) (x i) (y i) j
  have step := (selectedSampleSweepStep_bounded n t s x y hx hy raw).mono ha hw
  have hstate (i : I) (j : ℕ) :
      size (retained i j) ≤
        size ((sampleWidthWords (n i), selectedSampleDigits (n i) (x i),
          selectedSampleDigits (n i) (y i)), selectedSampleStream (n i) (x i) (y i)) :=
    sampleSweepState_size_le (n i) (x i) (y i) j
  have sweep := BoundedTask.indexedSweep d table (fun i j => send (retained i j))
    a V work step
    (fun i => by
      rw [show d i = (nodes i).length by rfl, sampleSweepNodeForest]
      exact Nat.le_add_right _ _)
    (fun i j _ => (hstate i j).trans (Nat.le_add_left _ _))
  have start := selectedSampleBank_bounded x y hx hy
  let prepare (p : List Word × SampleSweepData) := (p.1, (p.2, ([] : List Word)))
  let finish (p : SampleSweepData × List Word) := (p.1.1, p.2.reverse)
  have easyPrepare : Easy prepare := by dsimp [prepare]; fun_prop
  have easyFinish : Easy finish := by dsimp [finish]; fun_prop
  let prepared i : List Word × SampleSweepData :=
    (nodes i, sampleWidthWords (n i), selectedSampleDigits (n i) (x i), selectedSampleDigits (n i) (y i))
  have run := start.compose ((BoundedTask.of_time easyPrepare).on prepared)
  have sweep' := sweep.conform (fun _ => rfl) (fun _ => rfl)
    (show ∀ i, _ = send (prepare (prepared i)) from fun i => by
      simp only [table, d]
      rw [sampleSweepNodeForest]
      rfl)
    (fun _ => rfl)
  have result := (run.compose sweep').compose
    ((BoundedTask.of_time easyFinish).on (fun i => retained i (d i)))
  have hprepared (i : I) : size (prepared i) ≤ V i := by
    have h := hstate i 0
    simp only [V, selectedSampleSweepVolume, prepared, nodes, retained, sampleSweepState,
      List.take_zero, List.reverse_nil, size_prod, size_nil] at h ⊢
    omega
  have hdone (i : I) : size (retained i (d i)) ≤ V i :=
    (hstate i (d i)).trans (Nat.le_add_left _ _)
  refine (result.mono (fun i => ?_) (fun i => ?_)).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => ?_)
  · have hp := hprepared i
    have hd := hdone i
    omega
  · simp only [size, max_le_iff]
    have hp := hprepared i
    have hd := hdone i
    simp only [size] at hp hd
    omega
  · have hlen : (selectedSampleStream (n i) (x i) (y i)).length = d i := by
      simp only [selectedSampleStream, List.length_map, d]
    simp [finish, retained, sampleSweepState, ← hlen]

/-- Only the raw multiplication command remains an input to the serial
sample sweep. Time counts all Horner and raw calls, and workspace adds one
raw call's workspace to a linear bound for the shared bank. -/
theorem selectedSampleSweep_bounded_of_raw {I : Type} (n t s : I → ℕ) (x y : I → Word)
    (hx : ∀ i, (x i).length = n i) (hy : ∀ i, (y i).length = n i) :
    let J := (i : I) × Fin (selectedSampleNodes (n i)).length
    let row := fun p : J => selectedSampleRow (n p.1) (x p.1) (y p.1) (hx p.1) (hy p.1) p.2
    BoundedTask (t ∘ Sigma.fst) (s ∘ Sigma.fst)
      (fun p => send (sampleOperandWord (sharedSamplePair (row p)).val.1,
        sampleOperandWord (sharedSamplePair (row p)).val.2))
      (fun p => send (sampleCallWord (sharedSamplePair (row p)))) →
    BoundedTask (fun i => (2 * sampleSplitCount (n i) - 1) *
        (t i + 602 * sampleHornerWork (n i) + 1200 * (n i + 1)) + 541 * (n i + 1))
      (fun i => s i + 2765 * (n i + 1))
      (fun i => send (x i, y i))
      (fun i => send (sampleWidthWords (n i), selectedSampleStream (n i) (x i) (y i))) := by
  intro J row raw
  let a i := t i + 602 * sampleHornerWork (n i) + 1200 * (n i + 1)
  let work i := s i + 2400 * (n i + 1)
  have task := selectedSampleSweep_bounded n t s a work x y hx hy raw
    (fun p => (selectedSampleSweepStep_bounds (n p.1) (t p.1) (s p.1)
      (x p.1) (y p.1) (hx p.1) (hy p.1) p.2).1)
    (fun p => (selectedSampleSweepStep_bounds (n p.1) (t p.1) (s p.1)
      (x p.1) (y p.1) (hx p.1) (hy p.1) p.2).2)
  have hlength (i : I) : (selectedSampleNodes (n i)).length = 2 * sampleSplitCount (n i) - 1 := by
    have h := congrArg List.length (selectedSampleNodes_values (n i))
    simpa only [List.length_map, List.length_range] using h
  refine task.mono (fun i => ?_) (fun i => ?_)
  · simp only [hlength]
    have hv := selectedSampleSweepVolume_le (n i) (x i) (y i) (hx i) (hy i)
    change n i + 1 + (2 * sampleSplitCount (n i) - 1) * a i +
        3 * selectedSampleSweepVolume (n i) (x i) (y i) ≤
      (2 * sampleSplitCount (n i) - 1) * a i + 541 * (n i + 1)
    omega
  · have hv := selectedSampleSweepVolume_le (n i) (x i) (y i) (hx i) (hy i)
    change 5 * (n i + 1) + 2 * selectedSampleSweepVolume (n i) (x i) (y i) + work i ≤ _
    dsimp only [work]
    omega

end AdaptiveTape

#print axioms AdaptiveTape.selectedSampleStream_eq
#print axioms AdaptiveTape.selectedSampleSweepVolume_le
#print axioms AdaptiveTape.selectedSampleSweep_bounded
#print axioms AdaptiveTape.selectedSampleSweep_bounded_of_raw
#print axioms AdaptiveTape.selectedSampleSweep_overhead_le
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
