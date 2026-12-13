/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationFoldBudget
import AdaptiveInterpolationNumeratorBudget
import OAI.Computability.NearSquareRoot.CRTTableStageStream

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open private dynamicBankFoldStepSaved dynamicBankFoldStepResult from AdaptiveInterpolationDynamicBankFold
open private selectedSampleStream_size sampleInterpolationHeight_le
  sampleInterpolationNumeratorWidth_le from AdaptiveInterpolationSampleHeader
open private sampleInterpolation_degree_add_one from AdaptiveInterpolationSampleHandoff
open private lineup_range from OAI.Computability.NearSquareRoot.CRTTableStageStream
open private interpolationForestRangeSend from AdaptiveInterpolationFold

private theorem bankFoldBoolSize (b : Bool) : size b = 1 := by cases b <;> rfl

private theorem dynamicBankFoldStep_overhead
    (p : DynamicBankFoldStepInput) (time space : GeneratedLagrangeScanStepInput → ℕ) :
    dynamicBankFoldStepTime time p ≤ time (dynamicBankFoldStepNode p) + 8 * (size p + 1) ∧
      dynamicBankFoldStepSpace space p ≤ space (dynamicBankFoldStepNode p) + 16 * (size p + 1) := by
  let call := dynamicBankFoldStepNode p
  let saved := dynamicBankFoldStepSaved p
  let state := (dynamicBankFoldUpdate p.2.1 p.1 p.2.2).2
  have width : state.1 = call.2.2.1 := rfl
  have length : state.2.2.length = state.1.length := by
    exact signedMagnitudeMerge_length _ _ _
  have widthSize : size state.1 ≤ size p := by
    rw [width]
    change size (bif p.2.2.1 then p.2.1.2 else p.2.2.2).1 ≤
      size (p.1, ((p.2.1.1, p.2.1.2), (p.2.2.1, p.2.2.2)))
    cases p.2.2.1 <;> simp only [Bool.cond_false, Bool.cond_true, size_prod] <;> omega
  have headerSize : size p.2.1.1 ≤ size p := by
    change size p.2.1.1 ≤ size (p.1, ((p.2.1.1, p.2.1.2), p.2.2))
    simp only [size_prod]
    omega
  have savedSize : size saved ≤ size p := by
    change size (p.2.1, p.2.2.1) ≤ size (p.1, (p.2.1, (p.2.2.1, p.2.2.2)))
    simp only [size_prod]
    omega
  have stateSize : size state ≤ 2 * size state.1 + 3 := by
    have split : size state = size state.1 + size state.2 + 1 := size_prod _
    rw [split]
    simp only [size_prod, size_tally, size_word, bankFoldBoolSize, length]
    omega
  have result : size (dynamicBankFoldStepResult p) ≤ 6 * (size p + 1) := by
    change size ((p.2.1.1, state), saved) ≤ _
    rw [size_prod, size_prod]
    change size p.2.1.1 + size state + 1 + size saved + 1 ≤ _
    omega
  constructor
  · change size p + time call + size (dynamicBankFoldStepResult p) ≤ time call + _
    omega
  · change max (max (2 * size p) (space call + size saved))
      (2 * size (dynamicBankFoldStepResult p)) ≤ space call + _
    exact max_le (max_le (by omega) (by omega)) (by omega)

private theorem dynamicBankFoldPrefix_storage
    (data : DynamicBankFoldData) (nodes : List Tally)
    (initialWidth : data.2.2.2.length = data.2.1.length) :
    let out := nodes.foldl (fun state node => dynamicBankFoldUpdate data node state)
      (true, (default : GeneratedLagrangeAccumulator))
    let selected := dynamicBankFoldFinish data out
    selected.1 = data.2.1 ∧ selected.2.2.length = data.2.1.length ∧
      out.2.1.length ≤ data.2.1.length ∧ out.2.2.2.length ≤ data.2.1.length := by
  intro out selected
  have exactFold : selected = generatedLagrangeScanFold nodes data.1 data.2 :=
    dynamicBankFoldFinish_eq_fold data nodes
  have dim := generatedLagrangeScanFold_width nodes data.1 data.2 initialWidth
  rw [← exactFold] at dim
  refine ⟨dim.1, dim.2, ?_⟩
  have hflag (xs : List Tally) (state : DynamicBankFoldState) :
      (xs.foldl (fun z node => dynamicBankFoldUpdate data node z) state).1 = true →
      (xs.foldl (fun z node => dynamicBankFoldUpdate data node z) state).2 = state.2 := by
    induction xs generalizing state with
    | nil => simp
    | cons node xs ih =>
      have falseFlag (ys : List Tally) (s : DynamicBankFoldState) (hs : s.1 = false) :
          (ys.foldl (fun z node => dynamicBankFoldUpdate data node z) s).1 = false := by
        induction ys generalizing s with
        | nil => exact hs
        | cons y ys ih => exact ih _ rfl
      intro h
      have bad := falseFlag xs (dynamicBankFoldUpdate data node state) rfl
      change _ = true at h
      simp only [List.foldl_cons] at h
      rw [bad] at h
      contradiction
  cases flag : out.1 with
  | false =>
    have useOut : selected = out.2 := by simp [selected, dynamicBankFoldFinish, flag]
    rw [useOut] at dim
    rw [dim.1, dim.2]
    exact ⟨le_rfl, le_rfl⟩
  | true =>
    have empty : out.2 = default := hflag nodes (true, default) flag
    rw [empty]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem sampleInterpolationLineup_budget (n : ℕ) :
    let count := sampleInterpolationDegree n + 1
    let nodes := Iter.lineup (tally count)
    nodes.length = count ∧ size nodes ≤ 40 * (n + 1) ∧
      ∀ j : Fin count, nodes[j.val]?.getD default = tally j.val := by
  intro count nodes
  let r := sampleSplitCount n
  have countBound : count ≤ 2 * r := by
    change sampleInterpolationDegree n + 1 ≤ 2 * sampleSplitCount n
    rw [sampleInterpolation_degree_add_one]
    exact Nat.sub_le ..
  have height : 0 < sampleInterpolationHeight n :=
    Nat.clog_pos (by decide) (by have := sampleSplitCount_pos n; omega)
  have square : r * r ≤ n + 2 := by
    have h := sampleSplitCount_padding_le n
    change r ^ 2 * sampleInterpolationHeight n ≤ 2 + n at h
    have mono := Nat.le_mul_of_pos_right (r ^ 2) height
    rw [← pow_two]
    omega
  have rBound : r ≤ n + 2 := by
    have := sampleSplitCount_le n
    change r ≤ 2 + n at this
    omega
  have order : nodes = (List.range count).map tally := lineup_range count
  have len : nodes.length = count := by simp [order]
  refine ⟨len, ?_, ?_⟩
  · have listBound (xs : List Tally) (limit : ℕ) (h : ∀ a ∈ xs, a.length ≤ limit) :
        size xs ≤ xs.length * (2 * limit + 2) + 1 := by
      induction xs with
      | nil => simp
      | cons a xs ih =>
        have first := h a (by simp)
        have rest := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
        simp only [size_cons, size_tally, List.length_cons]
        rw [Nat.succ_mul xs.length (2 * limit + 2)]
        omega
    have bound := listBound nodes count (by
      intro a ha
      rw [order] at ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      rw [tally_length]
      exact (List.mem_range.mp hj).le)
    rw [len] at bound
    calc
      _ ≤ (2 * r) * (2 * (2 * r) + 2) + 1 := bound.trans
        (Nat.add_le_add_right (Nat.mul_le_mul countBound (by omega)) _)
      _ = 8 * (r * r) + 4 * r + 1 := by ring
      _ ≤ _ := by omega
  · intro j
    rw [order]
    simp [j.isLt]

abbrev SampleInterpolationBankFoldInput :=
  {p : ℕ × Word × Word × Tally // p.2.2.2.length ≤ sampleInterpolationDegree p.1 + 1}

noncomputable def sampleInterpolationBankFoldRuntimeData (p : SampleInterpolationBankFoldInput) :
    RuntimeLagrangeOutputData :=
  let seed := (runtimeInterpolationBankPrepared
    (sampleInterpolationInput p.val.1 (selectedSampleStream p.val.1 p.val.2.1 p.val.2.2.1))).1
  (Iter.lineup (runtimeLagrangeNodeCount seed), seed)

noncomputable def sampleInterpolationBankFoldArgs (p : SampleInterpolationBankFoldInput) :
    List Tally × DynamicBankFoldData :=
  runtimeLagrangeStepInput (p.val.2.2.2, (sampleInterpolationBankFoldRuntimeData p, []))

private theorem sampleInterpolationBankFoldData_size (p : SampleInterpolationBankFoldInput) :
    size (sampleInterpolationBankFoldArgs p).2 ≤ 512 * (p.val.1 + 1) := by
  let n := p.val.1
  let coefficient := p.val.2.2.2
  let width := sampleInterpolationNumeratorWidth n
  let w := sampleInterpolationWeightWidth n
  let b := selectedSampleStream n p.val.2.1 p.val.2.2.1
  let count := sampleInterpolationDegree n + 1
  let h := sampleInterpolationHeight n
  have heightBound : h ≤ n + 2 := sampleInterpolationHeight_le n
  have bsize : size b ≤ 65 * (n + 1) := selectedSampleStream_size _ _ _
  have widths : width ≤ 23 * (n + 1) := sampleInterpolationNumeratorWidth_le n
  have short : w ≤ width := by change _ ≤ 2 * _ + w + h + 2; omega
  have coeff : coefficient.length ≤ count := p.property
  have tallyCount : count ≤ 4 * (n + 1) := by
    have r := sampleSplitCount_le n
    dsimp only [count]
    rw [sampleInterpolation_degree_add_one]
    omega
  change size (((((tally h, tally count), tally w), coefficient), b),
    (tally width, (false, fill false (tally width)))) ≤ 512 * (n + 1)
  simp only [size_prod, size_word, size_tally, tally_length, bankFoldBoolSize, fill, List.length_map]
  omega

/-- Complete one generated coefficient pass over the retained input bank.
Every loop iteration uses the same node consumer and reuses its scratch. -/
theorem sampleInterpolationBankFold_bounded :
    ∃ C d : ℕ,
      let compact (n : ℕ) := 1344 * (sampleSplitCount n + 1) ^ 2 +
        C * (256 * (sampleSplitCount n + 1) ^ 2) ^ d
      let tick (p : SampleInterpolationBankFoldInput) :=
        100000 * (p.val.1 + 1) * (sampleInterpolationHeight p.val.1 + 1) + compact p.val.1
      let room (p : SampleInterpolationBankFoldInput) :=
        100000 * (p.val.1 + 1) + compact p.val.1
      BoundedTask
        (fun p => size (sampleInterpolationBankFoldArgs p) +
          ((sampleInterpolationDegree p.val.1 + 1) * tick p + 1 + room p) + 700 * (p.val.1 + 1))
        (fun p => 2 * room p)
        (fun p => send (sampleInterpolationBankFoldArgs p))
        (fun p => send (runtimeLagrangeCoefficientWord (sampleInterpolationBankFoldRuntimeData p)
          p.val.2.2.2)) := by
  obtain ⟨clock, workspace, C, d, nodeTask, nodeBound⟩ := sampleInterpolationNode_bounded
  refine ⟨C, d, ?_⟩
  let I := SampleInterpolationBankFoldInput
  let args := sampleInterpolationBankFoldArgs
  let compact (n : ℕ) := 1344 * (sampleSplitCount n + 1) ^ 2 +
    C * (256 * (sampleSplitCount n + 1) ^ 2) ^ d
  let tick (p : I) :=
    100000 * (p.val.1 + 1) * (sampleInterpolationHeight p.val.1 + 1) + compact p.val.1
  let room (p : I) := 100000 * (p.val.1 + 1) + compact p.val.1
  let stateAt (p : I) (j : ℕ) : DynamicBankFoldState :=
    ((args p).1.take j).foldl (fun state node => dynamicBankFoldUpdate (args p).2 node state)
      (true, (default : GeneratedLagrangeAccumulator))
  have count (p : I) : (args p).1.length = sampleInterpolationDegree p.val.1 + 1 :=
    (sampleInterpolationLineup_budget p.val.1).1
  have table (p : I) : size (args p).1 ≤ 40 * (p.val.1 + 1) :=
    (sampleInterpolationLineup_budget p.val.1).2.1
  have data (p : I) : size (args p).2 ≤ 512 * (p.val.1 + 1) := sampleInterpolationBankFoldData_size p
  have dimensions (p : I) (j : ℕ) :
      let selected := dynamicBankFoldFinish (args p).2 (stateAt p j)
      selected.1 = tally (sampleInterpolationNumeratorWidth p.val.1) ∧
        selected.2.2.length = sampleInterpolationNumeratorWidth p.val.1 ∧
        (stateAt p j).2.1.length ≤ sampleInterpolationNumeratorWidth p.val.1 ∧
        (stateAt p j).2.2.2.length ≤ sampleInterpolationNumeratorWidth p.val.1 := by
    have h := dynamicBankFoldPrefix_storage (args p).2 ((args p).1.take j) (by
      change (fill false (tally (sampleInterpolationNumeratorWidth p.val.1))).length = (tally _).length
      simp [fill])
    dsimp only at h ⊢
    have pin : (args p).2.2.1 = tally (sampleInterpolationNumeratorWidth p.val.1) := rfl
    rw [pin, tally_length] at h
    exact h
  have frameSize (p : I) (j : ℕ) : size ((args p).2, stateAt p j) ≤ 700 * (p.val.1 + 1) := by
    have dims := dimensions p j
    have width := sampleInterpolationNumeratorWidth_le p.val.1
    have frame : size (stateAt p j) ≤ 4 * sampleInterpolationNumeratorWidth p.val.1 + 8 := by
      simp only [size_prod, size_tally, size_word, bankFoldBoolSize]
      omega
    have packed : size ((args p).2, stateAt p j) = size (args p).2 + size (stateAt p j) + 1 := size_prod _
    rw [packed]
    have saved := data p
    omega
  have inputSize (p : I) : size (args p) ≤ room p := by
    change size (args p).1 + size (args p).2 + 1 ≤ room p
    have header := data p
    have schedule := table p
    unfold room
    omega
  have frames (p : I) (j : ℕ) : size ((args p).2, stateAt p j) ≤ room p := by
    have bound := frameSize p j
    unfold room
    omega
  have steps (p : I) (j : ℕ) (hj : j < (args p).1.length) :
      let node := (args p).1[j]?.getD default
      let q : DynamicBankFoldStepInput := (node, ((args p).2, stateAt p j))
      dynamicBankFoldStepTime clock q + size node + 1 ≤ tick p ∧
        dynamicBankFoldStepSpace workspace q ≤ room p := by
    intro node q
    let n := p.val.1
    let x := p.val.2.1
    let y := p.val.2.2.1
    let coefficient := p.val.2.2.2
    let h := sampleInterpolationHeight n
    let k : Fin (sampleInterpolationDegree n + 1) := ⟨j, (count p) ▸ hj⟩
    let selected := dynamicBankFoldFinish (args p).2 (stateAt p j)
    have nodeEq : node = tally k.val := (sampleInterpolationLineup_budget n).2.2 k
    have selectedBounds := dimensions p j
    have call : dynamicBankFoldStepNode q =
        sampleInterpolationNodeInput n x y (tally k.val) coefficient selected.2 := by
      change (node, ((args p).2.1, selected)) =
        (tally k.val, ((args p).2.1, (tally (sampleInterpolationNumeratorWidth n), selected.2)))
      rw [nodeEq, ← selectedBounds.1]
    have oneNode := nodeBound n x y k coefficient p.property selected.2 selectedBounds.2.1.le
    rw [← call] at oneNode
    have nodeSize : size node ≤ 10 * (n + 1) := by
      have countBound : sampleInterpolationDegree n + 1 ≤ 4 * (n + 1) := by
        rw [sampleInterpolation_degree_add_one]
        have := sampleSplitCount_le n
        omega
      rw [nodeEq, size_tally, tally_length]
      have := k.isLt
      omega
    have qSize : size q ≤ 800 * (n + 1) := by
      have packed : size q = size node + size ((args p).2, stateAt p j) + 1 := size_prod _
      rw [packed]
      have bound := frameSize p j
      omega
    have overhead := dynamicBankFoldStep_overhead q clock workspace
    constructor
    · change dynamicBankFoldStepTime clock q + size node + 1 ≤
        100000 * (n + 1) * (h + 1) + compact n
      have spare : 7000 * (n + 1) ≤ 34464 * (n + 1) * (h + 1) :=
        ((Nat.mul_le_mul_right _ (by decide : 7000 ≤ 34464))).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos h))
      have timeBound : clock (dynamicBankFoldStepNode q) ≤ 65536 * (n + 1) * (h + 1) + compact n := oneNode.1
      rw [show 100000 * (n + 1) = 65536 * (n + 1) + 34464 * (n + 1) by ring, Nat.add_mul]
      omega
    · change dynamicBankFoldStepSpace workspace q ≤ 100000 * (n + 1) + compact n
      have spaceBound : workspace (dynamicBankFoldStepNode q) ≤ 65536 * (n + 1) + compact n := oneNode.2
      omega
  have fold := sharedListAccumulatorFold_uniform_bounded
    (dynamicBankFoldStepTime clock) (dynamicBankFoldStepSpace workspace)
    (true, (default : GeneratedLagrangeAccumulator)) dynamicBankFoldUpdate
    (dynamicBankFoldStep_bounded nodeTask) args tick room
    (fun p => (table p).trans (by unfold room; omega)) (fun p j _ => frames p j) steps
  let done (p : I) := ((args p).2, stateAt p (args p).1.length)
  have doneSize (p : I) : size (done p) ≤ 700 * (p.val.1 + 1) := frameSize p _
  let publish (p : DynamicBankFoldData × DynamicBankFoldState) :=
    interpolationSignedEncode (dynamicBankFoldFinish p.1 p.2).2
  have publishEasy : Easy publish := by
    let select (p : DynamicBankFoldData × DynamicBankFoldState) :=
      (p.2.1, (p.1.2, p.2.2))
    have prepare : Easy select := by unfold select; fun_prop
    have choose : Easy (fun q : Bool × (GeneratedLagrangeAccumulator × GeneratedLagrangeAccumulator) =>
        bif q.1 then q.2.1 else q.2.2) := Easy.ifst Easy.snd Easy.fst
    have emit : Easy (fun s : GeneratedLagrangeAccumulator => interpolationSignedEncode s.2) := by
      unfold interpolationSignedEncode
      fun_prop
    exact prepare.compose (choose.compose emit)
  have raw := (BoundedTask.of_time publishEasy).on done
  have publishTask : BoundedTask (fun p : I => 700 * (p.val.1 + 1)) (fun p => 2 * room p)
      (fun p => send ((args p).2, (args p).1.foldl
        (fun state node => dynamicBankFoldUpdate (args p).2 node state) (true, default)))
      (fun p => send (runtimeLagrangeCoefficientWord (sampleInterpolationBankFoldRuntimeData p)
        p.val.2.2.2)) := by
    have publishSpace (p : I) : size (done p) + size (done p) ≤ 2 * room p := by
      have h := (doneSize p).trans (show 700 * (p.val.1 + 1) ≤ room p by unfold room; omega)
      omega
    refine (raw.mono doneSize publishSpace).conform (fun _ => rfl) (fun _ => rfl) (fun p => ?_) (fun p => ?_)
    · simp only [done, stateAt, List.take_length]
    · simp only [done, stateAt, publish, List.take_length, dynamicBankFoldFinish_eq_fold]
      rfl
  exact (fold.compose publishTask).conform (fun p => by rw [count])
    (fun p => by rw [max_eq_right (inputSize p), max_self]) (fun _ => rfl) (fun _ => rfl)

#print axioms sampleInterpolationBankFold_bounded

noncomputable def sampleInterpolationSweepData (p : ℕ × Word × Word) : RuntimeLagrangeOutputData :=
  sampleInterpolationBankFoldRuntimeData ⟨(p.1, p.2.1, p.2.2, []), by simp⟩

/-- Emit the complete signed numerator bank in coefficient order. Each
coefficient pass receives the same sample bank and appends one signed word. -/
theorem sampleInterpolationCoefficientSweep_bounded :
    ∃ C d : ℕ,
      let compact (n : ℕ) := 1344 * (sampleSplitCount n + 1) ^ 2 +
        C * (256 * (sampleSplitCount n + 1) ^ 2) ^ d
      let terms (n : ℕ) := sampleInterpolationDegree n + 1
      let tick (n : ℕ) := 100000 * (n + 1) * (sampleInterpolationHeight n + 1) + compact n
      BoundedTask
        (fun p : ℕ × Word × Word => terms p.1 * (terms p.1 * tick p.1 +
          110000 * (p.1 + 1) + compact p.1) + 2000 * (p.1 + 1) + 1)
        (fun p => 210000 * (p.1 + 1) + 2 * compact p.1)
        (fun p => .fork (send (sampleInterpolationSweepData p).1) (send (sampleInterpolationSweepData p)))
        (fun p => send (sampleInterpolationSweepData p,
          (sampleInterpolationSweepData p).1.map (runtimeLagrangeCoefficientWord (sampleInterpolationSweepData p)))) := by
  obtain ⟨C, d, coefficientTask⟩ := sampleInterpolationBankFold_bounded
  refine ⟨C, d, ?_⟩
  let I := ℕ × Word × Word
  let D := RuntimeLagrangeOutputData
  let data := sampleInterpolationSweepData
  let terms (p : I) := sampleInterpolationDegree p.1 + 1
  let compact (n : ℕ) := 1344 * (sampleSplitCount n + 1) ^ 2 +
    C * (256 * (sampleSplitCount n + 1) ^ 2) ^ d
  let tick (n : ℕ) := 100000 * (n + 1) * (sampleInterpolationHeight n + 1) + compact n
  let room (p : I) := 210000 * (p.1 + 1) + 2 * compact p.1
  let coeffClock (p : I) := terms p * tick p.1 + 109000 * (p.1 + 1) + compact p.1
  let idx (p : I) (j : ℕ) := (data p).1[j]?.getD default
  let frame (p : I) (j : ℕ) : D × List Word := (data p,
    ((data p).1.take j).map (runtimeLagrangeCoefficientWord (data p)))
  let state (p : I) (j : ℕ) := send (frame p j)
  let table (p : I) (j : ℕ) := send (idx p j)
  have count (p : I) : (data p).1.length = terms p := (sampleInterpolationLineup_budget p.1).1
  have countBound (p : I) : terms p ≤ 4 * (p.1 + 1) := by
    unfold terms
    rw [sampleInterpolation_degree_add_one]
    have := sampleSplitCount_le p.1
    omega
  have idxEq (p : I) (j : Fin (terms p)) : idx p j.val = tally j.val :=
    (sampleInterpolationLineup_budget p.1).2.2 j
  have idxSize (p : I) (j : Fin (terms p)) : size (idx p j.val) ≤ 10 * (p.1 + 1) := by
    rw [idxEq, size_tally, tally_length]
    have h := j.isLt.trans_le (countBound p)
    omega
  have forest (p : I) : Task.forest (table p) (List.range (terms p)) = send (data p).1 := by
    rw [← count p]
    exact interpolationForestRangeSend (data p).1
  have tableSize (p : I) : size (data p).1 ≤ 40 * (p.1 + 1) := (sampleInterpolationLineup_budget p.1).2.1
  let request (u : (p : I) × Fin (terms p)) : SampleInterpolationBankFoldInput :=
    ⟨(u.1.1, u.1.2.1, u.1.2.2, idx u.1 u.2.val), by
      rw [idxEq, tally_length]
      exact u.2.isLt.le⟩
  have requestSize (u : (p : I) × Fin (terms p)) :
      size (sampleInterpolationBankFoldArgs (request u)) ≤ 600 * (u.1.1 + 1) := by
    let a := sampleInterpolationBankFoldArgs (request u)
    have head : size a.1 ≤ 40 * (u.1.1 + 1) := tableSize u.1
    have body : size a.2 ≤ 512 * (u.1.1 + 1) := sampleInterpolationBankFoldData_size (request u)
    change size a ≤ _
    have join : size a = size a.1 + size a.2 + 1 := size_prod _
    rw [join]
    omega
  have dataSize (p : I) : size (data p) ≤ 600 * (p.1 + 1) := by
    let empty : SampleInterpolationBankFoldInput := ⟨(p.1, p.2.1, p.2.2, []), by simp⟩
    have body : size (sampleInterpolationBankFoldArgs empty).2 ≤ 512 * (p.1 + 1) :=
      sampleInterpolationBankFoldData_size empty
    have header : size (data p).2 ≤ size (sampleInterpolationBankFoldArgs empty).2 := by
      change size (((data p).2.1.1, (data p).2.1.2), (data p).2.2) ≤
        size ((((data p).2.1.1, ([] : Tally)), (data p).2.1.2), (data p).2.2)
      simp only [size_prod]
      omega
    have packed : size (data p) = size (data p).1 + size (data p).2 + 1 := size_prod _
    rw [packed]
    have schedule := tableSize p
    omega
  have wordsSize (p : I) (xs : List Tally) (h : xs.length ≤ terms p) :
      size (xs.map (runtimeLagrangeCoefficientWord (data p))) ≤ 140 * (p.1 + 1) := by
    have count : terms p ≤ 2 * sampleSplitCount p.1 := by
      unfold terms
      rw [sampleInterpolation_degree_add_one]
      exact Nat.sub_le ..
    exact sampleInterpolationNumeratorPrefix_size p.1 (selectedSampleStream p.1 p.2.1 p.2.2) xs (h.trans count)
  have frameSize (p : I) (j : ℕ) : size (frame p j) ≤ 1000 * (p.1 + 1) := by
    have resident := dataSize p
    have taken : ((data p).1.take j).length ≤ terms p := by
      rw [List.length_take, count p]
      exact Nat.min_le_right ..
    have outputs := wordsSize p ((data p).1.take j) taken
    have join : size (frame p j) = size (data p) + size ((frame p j).2) + 1 := size_prod _
    change size (frame p j).2 ≤ _ at outputs
    rw [join]
    omega
  let primitive (u : (p : I) × Fin (terms p)) : Tally × (D × List Word) :=
    (idx u.1 u.2.val, frame u.1 u.2.val)
  let first (z : Tally × (D × List Word)) := (runtimeLagrangeStepInput z, z.2)
  have firstEasy : Easy first := by
    unfold first runtimeLagrangeStepInput runtimeLagrangeDataAt
    fun_prop
  let firstTask := (BoundedTask.of_time firstEasy).on primitive
  let word (u : (p : I) × Fin (terms p)) := runtimeLagrangeCoefficientWord (data u.1) (idx u.1 u.2.val)
  let called := (coefficientTask.on request).left (fun u => send (primitive u).2)
  let finish (z : Word × (D × List Word)) := (z.2.1, z.2.2 ++ [z.1])
  have finishEasy : Easy finish := by unfold finish; fun_prop
  let packed (u : (p : I) × Fin (terms p)) := (word u, (primitive u).2)
  let finishTask := (BoundedTask.of_time finishEasy).on packed
  have firstPacked := firstTask.conform (fun _ => rfl) (fun _ => rfl)
    (fun u => show send (primitive u) = (table u.1 u.2.val).fork (state u.1 u.2.val) by
      simp only [primitive, table, state, send_prod])
    (fun u => show send (first (primitive u)) =
      (send (sampleInterpolationBankFoldArgs (request u))).fork (send (primitive u).2) by
      change send (sampleInterpolationBankFoldArgs (request u), (primitive u).2) = _
      rw [send_prod])
  have finishPacked := finishTask.conform (fun _ => rfl) (fun _ => rfl)
    (fun u => show send (packed u) = (send (word u)).fork (send (primitive u).2) by simp [packed, send_prod])
    (fun u => show send (finish (packed u)) = state u.1 (u.2.val + 1) by
      have hj : u.2.val < (data u.1).1.length := (count u.1).symm ▸ u.2.isLt
      simp only [state, frame, finish, packed, primitive, word, idx]
      rw [List.take_succ_eq_append_getElem hj, List.map_append, List.map_cons, List.map_nil,
        List.getElem?_eq_getElem hj, Option.getD_some])
  have step : BoundedTask (fun u : (p : I) × Fin (terms p) => coeffClock u.1)
      (fun u => room u.1) (fun u => (table u.1 u.2.val).fork (state u.1 u.2.val))
      (fun u => state u.1 (u.2.val + 1)) := by
    have run := (firstPacked.compose called).compose finishPacked
    have firstSize (u : (p : I) × Fin (terms p)) : size (primitive u) ≤ 1100 * (u.1.1 + 1) := by
      have h := idxSize u.1 u.2
      have g := frameSize u.1 u.2.val
      have join : size (primitive u) = size (idx u.1 u.2.val) + size (frame u.1 u.2.val) + 1 := size_prod _
      rw [join]
      omega
    have lastSize (u : (p : I) × Fin (terms p)) : size (packed u) ≤ 2000 * (u.1.1 + 1) := by
      have wordSize : size (word u) ≤ 140 * (u.1.1 + 1) := by
        have length : ([idx u.1 u.2.val] : List Tally).length ≤ terms u.1 := by dsimp [terms]; simp
        have h := wordsSize u.1 [idx u.1 u.2.val] length
        change size ([word u] : List Word) ≤ _ at h
        simp only [size_cons] at h
        omega
      have current := frameSize u.1 u.2.val
      have join : size (packed u) = size (word u) + size (frame u.1 u.2.val) + 1 := size_prod _
      rw [join]
      omega
    refine run.mono (fun u => ?_) (fun u => ?_)
    · have h := firstSize u
      have g := lastSize u
      have a := requestSize u
      change size (primitive u) + (size (sampleInterpolationBankFoldArgs (request u)) +
        (terms u.1 * tick u.1.1 + 1 + (100000 * (u.1.1 + 1) + compact u.1.1)) +
        700 * (u.1.1 + 1)) + size (packed u) ≤ coeffClock u.1
      unfold coeffClock
      omega
    · have h := firstSize u
      have g := lastSize u
      have f := frameSize u.1 u.2.val
      change max (max (size (primitive u) + size (primitive u))
        (2 * (100000 * (u.1.1 + 1) + compact u.1.1) + size (frame u.1 u.2.val)))
        (size (packed u) + size (packed u)) ≤ room u.1
      unfold room
      exact max_le (max_le (by omega) (by omega)) (by omega)
  have sweep := BoundedTask.indexedPasses terms table state (fun p _ => coeffClock p)
    (fun p _ => room p) room step
    (fun p => by rw [forest]; exact (tableSize p).trans (by unfold room; omega))
    (fun p j _ => (frameSize p j).trans (by unfold room; omega)) (fun _ _ _ => le_rfl)
  have prepare : Easy (fun p : List Tally × D => (p.1, (p.2, ([] : List Word)))) := by fun_prop
  have prepared := (BoundedTask.of_time prepare).on (fun p : I => ((data p).1, data p))
  have start : BoundedTask (fun p : I => 2000 * (p.1 + 1)) room
      (fun p => (send (data p).1).fork (send (data p)))
      (fun p => (Task.forest (table p) (List.range (terms p))).fork (state p 0)) := by
    have pack (p : I) : size ((data p).1, data p) ≤ 2000 * (p.1 + 1) := by
      have ht := tableSize p
      have hd := dataSize p
      rw [size_prod]
      change size (data p).1 + size (data p) + 1 ≤ _
      omega
    refine (prepared.mono pack (fun p => ?_)).conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by change send ((data p).1, data p) = _; rw [send_prod]) (fun p => by
        rw [forest]
        simp only [state, frame, List.take_zero, List.map_nil, send_prod])
    change size ((data p).1, data p) + size ((data p).1, data p) ≤ room p
    have h := pack p
    unfold room
    omega
  have full := start.compose sweep
  refine (full.mono (fun p => ?_) (fun p =>
    show max (room p) (room p) ≤ room p from max_le le_rfl le_rfl)).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun p => ?_)
  · have hsum : ∑ j ∈ Finset.range (terms p), (coeffClock p + (table p j).count + 1) ≤
        terms p * (terms p * tick p.1 + 110000 * (p.1 + 1) + compact p.1) := by
      calc
        _ ≤ ∑ _j ∈ Finset.range (terms p), (terms p * tick p.1 + 110000 * (p.1 + 1) + compact p.1) := by
          apply Finset.sum_le_sum
          intro j hj
          have h : size (idx p j) ≤ 10 * (p.1 + 1) := idxSize p ⟨j, Finset.mem_range.mp hj⟩
          change coeffClock p + size (idx p j) + 1 ≤ _
          unfold coeffClock
          omega
        _ = _ := by simp
    change 2000 * (p.1 + 1) + ((∑ j ∈ Finset.range (terms p),
        (coeffClock p + (table p j).count + 1)) + 1) ≤
      terms p * (terms p * tick p.1 + 110000 * (p.1 + 1) + compact p.1) + 2000 * (p.1 + 1) + 1
    omega
  · simp only [state, frame, ← count p, List.take_length]
    rfl

#print axioms sampleInterpolationCoefficientSweep_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
