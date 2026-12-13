/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativeStrideHeader
import ChartBatch
import AdaptiveNativeGatherVolumeClosure
import AdaptiveNativeGatherVolume

/-! Project the gathered state and attach dimensions in linear packet volume. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace AdaptiveTape.NativeGatherLabelPrice

open AdaptiveTape
open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativeGatherVolumeClosure
open AdaptiveTape.NativeLabelControls
open AdaptiveTape.NativeStrideGather
open AdaptiveTape.NativeStrideHeader
open AdaptiveTape.NativePacketFlatRead (flatRows flatRows_size_le)
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

variable {cutoff parameter : ℕ}

/-- The volume of the actual packet on a real stage. -/
abbrev volumeOf (j : StrideStage cutoff parameter) : ℕ :=
  OAI.Computability.NearSquareRoot.AdaptivePacketDirect.volume j.1.packet.1

/-- The gathered state produced by stage (4) of `forward_command_bounded`
on the production controls of a real stage `j`. -/
noncomputable def gatheredState (j : StrideStage cutoff parameter) :
    FragmentGatherState Record :=
  runStages gatherFragmentIntervalStage
    (fragmentOffsets (forwardInput j.1.packet.1 j.1.fragment
        (labelFullControls j.1)).1
      (forwardInput j.1.packet.1 j.1.fragment
        (labelFullControls j.1)).2.2.1.1)
    (forwardInput j.1.packet.1 j.1.fragment (labelFullControls j.1)).2

/-- The Easy projection of stage (5): the `(dims, bank)` pair fed to
`orderedFlatFragmentBank_bounded`, exactly as in `forward_command_bounded`. -/
noncomputable def projPair (j : StrideStage cutoff parameter) :
    (Tally × Tally) × List (List Record) :=
  ((gatheredRawFragmentBank (gatheredState j)).1.1,
    (gatheredRawFragmentBank (gatheredState j)).1.2)

/-- The gather leaves `s.1` and `s.2.1` fixed
(`gatherFragmentIntervalStages_output`); at the production controls
these are the stock dims and the `(u, zero)` pair. -/
theorem gatheredState_meta (j : StrideStage cutoff parameter) :
    ((gatheredState j).1 =
        (((labelFullControls j.1).2.2.2.1, (labelFullControls j.1).2.2.2.2),
          (stockChunks j.1.packet.1 j.1.fragment).flatten)) ∧
      (gatheredState j).2.1 =
        ((labelFullControls j.1).2.1, zeroOfControls (labelFullControls j.1)) := by
  have h := gatherFragmentIntervalStages_output
    (fragmentOffsets (forwardInput j.1.packet.1 j.1.fragment
        (labelFullControls j.1)).1
      (forwardInput j.1.packet.1 j.1.fragment
        (labelFullControls j.1)).2.2.1.1)
    (forwardInput j.1.packet.1 j.1.fragment (labelFullControls j.1)).2
  have e1 := congrArg Prod.fst h
  have e2 := congrArg (fun s => s.2.1) h
  simp only [forwardInput, forwardState] at e1 e2
  exact ⟨e1, e2⟩

/-- The projection pair is `((dims), bank)` at the production controls,
and its ordered bank is exactly `strideLabels j` (definitionally the
checked leaf output of `forward_command_bounded` stage (5)). -/
theorem projPair_eq (j : StrideStage cutoff parameter) :
    projPair j =
      (((labelFullControls j.1).2.2.2.1, (labelFullControls j.1).2.1),
        (gatheredState j).2.2) ∧
    orderedFlatFragmentBank (projPair j).1 (projPair j).2 = strideLabels j := by
  obtain ⟨e1, e2⟩ := gatheredState_meta j
  constructor
  · unfold projPair gatheredRawFragmentBank
    rw [e1, e2]
  · unfold strideLabels forwardLabels projPair gatheredRawFragmentBank
    rw [e1, e2]
    rfl

/-- The gathered bank has exactly `q` bundles: from the checked
`generatedFlatFragmentBank_eq` at the stock chunks (its label list is
`(List.range q).map …`, and `orderedFlatFragmentBank` preserves
length). -/
theorem bank_length_eq (j : StrideStage cutoff parameter) :
    (gatheredState j).2.2.length = (labelFullControls j.1).1.length := by
  have hconf := labelFullControls_conform j.1
  have hlabels := forwardLabels_eq j.1.packet.1 j.1.fragment
    j.1.fragmentFits (labelFullControls j.1) hconf
  have hlen := congrArg List.length hlabels
  simp only [List.length_map, List.length_range] at hlen
  have hlen' : (forwardLabels j.1.packet.1 j.1.fragment
      (labelFullControls j.1)).length = (labelFullControls j.1).1.length := by
    simpa using hlen
  have h2 : (orderedFlatFragmentBank ((labelFullControls j.1).2.2.2.1,
        (labelFullControls j.1).2.1) (gatheredState j).2.2).length =
      (gatheredState j).2.2.length := by
    simp [orderedFlatFragmentBank]
  exact h2.symm.trans hlen'

/-- `q = batches * labels ≥ 1` on a real stage: `labelsPositive` and
`batches ≥ 1` (live geometry: the batch count is
`width / bw + (if width % bw = 0 then 0 else 1)` at positive width). -/
theorem q_pos (j : StrideStage cutoff parameter) :
    0 < (labelFullControls j.1).1.length := by
  rw [labelFullControls_eq]
  simp only [tally_length]
  have hlab : 0 < j.1.geometry.labels := j.1.labelsPositive
  have hwidth : 0 < j.1.geometry.width := by
    have h : j.1.geometry.width = 2 ^ j.1.fragment := rfl
    rw [h]
    exact Nat.pow_pos (by norm_num)
  have hge := j.1.geometry.cover
  have hbatch : 0 < j.1.geometry.batches := by
    by_contra hc
    push Not at hc
    interval_cases hb : j.1.geometry.batches
    · simp only [Nat.zero_mul] at hge
      omega
  exact Nat.mul_pos hbatch hlab

/-- Volume domination: every piece of the gathered state is ≤ V-scaled.
`size (gatheredState j) ≤ 40 * (V + 1)`. -/
theorem gatheredState_size_le (j : StrideStage cutoff parameter) :
    size (gatheredState j) ≤ 40 * (volumeOf j + 1) := by
  obtain ⟨e1, e2⟩ := gatheredState_meta j
  have hlabels := strideLabels_size_volume_le j
  have hbank : size (gatheredState j).2.2 ≤
      24 * (volumeOf j + 1) := by
    have heq := orderedFlatFragmentBank_size
      ((labelFullControls j.1).2.2.2.1, (labelFullControls j.1).2.1)
      (gatheredState j).2.2
    have hdef : strideLabels j =
        orderedFlatFragmentBank ((labelFullControls j.1).2.2.2.1,
            (labelFullControls j.1).2.1) (gatheredState j).2.2 := by
      rw [← (projPair_eq j).2, (projPair_eq j).1]
    rw [hdef, heq] at hlabels
    simp only [volumeOf] at hlabels ⊢
    omega
  have hflat : (stockChunks j.1.packet.1 j.1.fragment).flatten =
      flatRows j.1.packet.1 :=
    stockChunks_flatten j.1.packet.1 j.1.fragment j.1.fragmentFits
      (liveWidthStock_pos j.1.packet.1 j.1.fragment ⟨j.2, j.1.fragmentFits⟩)
  have hrows := flatRows_size_le j.1.packet.1
  have hvol : volumeOf j =
      j.1.packet.1.rows.count * (j.1.packet.1.w + 1) +
        j.1.packet.1.description.count := rfl
  have hP0 : 0 < prefixCount j.1.packet.1 := prefixCount_pos j.1.packet.1
  have hW0 : 0 < liveWidthStock j.1.packet.1 j.1.fragment :=
    liveWidthStock_pos j.1.packet.1 j.1.fragment ⟨j.2, j.1.fragmentFits⟩
  have hPW : prefixCount j.1.packet.1 *
      liveWidthStock j.1.packet.1 j.1.fragment * (j.1.packet.1.w + 1) ≤
        volumeOf j := by
    rw [hvol, stock_count_factor j.1.packet.1 j.1.fragment j.1.fragmentFits]
    have heq : prefixCount j.1.packet.1 *
        liveWidthStock j.1.packet.1 j.1.fragment *
          (j.1.packet.1.w + 1) =
        (prefixCount j.1.packet.1 *
          liveWidthStock j.1.packet.1 j.1.fragment) *
            (j.1.packet.1.w + 1) := by ring
    rw [heq]
    exact Nat.le_add_right _ _
  have hP_le : prefixCount j.1.packet.1 ≤ volumeOf j :=
    (Nat.le_mul_of_pos_right _ hW0).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hPW)
  have hW_le : liveWidthStock j.1.packet.1 j.1.fragment ≤ volumeOf j := by
    have h1 : liveWidthStock j.1.packet.1 j.1.fragment *
        (j.1.packet.1.w + 1) ≤
          prefixCount j.1.packet.1 *
            liveWidthStock j.1.packet.1 j.1.fragment *
              (j.1.packet.1.w + 1) := by
      rw [mul_assoc]
      exact Nat.le_mul_of_pos_left _ hP0
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (h1.trans hPW)
  have hu_le : (labelFullControls j.1).2.1.length ≤ volumeOf j := by
    obtain ⟨_, _, _, _, hfit, _⟩ := labelFullControls_conform j.1
    exact hfit.trans hW_le
  have hstate : size (gatheredState j) =
      size (labelFullControls j.1).2.2.2.1 +
        size (labelFullControls j.1).2.2.2.2 +
        size (flatRows j.1.packet.1) +
        size (labelFullControls j.1).2.1 +
        size (zeroOfControls (labelFullControls j.1)) +
        size (gatheredState j).2.2 + 5 := by
    have hprod : size (gatheredState j) =
        size (gatheredState j).1 + size (gatheredState j).2.1 +
          size (gatheredState j).2.2 + 2 := by
      simp only [size_prod]
      omega
    rw [hprod, e1, e2, hflat]
    simp only [size_prod]
    omega
  have htallyP : size (labelFullControls j.1).2.2.2.1 ≤
      2 * (volumeOf j + 1) := by
    have h := congrArg (fun c : ForwardControls => c.2.2.2.1.length)
      (labelFullControls_eq j.1)
    simp only [tally_length, size_tally] at h ⊢
    rw [show (labelFullControls j.1).2.2.2.1.length =
        prefixCount j.1.packet.1 from h]
    omega
  have htallyW : size (labelFullControls j.1).2.2.2.2 ≤
      2 * (volumeOf j + 1) := by
    have h := congrArg (fun c : ForwardControls => c.2.2.2.2.length)
      (labelFullControls_eq j.1)
    simp only [tally_length, size_tally] at h ⊢
    rw [show (labelFullControls j.1).2.2.2.2.length =
        liveWidthStock j.1.packet.1 j.1.fragment from h]
    omega
  have htallyu : size (labelFullControls j.1).2.1 ≤
      2 * (volumeOf j + 1) := by
    simp only [size_tally]
    omega
  have hzero : size (zeroOfControls (labelFullControls j.1)) ≤
      2 * (volumeOf j + 1) := by
    have hz : (labelFullControls j.1).2.2.1.length = j.1.packet.1.w := by
      rw [labelFullControls_eq]
      simp [tally_length]
    unfold zeroOfControls
    have hsize : size (List.replicate (labelFullControls j.1).2.2.1.length false) =
        2 * (labelFullControls j.1).2.2.1.length + 1 := by
      induction (labelFullControls j.1).2.2.1.length with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, size_cons, ih]
        simp
        omega
    rw [hsize, hz]
    have hw_le : j.1.packet.1.w ≤ volumeOf j := by
      have hrc : 0 < j.1.packet.1.rows.count := by
        rw [stock_count_factor j.1.packet.1 j.1.fragment j.1.fragmentFits]
        exact Nat.mul_pos hP0 hW0
      rw [hvol]
      calc j.1.packet.1.w ≤ j.1.packet.1.w + 1 := Nat.le_succ _
        _ ≤ j.1.packet.1.rows.count * (j.1.packet.1.w + 1) :=
            Nat.le_mul_of_pos_left _ hrc
        _ ≤ _ := Nat.le_add_right _ _
    omega
  have hrows2 : size (flatRows j.1.packet.1) ≤ 3 * (volumeOf j + 1) := by
    have hmul : j.1.packet.1.rows.count * (2 * j.1.packet.1.w + 2) =
        2 * (j.1.packet.1.rows.count * (j.1.packet.1.w + 1)) := by ring
    have hle : j.1.packet.1.rows.count * (j.1.packet.1.w + 1) ≤ volumeOf j := by
      rw [hvol]
      exact Nat.le_add_right _ _
    omega
  rw [hstate]
  omega

/-- The leaf volume on the production pair:
`size pair + (bank.length + 1) * size dims ≤ 72 * (V + 1)`. -/
theorem projVolume_le (j : StrideStage cutoff parameter) :
    size (projPair j) + ((projPair j).2.length + 1) * size (projPair j).1 ≤
      72 * (volumeOf j + 1) := by
  obtain ⟨hpair, hlabels_eq⟩ := projPair_eq j
  have hlabels := strideLabels_size_volume_le j
  have heq := orderedFlatFragmentBank_size (projPair j).1 (projPair j).2
  rw [hlabels_eq] at heq
  have hlen : (projPair j).2.length = (labelFullControls j.1).1.length := by
    rw [hpair]
    exact bank_length_eq j
  have hq := q_pos j
  have hsize : size (projPair j) =
      size (projPair j).1 + size (projPair j).2 + 1 :=
    size_prod (projPair j)
  rw [hlen] at heq ⊢
  -- heq : size labels = size bank + q * (size dims + 1)
  have h1 : size (projPair j).1 + 1 ≤
      (labelFullControls j.1).1.length * (size (projPair j).1 + 1) :=
    Nat.le_mul_of_pos_left _ hq
  have hexp : ((labelFullControls j.1).1.length + 1) * size (projPair j).1 ≤
      (labelFullControls j.1).1.length * (size (projPair j).1 + 1) +
        size (projPair j).1 := by ring_nf; omega
  simp only [volumeOf] at hlabels ⊢
  omega

set_option maxHeartbeats 2000000 in
/-- **Final step price.** From the gathered-state value (stage (4)
output of `forward_command_bounded`) to `send (strideLabels j)`,
the composed Easy projection + checked `orderedFlatFragmentBank`
leaf is a `BoundedTask` with both clocks `≤ 200 * (V + 1)` on a real
`j : StrideStage`. The gather itself is not charged here. -/
theorem finalProjection_bounded :
    ∃ C : ℕ, BoundedTask (fun j : StrideStage cutoff parameter => C * (V j + 1))
      (fun j : StrideStage cutoff parameter => C * (V j + 1))
      (fun j => send (gatheredState j))
      (fun j => send (strideLabels j)) := by
  have hproj : Easy (fun z : FragmentGatherState Record =>
      ((gatheredRawFragmentBank z).1.1, (gatheredRawFragmentBank z).1.2)) := by
    have h := gatheredRawFragmentBank_easy (A := Record)
    fun_prop
  have hprojTask : BoundedTask (fun j : StrideStage cutoff parameter =>
        size (gatheredState j))
      (fun j => (send (gatheredState j)).count + size (gatheredState j))
      (fun j => send (gatheredState j))
      (fun j => send ((gatheredRawFragmentBank (gatheredState j)).1.1,
        (gatheredRawFragmentBank (gatheredState j)).1.2)) :=
    (BoundedTask.of_time hproj).on (gatheredState (cutoff := cutoff) (parameter := parameter))
  have hleaf : BoundedTask
      (fun j : StrideStage cutoff parameter =>
        size (projPair j) + ((projPair j).2.length + 1) * size (projPair j).1)
      (fun j => size (projPair j) + ((projPair j).2.length + 1) * size (projPair j).1)
      (fun j => send (projPair j))
      (fun j => send (orderedFlatFragmentBank (projPair j).1 (projPair j).2)) :=
    (orderedFlatFragmentBank_bounded (A := Record)).on
      (projPair (cutoff := cutoff) (parameter := parameter))
  have composed := hprojTask.compose hleaf
  have composed' := composed.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun j => congrArg send (projPair_eq j).2)
  refine ⟨200, composed'.bound 1 1 ?_ ?_⟩
  · intro j
    have h1 := gatheredState_size_le j
    have h2 := projVolume_le j
    change size (gatheredState j) + (size (projPair j) +
        ((projPair j).2.length + 1) * size (projPair j).1) + 1 ≤ 1 * (200 * (V j + 1) + 1)
    simp only [volumeOf, V] at h1 h2 ⊢
    omega
  · intro j
    have h1 := gatheredState_size_le j
    have h2 := projVolume_le j
    have hcount : (send (gatheredState j)).count = size (gatheredState j) := rfl
    change max ((send (gatheredState j)).count + size (gatheredState j))
        (size (projPair j) + ((projPair j).2.length + 1) *
          size (projPair j).1) + 1 ≤ 1 * (200 * (V j + 1) + 1)
    rw [hcount]
    simp only [volumeOf, V] at h1 h2 ⊢
    omega

#print axioms finalProjection_bounded

end AdaptiveTape.NativeGatherLabelPrice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
