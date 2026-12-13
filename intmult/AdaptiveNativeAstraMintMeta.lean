/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintWidths
import AdaptiveNativeAstraChartSetup

/-! P and S from the production meta stock. Count live labels by their
marks, then every occupied bit position from their row width tallies. -/
namespace AdaptiveTape.NativeSite.AstraMint.Meta
open OAI.Computability.IntegerMultiplication Code Bits Carry
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeMergeDims NativeLiveFrame.Radices NativePaddedRead
open NativeAstraChart.Layout NativeAstraChart.Slab.Setup NativeAstraChart
open NativeLabelWire NativeStrideGather NativeLabelControls InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (D : Radices cutoff parameter)

abbrev P (i : WidePacket cutoff) := cols (D.job i) * pre (D.job i)
abbrev S (i : WidePacket cutoff) := tail (D.job i) * (src (D.job i)).w
abbrev N (i : WidePacket cutoff) := live (D.job i) * (src (D.job i)).w

theorem pos (i : WidePacket cutoff) : 0 < P D i ∧ 0 < S D i ∧ 0 < J (D.job i) := by
  let j := D.job i
  have hc := Nat.pos_of_mul_pos_right ((Nat.two_pow_pos _).trans_le (fill_bounds j).1)
  exact ⟨Nat.mul_pos hc (NativeGatherVolumeClosure.prefixCount_pos _),
    Nat.mul_pos (NativeLabelControls.tailCount_pos _ _) j.1.wordPositive,
    Nat.mul_pos j.1.shiftsPositive j.1.clocksPositive⟩

theorem split (i : WidePacket cutoff) : N D i = P D i * J (D.job i) * S D i := by
  unfold N P S live; ac_rfl

theorem profile : Makes D (fun i => tally (pre (D.job i))) := by
  obtain ⟨K,t,r,h,hK⟩ := genStage D
  have hred : Makes D (fun i => redOf (hdrVal D i)) :=
    Pass.easy (meta_paid D) (fun z => (z.1.1.2.1,z.1.1.1)) (by fun_prop)
  have hk : NativeAstraChart.Fits (scale (parameter := parameter)) (fun i => t i + r i) := by
    refine ⟨K,fun i => ?_⟩
    have hv : vol i + 1 ≤ scale (parameter := parameter) i + 1 :=
      Nat.succ_le_succ (Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))
    exact (Nat.le_add_right _ _).trans ((hK i).trans (Nat.mul_le_mul_left _ hv))
  have q : Makes D (fun i => (tally (profP D i),tally (profW D i))) :=
    hred.trans (Pass.ofTask h (hk.mono fun _ => Nat.le_add_right _ _) (hk.mono fun _ => Nat.le_add_left _ _))
  exact q.post Prod.fst Easy.fst

theorem labels : Makes D (fun i => tally (cols (D.job i))) := by
  have h : Easy (fun z : Radices.Meta => ruler z.2) := Easy.snd.ruler
  refine (Pass.easy (meta_paid D) _ h).eq ?_
  intro i
  change ruler (marks (strideLabels (D.job i))) = _
  rw [show ∀ v : Marks, ruler v = tally v.length from fun v => by simp [ruler,List.map_const',tally]]
  rw [marks,List.length_map,strideLabels_length,labelFullControls_eq,tally_length]

theorem slots : Makes D (fun i => tally (N D i)) := by
  have h := (Easy.snd (X := InterchangePivotHeader.StageHeader)).compose (rowCounts_easy.compose Easy.flatten)
  refine (Pass.easy (meta_paid D) _ h).eq ?_
  intro i
  change (rowCounts (marks (strideLabels (D.job i)))).flatten = _
  rw [marks_counts]
  unfold N
  generalize live (D.job i) = n
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,ih,Nat.succ_mul,Nat.add_comm]; simp [tally]

theorem slotsFits : NativeAstraChart.Fits (scale (parameter := parameter)) (N D) := by
  refine (slots D).counts.2.mono ?_
  intro i; rw [size_tally,tally_length]; omega

def numbers (i : WidePacket cutoff) : Widths.W := (P D i,N D i,J (D.job i))

theorem widths : Makes D (fun i => (binary (P D i),binary (S D i))) := by
  have hp : NativeAstraChart.Fits (scale (parameter := parameter)) (P D) :=
    (slotsFits D).mono (fun i => by
      rw [split]; exact (Nat.le_mul_of_pos_right _ (pos D i).2.2).trans
        (Nat.le_mul_of_pos_right _ (pos D i).2.1))
  have hp' := Pass.product (labels D) (profile D) hp
  have h : Makes D (fun i => Widths.input (numbers D i)) := hp'.pair ((slots D).pair (stride D))
  have budget : NativeAstraChart.Fits (scale (parameter := parameter)) (Widths.volume ∘ numbers D) := by
    apply h.counts.2.mono
    intro i; simp only [Function.comp_apply,Widths.input,Widths.volume,size_prod,size_tally,tally_length]; omega
  have draw : Makes D (fun i => Widths.output (numbers D i)) :=
    h.trans (Pass.ofTask (Widths.task.on (numbers D)) budget budget)
  refine draw.eq (fun i => congrArg (fun v => (binary (P D i),binary v)) ?_)
  change N D i / (P D i * J (D.job i)) = S D i
  rw [split,Nat.mul_div_cancel_left _ (Nat.mul_pos (pos D i).1 (pos D i).2.2)]

#print axioms widths
end
end AdaptiveTape.NativeSite.AstraMint.Meta
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
