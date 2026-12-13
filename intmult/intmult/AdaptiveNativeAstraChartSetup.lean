/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartMint
import AdaptiveNativeStockRoute

/-! Pay the factor tallies **once**, using the same Figures as the actual
stride entry. All compact data used by the callback loop are now generated
from the production meta stock. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Setup
open OAI.Computability.IntegerMultiplication Code Bits Carry Strip.Dims
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeMergeDims NativeLiveFrame.Radices NativeFactorMint
open Layout InterchangeFrameExec InterchangePivotHeader
noncomputable section
set_option maxHeartbeats 700000
variable {cutoff parameter : ℕ} (D : Radices cutoff parameter)

abbrev scale (i : WidePacket cutoff) := Entry.scale parameter i 100000

abbrev Makes {X : Type} [Codec X] (x : WidePacket cutoff → X) := Pass (scale (parameter := parameter)) D.context x

theorem meta_paid : NativeAstraChart.Fits (scale (parameter := parameter)) (fun i => size (D.context i)) := by
  obtain ⟨K,h⟩ := D.metaStock.paid
  exact ⟨K,fun i => (h i).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩

theorem volume : NativeAstraChart.Fits (scale (cutoff := cutoff) (parameter := parameter)) vol := by
  refine ⟨1,fun i => ?_⟩
  rw [Nat.one_mul]
  exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))).trans (Nat.le_succ _))

theorem axes : Makes D (fun i => (tally (D.R i),tally (D.C i))) := by
  have hb := NativeFigureBatches.labelBatchCountFn_realizes_of_figures parameter
    D.shifts D.clocks D.hs D.hc
  have t := NativeFigureMint.factorMint_bounded hb D.shifts D.clocks D.hs D.hc D.fits
  have hh : Makes D (packetHeader (cutoff := cutoff)) := Pass.easy (meta_paid D) (fun z => z.1.1.1) (by fun_prop)
  have ha : Pass (scale (parameter := parameter)) (packetHeader (cutoff := cutoff))
      (factorTuple (NativeBatchMint.batchCountFn D.W) D.R D.C parameter) :=
    Pass.ofTask t volume volume
  exact (hh.trans ha).post Prod.snd Easy.snd

theorem stride : Makes D (fun i => tally (J (D.job i))) := by
  have h := axes D
  have hp : NativeAstraChart.Fits (scale (parameter := parameter)) (fun i => D.R i * D.C i) := by
    apply volume.mono
    intro i
    have hh := job_slack D i
    have h₁ : J (D.job i) ≤ 2^frag (D.job i) :=
      (Nat.le_mul_of_pos_left _ (D.job i).1.labelsPositive).trans hh
    have h₂ : 2^frag (D.job i) ≤ 2^i.val.n := Nat.pow_le_pow_right (by decide) (D.job i).1.fragmentFits
    exact (h₁.trans h₂).trans (NativeFigureMint.two_pow_n_le_volume i)
  exact Pass.product (h.post Prod.fst Easy.fst) (h.post Prod.snd Easy.snd) hp

private theorem self {I X : Type} [Codec X] {e : I → ℕ} (x : I → X)
    (h : NativeAstraChart.Fits e (fun i => size (x i))) : Pass e x x := Pass.easy h id Easy.identity

theorem compact_pass : Makes D (fun i => compact (D.job i)) := by
  have hm : Makes D D.context := self D.context (meta_paid D)
  exact ((hm.pair (stride D)).post build build_easy).eq (build_eq D)

def stock : Stock cutoff parameter Compact where
  get i := compact (D.job i)
  paid := by
    obtain ⟨K,hK⟩ := (compact_pass D).counts.2
    refine ⟨K*2,fun i => (hK i).trans ?_⟩
    have hp : 1 ≤ scale (parameter := parameter) i := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
    rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left
    change scale (parameter := parameter) i + 1 ≤ 2 * scale (parameter := parameter) i
    omega

theorem ready : D.metaStock.Acts (stock D) := by
  let s := FrameStage.ofBoundedTask (compact_pass D)
  have no (i : WidePacket cutoff) : s.calls i = [] := rfl
  obtain ⟨C,hC⟩ := paid_stage (compact_pass D)
  refine ⟨s,⟨⟨?_,0,0,le_rfl,?_,1,le_rfl,0,?_,?_⟩⟩⟩
  · intro i q h; simp [no] at h
  · intro i; simp [no]
  · intro i q h; simp [no] at h
  · refine ⟨C*2,fun i => (hC i).trans ?_⟩
    rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left
    exact (Nat.add_le_add (Entry.scale_le_allowance parameter i)
      (Entry.allowance_pos parameter i)).trans (Nat.two_mul _).symm.le

#print axioms compact_pass
#print axioms ready
end
end AdaptiveTape.NativeAstraChart.Slab.Setup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
