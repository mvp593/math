/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartPlan

/-! Issue all the label-local callbacks without supplying their derived
controls. The parent sees only `D.context` and a list of actual operand
buffers with two slot numbers. -/
namespace AdaptiveTape.NativeAstraChart.Slab
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeMergeDims NativeLiveFrame.Radices NativeStrideGather
open InterchangeFrameExec InterchangeStepLedger Layout
noncomputable section
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {X Y : Type} [Codec X] [Codec Y]

theorem stock_paid (x : Stock cutoff parameter X) :
    NativeAstraChart.Fits (Setup.scale (parameter := parameter)) (fun i => size (x.get i)) := by
  obtain ⟨K,h⟩ := x.paid; exact ⟨K,fun i => (h i).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩

theorem stock_run (x : Stock cutoff parameter X) (y : Stock cutoff parameter Y)
    (h : Pass (Setup.scale (parameter := parameter)) x.get y.get) : x.Acts y := by
  let s := FrameStage.ofBoundedTask h
  have no (i : WidePacket cutoff) : s.calls i = [] := rfl
  obtain ⟨C,hC⟩ := paid_stage h
  refine ⟨s,⟨⟨?_,0,0,le_rfl,?_,1,le_rfl,0,?_,?_⟩⟩⟩
  · intro i q hq; simp [no] at hq
  · intro i; simp [no]
  · intro i q hq; simp [no] at hq
  · refine ⟨C*2,fun i => (hC i).trans ?_⟩
    rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left
    exact (Nat.add_le_add (Entry.scale_le_allowance parameter i)
      (Entry.allowance_pos parameter i)).trans (Nat.two_mul _).symm.le

theorem duplicate {I : Type} {e : I → ℕ} {z : I → X} {n : I → ℕ} {y : I → Y}
    (hn : Pass e z (fun i => tally (n i))) (hy : Pass e z y)
    (hc : NativeAstraChart.Fits e (fun i => (n i + 1)*size (y i))) :
    Pass e z (fun i => List.replicate (n i) (y i)) := by
  let u := fun i => (tally (n i),y i)
  have hu : Pass e z u := hn.pair hy
  have h : NativeAstraChart.Fits e (fun i => ((u i).1.length+1)*size (u i).2) := by
    simpa only [u,tally_length] using hc
  have h' : Pass e u (fun i => List.replicate (u i).1.length (u i).2) :=
    Pass.ofTask (BoundedTask.of_time ((Code.generate (X := Y)).on u)) h (hu.counts.2.add h)
  exact (hu.trans h').eq (fun i => by simp [u])

def attach := lock Demand.issue (default : Compact) (default : Demand.Request)

theorem attach_easy : Easy attach := easy_lock _ Demand.issue_easy _ _

theorem attach_eq {j : StrideStage cutoff parameter} (h : slack j) (l : List (Demand j)) :
    attach (List.replicate l.length (compact j),l.map Demand.request) = Batch.wire h l := by
  have he := fair (fun _ : Demand j => compact j) Demand.request l
    (default : Compact) (default : Demand.Request)
  simp only [List.map_const'] at he
  rw [attach,lock,he,List.map_map]; rfl


#print axioms stock_run
#print axioms duplicate
#print axioms attach_eq
end
end AdaptiveTape.NativeAstraChart.Slab
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
