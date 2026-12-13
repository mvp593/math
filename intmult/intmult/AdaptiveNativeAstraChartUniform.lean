/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartControls
import AdaptiveNativeAstraChartDispatch
import AdaptiveNativeAstraChartVolume

/-! The uniform physical callback and the exact one-visit `FieldMeter`.
The all-slots family intentionally shares syntax over the `Visit` index. -/
namespace AdaptiveTape.NativeAstraChart.Visit
open OAI.Computability.IntegerMultiplication.Code (Codec size send Tree Tally tally size_tally
  tally_length size_prod size_nil size_cons Easy ruler)
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open NativeLabelWire NativeStrideGather NativeLiveFrame NativeMergeDims InterchangeFrameExec
open InterchangeStepLedger Layout NativeLiveFrame.Radices
noncomputable section
set_option maxHeartbeats 700000
variable {cutoff parameter : ℕ} (D : Radices cutoff parameter)

abbrev execute := FrameStage (Visit D) (fun v => send v.wire) (fun v => send v.sheet.result)

theorem uniform : ∃ r : execute D, (∀ v, r.calls v = [v.sheet.child]) ∧ Fits E r.localCost := by
  have hv : Fits (E : Visit D → ℕ) (fun v => v.sheet.packetCost) :=
    ⟨16,fun v => v.payload_paid.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  exact Sheet.dispatch (v := sheet) controls hv

def run : execute D := (uniform D).choose

theorem calls (v : Visit D) : (run D).calls v = [v.sheet.child] := (uniform D).choose_spec.1 v

variable {D} (S : (i : WidePacket cutoff) → Selection (D.job i))

def visit (i : WidePacket cutoff) : Visit D := ⟨i,S i⟩

abbrev wireAt (i : WidePacket cutoff) := (visit S i).wire
abbrev resultAt (i : WidePacket cutoff) := (visit S i).sheet.result

def atSelection : FrameStage (WidePacket cutoff) (fun i => send (wireAt S i))
    (fun i => send (resultAt S i)) where
  cmd := (run D).cmd
  calls i := (run D).calls (visit S i)
  work i := (run D).work (visit S i)
  cells i := (run D).cells (visit S i)
  stack i := (run D).stack (visit S i)
  run i := (run D).run (visit S i)

theorem trace (i : WidePacket cutoff) : (atSelection S).calls i = [(visit S i).sheet.child] :=
  calls _ _

theorem metered : Nonempty (FieldMeter (atSelection S) parameter) := by
  obtain ⟨K,hK,hcharge⟩ := descriptor (D := D)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  refine ⟨⟨?_,1,K,hK₀,?_,K,hK,1,?_,?_⟩⟩
  · intro i q hq
    rw [trace,List.mem_singleton] at hq; subst q
    exact (visit S i).contract
  · intro i
    rw [trace,List.map_singleton,List.sum_singleton,pow_one]
    have hp : 0 ≤ packetLogWidth i.val := zero_le_one.trans (packetLogWidth_ge_one _)
    have ht := NativeLedger.one_le_frameTheta parameter i.val.n
    exact (hcharge (visit S i)).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) ht) (by positivity))
  · intro i q hq
    rw [trace,List.mem_singleton] at hq; subst q; rw [pow_one]
    exact hcharge (visit S i)
  · obtain ⟨C,hC⟩ := (uniform D).choose_spec.2
    refine ⟨C*2,fun i => (hC (visit S i)).trans ?_⟩
    rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left
    exact (Nat.add_le_add (Entry.scale_le_allowance parameter i)
      (Entry.allowance_pos parameter i)).trans (Nat.two_mul _).symm.le

#print axioms uniform
#print axioms trace
#print axioms metered
end
end AdaptiveTape.NativeAstraChart.Visit
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
