/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLabelInvariant
import AdaptiveNativePathABI

namespace AdaptiveTape.NativeLabelWire
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open NativeStrideGather NativeLabelControls NativePaddedRead NativeLiveFragment
open NativeTileInject NativePairLoop.Path NativeGatherVolumeClosure
open PackedSignedClock.Stream.Slot.Rect
noncomputable section
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter)

def width := (bits (strideLabels j)).length
def leading := (j.1.geometry.batches * j.1.geometry.labels) *
  prefixCount j.1.packet.1 * j.1.geometry.shifts
def trailing := tailCount j.1.packet.1 j.1.fragment * j.1.packet.1.w

theorem width_eq : width j = leading j * j.1.geometry.clocks * trailing j := by
  unfold width leading trailing
  rw [bits_strideLabels_length, strideLabels_length, labelFullControls_eq]
  simp only [tally_length, Geometry.stride]
  ring

theorem width_split {left b right : ℕ} (h : j.1.geometry.clocks = left*b*right) :
    (leading j * left) * b * (right * trailing j) = width j := by
  rw [width_eq,h]; ring

theorem width_paid : ∃ K : ℕ, ∀ i : StrideStage cutoff parameter,
    width i ≤ K*(OAI.Computability.NearSquareRoot.AdaptivePacketDirect.volume i.1.packet.1+1) := by
  obtain ⟨C,hC⟩ := bits_easy.length
  refine ⟨C*24,fun i => ?_⟩
  have small (bs : List Bool) : bs.length ≤ size bs := by
    induction bs with
    | nil => simp
    | cons b bs ih => rw [List.length_cons,size_cons]; omega
  rw [Nat.mul_assoc]
  exact (small _).trans ((hC _).trans (Nat.mul_le_mul_left _ (strideLabels_size_volume_le i)))

def limits (p : Word) (w b steps : ℕ) (hp : p.length ≤ w) : Limits :=
  ⟨width j,1,w,b,steps,p,hp⟩

set_option maxHeartbeats 1800000 in
theorem full_input (p : Word) (w b steps : ℕ) (hp : p.length ≤ w) (hw : 1 ≤ w) :
    Full (limits j p w b steps hp) (wire (strideLabels j)).2 := by
  refine ⟨List.length_map _,?_,?_⟩
  · intro r hr; change r ∈ inject (bits (strideLabels j)) at hr; unfold inject at hr; obtain ⟨bit,_,he⟩ := List.mem_map.mp hr; subst r
    exact ⟨le_rfl,fun v hv => by rw [List.mem_singleton] at hv; subst v; exact hw⟩
  · intro r hr; change r ∈ inject (bits (strideLabels j)) at hr; unfold inject at hr; obtain ⟨bit,_,he⟩ := List.mem_map.mp hr; subst r; rfl

#print axioms width_eq
#print axioms width_paid
#print axioms full_input
end
end AdaptiveTape.NativeLabelWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
