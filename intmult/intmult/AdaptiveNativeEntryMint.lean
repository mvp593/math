/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLivePrice
import AdaptiveNativeHeaderExtract
import AdaptiveNativeBankDecode
import AdaptiveNativeBatchMint
import AdaptiveNativeRectFromDyadic

namespace AdaptiveTape.NativeLiveFrame
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec
open NativeStrideGather NativeStrideInputABI NativePositivePacket NativeHeaderExtract
open NativeCompactLabelGeometry NativeStrideSize NativePacketFlatRead
noncomputable section
variable {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)

private abbrev V (i : WidePacket cutoff) := AdaptivePacketDirect.volume i.1
private abbrev H (i : WidePacket cutoff) := G.regime.header i
private abbrev T (i : WidePacket cutoff) := send (tally (G.fragment i))

/-- Duplicate only the description; expose the original packet without
moving any row. The equality of payloads uses the actual slice chart. -/
theorem expose : BoundedTask V V G.bankInit (fun i => Tree.fork (H G i)
    (.fork i.1.description (.fork (T G i) (AdaptivePacketNative.input i.1)))) := by
  let f := fun z : (StageHeader × Tree) × Tree =>
    (z.1.1,z.1.1.1.1,z.1.1.1.2.1,z.1.1.1.1,z.2)
  have easy : Easy f := by unfold f; fun_prop
  have task := (BoundedTask.of_time easy).on (encoded G)
  have eq (i : WidePacket cutoff) : send (f (encoded G i)) = Tree.fork (H G i)
      (.fork i.1.description (.fork (T G i) (AdaptivePacketNative.input i.1))) := by
    have er : AdaptivePacketNative.payload (G.slot i).child = AdaptivePacketNative.payload i.1 :=
      AdaptivePacketNative.payload_eq_of_rows (G.slot i).childTab
    change Tree.fork (H G i) (.fork i.1.description (.fork (T G i)
      (.fork i.1.description (AdaptivePacketNative.payload (G.slot i).child)))) = _
    rw [er]; rfl
  obtain ⟨K,_,hK⟩ := encoded_size_le_volume G
  have t := task.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) eq
  refine t.bound K (2*K) (fun i => hK i) ?_
  intro i
  change size (encoded G i) + size (encoded G i) + 1 ≤ 2*K*(V i+1)
  rw [Nat.mul_assoc]
  have h : size (encoded G i)+1 ≤ K*(V i+1) := hK i
  omega

theorem mint (j : WidePacket cutoff → StrideStage cutoff parameter)
    (hp : ∀ i, (j i).1.packet.1 = pad i.1) (hf : ∀ i, (j i).1.fragment = G.fragment i)
    (make : BoundedTask V V (fun i : WidePacket cutoff => i.1.description)
      (fun i => send (compactLabelFactors (j i).1))) :
    BoundedTask V V G.bankInit (fun i => Tree.fork (H G i) (abiInput (j i))) := by
  let D := fun i : WidePacket cutoff => i.1.description
  let p := fun i : WidePacket cutoff => AdaptivePacketNative.input (pad i.1)
  have a := (((pad_bounded.on (fun i : WidePacket cutoff => i.1)).right (T G)).right D).right (H G)
  have b := (make.left (fun i => Tree.fork (T G i) (p i))).right (H G)
  have run := ((expose G).compose a).compose b
  have eq (i : WidePacket cutoff) : Tree.fork (H G i) (.fork (send (compactLabelFactors (j i).1))
      (.fork (T G i) (p i))) = Tree.fork (H G i) (abiInput (j i)) := by
    unfold abiInput
    rw [hp,hf]
  obtain ⟨C,hC⟩ := NativeBankDecode.bankComponents_le_volume G
  have t := run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) eq
  refine t.bound (2*C+20) (2*C+20) ?_ ?_ <;> intro i
  all_goals
    have hh : (H G i).count ≤ C*(V i+1) := by
      have h := hC i
      unfold H V; omega
    have hd : (D i).count ≤ V i := Nat.le_add_left _ _
    have ht : (T G i).count ≤ (H G i).count := by
      unfold H
      rw [NativeBankDecode.regimeHeader_eq_description_fork G i]
      unfold T
      simp only [Tree.count]; omega
    have vp : AdaptivePacketDirect.volume (pad i.1) ≤ 2 * V i := pad_volume_le _
    have ps : (p i).count ≤ 12*(V i+1) := by
      unfold p
      rw [nativeInput_eq]
      refine (encodedPair_size_le_volume _).trans ?_; omega
  · change V i + ((H G i).count + ((D i).count + ((T G i).count + V i))) +
      ((H G i).count + V i) + 1 ≤ (2*C+20)*(V i+1)
    rw [Nat.add_mul _ 20 (V i+1),Nat.mul_assoc 2 C]
    have ht' : (T G i).count ≤ 2*V i+1 := by
      change size (tally (G.fragment i)) ≤ _
      rw [size_tally,tally_length]
      have hn := n_le_volume i.1 _ (G.fits i)
      have hf' := G.fits i
      unfold V; omega
    omega
  · change max (max (V i) (V i + (T G i).count + (D i).count + (H G i).count))
      (V i + (Tree.fork (T G i) (p i)).count + (H G i).count) + 1 ≤ (2*C+20)*(V i+1)
    rw [Nat.add_mul _ 20 (V i+1),Nat.mul_assoc 2 C]
    simp only [Tree.count]; omega

#print axioms expose
#print axioms mint
end
end AdaptiveTape.NativeLiveFrame
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
