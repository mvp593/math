/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeClockBank
import AdaptivePacketNative

namespace AdaptiveTape.PackedSignedClock.Stream

open OAI.Computability.IntegerMultiplication Code Bits Strip
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary

/-- The packet's physical ABI, in its actual stripe order. -/
def packetRows (p : Packet) : NativeRows := nativeRows (p.rows.tab p.bits)

theorem packetRows_payload (p : Packet) : send (packetRows p) = AdaptivePacketNative.payload p := rfl

@[simp] theorem packetRows_count (p : Packet) : (packetRows p).length = p.rows.count := by
  simp [packetRows, nativeRows]

theorem packetRows_width (p : Packet) (r : List Tally) (hr : r ∈ packetRows p) :
    r.length = p.w := by
  obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨a, rfl⟩ := (Series.elements _ _ _).mp hx
  simpa using p.exactWidth a

/-- Start at the real native payload. This is also the payload of a slotted
child by applying this theorem to that child. The axis equalities are required
here: no padding or permutation of the native tape is hidden in the packing.
Controls are parked separately, and the result is still signed. -/
theorem packet_clock_bounded {I : Type*} (p : I → Packet) (src : I → FlatSource)
    (pre : ∀ i, (src i).g.prefixes = (p i).rows.count)
    (width : ∀ i, liveStripWidth (src i).g = (p i).w) :
    let source i := withNativeRows (src i) (packetRows (p i))
      (by rw [packetRows_count, pre]) (fun r hr => (packetRows_width _ r hr).trans (width i).symm)
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => (AdaptivePacketNative.payload (p i)).fork (send (clockControls (src i))))
      (fun i => send (flatSourceReadback (source i))) := by
  intro source
  have flat := ((BoundedTask.of_time (Easy.flatten : Easy (List.flatten : NativeRows → List Tally))).on
    (fun i => packetRows (p i))).left (fun i => send (clockControls (src i)))
  have pack := (packClock_scan.on (fun i => ((packetRows (p i)).flatten, clockControls (src i)))).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => by
      rw [← clockControls_withNativeRows (src i) (packetRows (p i))
        (by rw [packetRows_count, pre]) (fun r hr => (packetRows_width _ r hr).trans (width i).symm),
        packClock_exact])
  obtain ⟨_, _, run⟩ := flatSource_bounded
  exact ⟨_, _, (flat.compose pack).compose (run.on source)⟩

/-- Compose a certified front scan from the packet with the actual gather,
inverse and signed readback. The front scan must generate the little control
wire and interval rulers from its serialized header (not from the theorem
parameters); it supplies no final bank. -/
theorem packet_gatherClock_bounded {I : Type*} (p : I → Packet) (header : I → Tree)
    (w q u : I → ℕ) (intervalRows : I → NativeRows) (src : I → FlatSource)
    (shape : ∀ i, 0 < u i ∧ 0 < (intervalRows i).length ∧ u i ≤ w i ∧
      w i ≤ q i * u i ∧ q i * u i ≤ 2 * w i ∧
      ∀ row ∈ intervalRows i, (row : List Tally).length = w i)
    (order : ∀ i, (intervalRows i).flatten = (packetRows (p i)).flatten)
    (pre : ∀ i, (src i).g.prefixes = (p i).rows.count)
    (width : ∀ i, liveStripWidth (src i).g = (p i).w)
    {t s : I → ℕ}
    (front : BoundedTask t s
      (fun i => (header i).fork (AdaptivePacketNative.payload (p i)))
      (fun i => send ((tally (q i), (((tally (intervalRows i).length, tally (w i)),
        (intervalRows i).flatten), (tally (u i), ([] : Tally)), ([] : List (List Tally)))),
        clockControls (src i)))) :
    let source i := withNativeRows (src i) (packetRows (p i))
      (by rw [packetRows_count, pre]) (fun r hr => (packetRows_width _ r hr).trans (width i).symm)
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => (header i).fork (AdaptivePacketNative.payload (p i)))
      (fun i => send (flatSourceReadback (source i))) := by
  intro source
  obtain ⟨_, _, run⟩ := gatherClock_bounded w q u intervalRows (fun i => packetRows (p i)) src
    shape order (fun i => by rw [packetRows_count, pre])
    (fun i r hr => (packetRows_width _ r hr).trans (width i).symm)
  exact ⟨_, _, front.compose run⟩

/-- The front packing scan can be executed directly when the live header has
already emitted the interval rulers and signed controls. No interval rows are
materialized: their flattening agrees with the actual native packet order. -/
theorem packet_gatherClock_fromControls {I : Type*} (p : I → Packet)
    (w q u : I → ℕ) (intervalRows : I → NativeRows) (src : I → FlatSource)
    (shape : ∀ i, 0 < u i ∧ 0 < (intervalRows i).length ∧ u i ≤ w i ∧
      w i ≤ q i * u i ∧ q i * u i ≤ 2 * w i ∧
      ∀ row ∈ intervalRows i, (row : List Tally).length = w i)
    (order : ∀ i, (intervalRows i).flatten = (packetRows (p i)).flatten)
    (pre : ∀ i, (src i).g.prefixes = (p i).rows.count)
    (width : ∀ i, liveStripWidth (src i).g = (p i).w) :
    let source i := withNativeRows (src i) (packetRows (p i))
      (by rw [packetRows_count, pre]) (fun r hr => (packetRows_width _ r hr).trans (width i).symm)
    let h i := (tally (q i), tally (intervalRows i).length, tally (w i), tally (u i), clockControls (src i))
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => (send (h i)).fork (AdaptivePacketNative.payload (p i)))
      (fun i => send (flatSourceReadback (source i))) := by
  intro source h
  let arrange (x : (Tally × Tally × Tally × Tally × ClockControls) × NativeRows) :=
    ((x.1.1, (((x.1.2.1, x.1.2.2.1), x.2.flatten),
      (x.1.2.2.2.1, ([] : Tally)), ([] : List (List Tally)))), x.1.2.2.2.2)
  have ea : Easy arrange := by unfold arrange; fun_prop
  refine packet_gatherClock_bounded p (fun i => send (h i)) w q u intervalRows src shape order pre width
    (t := fun i => size (h i, packetRows (p i)))
    (s := fun i => (send (h i, packetRows (p i))).count + size (h i, packetRows (p i))) ?_
  exact ((BoundedTask.of_time ea).on (fun i => (h i, packetRows (p i)))).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => by unfold arrange h; rw [order i])

#print axioms packet_gatherClock_fromControls
#print axioms packet_gatherClock_bounded
#print axioms packetRows_payload
#print axioms packet_clock_bounded

end AdaptiveTape.PackedSignedClock.Stream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
