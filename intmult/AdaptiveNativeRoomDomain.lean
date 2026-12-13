/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrideLeaves
import AdaptiveNativeStrideSize

set_option maxHeartbeats 1000000

/-! # Native room domain: the `2 ≤ t.length` price hypothesis discharged
for actual packet shapes

`AdaptiveNativeStrideLeaves.roomTally_linear_bounded` /
`roomFoldCost_le` are conditional on `∀ t ∈ s, 2 ≤ t.length`.
Here `shape s = s.map tally` (`Strip/Room.lean`), so `t = tally d`,
`(tally d).length = d`, and packet admissibility
`Packet.admissible : ∀ d ∈ P ++ G ++ B, 2 ≤ d ∧ d ≤ Net.Shuttle.base`
gives `2 ≤ t.length` for every `t ∈ shape p.P/G/B` (and the appended
shape). Hence the explicit fold clock bound holds unconditionally
for actual packet headers — no fold redesign / skipping of `1`s is
needed, since a real packet shape contains no `1`s (`solid`).
Volume form: `roomTally (shape s) = tally (room s)` (`room_shape`),
`size (shape s) ≤ size (headerVal p) = p.description.count ≤ V`,
so the fold is `≤ 400 * (19 * (V + 1) + 2 * room s + 2)`. -/

namespace AdaptiveTape.NativeRoomDomain

open AdaptiveTape.NativeStrideAssemblyPrice
open AdaptiveTape.NativeStrideSize
open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.InterchangeFrameExec.WideRectBridge
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.InterchangeROMBinary

variable {cutoff parameter : ℕ}

/-!## §1. Proof -/

theorem mem_shape_iff {s : Tape} {t : Tally} :
    t ∈ shape s ↔ ∃ d ∈ s, tally d = t := by
  show t ∈ s.map tally ↔ _
  exact List.mem_map

/-- `2 ≤ t.length` for every element of an actual packet shape. -/
theorem two_le_length_of_shape (p : Packet) {s : Tape}
    (hs : s = p.P ∨ s = p.G ∨ s = p.B) :
    ∀ t ∈ shape s, 2 ≤ t.length := by
  intro t ht
  obtain ⟨d, hd, rfl⟩ := mem_shape_iff.mp ht
  have hadm : 2 ≤ d := by
    have hmem : d ∈ p.P ++ p.G ++ p.B := by
      rcases hs with rfl | rfl | rfl <;> simp [hd]
    exact (p.admissible d hmem).1
  rw [tally_length]; exact hadm

theorem two_le_length_shapeG (p : Packet) : ∀ t ∈ shape p.G, 2 ≤ t.length :=
  two_le_length_of_shape p (Or.inr (Or.inl rfl))

theorem two_le_length_shapeB (p : Packet) : ∀ t ∈ shape p.B, 2 ≤ t.length :=
  two_le_length_of_shape p (Or.inr (Or.inr rfl))

theorem two_le_length_shapeP (p : Packet) : ∀ t ∈ shape p.P, 2 ≤ t.length :=
  two_le_length_of_shape p (Or.inl rfl)

theorem two_le_length_shapeAppend (p : Packet) :
    ∀ t ∈ shape (p.P ++ p.G ++ p.B), 2 ≤ t.length := by
  intro t ht
  obtain ⟨d, hd, rfl⟩ := mem_shape_iff.mp ht
  rw [tally_length]; exact (p.admissible d hd).1

theorem solid_packet_wings (p : Packet) :
    solid p.P ∧ solid p.G ∧ solid p.B := by
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_⟩
  · exact (p.admissible d (by simp [hd])).1
  · exact (p.admissible d (by simp [hd])).1
  · exact (p.admissible d (by simp [hd])).1

/-!## §2. Actual linear fold bound; `roomTally_linear_bounded` at packets -/

theorem roomFoldCost_shapeG_le (p : Packet) :
    Task.foldCost (fun t ts => roomStepTime (t, roomTally ts) + (send t).count)
        (shape p.G) ≤
      400 * (size (shape p.G) + size (roomTally (shape p.G)) + 1) :=
  roomFoldCost_le _ (two_le_length_shapeG p)

theorem roomFoldCost_shapeB_le (p : Packet) :
    Task.foldCost (fun t ts => roomStepTime (t, roomTally ts) + (send t).count)
        (shape p.B) ≤
      400 * (size (shape p.B) + size (roomTally (shape p.B)) + 1) :=
  roomFoldCost_le _ (two_le_length_shapeB p)

theorem roomFoldCost_shapeP_le (p : Packet) :
    Task.foldCost (fun t ts => roomStepTime (t, roomTally ts) + (send t).count)
        (shape p.P) ≤
      400 * (size (shape p.P) + size (roomTally (shape p.P)) + 1) :=
  roomFoldCost_le _ (two_le_length_shapeP p)

theorem roomFoldCost_shapeAppend_le (p : Packet) :
    Task.foldCost (fun t ts => roomStepTime (t, roomTally ts) + (send t).count)
        (shape (p.P ++ p.G ++ p.B)) ≤
      400 * (size (shape (p.P ++ p.G ++ p.B)) +
        size (roomTally (shape (p.P ++ p.G ++ p.B))) + 1) :=
  roomFoldCost_le _ (two_le_length_shapeAppend p)

/-- **`roomTally_linear_bounded` discharged for actual packet headers.** -/
theorem roomTally_linear_bounded_packet (p : Packet) :
    ∃ t r, OAI.Computability.NearSquareRoot.Space.BoundedTask t r send (fun s : List Tally => send (roomTally s)) ∧
      (∀ s ∈ [shape p.P, shape p.G, shape p.B],
        t s ≤ 430 * (size s + size (roomTally s) + 1) ∧
        r s ≤ 435 * (size s + size (roomTally s) + 1)) := by
  obtain ⟨t, r, htask, ht, hr⟩ := roomTally_linear_bounded
  refine ⟨t, r, htask, ?_⟩
  intro s hs
  have hadm : ∀ u ∈ s, 2 ≤ u.length := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact two_le_length_shapeP p
    · exact two_le_length_shapeG p
    · exact two_le_length_shapeB p
  exact ⟨ht s hadm, hr s hadm⟩

theorem roomTally_linear_space_le_packet (p : Packet) :
    size (shape p.G) +
        (Task.foldCost (fun t ts => roomStepTime (t, roomTally ts) + (send t).count)
          (shape p.G) + (size (shape p.G) + 3)) ≤
      435 * (size (shape p.G) + size (roomTally (shape p.G)) + 1) ∧
    size (shape p.B) +
        (Task.foldCost (fun t ts => roomStepTime (t, roomTally ts) + (send t).count)
          (shape p.B) + (size (shape p.B) + 3)) ≤
      435 * (size (shape p.B) + size (roomTally (shape p.B)) + 1) :=
  ⟨roomTally_linear_space_le _ (two_le_length_shapeG p),
   roomTally_linear_space_le _ (two_le_length_shapeB p)⟩

/-!## §3. Geometric (volume) form -/

theorem roomTally_shape_size (s : Tape) :
    size (roomTally (shape s)) = 2 * room s + 1 := by
  rw [room_shape s, size_tally, tally_length]

/-- Input shape size is part of the packet header, hence `≤ V`. -/
theorem shape_size_le_header (p : Packet) :
    size (shape p.P) ≤ size (headerVal p) ∧
    size (shape p.G) ≤ size (headerVal p) ∧
    size (shape p.B) ≤ size (headerVal p) := by
  have hexp : size (headerVal p) = size (tally p.n) +
      (size (shape p.P) + (size (shape p.G) + size (shape p.B) + 1) + 1) + 1 := by
    show size ((tally p.n, shape p.P, shape p.G, shape p.B) :
      Tally × List Tally × List Tally × List Tally) = _
    simp only [size_prod]
  omega

theorem shape_size_le_volume (p : Packet) :
    size (shape p.P) ≤ AdaptivePacketDirect.volume p ∧
    size (shape p.G) ≤ AdaptivePacketDirect.volume p ∧
    size (shape p.B) ≤ AdaptivePacketDirect.volume p := by
  obtain ⟨hP, hG, hB⟩ := shape_size_le_header p
  rw [headerVal_size] at hP hG hB
  have hv := description_count_le_volume p
  exact ⟨le_trans hP hv, le_trans hG hv, le_trans hB hv⟩

/-- **Volume-linear fold bound for actual packet headers.** -/
theorem roomFoldCost_le_volume (p : Packet) :
    Task.foldCost (fun t ts => roomStepTime (t, roomTally ts) + (send t).count)
        (shape p.G) ≤
      400 * (19 * (AdaptivePacketDirect.volume p + 1) + 2 * room p.G + 2) ∧
    Task.foldCost (fun t ts => roomStepTime (t, roomTally ts) + (send t).count)
        (shape p.B) ≤
      400 * (19 * (AdaptivePacketDirect.volume p + 1) + 2 * room p.B + 2) ∧
    Task.foldCost (fun t ts => roomStepTime (t, roomTally ts) + (send t).count)
        (shape p.P) ≤
      400 * (19 * (AdaptivePacketDirect.volume p + 1) + 2 * room p.P + 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := roomFoldCost_shapeG_le p
    have h2 := (shape_size_le_volume p).2.1
    rw [roomTally_shape_size p.G] at h1; omega
  · have h1 := roomFoldCost_shapeB_le p
    have h2 := (shape_size_le_volume p).2.2
    rw [roomTally_shape_size p.B] at h1; omega
  · have h1 := roomFoldCost_shapeP_le p
    have h2 := (shape_size_le_volume p).1
    rw [roomTally_shape_size p.P] at h1; omega

#print axioms two_le_length_of_shape
#print axioms two_le_length_shapeG
#print axioms two_le_length_shapeB
#print axioms roomFoldCost_shapeG_le
#print axioms roomFoldCost_shapeB_le
#print axioms roomTally_linear_bounded_packet
#print axioms roomTally_linear_space_le_packet
#print axioms roomTally_shape_size
#print axioms shape_size_le_volume
#print axioms roomFoldCost_le_volume

end AdaptiveTape.NativeRoomDomain
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
