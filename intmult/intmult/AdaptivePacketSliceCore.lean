/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptivePacketDirect
import OAI.Computability.IntegerMultiplication.Packed.Rep

/-! Serialized binary packets can expose a smaller slot of each active field
without moving any records. The byte-compatible view is also the return
layout for that child. -/

namespace OAI.Computability.NearSquareRoot.AdaptivePacketSlice

open IntegerMultiplication Code Strip Strip.Dims Loom Adic Spindle Space
open InterchangeROMBinary


noncomputable section

/-- Select two width-`width` intervals independently within the original
left and right binary fields. -/
structure Slice where
  parent : Packet
  leftOffset : ℕ
  rightOffset : ℕ
  width : ℕ
  leftFits : leftOffset + width ≤ parent.n
  rightFits : rightOffset + width ≤ parent.n

namespace Slice

private abbrev packetVolume := AdaptivePacketDirect.volume

abbrev leftTail (s : Slice) := s.parent.n - (s.leftOffset + s.width)
abbrev rightTail (s : Slice) := s.parent.n - (s.rightOffset + s.width)
abbrev before (s : Slice) := s.parent.P ++ field 2 s.leftOffset
abbrev gap (s : Slice) := field 2 s.leftTail ++ (s.parent.G ++ field 2 s.rightOffset)
abbrev suffix (s : Slice) := field 2 s.rightTail ++ s.parent.B
abbrev left (s : Slice) := Board (field 2 s.leftOffset) (line 2 s.width) (field 2 s.leftTail)
abbrev right (s : Slice) := Board (field 2 s.rightOffset) (line 2 s.width) (field 2 s.rightTail)
abbrev splitRows (s : Slice) := Loom.Path s.parent.P s.left s.parent.G s.right s.parent.B

private def assemble (a f t n : ℕ) (h : a + (f+t) = n) :
    Adopt (Board (field 2 a) (line 2 f) (field 2 t)) (line 2 n) := by
  subst n
  exact ((Adopt.same (line 2 a)).split (fPlus 2 f t)).thenDo (fPlus 2 a (f+t))

private theorem adopt_cast_eq {X Y : Type} {s : Series X} {t : Series Y} (e f : Adopt s t) :
    (e.cast : X → Y) = f.cast :=
  s.faithful (by simpa only [Function.id_comp] using (e.route id).symm.trans (f.route id))

theorem assemble_most {a f t n : ℕ} (h : a + (f+t) = n)
    (x : Block 2 a) (y : Block 2 f) (z : Block 2 t) :
    Adic.most ((assemble a f t n h).cast (x,y,z)) = Adic.most x ++ Adic.most y ++ Adic.most z := by
  subst n
  change Adic.most ((fPlus 2 a (f+t)).cast (x,(fPlus 2 f t).cast (y,z))) = _
  rw [show ((fPlus 2 a (f+t)).cast : _ → _) = (Packed.tile 2 a (f+t)).cast from adopt_cast_eq ..,
    show ((fPlus 2 f t).cast : _ → _) = (Packed.tile 2 f t).cast from adopt_cast_eq ..,
    Packed.tile_most, Packed.tile_most, List.append_assoc]

def parentView (s : Slice) : Adopt s.splitRows s.parent.rows :=
  let l := assemble s.leftOffset s.width s.leftTail s.parent.n (by have := s.leftFits; unfold leftTail; omega)
  let r := assemble s.rightOffset s.width s.rightTail s.parent.n (by have := s.rightFits; unfold rightTail; omega)
  (Adopt.same _).split (l.split ((Adopt.same _).split (r.split (Adopt.same _))))

def axis (s : Slice) :
    Axis s.splitRows s.before (line 2 s.width) s.gap (line 2 s.width) s.suffix :=
  let l : Slot s.left (field 2 s.leftOffset) (line 2 s.width) (field 2 s.leftTail) :=
    ⟨Adopt.same _⟩
  let r : Slot s.right (field 2 s.rightOffset) (line 2 s.width) (field 2 s.rightTail) :=
    ⟨Adopt.same _⟩
  (Axis.both l ((r.exit (Adopt.same (layout s.parent.B))).enter
    (Adopt.same (layout s.parent.G)))).enter (Adopt.same (layout s.parent.P))

def view (s : Slice) : Adopt s.parent.rows (stock 2 s.before s.gap s.suffix s.width) :=
  s.parentView.back.thenDo s.axis.view

private theorem good (s : Slice) :
    ∀ d ∈ s.before ++ s.gap ++ s.suffix, 2 ≤ d ∧ d ≤ Net.Shuttle.base := by
  intro d present
  have old := s.parent.admissible d
  have new (k : ℕ) (h : d ∈ field 2 k) : 2 ≤ d ∧ d ≤ Net.Shuttle.base := by
    obtain ⟨lower, upper⟩ := Loom.ivory (by decide : 2 ≤ 2) d h
    exact ⟨lower, upper.trans Net.Shuttle.base_large.le⟩
  simp only [before, gap, suffix, List.mem_append] at present
  rcases present with (((h | h) | (h | h | h)) | (h | h))
  · exact old (by simp [h])
  · exact new _ h
  · exact new _ h
  · exact old (by simp [h])
  · exact new _ h
  · exact new _ h
  · exact old (by simp [h])

def child (s : Slice) : Packet :=
  ⟨s.before, s.gap, s.suffix, s.width, s.parent.w, s.good,
    s.parent.bits ∘ s.view.cast.symm, fun k => s.parent.exactWidth (s.view.cast.symm k)⟩

def payload (p : Packet) : Tree := stripe p.rows (send ∘ p.bits)

theorem childPayload (s : Slice) : payload s.child = payload s.parent :=
  (s.view.back.packet (send ∘ s.parent.bits)).symm

theorem childRows (s : Slice) : s.child.rows.count = s.parent.rows.count := s.view.cost.symm

theorem childTab (s : Slice) : s.child.rows.tab s.child.bits = s.parent.rows.tab s.parent.bits :=
  (s.view.back.route s.parent.bits).symm

end Slice
end
end OAI.Computability.NearSquareRoot.AdaptivePacketSlice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
