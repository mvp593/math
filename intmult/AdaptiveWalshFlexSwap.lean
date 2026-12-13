/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexRectangle
import AdaptiveWalshFlexCodec
import OAI.Computability.NearSquareRoot.PhysicalWalshSwapSource

/-! Marshal a whole rectangular swap on a flat list of Dusk records.
Every suffix record is carried in the same packed payload. -/
namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication Code Strip Strip.Dims Adic Space
open PhysicalWalshNode PhysicalWalshSwapCodec PhysicalWalsh.XorWindow
open _root_.AdaptiveTape.PositionSharpRate _root_.AdaptiveTape.MultiplierWorkDraft
noncomputable section
set_option maxHeartbeats 420000

abbrev Grid := SlotSwap.Geometry

def swapKey (g : Grid) (s w : ℕ) :=
  ((tally g.grid.count,tally (s*(2*(w+1)))),g.header,dims (g.grid.count*s) w)

def swapped (g : Grid) (s : ℕ) := SwapOrdinal.source (2^g.wing) (2^g.gap) s

def blockPacket {w : ℕ} (g : Grid) (s : ℕ) (f : ℕ → Dusk.Grain w) : SlotSwap.Packet :=
  ⟨g,s*(2*(w+1)),payload s f,payload_length _ _⟩

private theorem emitted {w : ℕ} (g : Grid) (s : ℕ) (hs : 0 < s) (f : ℕ → Dusk.Grain w) :
    (blockPacket g s f).output = send ((List.range g.grid.count).map (payload s (f ∘ swapped g s))) := by
  have e : swapped g s = fun n => SwapOrdinal.source (2^g.wing) (2^g.gap) 1 (n/s)*s+n%s := by
    funext n
    simpa only [one_mul,swapped] using SwapWord.source_stride (2^g.wing) (2^g.gap) 1 s n
  change send ((List.range g.grid.count).map (payload s f ∘
    SwapOrdinal.source (2^g.wing) (room (field 2 g.gap)) 1)) = _
  rw [show room (field 2 g.gap) = 2^g.gap from (space _).symm.trans (lineSize ..),e]
  apply congrArg send
  apply List.map_congr_left
  intro j _
  exact (payload_map hs f _ j).symm

def swapRate (p : InterchangeProgram) (n : ℕ) := opcode p.packetTimeConstant n + wingRoom n

theorem recordSwap (p : InterchangeProgram) {I : Type} (g : I → Grid) (s w : I → ℕ)
    (hs : ∀ i, 0 < s i) (f : (i : I) → ℕ → Dusk.Grain (w i)) :
    let n i := (g i).grid.count * s i
    let V i := n i * (2*(w i+1))
    BoundedTask (fun i => V i * swapRate p (g i).wing) (fun i => V i * wingRoom (g i).wing)
      (fun i => .fork (send (swapKey (g i) (s i) (w i))) (send (records (n i) (f i))))
      (fun i => send (records (n i) (f i ∘ swapped (g i) (s i)))) := by
  intro n V
  let m i := (g i).grid.count
  have hm i : 0 < m i := by unfold m; rw [SlotSwap.geometry_count]; positivity
  let data i := blockPacket (g i) (s i) (f i)
  let out i := f i ∘ swapped (g i) (s i)
  let T i := V i * swapRate p (g i).wing
  let S i := V i * wingRoom (g i).wing
  have pay i : (m i*s i+1)*(w i+1) ≤ S i := by
    have h : 0 < m i*s i := Nat.mul_pos (hm i) (hs i)
    apply le_trans _ (Nat.le_mul_of_pos_right _ (show 0 < wingRoom (g i).wing from Nat.succ_pos _))
    change _ ≤ m i*s i*(2*(w i+1))
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have cost i : S i ≤ T i := Nat.mul_le_mul_left _ (Nat.le_add_left ..)
  have first := (packOrdinal w s m f hm hs).mono pay pay
  have last := (unpackOrdinal w s m out hm hs).mono pay pay
  have volume i : (data i).volume = V i := (Nat.mul_assoc _ _ _).symm
  have raw := p.slotSwap data (fun i => Nat.mul_pos (hs i) (by positivity))
  have core : BoundedTask T S
      (fun i => .fork (send (g i).header) (send ((List.range (m i)).map (payload (s i) (f i)))))
      (fun i => send ((List.range (m i)).map (payload (s i) (out i)))) := by
    refine (raw.mono (time' := T) (space' := S) ?_ ?_).conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun i => emitted (g i) (s i) (hs i) (f i))
    · intro i; rw [volume]; exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
    · intro i; rw [volume]; exact le_rfl
  exact threeKeys cost first core last

#print axioms recordSwap
end
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
