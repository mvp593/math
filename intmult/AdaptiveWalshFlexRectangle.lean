/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterchangeCompiler
import OAI.Computability.NearSquareRoot.PhysicalWalshCompileRect

/-! The native rectangle pays its descriptor additively. Since every
spectator is binary, even a one-bit payload pays for the full descriptor;
no low-bit fallback loop is needed when exchanging two complete slots. -/
namespace AdaptiveTape.MultiplierWorkDraft
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode SlotSwap PhysicalWalshCompileRect
open private header_size from OAI.Computability.NearSquareRoot.PhysicalWalshCompileRect
noncomputable section
set_option maxHeartbeats 420000

def wingRoom (n : ℕ) := ⌈(2+(n:ℝ))^(1/12:ℝ)⌉₊ + 1

private theorem gridCost (x : SlotSwap.Packet) (hw : 0 < x.width) :
    packetVolume (native x) ≤ 36 * x.volume := by
  have exp : x.geometry.pre+x.geometry.wing+x.geometry.gap+x.geometry.wing < x.geometry.grid.count := by
    rw [geometry_count]; exact Nat.lt_two_pow_self
  have sz := header_size x
  simp only [Geometry.header,size_prod,size_tally,tally_length] at sz
  have h : x.geometry.grid.count ≤ x.geometry.grid.count*x.width := Nat.le_mul_of_pos_right _ hw
  change x.geometry.grid.count*(x.width+1)+(native x).description.count ≤ 36*(x.geometry.grid.count*x.width)
  rw [Nat.mul_succ]; omega

private theorem gridBound {z v f m : ℕ} {C a : ℝ} (_hc : 0 ≤ C) (ha : 0 ≤ a)
    (time : (z:ℝ) ≤ C * (m:ℝ) * a) (cost : m ≤ 36*v) (fit : a ≤ f) (pos : 1 ≤ f) :
    max v z + 1 ≤ (⌈C⌉₊*36+1)*(v*f+1) := by
  have small : z ≤ ⌈C⌉₊*36*(v*f) := by
    have h := time.trans (mul_le_mul (mul_le_mul (Nat.le_ceil C)
      (show (m:ℝ) ≤ (36:ℝ)*v by exact_mod_cast cost) (Nat.cast_nonneg _) (by positivity)) fit ha (by positivity))
    rw [show (⌈C⌉₊:ℝ)*(36*v)*f = (⌈C⌉₊:ℝ)*36*(v*f) by ring] at h
    exact_mod_cast h
  have := Nat.le_mul_of_pos_right v pos
  rw [Nat.add_mul,Nat.mul_succ,one_mul]; omega

theorem InterchangeProgram.slotSwap (p : InterchangeProgram) {I : Type} (data : I → SlotSwap.Packet)
    (wide : ∀ i, 0 < (data i).width) :
    BoundedTask (fun i => (data i).volume * PositionSharpRate.opcode p.packetTimeConstant (data i).geometry.wing)
      (fun i => (data i).volume * wingRoom (data i).geometry.wing)
      (SlotSwap.Packet.input ∘ data) (SlotSwap.Packet.output ∘ data) := by
  have run : BoundedTask (fun i => max (data i).volume (p.frames.time (PhysicalWalshCompileRect.native (data i))))
      (fun i => max (data i).volume (p.frames.arena (PhysicalWalshCompileRect.native (data i))))
      (SlotSwap.Packet.input ∘ data) (SlotSwap.Packet.output ∘ data) :=
    ⟨_,PhysicalWalshCompileRect.total data wide p.frames.close⟩
  apply run.bound (⌈p.packetTimeConstant⌉₊*36+1) (⌈p.packetSpaceConstant⌉₊*36+1)
  · intro i
    have hc := p.packetTimeConstant_pos.le
    refine gridBound hc (a := PositionSharpRate.rectangle p.packetTimeConstant (data i).geometry.wing)
      (by unfold PositionSharpRate.rectangle; positivity) ?_ (gridCost _ (wide i)) (Nat.le_ceil _)
      (PositionSharpRate.opcode_positive hc _)
    unfold PositionSharpRate.rectangle
    rw [← mul_assoc]
    exact p.packetTime (PhysicalWalshCompileRect.native (data i))
  · intro i
    exact gridBound p.packetSpaceConstant_nonneg (by positivity) (p.packetSpace (PhysicalWalshCompileRect.native (data i)))
      (gridCost _ (wide i)) ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))) (Nat.succ_pos _)

#print axioms InterchangeProgram.slotSwap
end
end AdaptiveTape.MultiplierWorkDraft
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
