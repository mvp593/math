/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterchangeCompiler

/-! Expose the opcode layer of the sharp interchange, before restricting the
instruction stream to permutations of bit positions. -/
namespace AdaptiveTape.MultiplierWorkDraft
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space Controlled Controlled.Reflections
open InterchangeROMBinary

theorem InterchangeProgram.dispatch (backend : InterchangeProgram) :
    ∃ c : Cmd, PositionProgram.OpcodeRunsAtRate c
      (PositionSharpRate.opcode backend.packetTimeConstant) := by
  let frames := backend.frames
  let C := backend.packetTimeConstant
  have hC : 0 ≤ C := backend.packetTimeConstant_pos.le
  let F := PositionSharpRate.opcode C
  have pos := PositionSharpRate.opcode_positive hC
  apply PositionProgram.opcodeAtRate_of_rectangle (c := .tie frames.body) pos
    (PositionSharpRate.opcode_mono hC)
  refine ⟨frames.time, ⌈C⌉₊ + 1, command_contract (.tie frames.body) from
    Space.BoundedTask.forget ⟨.tie frames.body, frames.close⟩, fun p => ?_⟩
  have area : 0 < p.rows.count := by
    have good : Strip.Dims.solid (p.P ++ p.G ++ p.B) := fun d hd => (p.admissible d hd).1
    rw [Strip.Dims.solid_cat, Strip.Dims.solid_cat] at good
    have field : 0 < Strip.Dims.room (Adic.field 2 p.n) :=
      Strip.Dims.wide _ (fun d hd => (Loom.ivory (by decide : 2 ≤ 2) d hd).1)
    simp only [Packet.rows, Loom.stock, Loom.Path, Strip.Series.count_cart, Strip.Dims.space]
    exact Nat.mul_pos (Strip.Dims.wide _ good.1.1) (Nat.mul_pos field
      (Nat.mul_pos (Strip.Dims.wide _ good.1.2) (Nat.mul_pos field (Strip.Dims.wide _ good.2))))
  have volume : (packetVolume p : ℝ) ≤ (p.mass 1 : ℝ) := by
    norm_cast
    simp only [packetVolume, AdaptivePacketDirect.volume, Packet.mass, InterchangeROMBinary.charge,
      pow_one, Nat.mul_add, Nat.mul_one]
    have desc := Nat.le_mul_of_pos_left p.description.count area
    omega
  have ceilBound : PositionSharpRate.rectangle C p.n ≤ (F p.n : ℝ) := Nat.le_ceil _
  have realTime : (frames.time p : ℝ) ≤ C * (p.mass 1 : ℝ) * F p.n := by
    calc
      _ ≤ C * (packetVolume p : ℝ) * PositionSharpRate.rectangle C p.n := by
        simpa only [PositionSharpRate.rectangle, PositionSharpRate.penalty, mul_assoc] using backend.packetTime p
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left volume hC) ceilBound
        (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (by positivity)
  have one : (1 : ℝ) ≤ (p.mass 1 : ℝ) * F p.n := by
    have hv : 1 ≤ p.mass 1 :=
      area.trans_le ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right ..))
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hv) (by exact_mod_cast pos p.n)
  have ceil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil _
  have time := add_le_add (realTime.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ceil (Nat.cast_nonneg _)) (Nat.cast_nonneg _))) one
  push_cast
  exact time.trans_eq (by ring)

#print axioms InterchangeProgram.dispatch
end AdaptiveTape.MultiplierWorkDraft
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
