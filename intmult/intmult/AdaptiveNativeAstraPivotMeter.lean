/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotRow

/-! # Uniform linear-in-rank and linear-in-length row budget -/
namespace AdaptiveTape.AstraPivot.Rows.Row
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot.Space
open NativeFieldCommon
noncomputable section
variable (j : Row) {d : ℕ}

theorem unit_pos (j : Row) (d : ℕ) : 0 < j.unitCost d := by unfold unitCost; positivity

theorem unit_le (hd : 2 ≤ d) : j.unitCost 1 ≤ j.unitCost d := by
  unfold unitCost
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem packet_size (hd : 2 ≤ d) : size j.packets ≤ 12 * j.meter d := by
  have hu := unit_pos j d
  have h (c : Packet) (hc : c ∈ j.packets) : size c ≤ 10*j.unitCost d := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact (front_size (j.pass [] i)).trans (Nat.mul_le_mul_left 10 (j.unit_le hd))
  have he := listSize_le h
  rw [show j.packets.length = j.r by simp [packets]] at he
  unfold meter
  refine he.trans ?_
  have h' := Nat.mul_le_mul_left j.r (show 10*j.unitCost d + 1 ≤ 11*j.unitCost d by omega)
  rw [Nat.mul_left_comm j.r 11] at h'
  rw [Nat.succ_mul j.r]; omega

theorem wire_size (hd : 2 ≤ d) : size j.wire ≤ 20 * j.meter d := by
  have hs : size (encode j.seed) ≤ 6*j.unitCost 1 := by
    have h := encode_size j.seed
    simp only [unitCost,pow_one]
    nlinarith
  have hu := j.unit_le hd
  have hv : j.unitCost d ≤ j.meter d := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have := j.unit_pos d
  simp only [wire,size_prod]
  have he := j.packet_size hd
  omega

theorem task : ∃ d : ℕ, 2 ≤ d ∧ BoundedTask (fun j : Row => j.meter d)
    (fun j => j.meter d) (fun j => send j.wire) (fun j => send (encode j.result)) := by
  obtain ⟨d,hd,t⟩ := sum_task
  refine ⟨d,hd,(BoundedTask.of_time t).bound 14 34 ?_ ?_⟩ <;> intro j <;>
    have hp := j.packet_size hd <;> have hw := j.wire_size hd <;>
    have h : j.r*j.unitCost d ≤ j.meter d := Nat.mul_le_mul_right _ (Nat.le_succ _)
  · omega
  · change size j.wire + (j.r*j.unitCost d + size j.packets) + 1 ≤ _
    omega
end
#print axioms task
end AdaptiveTape.AstraPivot.Rows.Row
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
