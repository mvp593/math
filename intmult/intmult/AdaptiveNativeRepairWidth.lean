/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathSem
import AdaptiveNativeRepairClose

namespace AdaptiveTape.NativePairLoop.Path

/-- Polynomial (in `clog₂ (m+2)`) versus exponential (`m+2`): for every
fixed degree `d`, `(clog₂ (m+2) + 5)^d` is `O(m+2)`, with an explicit
constant `32 * d! * 2^d`.  This is the width estimate behind the
`Repair.Data.cost` bound `(px.length + 1) * (1 + w + 2)^d` when
`w ≤ clog₂ (px.length + 2) + 2`. -/
theorem exists_pow_clog_add_le (d : ℕ) :
    ∃ K : ℕ, ∀ m : ℕ, (1 + (Nat.clog 2 (m + 2) + 2) + 2) ^ d ≤ K * (m + 2) := by
  refine ⟨32 * (d.factorial * 2 ^ d), fun m => ?_⟩
  set S := m + 2 with hSdef
  set t := Nat.clog 2 S with htdef
  have hS : 1 < S := by omega
  have ht : 0 < t := Nat.clog_pos (by decide) hS
  have hp : 2 ^ (t - 1) < S := Nat.pow_pred_clog_lt_self (by decide) hS
  have h2t4 : 2 ^ (t + 4) ≤ 32 * S := by
    have hexp : t + 4 = (t - 1) + 5 := by omega
    calc
      2 ^ (t + 4) = 32 * 2 ^ (t - 1) := by
        rw [hexp, pow_add]
        simp [Nat.mul_comm]
      _ ≤ 32 * S := Nat.mul_le_mul_left 32 hp.le
  have hpow := AdaptiveTape.pow_le_factorial_mul_two_pow (t + 4) d
  calc
    (1 + (t + 2) + 2) ^ d = ((t + 4) + 1) ^ d := by congr 1; omega
    _ ≤ (d.factorial * 2 ^ d) * 2 ^ (t + 4) := hpow
    _ ≤ (d.factorial * 2 ^ d) * (32 * S) := Nat.mul_le_mul_left _ h2t4
    _ = (32 * (d.factorial * 2 ^ d)) * S := by ac_rfl

/-- The same estimate at the actual `Repair.Data` width:
if `w ≤ clog₂ (px.length + 2) + 2`, then `(1 + w + 2)^d` is linear in
`px.length + 2`. -/
theorem exists_pow_width_le (d : ℕ) :
    ∃ K : ℕ, ∀ a : AdaptiveTape.NativeLabelWire.Repair.Data,
      a.w ≤ Nat.clog 2 (a.px.length + 2) + 2 →
      (1 + a.w + 2) ^ d ≤ K * (a.px.length + 2) := by
  obtain ⟨K, hK⟩ := exists_pow_clog_add_le d
  refine ⟨K, fun a hw => ?_⟩
  exact (Nat.pow_le_pow_left (by omega) d).trans (hK a.px.length)

/-- Consequently `Repair.Data.cost d = (px.length + 1) * (1 + w + 2)^d`
is bounded by `K * (px.length + 2)^2` under the same width hypothesis. -/
theorem exists_repair_cost_le (d : ℕ) :
    ∃ K : ℕ, ∀ a : AdaptiveTape.NativeLabelWire.Repair.Data,
      a.w ≤ Nat.clog 2 (a.px.length + 2) + 2 →
      a.cost d ≤ K * (a.px.length + 2) ^ 2 := by
  obtain ⟨K, hK⟩ := exists_pow_width_le d
  refine ⟨K, fun a hw => ?_⟩
  have h1 : (1 + a.w + 2) ^ d ≤ K * (a.px.length + 2) := hK a hw
  have h2 : a.px.length + 1 ≤ a.px.length + 2 := by omega
  show (a.px.length + 1) * (1 + a.w + 2) ^ d ≤ K * (a.px.length + 2) ^ 2
  calc
    (a.px.length + 1) * (1 + a.w + 2) ^ d
        ≤ (a.px.length + 2) * (K * (a.px.length + 2)) := Nat.mul_le_mul h2 h1
    _ = K * (a.px.length + 2) ^ 2 := by ring

#print axioms exists_pow_clog_add_le
#print axioms exists_pow_width_le
#print axioms exists_repair_cost_le

end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
