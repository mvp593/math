/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshHermite

/-! Native-good tail bound: arbitrary `m ≥ 2` analogue of
`AdaptiveTape.walshExceptionalShifts_card`, with
`d = Nat.clog 2 m`, `v = 6 * d`, `R = 2 ^ (d * v)` and
`radius = Nat.sqrt (m * v) + 1`. -/

namespace AdaptiveTape.NativeGood

/-- The number of compact exceptional shifts is at most `R / m ^ 3`
for every `m ≥ 2`, where `d = Nat.clog 2 m`, `v = 6 * d`,
`R = 2 ^ (d * v)` and the radius is `Nat.sqrt (m * v) + 1`. -/
theorem nativeGood_compactExceptionalShifts_card
    {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 2 ≤ m)
    (hF : Fintype.card F = 2 ^ Nat.clog 2 m)
    (project : F →+ ZMod 2) (hproject : Function.Surjective project)
    (node : Fin m → F) (hnode : Function.Injective node)
    (sign : Fin m → ZMod 2) :
    let d := Nat.clog 2 m
    let v := 6 * d
    let R := 2 ^ (d * v)
    let radius := Nat.sqrt (m * v) + 1
    (AdaptiveTape.compactExceptionalShifts (v := v) project node sign radius).card
      ≤ R / m ^ 3 := by
  intro d v R radius
  have hd_pos : 0 < d := Nat.clog_pos (by norm_num) (by omega)
  have hm_pos : 0 < m := by omega
  have hv_pos : 0 < v := by
    show 0 < 6 * d
    omega
  have hv_even : Even v := by
    refine ⟨3 * d, ?_⟩
    show 6 * d = 3 * d + 3 * d
    ring
  have hr_pos : 0 < radius := Nat.succ_pos _
  have hscale : m * v ≤ radius ^ 2 := by
    show m * v ≤ (Nat.sqrt (m * v) + 1) ^ 2
    exact (Nat.lt_succ_sqrt' (m * v)).le
  have size := AdaptiveTape.compactExceptionalShifts_card (v := v)
    project hproject node hnode sign radius hr_pos hscale hv_pos hv_even
  have hF' : Fintype.card F = 2 ^ d := hF
  rw [hF'] at size
  have hR : (2 ^ d) ^ v = R := by
    show (2 ^ d) ^ v = 2 ^ (d * v)
    rw [← pow_mul]
  rw [hR] at size
  have hm_le : m ≤ 2 ^ d := Nat.le_pow_clog (by norm_num) m
  have hm3_le : m ^ 3 ≤ 2 ^ v := by
    calc
      m ^ 3 ≤ (2 ^ d) ^ 3 := Nat.pow_le_pow_left hm_le 3
      _ = 2 ^ (3 * d) := by rw [← pow_mul, Nat.mul_comm d 3]
      _ ≤ 2 ^ (6 * d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ v := rfl
  apply (Nat.le_div_iff_mul_le (pow_pos hm_pos 3)).mpr
  exact (Nat.mul_le_mul_left _ hm3_le).trans size

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.nativeGood_compactExceptionalShifts_card
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
