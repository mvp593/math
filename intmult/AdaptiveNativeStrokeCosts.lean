/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Pure Nat bound for the RHS template of
`plan_listing_length_le_template` in `AdaptiveNativeStrokeListing`:
with `L` for the label cardinality and `B` for the rectangle-key
cardinality, the nine-term template is at most `2^(600000*(t+1)^2)`.
No project imports; all parameters are universally quantified variables. -/


set_option maxRecDepth 8192
namespace AdaptiveTape.NativeSite.AstraMint.StrokeCosts
open NativeSite.AstraMint

theorem template_rhs_le_pow_two (t L B m rank incidence : Nat)
    (hm : m ≤ 2 ^ (t + 1))
    (hL : L ≤ 2 ^ (64 * t ^ 2 + 3204 * t + 6912))
    (hmr : m * rank ≤ L)
    (hB : B ≤ 2 ^ (500000 * (t + 1) ^ 2))
    (hinc : 1 + incidence ≤ 2 ^ (352 * t ^ 2 + 293 * t + 3)) :
    6 * L + m * L + L * incidence + m * (L * incidence) + 2 * m * B
      + m * (rank * (1 + incidence)) + m * (rank * (1 + incidence))
      + m * (L * incidence) + L * incidence
      ≤ 2 ^ (600000 * (t + 1) ^ 2) := by
  have hS1 : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow 2 (t + 1) (by omega)
  have ht1S : t + 1 ≤ (t + 1) ^ 2 := by
    have h := Nat.pow_le_pow_right (n := t + 1) (show 0 < t + 1 by omega)
      (show 1 ≤ 2 by omega)
    simpa using h
  have htS : t ≤ (t + 1) ^ 2 := Nat.le_trans (by omega) ht1S
  have hsqS : t ^ 2 ≤ (t + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hpow : ∀ {a b : Nat}, a ≤ b → 2 ^ a ≤ 2 ^ b :=
    fun h => Nat.pow_le_pow_right (by omega) h
  have hinc' : incidence ≤ 2 ^ (352 * t ^ 2 + 293 * t + 3) :=
    Nat.le_trans (by omega) hinc
  -- Each of the nine terms is at most `2^(599992*(t+1)^2)`.
  have h1 : 6 * L ≤ 2 ^ (599992 * (t + 1) ^ 2) := by
    calc 6 * L ≤ 2 ^ 3 * 2 ^ (64 * t ^ 2 + 3204 * t + 6912) :=
          Nat.mul_le_mul (by omega) hL
      _ = 2 ^ (3 + (64 * t ^ 2 + 3204 * t + 6912)) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ (599992 * (t + 1) ^ 2) := hpow (by omega)
  have h2 : m * L ≤ 2 ^ (599992 * (t + 1) ^ 2) := by
    calc m * L ≤ 2 ^ (t + 1) * 2 ^ (64 * t ^ 2 + 3204 * t + 6912) :=
          Nat.mul_le_mul hm hL
      _ = 2 ^ ((t + 1) + (64 * t ^ 2 + 3204 * t + 6912)) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ (599992 * (t + 1) ^ 2) := hpow (by omega)
  have h3 : L * incidence ≤ 2 ^ (599992 * (t + 1) ^ 2) := by
    calc L * incidence
        ≤ 2 ^ (64 * t ^ 2 + 3204 * t + 6912) * 2 ^ (352 * t ^ 2 + 293 * t + 3) :=
          Nat.mul_le_mul hL hinc'
      _ = 2 ^ ((64 * t ^ 2 + 3204 * t + 6912) + (352 * t ^ 2 + 293 * t + 3)) := by
          rw [← Nat.pow_add]
      _ ≤ 2 ^ (599992 * (t + 1) ^ 2) := hpow (by omega)
  have h4 : m * (L * incidence) ≤ 2 ^ (599992 * (t + 1) ^ 2) := by
    calc m * (L * incidence)
        ≤ 2 ^ (t + 1) * (2 ^ (64 * t ^ 2 + 3204 * t + 6912)
            * 2 ^ (352 * t ^ 2 + 293 * t + 3)) :=
          Nat.mul_le_mul hm (Nat.mul_le_mul hL hinc')
      _ = 2 ^ ((t + 1) + ((64 * t ^ 2 + 3204 * t + 6912)
            + (352 * t ^ 2 + 293 * t + 3))) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ (599992 * (t + 1) ^ 2) := hpow (by omega)
  have h5 : 2 * m * B ≤ 2 ^ (599992 * (t + 1) ^ 2) := by
    calc 2 * m * B ≤ (2 ^ 1 * 2 ^ (t + 1)) * 2 ^ (500000 * (t + 1) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) hm) hB
      _ = 2 ^ ((1 + (t + 1)) + 500000 * (t + 1) ^ 2) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ (599992 * (t + 1) ^ 2) := hpow (by omega)
  have h6 : m * (rank * (1 + incidence)) ≤ 2 ^ (599992 * (t + 1) ^ 2) := by
    have heq : m * (rank * (1 + incidence)) = (m * rank) * (1 + incidence) :=
      (Nat.mul_assoc m rank (1 + incidence)).symm
    calc m * (rank * (1 + incidence)) = (m * rank) * (1 + incidence) := heq
      _ ≤ L * 2 ^ (352 * t ^ 2 + 293 * t + 3) := Nat.mul_le_mul hmr hinc
      _ ≤ 2 ^ (64 * t ^ 2 + 3204 * t + 6912)
            * 2 ^ (352 * t ^ 2 + 293 * t + 3) :=
          Nat.mul_le_mul hL (Nat.le_refl _)
      _ = 2 ^ ((64 * t ^ 2 + 3204 * t + 6912) + (352 * t ^ 2 + 293 * t + 3)) := by
          rw [← Nat.pow_add]
      _ ≤ 2 ^ (599992 * (t + 1) ^ 2) := hpow (by omega)
  have hsum : 6 * L + m * L + L * incidence + m * (L * incidence) + 2 * m * B
      + m * (rank * (1 + incidence)) + m * (rank * (1 + incidence))
      + m * (L * incidence) + L * incidence
      ≤ 9 * 2 ^ (599992 * (t + 1) ^ 2) := by omega
  calc 6 * L + m * L + L * incidence + m * (L * incidence) + 2 * m * B
        + m * (rank * (1 + incidence)) + m * (rank * (1 + incidence))
        + m * (L * incidence) + L * incidence
      ≤ 9 * 2 ^ (599992 * (t + 1) ^ 2) := hsum
    _ ≤ 16 * 2 ^ (599992 * (t + 1) ^ 2) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ (4 + 599992 * (t + 1) ^ 2) := by
        have : (16 : Nat) = 2 ^ 4 := rfl
        rw [this, ← Nat.pow_add]
    _ ≤ 2 ^ (600000 * (t + 1) ^ 2) := hpow (by omega)

end AdaptiveTape.NativeSite.AstraMint.StrokeCosts

#print axioms AdaptiveTape.NativeSite.AstraMint.StrokeCosts.template_rhs_le_pow_two
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
