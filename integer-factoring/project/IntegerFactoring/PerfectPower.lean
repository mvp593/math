/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.FactoringSchedule

namespace IntegerFactoring

def powerDivisorAt (n bits degree : Nat) : Option Nat :=
  let r := floorRootDigits n degree bits 0
  if 2 ≤ r ∧ r < n ∧ r ^ degree = n then some r else none

/-- On binary input, no exponent of a proper perfect power exceeds the bit length. -/
def perfectPowerDivisor (n : Nat) : Option Nat :=
  let bits := factoringLog n
  (List.range' 2 (bits - 1)).findSome? (powerDivisorAt n bits)

private theorem rootDigits_eq_of_power {n r degree bits : Nat} (hk : 0 < degree)
    (hfits : n < 2 ^ bits) (hn : r ^ degree = n) : floorRootDigits n degree bits 0 = r := by
  have hzero : (0 : Nat) ^ degree ≤ n := by
    rw [Nat.zero_pow hk]
    exact Nat.zero_le _
  have htop : n < (0 + 2 ^ bits) ^ degree := by
    simp only [Nat.zero_add]
    exact Nat.lt_of_lt_of_le hfits (Nat.le_self_pow (Nat.ne_of_gt hk) _)
  obtain ⟨hlo, hhi, _⟩ := floorRootDigits_spec hzero htop
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    have hbad := Nat.pow_lt_pow_left h (Nat.ne_of_gt hk)
    exact (Nat.not_lt_of_ge hlo) (hn ▸ hbad)
  · apply Nat.le_of_not_gt
    intro h
    have hbad := Nat.pow_le_pow_left (Nat.succ_le_of_lt h) degree
    exact (Nat.not_le_of_gt hhi) (hn ▸ hbad)

theorem perfectPowerDivisor_sound {n d : Nat} (h : perfectPowerDivisor n = some d) :
    2 ≤ d ∧ d < n ∧ d ∣ n := by
  obtain ⟨k, hk, he⟩ := List.exists_of_findSome?_eq_some h
  have hk2 : 2 ≤ k := (List.mem_range'_1.mp hk).1
  let r := floorRootDigits n k (factoringLog n) 0
  change (if 2 ≤ r ∧ r < n ∧ r ^ k = n then some r else none) = some d at he
  by_cases hgood : 2 ≤ r ∧ r < n ∧ r ^ k = n
  · have hd : r = d := by simpa [hgood] using he
    have heq : d ^ k = n := hd ▸ hgood.2.2
    refine ⟨hd ▸ hgood.1, hd ▸ hgood.2.1, ?_⟩
    rw [← heq]
    refine ⟨d ^ (k - 1), ?_⟩
    calc
      d ^ k = d ^ (k - 1).succ := congrArg (d ^ ·) (by omega)
      _ = _ := Nat.pow_succ'
  · simp [hgood] at he

theorem perfectPowerDivisor_of_power {n r k : Nat} (hr : 2 ≤ r) (hk : 2 ≤ k) (hn : r ^ k = n) :
    perfectPowerDivisor n ≠ none := by
  have hfits : n < 2 ^ factoringLog n := Nat.lt_log2_self
  have hbound : k < factoringLog n := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mp
    have hle := Nat.pow_le_pow_left hr k
    rw [hn] at hle
    exact Nat.lt_of_le_of_lt hle hfits
  have hmem : k ∈ List.range' 2 (factoringLog n - 1) := List.mem_range'_1.mpr ⟨hk, by omega⟩
  have hroot := rootDigits_eq_of_power (show 0 < k by omega) hfits hn
  have hlt : r < n := by
    simpa only [Nat.pow_one, hn] using (Nat.pow_lt_pow_right (show 1 < r by omega) (show 1 < k by omega))
  intro h
  have he := List.findSome?_eq_none_iff.mp h k hmem
  simp [powerDivisorAt, hroot, hr, hlt, hn] at he

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
