/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeKeyCount
import Mathlib.Data.Nat.Choose.Bounds

namespace AdaptiveTape.StrokeMinor.KeyCap

open OAI.Computability.NearSquareRoot

noncomputable section

set_option maxHeartbeats 800000

/-- Generic cap in base `q`: any exponent `e ≤ 8·h·h` is at most `N^8`
for `N = (q^h)^h`. All of `q, h, e` vary. -/
theorem pow_le_N8 {q h e : ℕ} (hq : 1 ≤ q) (he : e ≤ 8 * (h * h)) :
    q ^ e ≤ ((q ^ h) ^ h) ^ 8 := by
  have hR : ((q ^ h) ^ h) ^ 8 = q ^ (8 * (h * h)) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [hR]
  exact Nat.pow_le_pow_right hq he

/-- `2^h ≤ N` where `q = 2^k`, `M = q^h`, `N = M^h`; `1 ≤ k`, `h` arbitrary. -/
theorem two_pow_h_le_N {h k : ℕ} (hk : 1 ≤ k) :
    2 ^ h ≤ (((2 ^ k) ^ h) ^ h) := by
  have h2q : 2 ≤ 2 ^ k := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  calc 2 ^ h ≤ (2 ^ k) ^ h := Nat.pow_le_pow_left h2q h
    _ ≤ ((2 ^ k) ^ h) ^ h := by
        by_cases hh : h = 0
        · simp [hh]
        · exact le_self_pow (Nat.one_le_pow h _ Nat.one_le_two_pow) hh

/-- `q^(h-p) ≤ N^8`, all parameters varying, `hp : 0 < p`, `1 ≤ h`. -/
theorem q_pow_sub_le_N8 {q h p : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) :
    q ^ (h - p) ≤ ((q ^ h) ^ h) ^ 8 := by
  apply pow_le_N8 hq
  calc h - p ≤ h := Nat.sub_le h p
    _ = 1 * h := by ring
    _ ≤ h * h := Nat.mul_le_mul_right h hh
    _ ≤ 8 * (h * h) := Nat.le_mul_of_pos_left _ (by norm_num)

/-- `M^(h-p) ≤ N^8` for `M = q^h`, all parameters varying, `1 ≤ h`. -/
theorem M_pow_sub_le_N8 {q h p : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) :
    (q ^ h) ^ (h - p) ≤ ((q ^ h) ^ h) ^ 8 := by
  have hexp : (q ^ h) ^ (h - p) = q ^ (h * (h - p)) := by rw [← pow_mul]
  rw [hexp]
  apply pow_le_N8 hq
  calc h * (h - p) ≤ h * h := Nat.mul_le_mul_left h (Nat.sub_le h p)
    _ ≤ 8 * (h * h) := Nat.le_mul_of_pos_left _ (by norm_num)

/-- Letter-key power cap: `(card (LetterRectangles.Key k))^(p-1) ≤ N^8`
for `N = ((2^k)^h)^h`, with `h = 2p-1`, `1 ≤ k`, `0 < p`. -/
theorem card_letterKey_pow_sub_le_N8 {p k : ℕ} (hp : 0 < p) (hk : 1 ≤ k) :
    (Fintype.card (LetterRectangles.Key k)) ^ (p - 1)
      ≤ (((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1)) ^ 8 := by
  set h := 2 * p - 1 with hh
  set q := 2 ^ k with hqdef
  have hh1 : 1 ≤ h := by omega
  have hkq : k ≤ q := Nat.lt_two_pow_self.le
  have hq1 : 1 ≤ q := Nat.one_le_two_pow
  have hcard : Fintype.card (LetterRectangles.Key k) ≤ q * q := by
    calc Fintype.card (LetterRectangles.Key k) ≤ k * 2 ^ k :=
          AdaptiveTape.NativeSite.AstraMint.StrokeOpCount.card_letterKey_le
      _ = k * q := rfl
      _ ≤ q * q := Nat.mul_le_mul_right q hkq
  calc (Fintype.card (LetterRectangles.Key k)) ^ (p - 1)
      ≤ (q * q) ^ (p - 1) := Nat.pow_le_pow_left hcard _
    _ = q ^ (2 * (p - 1)) := by rw [← pow_two, ← pow_mul]
    _ ≤ ((q ^ h) ^ h) ^ 8 := by
        apply pow_le_N8 hq1
        calc 2 * (p - 1) ≤ 2 * h := Nat.mul_le_mul_left 2 (by omega)
          _ ≤ 8 * (h * h) := by
              calc 2 * h = 2 * (1 * h) := by ring
                _ ≤ 2 * (h * h) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right h hh1)
                _ ≤ 8 * (h * h) := Nat.mul_le_mul_right _ (by norm_num)
    _ = (((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1)) ^ 8 := rfl

/-- **Inner stroke-key cap.** For `h = 2p-1`, `1 ≤ k`, `hp : 0 < p`,
`q = 2^k`, `M = q^h`, `N = M^h`:
`(card (FarRectangles.Key h p k hp))^p ≤ N^8`.
Via `StrokeOpCount.card_innerKey_le`, `choose ≤ 2^h`, and `k ≤ q`. -/
theorem card_farKey_pow_le_N8 {p k : ℕ} (hp : 0 < p) (hk : 1 ≤ k) :
    (Fintype.card (FarRectangles.Key (2 * p - 1) p k hp)) ^ p
      ≤ ((((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1))) ^ 8 := by
  set h := 2 * p - 1 with hhdef
  set q := 2 ^ k with hqdef
  have hh1 : 1 ≤ h := by omega
  have hple : p ≤ h := by omega
  have hkq : k ≤ q := Nat.lt_two_pow_self.le
  have hq1 : 1 ≤ q := Nat.one_le_two_pow
  have h2q : 2 ≤ q := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hsub : h - p = p - 1 := by omega
  -- The inner factor `q^2 * (k*q)^(p-1) * q^(h-p)` is at most `q^(h+p)`.
  have hA : q ^ 2 * (k * q) ^ (p - 1) * q ^ (h - p) ≤ q ^ (h + p) := by
    rw [hsub]
    calc q ^ 2 * (k * q) ^ (p - 1) * q ^ (p - 1)
        ≤ q ^ 2 * (q * q) ^ (p - 1) * q ^ (p - 1) := by
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right q hkq) _)
      _ = q ^ (h + p) := by
          have e1 : (q * q) ^ (p - 1) = q ^ (2 * (p - 1)) := by
            rw [← pow_two, ← pow_mul]
          rw [e1, ← pow_add, ← pow_add]
          congr 1
          omega
  -- Hence the far key itself is at most `2^h * q^(h+p)`.
  have hFar : Fintype.card (FarRectangles.Key h p k hp) ≤ 2 ^ h * q ^ (h + p) := by
    have hinner := AdaptiveTape.NativeSite.AstraMint.StrokeOpCount.card_innerKey_le
      (p := p) (k := k) hp
    have hchoose : h.choose p ≤ 2 ^ h := Nat.choose_le_two_pow h p
    calc Fintype.card (FarRectangles.Key h p k hp)
        ≤ h.choose p * (q ^ 2 * (k * q) ^ (p - 1) * q ^ (h - p)) := hinner
      _ ≤ 2 ^ h * q ^ (h + p) := Nat.mul_le_mul hchoose hA
  -- Raise to `p` and absorb into `q^(8·h·h) = N^8`.
  calc (Fintype.card (FarRectangles.Key h p k hp)) ^ p
      ≤ (2 ^ h * q ^ (h + p)) ^ p := Nat.pow_le_pow_left hFar p
    _ = (2 ^ h) ^ p * (q ^ (h + p)) ^ p := mul_pow _ _ _
    _ ≤ (q ^ h) ^ p * (q ^ (h + p)) ^ p :=
        Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (Nat.pow_le_pow_left h2q h) p)
    _ = q ^ (h * p + (h + p) * p) := by
        have e1 : (q ^ h) ^ p = q ^ (h * p) := by rw [← pow_mul]
        have e2 : (q ^ (h + p)) ^ p = q ^ ((h + p) * p) := by rw [← pow_mul]
        rw [e1, e2, ← pow_add]
    _ ≤ ((q ^ h) ^ h) ^ 8 := by
        apply pow_le_N8 hq1
        calc h * p + (h + p) * p ≤ h * h + (h + h) * h := by
              apply Nat.add_le_add
              · exact Nat.mul_le_mul_left h hple
              · exact Nat.mul_le_mul (Nat.add_le_add_left hple h) hple
          _ = 3 * (h * h) := by ring
          _ ≤ 8 * (h * h) := Nat.mul_le_mul_right _ (by norm_num)
    _ = ((((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1))) ^ 8 := rfl

/-- Combined package: the three caps above in the `2^k`-based form. -/
theorem strokeKeyCaps {p k : ℕ} (hp : 0 < p) (hk : 1 ≤ k) :
    (Fintype.card (FarRectangles.Key (2 * p - 1) p k hp)) ^ p
        ≤ ((((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1))) ^ 8
      ∧ 2 ^ (2 * p - 1) ≤ (((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1))
      ∧ (Fintype.card (LetterRectangles.Key k)) ^ (p - 1)
        ≤ ((((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1))) ^ 8
      ∧ (2 ^ k) ^ ((2 * p - 1) - p)
        ≤ ((((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1))) ^ 8
      ∧ ((2 ^ k) ^ (2 * p - 1)) ^ ((2 * p - 1) - p)
        ≤ ((((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1))) ^ 8 :=
  ⟨card_farKey_pow_le_N8 hp hk,
   two_pow_h_le_N hk,
   card_letterKey_pow_sub_le_N8 hp hk,
   q_pow_sub_le_N8 Nat.one_le_two_pow (by omega),
   M_pow_sub_le_N8 Nat.one_le_two_pow (by omega)⟩

#print axioms pow_le_N8
#print axioms two_pow_h_le_N
#print axioms q_pow_sub_le_N8
#print axioms M_pow_sub_le_N8
#print axioms card_letterKey_pow_sub_le_N8
#print axioms card_farKey_pow_le_N8
#print axioms strokeKeyCaps

end

end AdaptiveTape.StrokeMinor.KeyCap
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
