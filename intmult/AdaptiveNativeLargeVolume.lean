/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeEntry
import AdaptiveNativeShiftFigure

namespace AdaptiveTape.NativeLarge

open Filter
open OAI.Computability.NearSquareRoot.AdaptiveTape

/-- **Large-volume fit.** For every fixed `parameter ≥ 40000`, eventually
in `n`,

`stageReserve parameter n + interchangeArity parameter n
  + stageReserve parameter n ≤ n / 2`.

Proof: above `2 ^ 200010` the wide guard
(`AdaptiveTape.NativeWideGuard.wideGuard_of_large`, reached through
`AdaptiveNativeEntry` / `AdaptiveNativeFragmentGuard`) gives
`S + (2 + m) ^ 100000 ≤ n` where `S` is the reserve/arity/reserve sum and
`m = interchangeArity parameter n`. The polynomial reserve bound
`stageReserve_poly_arity` (`stageReserve ≤ 8 * (2 + m) ^ 2301`) and
`m ≤ 2 + m` give `S ≤ 3 * (2 + m) ^ 2304 ≤ (2 + m) ^ 2307
≤ (2 + m) ^ 100000`, hence `2 * S ≤ S + (2 + m) ^ 100000 ≤ n`, i.e.
`S ≤ n / 2`. No gate hypothesis is assumed. -/
theorem stageReserve_add_interchangeArity_add_stageReserve_le_half_eventually
    {parameter : ℕ} (hpar : 40000 ≤ parameter) :
    ∀ᶠ n : ℕ in atTop,
      stageReserve parameter n + _root_.AdaptiveTape.interchangeArity parameter n +
        stageReserve parameter n ≤ n / 2 := by
  filter_upwards [ eventually_ge_atTop (2 ^ 200010) ] with n hn
  set m := _root_.AdaptiveTape.interchangeArity parameter n with hmdef
  -- `m ≥ 2`, since `m = 1 + 2 ^ e` definitionally.
  have hm2 : 2 ≤ m := by
    show 2 ≤ 1 + 2 ^ interchangeExponent parameter n
    have hpos : (1 : ℕ) ≤ 2 ^ interchangeExponent parameter n :=
      Nat.one_le_two_pow
    omega
  -- Wide guard: `S + (2 + m) ^ 100000 ≤ n`.
  have hwide := AdaptiveTape.NativeWideGuard.wideGuard_of_large
    (parameter := parameter) (w := n) hpar hn
  rw [← hmdef] at hwide
  -- Reserve bound: `stageReserve ≤ (2 + m) ^ 2304` and `m ≤ (2 + m) ^ 2304`.
  have hres : stageReserve parameter n ≤ (2 + m) ^ 2304 := by
    have h0 := stageReserve_poly_arity parameter n
    have hstage : stageArity parameter n = m := rfl
    rw [hstage] at h0
    have h8 : (8 : ℕ) ≤ (2 + m) ^ 3 := by
      calc (8 : ℕ) = 2 ^ 3 := by norm_num
        _ ≤ (2 + m) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc stageReserve parameter n ≤ 8 * (2 + m) ^ 2301 := h0
      _ ≤ (2 + m) ^ 3 * (2 + m) ^ 2301 :=
          Nat.mul_le_mul_right _ h8
      _ = (2 + m) ^ (3 + 2301) := (pow_add _ _ _).symm
  have hmle : m ≤ (2 + m) ^ 2304 := by
    calc m ≤ 2 + m := by omega
      _ = (2 + m) ^ 1 := (pow_one _).symm
      _ ≤ (2 + m) ^ 2304 :=
          Nat.pow_le_pow_right (by omega) (by norm_num)
  -- Hence `S ≤ 3 * (2 + m) ^ 2304 ≤ (2 + m) ^ 2307 ≤ (2 + m) ^ 100000`,
  -- so `2 * S ≤ S + (2 + m) ^ 100000 ≤ n`.
  have hS : stageReserve parameter n + m + stageReserve parameter n ≤
      (2 + m) ^ 100000 := by
    have h3 : (3 : ℕ) ≤ (2 + m) ^ 3 := by
      calc (3 : ℕ) ≤ 2 ^ 3 := by norm_num
        _ ≤ (2 + m) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2307 : (2 + m) ^ 2307 ≤ (2 + m) ^ 100000 :=
      Nat.pow_le_pow_right (by omega) (by norm_num)
    calc stageReserve parameter n + m + stageReserve parameter n
        ≤ 3 * (2 + m) ^ 2304 := by omega
      _ ≤ (2 + m) ^ 3 * (2 + m) ^ 2304 := Nat.mul_le_mul_right _ h3
      _ = (2 + m) ^ 2307 := by rw [← pow_add]
      _ ≤ (2 + m) ^ 100000 := h2307
  have h2 : 2 * (stageReserve parameter n + m + stageReserve parameter n) ≤ n := by
    omega
  omega

#print axioms stageReserve_add_interchangeArity_add_stageReserve_le_half_eventually

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
