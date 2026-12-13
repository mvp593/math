/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! # Native stroke `EK` exponent bounds (pure Nat)

`EK p k` is the explicit exponent defined at lines 423-424 of
`.scratch/slim17/cap/AdaptiveNativeStrokeOpCount.lean`:

`EK = (2p-1) + p*((2p-1) + (2k + (clog₂(k+1)+k)*(p-1) + k*(2p-1-p)))
      + k*(2p-1)*(2p-1-p)`.

* `ek_le`: for `0 < p`, `EK p k ≤ 32*((k+1)*(2p-1)^2)`, by
  `clog₂(k+1) ≤ k+1 ≤ 2*(k+1)`, `p ≤ 2p-1 ≤ (2p-1)^2`, `p-1 ≤ 2p-1`,
  `2p-1-p ≤ 2p-1`, termwise `Nat.mul_le_mul`, and linear `omega`.
* `ek_le_of_t`: for `2 ≤ p`, `k*(2p-1)^2 ≤ 64t^2+3204t+6912` and
  `p ≤ 4t` imply `EK p k ≤ 500000*(t+1)^2`, by reducing
  `(k+1)*(2p-1)^2 = k*(2p-1)^2 + (2p-1)^2 ≤ (64t^2+3204t+6912) + 64t^2`
  and `t^2, t, 1 ≤ (t+1)^2` under constant multipliers (`omega`).

All parameters `p k t` vary; nothing is hardcoded. -/

namespace AdaptiveTape.NativeSite.AstraMint.NativeStrokeEK
open NativeSite.AstraMint

/-- The stroke key exponent `EK p k`, exactly as at
`.scratch/slim17/cap/AdaptiveNativeStrokeOpCount.lean` lines 423-424. -/
def EK (p k : ℕ) : ℕ :=
  (2 * p - 1) + p * ((2 * p - 1) + (2 * k + (Nat.clog 2 (k + 1) + k) * (p - 1)
    + k * (2 * p - 1 - p))) + k * (2 * p - 1) * (2 * p - 1 - p)

/-- Auxiliary: `clog₂ x ≤ x` (as in the cap file). -/
theorem clog_two_le (x : ℕ) : Nat.clog 2 x ≤ x := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
  exact Nat.le_of_lt Nat.lt_two_pow_self

/-- **`EK p k ≤ 32*((k+1)*(2p-1)^2)` for `0 < p`.** Termwise:
`(2p-1)` and `p*(2p-1)` contribute `1·(k+1)(2p-1)^2` each,
`p*(2k)` and `p*((clog₂(k+1)+k)*(p-1))` contribute `2·` each, and
`p*(k*(2p-1-p))` and `k*(2p-1)*(2p-1-p)` contribute `1·` each:
total `8·(k+1)(2p-1)^2 ≤ 32·(k+1)(2p-1)^2`. -/
theorem ek_le {p k : ℕ} (hp : 0 < p) :
    EK p k ≤ 32 * ((k + 1) * (2 * p - 1) ^ 2) := by
  have hpq : p ≤ 2 * p - 1 := by omega
  have hp1q : p - 1 ≤ 2 * p - 1 := by omega
  have hsubq : 2 * p - 1 - p ≤ 2 * p - 1 := by omega
  have hq1 : 1 ≤ 2 * p - 1 := by omega
  have hclogk2 : Nat.clog 2 (k + 1) + k ≤ 2 * (k + 1) := by
    have h := clog_two_le (k + 1)
    omega
  have hqle : 2 * p - 1 ≤ (2 * p - 1) ^ 2 := by
    calc 2 * p - 1 = (2 * p - 1) * 1 := by ring
      _ ≤ (2 * p - 1) * (2 * p - 1) := Nat.mul_le_mul_left _ hq1
      _ = (2 * p - 1) ^ 2 := by ring
  have hsqle : (2 * p - 1) ^ 2 ≤ (k + 1) * (2 * p - 1) ^ 2 := by
    calc (2 * p - 1) ^ 2 = 1 * (2 * p - 1) ^ 2 := by ring
      _ ≤ (k + 1) * (2 * p - 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have hpq2 : p ≤ (2 * p - 1) ^ 2 := hpq.trans hqle
  -- Termwise bounds, each a product bound times `(k+1)*(2p-1)^2`.
  have hA : 2 * p - 1 ≤ (k + 1) * (2 * p - 1) ^ 2 := hqle.trans hsqle
  have hB : p * (2 * p - 1) ≤ (k + 1) * (2 * p - 1) ^ 2 := by
    calc p * (2 * p - 1) ≤ (2 * p - 1) * (2 * p - 1) :=
          Nat.mul_le_mul_right _ hpq
      _ = (2 * p - 1) ^ 2 := by ring
      _ ≤ (k + 1) * (2 * p - 1) ^ 2 := hsqle
  have hpk : p * k ≤ (k + 1) * (2 * p - 1) ^ 2 := by
    calc p * k ≤ (2 * p - 1) ^ 2 * (k + 1) :=
          Nat.mul_le_mul hpq2 (by omega)
      _ = (k + 1) * (2 * p - 1) ^ 2 := by ring
  have hC : p * (2 * k) ≤ 2 * ((k + 1) * (2 * p - 1) ^ 2) := by
    calc p * (2 * k) = 2 * (p * k) := by ring
      _ ≤ 2 * ((k + 1) * (2 * p - 1) ^ 2) := Nat.mul_le_mul_left 2 hpk
  have hinner : (Nat.clog 2 (k + 1) + k) * (p - 1) ≤ (2 * (k + 1)) * (2 * p - 1) :=
    Nat.mul_le_mul hclogk2 hp1q
  have hD : p * ((Nat.clog 2 (k + 1) + k) * (p - 1))
      ≤ 2 * ((k + 1) * (2 * p - 1) ^ 2) := by
    calc p * ((Nat.clog 2 (k + 1) + k) * (p - 1))
        ≤ (2 * p - 1) * ((2 * (k + 1)) * (2 * p - 1)) :=
          Nat.mul_le_mul hpq hinner
      _ = 2 * ((k + 1) * (2 * p - 1) ^ 2) := by ring
  have hk1 : k * (2 * p - 1 - p) ≤ (k + 1) * (2 * p - 1) :=
    Nat.mul_le_mul (by omega) hsubq
  have hE : p * (k * (2 * p - 1 - p)) ≤ (k + 1) * (2 * p - 1) ^ 2 := by
    calc p * (k * (2 * p - 1 - p)) ≤ (2 * p - 1) * ((k + 1) * (2 * p - 1)) :=
          Nat.mul_le_mul hpq hk1
      _ = (k + 1) * (2 * p - 1) ^ 2 := by ring
  have hF : k * (2 * p - 1) * (2 * p - 1 - p) ≤ (k + 1) * (2 * p - 1) ^ 2 := by
    calc k * (2 * p - 1) * (2 * p - 1 - p)
        = (k * (2 * p - 1)) * (2 * p - 1 - p) := by ring
      _ ≤ ((k + 1) * (2 * p - 1)) * (2 * p - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega : k ≤ k + 1)) hsubq
      _ = (k + 1) * (2 * p - 1) ^ 2 := by ring
  have hexp : EK p k = (2 * p - 1) + p * (2 * p - 1) + p * (2 * k)
      + p * ((Nat.clog 2 (k + 1) + k) * (p - 1)) + p * (k * (2 * p - 1 - p))
      + k * (2 * p - 1) * (2 * p - 1 - p) := by
    unfold EK
    ring
  rw [hexp]
  omega

/-- **Under the `t`-hypotheses, `EK p k ≤ 500000*(t+1)^2`.**
With `2 ≤ p`, `k*(2p-1)^2 ≤ 64t^2+3204t+6912` and `p ≤ 4t`:
`(k+1)*(2p-1)^2 = k*(2p-1)^2 + (2p-1)^2 ≤ (64t^2+3204t+6912) + 64t^2`
since `2p-1 ≤ 8t`; multiplying `ek_le` by `32` and using
`t^2 ≤ (t+1)^2`, `t ≤ (t+1)^2`, `1 ≤ (t+1)^2` linearly gives the bound.
No `nlinarith`. -/
theorem ek_le_of_t {p k t : ℕ} (hp : 2 ≤ p)
    (hpk : k * (2 * p - 1) ^ 2 ≤ 64 * t ^ 2 + 3204 * t + 6912)
    (hpt : p ≤ 4 * t) :
    EK p k ≤ 500000 * (t + 1) ^ 2 := by
  have hqle : 2 * p - 1 ≤ 8 * t := by omega
  have hq2 : (2 * p - 1) ^ 2 ≤ 64 * t ^ 2 := by
    calc (2 * p - 1) ^ 2 ≤ (8 * t) ^ 2 := Nat.pow_le_pow_left hqle 2
      _ = 64 * t ^ 2 := by ring
  have hsplit : (k + 1) * (2 * p - 1) ^ 2
      = k * (2 * p - 1) ^ 2 + (2 * p - 1) ^ 2 := by ring
  have ht2 : t ^ 2 ≤ (t + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hle1 : t + 1 ≤ (t + 1) ^ 2 := by
    calc t + 1 = (t + 1) * 1 := by ring
      _ ≤ (t + 1) * (t + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (t + 1) ^ 2 := by ring
  have ht1 : t ≤ (t + 1) ^ 2 := (by omega : t ≤ t + 1).trans hle1
  have hone : 1 ≤ (t + 1) ^ 2 := (by omega : 1 ≤ t + 1).trans hle1
  calc EK p k ≤ 32 * ((k + 1) * (2 * p - 1) ^ 2) := ek_le (by omega)
    _ = 32 * (k * (2 * p - 1) ^ 2 + (2 * p - 1) ^ 2) := by rw [hsplit]
    _ ≤ 32 * ((64 * t ^ 2 + 3204 * t + 6912) + 64 * t ^ 2) :=
        Nat.mul_le_mul_left 32 (Nat.add_le_add hpk hq2)
    _ ≤ 500000 * (t + 1) ^ 2 := by omega

end AdaptiveTape.NativeSite.AstraMint.NativeStrokeEK

#print axioms AdaptiveTape.NativeSite.AstraMint.NativeStrokeEK.ek_le
#print axioms AdaptiveTape.NativeSite.AstraMint.NativeStrokeEK.ek_le_of_t
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
