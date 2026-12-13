/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePrefixDom
import AdaptiveNativeStrokeRank

/-! # `2^(600000·(t+1)²)` is `Dom` in `R = rows m` on `PlanJob`

For a varying `StrokeRank.PlanJob` (its own arity `m ≥ 2`, slot width
`f`, bias and moves all varying; nothing is hardcoded), with
`t = Nat.log 2 (2 + m)` and `R = rows m = 2^(clog₂ m · 6 · clog₂ m)`,
the function `2^(600000·(t+1)²)` is bounded by a fixed power of
`R + 1`: since `t ≤ clog₂ m + 1` (as in
`StrokePrefixDom.two_pow_le_R`), `t + 1 ≤ 3·clog₂ m`, so
`600000·(t+1)² ≤ 5400000·(clog₂ m)² = 900000 · (6·(clog₂ m)²)`,
the exponent of `R^900000`.  This is the `Dom` conversion of
`StrokeRank`/`StrokePrefixDom` applied at coefficient `600000`
(chapters 03–04; `t = log₂(2+m)` is the frame rate exponent). -/

namespace AdaptiveTape.NativeSite.AstraMint.StrokeLogDom
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication.Code

noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

/-- Conversion at coefficient `600000`: for every `m ≥ 2`,
`2^(600000·(log₂(2+m)+1)²) ≤ 1·(R m + 1)^900000`. -/
theorem two_pow600k_le_R {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (600000 * (Nat.log 2 (2 + m) + 1) ^ 2) ≤
      1 * (StrokeRank.R m + 1) ^ 900000 := by
  have hd : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by decide) hm
  have ht : Nat.log 2 (2 + m) ≤ Nat.clog 2 m + 1 := by
    calc Nat.log 2 (2 + m) ≤ Nat.log 2 (2 ^ (Nat.clog 2 m + 1)) := by
          apply Nat.log_mono_right
          have h1 : m ≤ 2 ^ Nat.clog 2 m :=
            Nat.le_pow_clog (by decide : 1 < 2) m
          have h2 : (2 : ℕ) ≤ 2 ^ Nat.clog 2 m := by
            calc (2 : ℕ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ Nat.clog 2 m :=
                Nat.pow_le_pow_right (by omega) hd
          calc 2 + m ≤ 2 ^ Nat.clog 2 m + 2 ^ Nat.clog 2 m :=
                Nat.add_le_add h2 h1
            _ = 2 ^ (Nat.clog 2 m + 1) := by rw [pow_succ]; ring
      _ = Nat.clog 2 m + 1 := by rw [Nat.log_pow]; norm_num
  have hexp : 600000 * (Nat.log 2 (2 + m) + 1) ^ 2 ≤
      5400000 * (Nat.clog 2 m) ^ 2 := by
    have h1 : Nat.log 2 (2 + m) + 1 ≤ Nat.clog 2 m + 2 :=
      Nat.add_le_add_right ht 1
    have h2 : Nat.clog 2 m + 2 ≤ 3 * Nat.clog 2 m := by omega
    calc 600000 * (Nat.log 2 (2 + m) + 1) ^ 2
        ≤ 600000 * (3 * Nat.clog 2 m) ^ 2 :=
          Nat.mul_le_mul_left 600000 (Nat.pow_le_pow_left (h1.trans h2) 2)
      _ = 5400000 * (Nat.clog 2 m) ^ 2 := by ring
  calc (2 : ℕ) ^ (600000 * (Nat.log 2 (2 + m) + 1) ^ 2)
      ≤ 2 ^ (5400000 * (Nat.clog 2 m) ^ 2) :=
        Nat.pow_le_pow_right (by norm_num) hexp
    _ = (StrokeRank.R m) ^ 900000 := by
        show 2 ^ (5400000 * (Nat.clog 2 m) ^ 2) =
          (2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m))) ^ 900000
        rw [← pow_mul]
        congr 1
        ring
    _ ≤ 1 * (StrokeRank.R m + 1) ^ 900000 := by
        rw [one_mul]
        exact Nat.pow_le_pow_left (by omega) 900000

/-- **Main statement.**  `Dom R (fun j => 2^(600000·(t+1)²))` on
varying `StrokeRank.PlanJob`s, `t = Nat.log 2 (2 + j.m)`. -/
theorem planJob_two_pow_log_dom :
    Dom (fun j : StrokeRank.PlanJob => StrokeRank.R j.m)
      (fun j : StrokeRank.PlanJob =>
        2 ^ (600000 * (Nat.log 2 (2 + j.m) + 1) ^ 2)) := by
  refine ⟨900000, 1, fun j => ?_⟩
  exact two_pow600k_le_R j.hm

#print axioms two_pow600k_le_R
#print axioms planJob_two_pow_log_dom

end
end AdaptiveTape.NativeSite.AstraMint.StrokeLogDom
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
