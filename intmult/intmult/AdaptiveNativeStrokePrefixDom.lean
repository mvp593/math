/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeRank
import AdaptiveNativeStrokeAtlas

/-! # Physical stroke limit is `Dom` in `R = rows m` on physical plans

Extension of `StrokeRank.planJob_dom` (completion-proof chapters 03–04):
for a *selected varying* `StrokeRank.PlanJob` (its own arity `m ≥ 2`,
`f`, bias and moves all varying; nothing is hardcoded), the physical
per-op script limit

  `StrokeScript.limit p k = 22 * width p k + 2 = 22 * card (Axis p k) + 2`

at `p = adaptivePrimeForArity m`, `k = adaptiveLabelRadixExponent p m`
is `Dom` in `R = rows m`.  The proof reuses the exponent estimates of
`.scratch/slim15/domain/AdaptiveNativeStrokeExponents` (reserve exponent
`O((log₂ m)²)`, sharp selected-prime bounds), transported from its
axis-`Job` to `StrokeRank.PlanJob`, and then only the `Dom` algebra
(constant multiple and addition).  It is independent of listing length
and of price/quote: no schedule, listing, cost or tariff hypothesis is
used.  No existing identical result was found (the domain file proves
`card (Axis _ _)` `Dom` for its own axis-indexed `Job`, not the
`22 * card + 2` limit for `PlanJob`). -/

namespace AdaptiveTape.NativeSite.AstraMint.StrokePrefixDom
open NativeSite.AstraMint
open OAI.Computability.NearSquareRoot Interchange
  OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.IntegerMultiplication.Code
open AstraPivot NativeFourier
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

/-- The row count `R = rows m`. -/
abbrev R (m : ℕ) := AdaptiveTape.NativeGood.rows m

/-- Cardinality of the axis space is exactly the Hamming reserve. -/
theorem card_axis (p k : ℕ) :
    Fintype.card (Axis p k) = hammingReserve p k := by
  have e := Fintype.card_congr (axisIndex p k)
  rw [Fintype.card_fin] at e
  exact e

/-- Auxiliary: `clog₂ x ≤ x`. -/
private theorem clog_two_le_self (x : ℕ) : Nat.clog 2 x ≤ x := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
  exact Nat.le_of_lt Nat.lt_two_pow_self

/-- Auxiliary: `2 + t ≤ 2^t` for `2 ≤ t`. -/
private theorem two_add_le_two_pow_self {t : ℕ} (ht : 2 ≤ t) : 2 + t ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    calc 2 + (t + 1) ≤ 2 * (2 + t) := by omega
      _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (t + 1) := by rw [pow_succ]; ring

/-- Reserve exponent at the pinned choice (from `StrokeExponents`). -/
theorem reserve_exponent_le {m : ℕ} (hm : 2 ≤ m) :
    let p := adaptivePrimeForArity m
    let k := adaptiveLabelRadixExponent p m
    let t := Nat.log 2 (2 + m)
    Nat.clog 2 (2 * p - 1) + (2 * p - 1) * k ≤ 256 * t ^ 2 + 298 * t + 4 := by
  intro p k t
  have hp2 : 2 < p := by
    have h := (adaptivePrimeForArity_spec m).1
    omega
  have hp2' : 2 ≤ p := hp2.le
  set L := Nat.log 2 (2 + t) with hL
  have ht2 : 2 ≤ t := by
    dsimp [t]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
    omega
  have hLle : L ≤ t := by
    dsimp [L, t]
    calc Nat.log 2 (2 + Nat.log 2 (2 + m))
        ≤ Nat.log 2 (Nat.log 2 (2 + m) + 2) := by
          apply Nat.log_mono_right
          omega
      _ ≤ Nat.log 2 (2 ^ (Nat.log 2 (2 + m))) := by
          apply Nat.log_mono_right
          have ht2' : 2 ≤ Nat.log 2 (2 + m) := by
            apply Nat.le_log_of_pow_le (by decide : 1 < 2)
            norm_num
            omega
          have := two_add_le_two_pow_self ht2'
          omega
      _ = Nat.log 2 (2 + m) := by rw [Nat.log_pow]; norm_num
  have hp_le : p ≤ 4 * t := by
    simpa [p, t] using adaptivePrimeForArity_le_four_log hm
  have hp3 : p ^ 3 ≤ 216 + 64 * (t / L) := by
    simpa [p, t, L] using adaptivePrimeForArity_cube_bound m
  have hp3L : p ^ 3 * L ≤ 280 * t := by
    calc p ^ 3 * L ≤ (216 + 64 * (t / L)) * L :=
          Nat.mul_le_mul_right L hp3
      _ = 216 * L + 64 * ((t / L) * L) := by ring
      _ ≤ 216 * t + 64 * t :=
          Nat.add_le_add (Nat.mul_le_mul_left 216 hLle)
            (Nat.mul_le_mul_left 64 (Nat.div_mul_le_self t L))
      _ = 280 * t := by ring
  have hp2L : p ^ 2 * L ≤ 140 * t := by
    have h : 2 * (p ^ 2 * L) ≤ p ^ 3 * L := by
      calc 2 * (p ^ 2 * L) ≤ p * (p ^ 2 * L) :=
            Nat.mul_le_mul_right _ hp2'
        _ = p ^ 3 * L := by ring
    omega
  have hp2_le : p ^ 2 ≤ 16 * t ^ 2 := by
    calc p ^ 2 ≤ (4 * t) ^ 2 := Nat.pow_le_pow_left hp_le 2
      _ = 16 * t ^ 2 := by ring
  have hpk : p * k ≤ 128 * t ^ 2 + 145 * t + 2 := by
    have h : p * k ≤ t / p + 2 + p ^ 2 * (L + 8) + p := by
      simpa [p, t, L] using adaptivePrimeForArity_pk_le_secondary_charge hm
    have hdiv : t / p ≤ t := Nat.div_le_self t p
    have hterm : p ^ 2 * (L + 8) ≤ 128 * t ^ 2 + 140 * t := by
      calc p ^ 2 * (L + 8) = p ^ 2 * L + 8 * p ^ 2 := by ring
        _ ≤ 140 * t + 8 * (16 * t ^ 2) := by
            exact Nat.add_le_add hp2L (Nat.mul_le_mul_left 8 hp2_le)
        _ = 128 * t ^ 2 + 140 * t := by ring
    omega
  have hclogp : Nat.clog 2 (2 * p - 1) ≤ 8 * t := by
    refine (clog_two_le_self _).trans ?_
    omega
  have h1 : (2 * p - 1) * k ≤ 2 * (p * k) := by
    calc (2 * p - 1) * k ≤ (2 * p) * k :=
          Nat.mul_le_mul_right k (by omega)
      _ = 2 * (p * k) := by ring
  omega

/-- `card (Axis p k) ≤ 2^(20000·(t+1)²)` at the pinned choice. -/
theorem card_axis_le_two_pow {m : ℕ} (hm : 2 ≤ m) :
    let p := adaptivePrimeForArity m
    let k := adaptiveLabelRadixExponent p m
    let t := Nat.log 2 (2 + m)
    Fintype.card (Axis p k) ≤ 2 ^ (20000 * (t + 1) ^ 2) := by
  intro p k t
  rw [card_axis]
  have hres : hammingReserve p k = (2 * p - 1) * (2 ^ k) ^ (2 * p - 1) := by
    simp [hammingReserve, Word, Fintype.card_fin, Interchange.card_word]
  have h2 : (2 * p - 1) * (2 ^ k) ^ (2 * p - 1) ≤
      2 ^ (Nat.clog 2 (2 * p - 1) + (2 * p - 1) * k) := by
    have h3 : (2 ^ k) ^ (2 * p - 1) ≤ 2 ^ ((2 * p - 1) * k) := by
      calc (2 ^ k) ^ (2 * p - 1) = 2 ^ (k * (2 * p - 1)) := by rw [← pow_mul]
        _ = 2 ^ ((2 * p - 1) * k) := by rw [Nat.mul_comm]
        _ ≤ 2 ^ ((2 * p - 1) * k) := le_rfl
    calc (2 * p - 1) * (2 ^ k) ^ (2 * p - 1)
        ≤ 2 ^ Nat.clog 2 (2 * p - 1) * 2 ^ ((2 * p - 1) * k) :=
          Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) _) h3
      _ = 2 ^ (Nat.clog 2 (2 * p - 1) + (2 * p - 1) * k) := by rw [← pow_add]
  have hexp : Nat.clog 2 (2 * p - 1) + (2 * p - 1) * k ≤
      256 * t ^ 2 + 298 * t + 4 := reserve_exponent_le hm
  refine (hres ▸ h2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have hsq : t ^ 2 ≤ (t + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hlin : t ≤ (t + 1) ^ 2 := by
    calc t ≤ t + 1 := by omega
      _ = (t + 1) ^ 1 := by ring
      _ ≤ (t + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
  have hone : (1 : ℕ) ≤ (t + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  omega

/-- Conversion: `2^(20000·(log₂(2+m)+1)²) ≤ 1·(R m + 1)^30000`. -/
theorem two_pow_le_R {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (20000 * (Nat.log 2 (2 + m) + 1) ^ 2) ≤ 1 * (R m + 1) ^ 30000 := by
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
  have hexp : 20000 * (Nat.log 2 (2 + m) + 1) ^ 2 ≤
      180000 * (Nat.clog 2 m) ^ 2 := by
    have h1 : Nat.log 2 (2 + m) + 1 ≤ Nat.clog 2 m + 2 :=
      Nat.add_le_add_right ht 1
    have h2 : Nat.clog 2 m + 2 ≤ 3 * Nat.clog 2 m := by omega
    calc 20000 * (Nat.log 2 (2 + m) + 1) ^ 2
        ≤ 20000 * (3 * Nat.clog 2 m) ^ 2 :=
          Nat.mul_le_mul_left 20000 (Nat.pow_le_pow_left (h1.trans h2) 2)
      _ = 180000 * (Nat.clog 2 m) ^ 2 := by ring
  calc (2 : ℕ) ^ (20000 * (Nat.log 2 (2 + m) + 1) ^ 2)
      ≤ 2 ^ (180000 * (Nat.clog 2 m) ^ 2) :=
        Nat.pow_le_pow_right (by norm_num) hexp
    _ = (R m) ^ 30000 := by
        show 2 ^ (180000 * (Nat.clog 2 m) ^ 2) =
          (2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m))) ^ 30000
        rw [← pow_mul]
        congr 1
        ring
    _ ≤ 1 * (R m + 1) ^ 30000 := by
        rw [one_mul]
        exact Nat.pow_le_pow_left (by omega) 30000

/-- `card (Axis p k)` at the pinned choice is `Dom` in `R`, over
varying `StrokeRank.PlanJob`s. -/
theorem planJob_card_dom :
    Dom (fun j : StrokeRank.PlanJob => R j.m)
      (fun j : StrokeRank.PlanJob =>
        Fintype.card (Axis (adaptivePrimeForArity j.m)
          (adaptiveLabelRadixExponent (adaptivePrimeForArity j.m) j.m))) := by
  refine ⟨30000, 1, fun j => ?_⟩
  have h := card_axis_le_two_pow (m := j.m) j.hm
  simp only [] at h
  exact h.trans (two_pow_le_R j.hm)

/-- **Physical limit `22 * card (Axis p k) + 2` is `Dom` in `R` over
varying selected `PlanJob`s.**  Independent of listing length and
price: only `Dom` algebra on `planJob_card_dom` is used. -/
theorem planJob_limit_dom :
    Dom (fun j : StrokeRank.PlanJob => R j.m)
      (fun j : StrokeRank.PlanJob =>
        22 * Fintype.card (Axis (adaptivePrimeForArity j.m)
          (adaptiveLabelRadixExponent (adaptivePrimeForArity j.m) j.m)) + 2) :=
  ((Dom.const _ 22).mul planJob_card_dom).add (Dom.const _ 2)

/-- The physical limit function above is exactly
`StrokeScript.limit p k = 22 * width p k + 2` with
`width p k = card (Axis p k)`. -/
theorem planJob_limit_eq (j : StrokeRank.PlanJob) :
    StrokeScript.limit (adaptivePrimeForArity j.m)
        (adaptiveLabelRadixExponent (adaptivePrimeForArity j.m) j.m)
      = 22 * Fintype.card (Axis (adaptivePrimeForArity j.m)
          (adaptiveLabelRadixExponent (adaptivePrimeForArity j.m) j.m)) + 2 := rfl

/-- `StrokeScript.limit` form of `planJob_limit_dom`. -/
theorem planJob_stroke_limit_dom :
    Dom (fun j : StrokeRank.PlanJob => R j.m)
      (fun j : StrokeRank.PlanJob =>
        StrokeScript.limit (adaptivePrimeForArity j.m)
          (adaptiveLabelRadixExponent (adaptivePrimeForArity j.m) j.m)) :=
  planJob_limit_dom.mono (fun j => le_of_eq (planJob_limit_eq j))

#print axioms card_axis
#print axioms reserve_exponent_le
#print axioms card_axis_le_two_pow
#print axioms planJob_card_dom
#print axioms planJob_limit_dom
#print axioms planJob_limit_eq
#print axioms planJob_stroke_limit_dom

end
end AdaptiveTape.NativeSite.AstraMint.StrokePrefixDom
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
