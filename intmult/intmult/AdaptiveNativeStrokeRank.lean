/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTariffPin
import AdaptiveNativeAstraFourierSync
import AdaptiveNativeAstraPivotVolume
import InterchangeAdaptiveTemplate

/-! # Native stroke rank: schedule lengths are `Dom` in `rows m`

The actual emitted schedule of one literal low-rank stage is
`AstraPivot.Pin.schedule hp f (AstraPivot.plan p k a b)`, for arbitrary
bias `a` and moves `b`.  `Pin.schedule_le` charges it by
`Compiles.cap p k * cost quote (plan p k a b)`, and `AstraPivot.conversions`
bounds that cost by the explicit template expression below.  This holds
for every `p, k, f, a, b` (no parameter is fixed).

At the *physical* choice `p = adaptivePrimeForArity m` and
`k = adaptiveLabelRadixExponent p m` (the schedule actually used by the
native frame, cf. chapters 03–04 of the completion proof), every factor
of that template bound is a power of two whose exponent is
`O((log₂ m)²)`: the reserve/launcher exponent, the incidence exponent
`adaptive_label_incidence_bound`, and the label cardinality
`card_label` are all absorbed using the sharp selected-prime estimates
`p³·L ≤ 280t`, `p·k ≤ t/p + 2 + p²(L+8) + p` and
`clog₂(k+1) ≤ L + 12`.  Since `rows m = 2^(6d²)` for `d = clog₂ m`,
the schedule length is bounded by a fixed power of `rows m`, i.e. it is
`Dom` in `rows m` — polynomial in `R = rows m`, not in the packet width.
Multiplying by `Batch.stages ≤ rows m ^ 12`
(`NativeFourier.Batch.stages_bound`, with `largeR m = rows m`) keeps the
same conclusion for a whole batch.  No downstream or `WalshVisit`
imports are used. -/

namespace AdaptiveTape.NativeSite.AstraMint.StrokeRank
open NativeSite.AstraMint
open OAI.Computability.NearSquareRoot Interchange
  OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.InterchangeROMRepair.Sizes
open AstraPivot NativeFourier
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

/-- The row count `R = rows m = 2^(d·6d)`, `d = clog₂ m`. -/
abbrev R (m : ℕ) := AdaptiveTape.NativeGood.rows m

theorem largeR_eq_rows (m : ℕ) : NativeLarge.largeR m = R m := rfl

/-- One physical plan job: arbitrary bias and moves at the actual
selected prime and radix exponent for its own arity `m`. -/
structure PlanJob where
  m : ℕ
  hm : 2 ≤ m
  f : ℕ
  bias : ZMod (adaptivePrimeForArity m) →+ ZMod (adaptivePrimeForArity m)
  moves : Fin m → ZMod (adaptivePrimeForArity m) →+ ZMod (adaptivePrimeForArity m)

/-- One physical batch job: a `Batch` (with its own varying `m`) together
with arbitrary bias and moves at its actual selected prime. -/
structure BatchJob where
  B : NativeFourier.Batch
  f : ℕ
  bias : ZMod (adaptivePrimeForArity B.m) →+ ZMod (adaptivePrimeForArity B.m)
  moves : Fin B.m → ZMod (adaptivePrimeForArity B.m) →+
    ZMod (adaptivePrimeForArity B.m)

/-- Cardinality of the label space: `card (Lbl p k) = ((2^k)^(2p-1))^(2p-1)`. -/
theorem card_lbl (p k : ℕ) :
    Fintype.card (Lbl p k) = ((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1) :=
  Interchange.card_label p (2 ^ k)

/-- **Explicit template bound, all parameters varying.**  For every prime
`p > 2`, radix exponent `k`, slot width `f`, and arbitrary bias/moves
`a, b`, the actual schedule length is at most `cap p k` times the
conversion count of the literal plan. -/
theorem schedule_length_le_template {p k m f : ℕ} [Fact p.Prime] (hp : 2 < p)
    {E : Type} [AddCommGroup E] [Module (ZMod p) E]
    (a : E →+ E) (b : Fin m → E →+ E) :
    (Pin.schedule hp f (plan p k a b)).length ≤
      Compiles.cap p k * (2 * (1 + incidence p k) *
        (Fintype.card (Lbl p k) + m * (hammingLabelMatrix p (2 ^ k)).rank)) :=
  (Pin.schedule_le hp f _).trans
    (Nat.mul_le_mul_left _ (conversions a b p k))

/-- The template bound with `Pin.cap` unfolded to the reserve:
`cap p k ≤ 54 * (hammingReserve p k + 2)`. -/
theorem schedule_length_le_reserve {p k m f : ℕ} [Fact p.Prime] (hp : 2 < p)
    {E : Type} [AddCommGroup E] [Module (ZMod p) E]
    (a : E →+ E) (b : Fin m → E →+ E) :
    (Pin.schedule hp f (plan p k a b)).length ≤
      54 * (hammingReserve p k + 2) * (2 * (1 + incidence p k) *
        (Fintype.card (Lbl p k) + m * (hammingLabelMatrix p (2 ^ k)).rank)) :=
  (schedule_length_le_template hp a b).trans
    (Nat.mul_le_mul_right _ Pin.cap_le)

/-- Auxiliary: `clog₂ x ≤ x`. -/
private theorem clog_two_le (x : ℕ) : Nat.clog 2 x ≤ x := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
  exact Nat.le_of_lt Nat.lt_two_pow_self

/-- Auxiliary: `2 + t ≤ 2^t` for `2 ≤ t`. -/
private theorem two_add_le_two_pow {t : ℕ} (ht : 2 ≤ t) : 2 + t ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    calc 2 + (t + 1) ≤ 2 * (2 + t) := by omega
      _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (t + 1) := by rw [pow_succ]; ring

/-- Product of two powers of two. -/
private theorem mul_two_pow_le {a b A B : ℕ} (ha : a ≤ 2 ^ A) (hb : b ≤ 2 ^ B) :
    a * b ≤ 2 ^ (A + B) := by
  calc a * b ≤ 2 ^ A * 2 ^ B := Nat.mul_le_mul ha hb
    _ = 2 ^ (A + B) := by rw [← pow_add]

local instance instSelPrime (m : ℕ) : Fact (adaptivePrimeForArity m).Prime :=
  ⟨(adaptivePrimeForArity_spec m).2.2⟩

/-- **Physical exponent bound.**  At `p = adaptivePrimeForArity m`,
`k = adaptiveLabelRadixExponent p m`, for arbitrary `f` and arbitrary
bias/moves, the actual schedule length is at most
`2 ^ (20000 * (t+1)^2)` where `t = log₂(2+m)`.  The exponent decomposes
as reserve exponent + incidence exponent + label-cardinality exponent,
each bounded by the sharp selected-prime estimates. -/
theorem schedule_length_le_two_pow {m f : ℕ} (hm : 2 ≤ m)
    {E : Type} [AddCommGroup E] [Module (ZMod (adaptivePrimeForArity m)) E]
    (a : E →+ E) (b : Fin m → E →+ E) :
    let p := adaptivePrimeForArity m
    let k := adaptiveLabelRadixExponent p m
    let t := Nat.log 2 (2 + m)
    (Pin.schedule (show 2 < p from by
      have h := (adaptivePrimeForArity_spec m).1
      omega) f (plan p k a b)).length ≤ 2 ^ (20000 * (t + 1) ^ 2) := by
  intro p k t
  haveI : Fact p.Prime := ⟨(adaptivePrimeForArity_spec m).2.2⟩
  have hp2 : 2 < p := by
    have h := (adaptivePrimeForArity_spec m).1
    omega
  have hp2' : 2 ≤ p := hp2.le
  -- The three template factors, each a power of two.
  have hlen := Pin.adaptive hp2 f a b hm
  dsimp only at hlen
  -- `15 * reserve + 1 ≤ 2^(4 + clog₂(2p-1) + (2p-1)k)`
  have hres : hammingReserve p k = (2 * p - 1) * (2 ^ k) ^ (2 * p - 1) := by
    simp [hammingReserve, Word, Fintype.card_fin, Interchange.card_word]
  have h15 : 15 * hammingReserve p k + 1 ≤
      2 ^ (4 + Nat.clog 2 (2 * p - 1) + (2 * p - 1) * k) := by
    have hrespos : 0 < hammingReserve p k := by
      rw [hres]
      exact Nat.mul_pos (by omega) (pow_pos (by positivity) _)
    have h1 : 15 * hammingReserve p k + 1 ≤ 16 * hammingReserve p k := by omega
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
    calc 15 * hammingReserve p k + 1 ≤ 16 * hammingReserve p k := h1
      _ = 2 ^ 4 * ((2 * p - 1) * (2 ^ k) ^ (2 * p - 1)) := by rw [hres]; norm_num
      _ ≤ 2 ^ 4 * 2 ^ (Nat.clog 2 (2 * p - 1) + (2 * p - 1) * k) :=
          Nat.mul_le_mul_left _ h2
      _ = 2 ^ (4 + (Nat.clog 2 (2 * p - 1) + (2 * p - 1) * k)) := by rw [← pow_add]
      _ = 2 ^ (4 + Nat.clog 2 (2 * p - 1) + (2 * p - 1) * k) := by congr 1; ring
  -- Incidence exponent `EX = (2p-1)(p+1) + pk + p²·clog₂(k+1)`.
  set EX := (2 * p - 1) * (p + 1) + p * k + p ^ 2 * Nat.clog 2 (k + 1) with hEX
  have hinc : 1 + incidence p k ≤ 2 ^ (EX + 1) := by
    have hX : incidence p k ≤
        ((2 * p - 1).choose p) ^ (p + 1) * (2 ^ k) ^ p * (k + 1) ^ (p ^ 2) :=
      adaptive_label_incidence_bound (p := p) (k := k) (Fact.out : p.Prime).pos
    have hchoosePow : ((2 * p - 1).choose p) ^ (p + 1) ≤ 2 ^ ((2 * p - 1) * (p + 1)) := by
      calc _ ≤ (2 ^ (2 * p - 1)) ^ (p + 1) :=
            Nat.pow_le_pow_left (Nat.choose_le_two_pow _ _) _
        _ = 2 ^ ((2 * p - 1) * (p + 1)) := by rw [← pow_mul]
    have hqpow : (2 ^ k) ^ p ≤ 2 ^ (p * k) := by
      calc (2 ^ k) ^ p = 2 ^ (k * p) := by rw [← pow_mul]
        _ = 2 ^ (p * k) := by rw [Nat.mul_comm]
        _ ≤ 2 ^ (p * k) := le_rfl
    have hkpow : (k + 1) ^ (p ^ 2) ≤ 2 ^ (p ^ 2 * Nat.clog 2 (k + 1)) := by
      calc (k + 1) ^ (p ^ 2) ≤ (2 ^ Nat.clog 2 (k + 1)) ^ (p ^ 2) :=
            Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _
        _ = 2 ^ (p ^ 2 * Nat.clog 2 (k + 1)) := by rw [← pow_mul, Nat.mul_comm]
    have hX2 : incidence p k ≤ 2 ^ EX := by
      refine hX.trans ?_
      have := mul_two_pow_le (mul_two_pow_le hchoosePow hqpow) hkpow
      refine this.trans_eq ?_
      rw [hEX]
    calc 1 + incidence p k ≤ 2 ^ EX + 2 ^ EX := by
          exact Nat.add_le_add (Nat.one_le_pow EX 2 (by norm_num)) hX2
      _ = 2 ^ (EX + 1) := by rw [pow_succ]; ring
  -- Label cardinality exponent `k·(2p-1)²`.
  have hcard : Fintype.card (Lbl p k) = 2 ^ (k * (2 * p - 1) ^ 2) := by
    rw [card_lbl]
    calc ((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1)
        = 2 ^ (k * (2 * p - 1) * (2 * p - 1)) := by
          rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ = 2 ^ (k * (2 * p - 1) ^ 2) := by congr 1; ring
  -- Assemble into `2 ^ E1`.
  set E1 := 2 + (4 + Nat.clog 2 (2 * p - 1) + (2 * p - 1) * k) + (EX + 1) +
    k * (2 * p - 1) ^ 2 with hE1
  have hbound : (Pin.schedule hp2 f (plan p k a b)).length ≤ 2 ^ E1 := by
    have h4 : (4 : ℕ) ≤ 2 ^ 2 := by norm_num
    have h := mul_two_pow_le (mul_two_pow_le h4 h15)
      (mul_two_pow_le hinc (le_of_eq hcard))
    have hlen' : (Pin.schedule hp2 f (plan p k a b)).length ≤
        4 * (15 * hammingReserve p k + 1) * (1 + incidence p k) *
          Fintype.card (Lbl p k) := hlen
    refine hlen'.trans ?_
    calc 4 * (15 * hammingReserve p k + 1) * (1 + incidence p k) *
          Fintype.card (Lbl p k)
        = (4 * (15 * hammingReserve p k + 1)) *
          ((1 + incidence p k) * Fintype.card (Lbl p k)) := by ring
      _ ≤ 2 ^ ((2 + (4 + Nat.clog 2 (2 * p - 1) + (2 * p - 1) * k)) +
          ((EX + 1) + k * (2 * p - 1) ^ 2)) := h
      _ = 2 ^ E1 := by congr 1; rw [hE1]; ring
  -- Everything is `O(t²)`: the sharp selected-prime estimates.
  set L := Nat.log 2 (2 + t) with hL
  have ht2 : 2 ≤ t := by
    dsimp [t]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
    omega
  have hL1 : 1 ≤ L := by
    dsimp [L]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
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
          have := two_add_le_two_pow ht2'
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
    have hp' : p ≤ 4 * t := hp_le
    omega
  have hclogk : Nat.clog 2 (k + 1) ≤ L + 12 := by
    simpa [p, t, L] using adaptiveNativeRadixIncidenceLog_le_secondary hm
  have hclogp : Nat.clog 2 (2 * p - 1) ≤ 8 * t := by
    refine (clog_two_le _).trans ?_
    omega
  have hresExp : Nat.clog 2 (2 * p - 1) + (2 * p - 1) * k ≤
      256 * t ^ 2 + 298 * t + 4 := by
    have h1 : (2 * p - 1) * k ≤ 2 * (p * k) := by
      calc (2 * p - 1) * k ≤ (2 * p) * k :=
            Nat.mul_le_mul_right k (by omega)
        _ = 2 * (p * k) := by ring
    omega
  have hEXle : EX ≤ 352 * t ^ 2 + 293 * t + 2 := by
    have h1 : (2 * p - 1) * (p + 1) ≤ 32 * t ^ 2 + 8 * t := by
      calc (2 * p - 1) * (p + 1) ≤ (2 * p) * (p + 1) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 2 * p ^ 2 + 2 * p := by ring
        _ ≤ 32 * t ^ 2 + 8 * t := by omega
    have h2 : p ^ 2 * Nat.clog 2 (k + 1) ≤ 192 * t ^ 2 + 140 * t := by
      calc p ^ 2 * Nat.clog 2 (k + 1) ≤ p ^ 2 * (L + 12) :=
            Nat.mul_le_mul_left _ hclogk
        _ = p ^ 2 * L + 12 * p ^ 2 := by ring
        _ ≤ 140 * t + 192 * t ^ 2 :=
            (Nat.add_le_add hp2L (Nat.mul_le_mul_left 12 hp2_le)).trans
              (le_of_eq (by ring))
        _ ≤ 192 * t ^ 2 + 140 * t := by omega
    rw [hEX]
    omega
  have hcardExp : k * (2 * p - 1) ^ 2 ≤ 64 * t ^ 2 + 3204 * t + 6912 := by
    have hpk' : p * k ≤ t / p + 2 + p ^ 2 * (L + 8) + p := by
      simpa [p, t, L] using adaptivePrimeForArity_pk_le_secondary_charge hm
    have hp3t : p ^ 3 ≤ 216 + 64 * t := by
      refine hp3.trans ?_
      have : 64 * (t / L) ≤ 64 * t :=
        Nat.mul_le_mul_left 64 (Nat.div_le_self t L)
      omega
    have h1 : k * (2 * p - 1) ^ 2 ≤ 4 * (p * (p * k)) := by
      calc k * (2 * p - 1) ^ 2 ≤ k * (2 * p) ^ 2 :=
            Nat.mul_le_mul_left k (Nat.pow_le_pow_left (by omega) 2)
        _ = 4 * (p * (p * k)) := by ring
    have h2 : p * (p * k) ≤ p * (t / p + 2 + p ^ 2 * (L + 8) + p) :=
      Nat.mul_le_mul_left p hpk'
    have h3 : p * (t / p) ≤ t := Nat.mul_div_le t p
    have h4 : p * (p ^ 2 * (L + 8)) = p ^ 3 * L + 8 * p ^ 3 := by ring
    have h5 : 4 * (p * (p * k)) ≤
        4 * t + 8 * p + 4 * (p ^ 3 * L + 8 * p ^ 3) + 4 * p ^ 2 := by
      calc 4 * (p * (p * k)) ≤ 4 * (p * (t / p + 2 + p ^ 2 * (L + 8) + p)) :=
            Nat.mul_le_mul_left 4 h2
        _ = 4 * (p * (t / p)) + 8 * p + 4 * (p * (p ^ 2 * (L + 8))) + 4 * p ^ 2 := by ring
        _ ≤ 4 * t + 8 * p + 4 * (p ^ 3 * L + 8 * p ^ 3) + 4 * p ^ 2 := by
            rw [h4]
            omega
    omega
  have hE1le : E1 ≤ 11387 * (t + 1) ^ 2 := by
    have hsq : t ^ 2 ≤ (t + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hlin : t ≤ (t + 1) ^ 2 := by
      calc t ≤ t + 1 := by omega
        _ = (t + 1) ^ 1 := by ring
        _ ≤ (t + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    have hone : (1 : ℕ) ≤ (t + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    rw [hE1]
    nlinarith [hclogp, hresExp, hEXle, hcardExp, hsq, hlin, hone]
  refine hbound.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  exact hE1le.trans (Nat.mul_le_mul_right _ (by norm_num))

local instance instPlanPrime (m : ℕ) : Fact (adaptivePrimeForArity m).Prime :=
  ⟨(adaptivePrimeForArity_spec m).2.2⟩

/-- **Schedule length is `Dom` in `R = rows m` on physical plans.** -/
theorem planJob_dom :
    Dom (fun j : PlanJob => R j.m)
      (fun j : PlanJob => (Pin.schedule (show 2 < adaptivePrimeForArity j.m from by
        have h := (adaptivePrimeForArity_spec j.m).1
        omega) j.f
        (plan (adaptivePrimeForArity j.m)
          (adaptiveLabelRadixExponent (adaptivePrimeForArity j.m) j.m)
          j.bias j.moves)).length) := by
  refine ⟨30000, 1, fun j => ?_⟩
  haveI : Fact (adaptivePrimeForArity j.m).Prime :=
    ⟨(adaptivePrimeForArity_spec j.m).2.2⟩
  have h := schedule_length_le_two_pow (m := j.m) (f := j.f) j.hm j.bias j.moves
  simp only [] at h
  refine h.trans ?_
  have hd : 1 ≤ Nat.clog 2 j.m := Nat.clog_pos (by decide) j.hm
  have ht : Nat.log 2 (2 + j.m) ≤ Nat.clog 2 j.m + 1 := by
    calc Nat.log 2 (2 + j.m) ≤ Nat.log 2 (2 ^ (Nat.clog 2 j.m + 1)) := by
          apply Nat.log_mono_right
          have h1 : j.m ≤ 2 ^ Nat.clog 2 j.m :=
            Nat.le_pow_clog (by decide : 1 < 2) j.m
          have h2 : (2 : ℕ) ≤ 2 ^ Nat.clog 2 j.m := by
            calc (2 : ℕ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ Nat.clog 2 j.m :=
                Nat.pow_le_pow_right (by omega) hd
          calc 2 + j.m ≤ 2 ^ Nat.clog 2 j.m + 2 ^ Nat.clog 2 j.m :=
                Nat.add_le_add h2 h1
            _ = 2 ^ (Nat.clog 2 j.m + 1) := by rw [pow_succ]; ring
      _ = Nat.clog 2 j.m + 1 := by rw [Nat.log_pow]; norm_num
  have hexp : 20000 * (Nat.log 2 (2 + j.m) + 1) ^ 2 ≤
      180000 * (Nat.clog 2 j.m) ^ 2 := by
    have h1 : Nat.log 2 (2 + j.m) + 1 ≤ Nat.clog 2 j.m + 2 :=
      Nat.add_le_add_right ht 1
    have h2 : Nat.clog 2 j.m + 2 ≤ 3 * Nat.clog 2 j.m := by omega
    calc 20000 * (Nat.log 2 (2 + j.m) + 1) ^ 2
        ≤ 20000 * (3 * Nat.clog 2 j.m) ^ 2 :=
          Nat.mul_le_mul_left 20000 (Nat.pow_le_pow_left (h1.trans h2) 2)
      _ = 180000 * (Nat.clog 2 j.m) ^ 2 := by ring
  calc (2 : ℕ) ^ (20000 * (Nat.log 2 (2 + j.m) + 1) ^ 2)
      ≤ 2 ^ (180000 * (Nat.clog 2 j.m) ^ 2) :=
        Nat.pow_le_pow_right (by norm_num) hexp
    _ = (R j.m) ^ 30000 := by
        show 2 ^ (180000 * (Nat.clog 2 j.m) ^ 2) =
          (2 ^ (Nat.clog 2 j.m * (6 * Nat.clog 2 j.m))) ^ 30000
        rw [← pow_mul]
        congr 1
        ring
    _ ≤ 1 * (R j.m + 1) ^ 30000 := by
        rw [one_mul]
        exact Nat.pow_le_pow_left (by omega) 30000

/-- **Whole-batch form.**  `B.stages` times the schedule length of one
physical stage is `Dom` in `R = rows B.m`, uniformly over all batches
and all bias/moves. -/
theorem batchJob_dom :
    Dom (fun j : BatchJob => R j.B.m)
      (fun j : BatchJob => j.B.stages *
        (Pin.schedule (show 2 < adaptivePrimeForArity j.B.m from by
          have h := (adaptivePrimeForArity_spec j.B.m).1
          omega) j.f
          (plan (adaptivePrimeForArity j.B.m)
            (adaptiveLabelRadixExponent (adaptivePrimeForArity j.B.m) j.B.m)
            j.bias j.moves)).length) := by
  have hstages : Dom (fun j : BatchJob => R j.B.m)
      (fun j : BatchJob => j.B.stages) := by
    refine ⟨12, 1, fun j => ?_⟩
    have h := j.B.stages_bound
    rw [largeR_eq_rows] at h
    calc j.B.stages ≤ j.B.stages * (j.B.m + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ (R j.B.m) ^ 12 := h
      _ ≤ 1 * (R j.B.m + 1) ^ 12 := by
          rw [one_mul]
          exact Nat.pow_le_pow_left (by omega) 12
  have hplan : Dom (fun j : BatchJob => R j.B.m)
      (fun j : BatchJob => (Pin.schedule
        (show 2 < adaptivePrimeForArity j.B.m from by
          have h := (adaptivePrimeForArity_spec j.B.m).1
          omega) j.f
        (plan (adaptivePrimeForArity j.B.m)
          (adaptiveLabelRadixExponent (adaptivePrimeForArity j.B.m) j.B.m)
          j.bias j.moves)).length) :=
    planJob_dom.map (fun j : BatchJob =>
      (⟨j.B.m, j.B.arity, j.f, j.bias, j.moves⟩ : PlanJob))
  exact hstages.mul hplan

#print axioms schedule_length_le_template
#print axioms schedule_length_le_reserve
#print axioms schedule_length_le_two_pow
#print axioms planJob_dom
#print axioms batchJob_dom

end
end AdaptiveTape.NativeSite.AstraMint.StrokeRank
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
