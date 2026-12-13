/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptivePacketDirect
import AdaptiveSharperLedger
import AdaptiveWidth
import InterchangeAdaptiveTemplate
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Quantitative child-ledger and rate bounds for `NativePacketStep`

This file defines a clean ledger-summary structure (`AdaptiveStepLedger`) capturing
the concrete emitted child-packet list (`mainCalls p ++ reserveCalls p ++ edgeCalls p`)
and local frame costs (`work p`, `cells p`, `stack p`) above the width cutoff, and
proves all five quantitative fields (`smaller`, `drop`, `charge`, `inflate`, `prices`)
required by `NativePacketStep` in `AdaptiveInterchangeWorkDraft.lean`.
-/

namespace AdaptiveTape.InterchangeStepLedger

open scoped BigOperators
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptiveTape

noncomputable section

/-- Packet volume, definitionally matching `AdaptiveInterchangeWorkDraft.packetVolume`. -/
abbrev packetVolume (p : Packet) : ℕ := AdaptivePacketDirect.volume p

/-- Logarithmic width rank, definitionally matching `AdaptiveInterchangeWorkDraft.packetLogWidth`. -/
noncomputable def packetLogWidth (p : Packet) : ℝ := max 1 (Real.log (2 + p.n))

/-- Width-normalized packet scale, definitionally matching `AdaptiveInterchangeWorkDraft.packetScale`. -/
noncomputable def packetScale (p : Packet) : ℝ := (packetVolume p : ℝ) * Real.sqrt (2 + p.n)

/-- Exact quantitative fields of `NativePacketStep` (`AdaptiveInterchangeWorkDraft.lean:1483,1493-1509`). -/
structure AdaptiveStepRates where
  cutoff : ℕ
  calls : Packet → List Packet
  work : Packet → ℕ
  cells : Packet → ℕ
  stack : Packet → ℕ
  smaller : ∀ p, cutoff < p.n → ∀ q ∈ calls p, q.n < p.n
  descent : ℝ
  excess : ℝ
  growth : ℝ
  ordinary : ℝ
  descent_pos : 0 < descent
  excess_nonneg : 0 ≤ excess
  growth_nonneg : 0 ≤ growth
  ordinary_nonneg : 0 ≤ ordinary
  drop : ∀ p, cutoff < p.n → ∀ q ∈ calls p,
    descent * Real.sqrt (packetLogWidth p) ≤ packetLogWidth p - packetLogWidth q
  charge : ∀ p, cutoff < p.n → ((calls p).map packetScale).sum ≤
    Real.exp (excess * adaptiveSharpOneFrameProfile (packetLogWidth p)) * packetScale p
  inflate : ∀ p, cutoff < p.n → ∀ q ∈ calls p, (packetVolume q : ℝ) ≤ (packetVolume p : ℝ) *
    Real.exp (growth * Real.log (2 + packetLogWidth p))
  prices : ∀ p, cutoff < p.n → ((max (work p) (max (cells p) (stack p)) : ℕ) : ℝ) ≤
    ordinary * (packetVolume p : ℝ) * Real.exp ((1 / 24 : ℝ) * packetLogWidth p)

/-! ## Basic packet volume and log-width lemmas -/

theorem packetVolume_pos (p : Packet) : 1 ≤ packetVolume p := by
  change 1 ≤ p.rows.count * (p.w + 1) + p.description.count
  have := p.description.count_pos
  omega

theorem packetVolume_add_one_le (p : Packet) : packetVolume p + 1 ≤ 2 * packetVolume p := by
  have := packetVolume_pos p
  omega

theorem packetVolume_real_ge_one (p : Packet) : (1 : ℝ) ≤ (packetVolume p : ℝ) := by
  exact_mod_cast packetVolume_pos p

theorem packetLogWidth_ge_one (p : Packet) : 1 ≤ packetLogWidth p :=
  le_max_left _ _

theorem packetLogWidth_eq_log {p : Packet} (hpos : 0 < p.n) :
    packetLogWidth p = Real.log (2 + p.n) := by
  have lower : (3 : ℝ) ≤ 2 + (p.n : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 + p.n)
  have one : (1 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  exact max_eq_right (one.trans (Real.log_le_log (by norm_num) lower))

theorem packetLogWidth_le_log_max_one (p : Packet) :
    packetLogWidth p ≤ Real.log (2 + (max 1 p.n : ℕ)) := by
  by_cases hpos : 0 < p.n
  · rw [packetLogWidth_eq_log hpos]
    have hmax : max 1 p.n = p.n := max_eq_right hpos
    rw [hmax]
  · have hzero : p.n = 0 := Nat.eq_zero_of_not_pos hpos
    have hmax : max 1 p.n = 1 := by omega
    rw [hmax]
    unfold packetLogWidth
    rw [hzero]
    have hlog2 : Real.log (2 + (0 : ℕ)) ≤ 1 := by
      have := Real.log_two_lt_d9
      norm_num at this ⊢
      linarith
    have hlog3 : (1 : ℝ) ≤ Real.log (2 + (1 : ℕ)) := by
      have := Real.log_three_gt_d9
      norm_num at this ⊢
      linarith
    exact max_le hlog3 (hlog2.trans hlog3)

/-! ## Cutoff, arity, and profile inequalities -/

/-- Minimal width cutoff ensuring `(5 * 2^parameter)^2 ≤ Nat.log 2 (2 + n)`. -/
def adaptiveCutoffAt (parameter : ℕ) : ℕ :=
  2 ^ ((5 * 2 ^ parameter) ^ 2)

theorem cutoff_log_of_gt {parameter cutoff n : ℕ}
    (hcut : adaptiveCutoffAt parameter ≤ cutoff + 1) (hn : cutoff < n) :
    (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + n) := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  unfold adaptiveCutoffAt at hcut
  omega

theorem interchangeExponent_pos_of_cutoff {parameter n : ℕ}
    (hcut : (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + n)) :
    0 < interchangeExponent parameter n := by
  have h5 := interchangeExponent_ge_five hcut
  omega

theorem interchangeArity_ge_two_of_cutoff {parameter n : ℕ}
    (hcut : (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + n)) :
    2 ≤ interchangeArity parameter n := by
  have h5 := interchangeExponent_ge_five hcut
  unfold interchangeArity
  have hpow : 1 ≤ 2 ^ interchangeExponent parameter n := Nat.one_le_pow _ 2 (by decide)
  omega

theorem interchangeArity_ge_three_of_cutoff {parameter n : ℕ}
    (hcut : (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + n)) :
    3 ≤ interchangeArity parameter n := by
  have h5 := interchangeExponent_ge_five hcut
  unfold interchangeArity
  have hpow : 2 ^ 5 ≤ 2 ^ interchangeExponent parameter n :=
    Nat.pow_le_pow_right (by decide : 0 < 2) h5
  omega

theorem interchangeArity_le_width_of_cutoff {parameter n : ℕ}
    (hcut : (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + n)) :
    interchangeArity parameter n ≤ n := by
  let e := interchangeExponent parameter n
  let L := Nat.log 2 (2 + n)
  have he5 : 5 ≤ e := interchangeExponent_ge_five hcut
  have hsq : (2 ^ parameter * e) ^ 2 ≤ L := (interchangeExponent_squared_bounds parameter n).1
  have h1 : 1 ≤ 2 ^ parameter := Nat.one_le_pow _ 2 (by decide)
  have he_le : e ≤ 2 ^ parameter * e := Nat.le_mul_of_pos_left e (by omega)
  have he2 : e ^ 2 ≤ L := (Nat.pow_le_pow_left he_le 2).trans hsq
  have he_add : e + 2 ≤ L := by nlinarith
  have hpow : 2 ^ (e + 2) ≤ 2 + n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) he_add).trans (Nat.pow_log_le_self 2 (by omega))
  have h2e : 32 ≤ 2 ^ e := by
    have : 2 ^ 5 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he5
    omega
  have h4 : 2 ^ (e + 2) = 4 * 2 ^ e := by ring
  unfold interchangeArity
  change 1 + 2 ^ e ≤ n
  omega

theorem width_pos_of_cutoff {parameter n : ℕ}
    (hcut : (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + n)) :
    0 < n := by
  have hm2 := interchangeArity_ge_two_of_cutoff hcut
  have hmn := interchangeArity_le_width_of_cutoff hcut
  omega

theorem logWidth_ge_three_of_cutoff {parameter n : ℕ}
    (hcut : (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + n)) :
    (3 : ℝ) ≤ Real.log (2 + (n : ℝ)) := by
  let L := Nat.log 2 (2 + n)
  have h25 : 25 ≤ L := by
    have h1 : 1 ≤ 2 ^ parameter := Nat.one_le_pow _ 2 (by decide)
    have h5 : 25 ≤ (5 * 2 ^ parameter) ^ 2 := by nlinarith
    exact h5.trans hcut
  have hpow : (2 : ℝ) ^ L ≤ 2 + (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 + n ≠ 0)
  have hlog : (L : ℝ) * Real.log 2 ≤ Real.log (2 + (n : ℝ)) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ L) hpow
    rwa [Real.log_pow] at h
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hL : (25 : ℝ) ≤ (L : ℝ) := by exact_mod_cast h25
  nlinarith

theorem adaptiveSharpOneFrameProfile_ge_one {y : ℝ} (hy : 3 ≤ y) :
    1 ≤ adaptiveSharpOneFrameProfile y := by
  have hy1 : 1 ≤ y := by linarith
  have hlogy1 : 1 ≤ Real.log y := by
    have h3 : (1 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
    exact h3.trans (Real.log_le_log (by norm_num) hy)
  unfold adaptiveSharpOneFrameProfile
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hy1 (by norm_num))
    (Real.one_le_rpow hlogy1 (by norm_num))

theorem log_add_two_le_four_profile {y : ℝ} (hy : 3 ≤ y) :
    Real.log (2 + y) ≤ 4 * adaptiveSharpOneFrameProfile y := by
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have h2y : 2 + y ≤ y ^ 2 := by nlinarith
  have hlog_add : Real.log (2 + y) ≤ 2 * Real.log y := by
    have h := Real.log_le_log (by linarith) h2y
    simpa [Real.log_pow] using h
  have hlog_sqrt : Real.log y ≤ 2 * Real.sqrt y := by
    have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log (Real.sqrt y) = Real.log y / 2 := Real.log_sqrt hy0.le
    linarith
  have hpow23 : (Real.log y) ^ (2 / 3 : ℝ) ≤ 2 * y ^ (1 / 3 : ℝ) := by
    have h1 : (Real.log y) ^ (2 / 3 : ℝ) ≤ (2 * Real.sqrt y) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow hlogy0 hlog_sqrt (by norm_num)
    have h2 : (2 * Real.sqrt y) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) * y ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg y), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hy0.le]
      norm_num
    have h2le : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (2 / 3 : ℝ) ≤ 1)
    calc
      (Real.log y) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * y ^ (1 / 3 : ℝ) := h1.trans_eq h2
      _ ≤ 2 * y ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hy0.le _)
  have hlog_le_prof : Real.log y ≤ 2 * adaptiveSharpOneFrameProfile y := by
    by_cases hly : Real.log y = 0
    · rw [hly]
      unfold adaptiveSharpOneFrameProfile
      positivity
    · have hly_pos : 0 < Real.log y := lt_of_le_of_ne hlogy0 (Ne.symm hly)
      have hsplit : Real.log y = (Real.log y) ^ (2 / 3 : ℝ) * (Real.log y) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hly_pos]
        norm_num
      rw [hsplit]
      unfold adaptiveSharpOneFrameProfile
      have := mul_le_mul_of_nonneg_right hpow23 (Real.rpow_nonneg hlogy0 (1 / 3 : ℝ))
      linarith
  linarith

/-! ## Width contraction helpers (`smaller` and `drop`) -/

theorem child_mul_arity_le_of_slot {parameter width fragment reserve child : ℕ}
    (hchild : child ≤ (width - fragment) / (reserve + interchangeArity parameter width + reserve)) :
    child * interchangeArity parameter width ≤ width := by
  let m := interchangeArity parameter width
  let d := reserve + m + reserve
  have hm : m ≤ d := by dsimp [d]; omega
  calc
    child * m ≤ child * d := Nat.mul_le_mul_left child hm
    _ ≤ ((width - fragment) / d) * d := Nat.mul_le_mul_right d hchild
    _ ≤ width - fragment := Nat.div_mul_le_self (width - fragment) d
    _ ≤ width := Nat.sub_le width fragment

theorem child_mul_arity_le_of_le_one {parameter width child : ℕ}
    (hcut : (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + width))
    (hchild : child ≤ 1) :
    child * interchangeArity parameter width ≤ width := by
  have hm := interchangeArity_le_width_of_cutoff hcut
  calc
    child * interchangeArity parameter width ≤ 1 * interchangeArity parameter width :=
      Nat.mul_le_mul_right _ hchild
    _ = interchangeArity parameter width := Nat.one_mul _
    _ ≤ width := hm

theorem packet_width_lt_of_contract {p q : Packet} {parameter : ℕ}
    (hcut : (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + p.n))
    (hcontract : q.n * interchangeArity parameter p.n ≤ p.n) :
    q.n < p.n := by
  have hm2 := interchangeArity_ge_two_of_cutoff hcut
  have hpos := width_pos_of_cutoff hcut
  have h2 : q.n * 2 ≤ p.n := (Nat.mul_le_mul_left q.n hm2).trans hcontract
  omega

/-- Descent constant for shift `parameter`. -/
noncomputable def descentRate (parameter : ℕ) : ℝ :=
  Real.sqrt (Real.log 2) / (2 * (2 : ℝ) ^ parameter)

theorem descentRate_pos (parameter : ℕ) : 0 < descentRate parameter := by
  unfold descentRate
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- Logarithmic width drop for any contracted child packet, including `q.n = 0`. -/
theorem packetLogWidth_drop_of_contract {p q : Packet} {parameter : ℕ}
    (hcut : (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + p.n))
    (hcontract : q.n * interchangeArity parameter p.n ≤ p.n) :
    descentRate parameter * Real.sqrt (packetLogWidth p) ≤
      packetLogWidth p - packetLogWidth q := by
  have hpos := width_pos_of_cutoff hcut
  rw [packetLogWidth_eq_log hpos]
  have hchildMax : max 1 q.n * interchangeArity parameter p.n ≤ p.n := by
    by_cases hq : q.n ≤ 1
    · have hmax : max 1 q.n = 1 := max_eq_left hq
      rw [hmax]
      simpa using interchangeArity_le_width_of_cutoff hcut
    · have hmax : max 1 q.n = q.n := max_eq_right (by omega)
      rw [hmax]
      exact hcontract
  have hdrop := interchangeArity_log_drop hcut hchildMax
  have hqle := packetLogWidth_le_log_max_one q
  unfold descentRate
  linarith

/-! ## Normalized child-scale charge helpers (`charge`) -/

private theorem list_sum_eq_fin_get {α : Type} (f : α → ℝ) (xs : List α) :
    (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change f x + (xs.map f).sum = ∑ i : Fin (xs.length + 1), f ((x :: xs).get i)
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero]
    exact congrArg (fun z : ℝ => f x + z) ih

/-- Explicit one-frame selector coefficient at shift `parameter`. -/
noncomputable def selectorCoeff (parameter : ℕ) : ℝ :=
  30000 * (4 : ℝ) ^ (2 / 3 : ℝ) * (12 : ℝ) ^ (1 / 3 : ℝ) *
    (2 / (2 : ℝ) ^ parameter) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ)

theorem selectorCoeff_nonneg (parameter : ℕ) : 0 ≤ selectorCoeff parameter := by
  unfold selectorCoeff
  positivity

/-- Convert an aggregate child packet-volume bound (relative to `adaptiveNativeLedgerTheta`,
with optional constant multiplier `volumeMul ≥ 1` and polynomial log-width factor
`(2 + packetLogWidth p) ^ wordDeg`) into the sharp `NativePacketStep.charge` inequality. -/
theorem packetScale_sum_le_of_volume_sum {p : Packet} {children : List Packet}
    {parameter wordDeg : ℕ} {volumeMul : ℝ}
    (hparam : 1 ≤ parameter)
    (hcut : (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + p.n))
    (hvmul : 1 ≤ volumeMul)
    (hcontract : ∀ q ∈ children, q.n * interchangeArity parameter p.n ≤ p.n)
    (hvol : (children.map (fun q => (packetVolume q : ℝ))).sum ≤
      (volumeMul * (2 + packetLogWidth p) ^ wordDeg *
        adaptiveNativeLedgerTheta
          (adaptivePrimeForArity (interchangeArity parameter p.n))
          (interchangeArity parameter p.n)) *
        (packetVolume p : ℝ)) :
    (children.map packetScale).sum ≤
      Real.exp ((Real.log volumeMul + 4 * (wordDeg : ℝ) + selectorCoeff parameter) *
        adaptiveSharpOneFrameProfile (packetLogWidth p)) * packetScale p := by
  let m := interchangeArity parameter p.n
  let prime := adaptivePrimeForArity m
  let y := packetLogWidth p
  let L : ℝ := volumeMul * (2 + y) ^ wordDeg
  let E : ℝ := adaptiveNativeRawExcess prime m
  let D : ℝ := Real.log volumeMul + 4 * (wordDeg : ℝ) + selectorCoeff parameter
  have hpos := width_pos_of_cutoff hcut
  have hy_eq : y = Real.log (2 + (p.n : ℝ)) := packetLogWidth_eq_log hpos
  have hy3 : 3 ≤ y := by rw [hy_eq]; exact logWidth_ge_three_of_cutoff hcut
  have hy2 : 2 ≤ Real.log (2 + (p.n : ℝ)) := by linarith [hy_eq ▸ hy3]
  have he_pos : 0 < interchangeExponent parameter p.n :=
    interchangeExponent_pos_of_cutoff hcut
  have hm2 : 2 ≤ m := interchangeArity_ge_two_of_cutoff hcut
  have hm_pos : 0 < m := by omega
  have hmw : (m : ℝ) ≤ (p.n : ℝ) := by exact_mod_cast interchangeArity_le_width_of_cutoff hcut
  have hL1 : 1 ≤ L := by
    dsimp [L]
    exact one_le_mul_of_one_le_of_one_le hvmul
      (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 + y))
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have htheta_pos : 0 < adaptiveNativeLedgerTheta prime m := by
    dsimp [adaptiveNativeLedgerTheta, adaptiveNativeCallFactor]
    positivity
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm_pos)
  let payload : Fin children.length → ℝ := fun i => (packetVolume (children.get i) : ℝ) / L
  let width : Fin children.length → ℝ := fun i => ((children.get i).n : ℝ)
  have hpayload_nonneg : ∀ i, 0 ≤ payload i := fun i =>
    div_nonneg (Nat.cast_nonneg _) hLpos.le
  have hraw : ∑ i : Fin children.length, payload i ≤
      (packetVolume p : ℝ) * Real.sqrt (m : ℝ) * Real.exp E := by
    have hsum_eq : ∑ i : Fin children.length, payload i =
        (children.map (fun q => (packetVolume q : ℝ))).sum / L := by
      rw [list_sum_eq_fin_get (fun q => (packetVolume q : ℝ)) children, Finset.sum_div]
    rw [hsum_eq, div_le_iff₀ hLpos]
    have hexpE : Real.sqrt (m : ℝ) * Real.exp E = adaptiveNativeLedgerTheta prime m := by
      dsimp [E, adaptiveNativeRawExcess]
      rw [Real.exp_log (div_pos htheta_pos hsqrt_pos)]
      field_simp [hsqrt_pos.ne']
    calc
      (children.map (fun q => (packetVolume q : ℝ))).sum
          ≤ (L * adaptiveNativeLedgerTheta prime m) * (packetVolume p : ℝ) := by
            simpa [L, m, prime, y] using hvol
      _ = (packetVolume p : ℝ) * (Real.sqrt (m : ℝ) * Real.exp E) * L := by
            rw [hexpE]; ring
      _ = (packetVolume p : ℝ) * Real.sqrt (m : ℝ) * Real.exp E * L := by ring
  have hwidth : ∀ i : Fin children.length, 2 + width i ≤ (3 / (m : ℝ)) * (2 + (p.n : ℝ)) := by
    intro i
    have hnat := hcontract (children.get i) (List.get_mem children i)
    have hreal : width i * (m : ℝ) ≤ (p.n : ℝ) := by
      dsimp [width]
      exact_mod_cast hnat
    exact adaptive_child_width_ratio_of_product hm_pos hmw hreal
  have hExcess : Real.log (3 * Real.exp E * L) ≤
      D * (y ^ (1 / 3 : ℝ) * Real.log y ^ (1 / 3 : ℝ)) := by
    have hsel := adaptiveNativeSharpSelectorCharge_le_arity_profile hparam he_pos hy2
    have hsel' : Real.log (3 * Real.exp E) ≤
        selectorCoeff parameter * adaptiveSharpOneFrameProfile y := by
      simpa [E, prime, m, y, hy_eq, selectorCoeff] using hsel
    have hprof1 : 1 ≤ adaptiveSharpOneFrameProfile y := adaptiveSharpOneFrameProfile_ge_one hy3
    have hlog_vmul : Real.log volumeMul ≤
        Real.log volumeMul * adaptiveSharpOneFrameProfile y :=
      le_mul_of_one_le_right (Real.log_nonneg hvmul) hprof1
    have hlog_poly : (wordDeg : ℝ) * Real.log (2 + y) ≤
        (4 * (wordDeg : ℝ)) * adaptiveSharpOneFrameProfile y := by
      have h4 := log_add_two_le_four_profile hy3
      have hmul := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) wordDeg)
      linarith
    have hsplit : Real.log (3 * Real.exp E * L) =
        Real.log (3 * Real.exp E) + Real.log volumeMul + (wordDeg : ℝ) * Real.log (2 + y) := by
      have h3E : 3 * Real.exp E ≠ 0 := by positivity
      have h2y_ne : (2 + y) ^ wordDeg ≠ 0 := by positivity
      rw [Real.log_mul h3E hLpos.ne']
      dsimp [L]
      rw [Real.log_mul (by linarith : volumeMul ≠ 0) h2y_ne, Real.log_pow]
      ring
    rw [hsplit]
    change _ ≤ D * adaptiveSharpOneFrameProfile y
    dsimp [D]
    linarith
  have hcharge := adaptive_normalized_sharp_charge payload width (packetVolume p : ℝ) (p.n : ℝ)
    m E L D y hpayload_nonneg hraw hwidth hm_pos hmw (Nat.cast_nonneg _) hL1 hExcess
  have hlhs : (children.map packetScale).sum =
      ∑ i : Fin children.length, (payload i * L) * Real.sqrt (2 + width i) := by
    rw [list_sum_eq_fin_get packetScale children]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [packetScale, payload, width]
    rw [div_mul_cancel₀ _ hLpos.ne']
  rw [hlhs]
  simpa [D, y, packetScale, adaptiveSharpOneFrameProfile] using hcharge

/-- Reserve-call list volume bound from the `prepareInterchangePostMain` ledger
(`length ≤ 2 * hammingReserve` and `packetVolume q + 1 ≤ C * (packetVolume p + 1)`). -/
theorem reserveCalls_volume_sum_le {p : Packet} {reserves : List Packet}
    {parameter C : ℕ}
    (hlen : reserves.length ≤
      2 * Interchange.hammingReserve
        (adaptivePrimeForArity (interchangeArity parameter p.n))
        (adaptiveLabelRadixExponent
          (adaptivePrimeForArity (interchangeArity parameter p.n))
          (interchangeArity parameter p.n)))
    (hchild : ∀ q ∈ reserves, packetVolume q + 1 ≤ C * (packetVolume p + 1)) :
    (reserves.map (fun q => (packetVolume q : ℝ))).sum ≤
      ((2 * (C : ℝ)) *
        adaptiveNativeLedgerTheta
          (adaptivePrimeForArity (interchangeArity parameter p.n))
          (interchangeArity parameter p.n)) *
        (packetVolume p : ℝ) := by
  let m := interchangeArity parameter p.n
  let prime := adaptivePrimeForArity m
  let r := Interchange.hammingReserve prime (adaptiveLabelRadixExponent prime m)
  have hle_each : ∀ q ∈ reserves, (packetVolume q : ℝ) ≤ (2 * (C : ℝ)) * (packetVolume p : ℝ) := by
    intro q hq
    have h1 := hchild q hq
    have h2 := packetVolume_add_one_le p
    have hnat : packetVolume q ≤ 2 * C * packetVolume p := by nlinarith
    have hcast : (packetVolume q : ℝ) ≤ ((2 * C * packetVolume p : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_mul, mul_assoc] using hcast
  have hsum : (reserves.map (fun q => (packetVolume q : ℝ))).sum ≤
      (reserves.length : ℝ) * ((2 * (C : ℝ)) * (packetVolume p : ℝ)) := by
    have h := List.sum_le_length_nsmul (reserves.map (fun q => (packetVolume q : ℝ)))
      ((2 * (C : ℝ)) * (packetVolume p : ℝ)) (by
        intro x hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact hle_each q hq)
    simpa [List.length_map, nsmul_eq_mul] using h
  have hlenR : (reserves.length : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hlen
  have hr_le : 2 * (r : ℝ) ≤ adaptiveNativeLedgerTheta prime m := by
    dsimp [adaptiveNativeLedgerTheta, r]
    have h0 : 0 ≤ 2 * (adaptiveNativeCallFactor prime m : ℝ) := by positivity
    linarith
  have hfac_nonneg : 0 ≤ (2 * (C : ℝ)) * (packetVolume p : ℝ) := by positivity
  calc
    (reserves.map (fun q => (packetVolume q : ℝ))).sum
        ≤ (reserves.length : ℝ) * ((2 * (C : ℝ)) * (packetVolume p : ℝ)) := hsum
    _ ≤ adaptiveNativeLedgerTheta prime m * ((2 * (C : ℝ)) * (packetVolume p : ℝ)) :=
        mul_le_mul_of_nonneg_right (hlenR.trans hr_le) hfac_nonneg
    _ = ((2 * (C : ℝ)) * adaptiveNativeLedgerTheta prime m) * (packetVolume p : ℝ) := by ring

/-! ## Per-child volume inflation helpers (`inflate`) -/

theorem packetVolume_inflate_of_poly {p q : Packet} {C : ℝ} {d : ℕ}
    (hC : 1 ≤ C)
    (hvol : (packetVolume q : ℝ) ≤ C * (2 + packetLogWidth p) ^ d * (packetVolume p : ℝ)) :
    (packetVolume q : ℝ) ≤ (packetVolume p : ℝ) *
      Real.exp ((Real.log C + (d : ℝ)) * Real.log (2 + packetLogWidth p)) := by
  have hy1 : 1 ≤ packetLogWidth p := packetLogWidth_ge_one p
  have h2y : (3 : ℝ) ≤ 2 + packetLogWidth p := by linarith
  have h2y_pos : 0 < 2 + packetLogWidth p := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log (2 + packetLogWidth p) := by
    have h3 : (1 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
    exact h3.trans (Real.log_le_log (by norm_num) h2y)
  have hC_pos : 0 < C := zero_lt_one.trans_le hC
  have hlogC_nonneg : 0 ≤ Real.log C := Real.log_nonneg hC
  have hfactor : C * (2 + packetLogWidth p) ^ d ≤
      Real.exp ((Real.log C + (d : ℝ)) * Real.log (2 + packetLogWidth p)) := by
    have hpow : (2 + packetLogWidth p) ^ d =
        Real.exp ((d : ℝ) * Real.log (2 + packetLogWidth p)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h2y_pos, mul_comm]
    conv_lhs => rw [hpow, ← Real.exp_log hC_pos, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : Real.log C ≤ Real.log C * Real.log (2 + packetLogWidth p) :=
      le_mul_of_one_le_right hlogC_nonneg hlog1
    linarith
  calc
    (packetVolume q : ℝ) ≤ C * (2 + packetLogWidth p) ^ d * (packetVolume p : ℝ) := hvol
    _ = (packetVolume p : ℝ) * (C * (2 + packetLogWidth p) ^ d) := by ring
    _ ≤ (packetVolume p : ℝ) *
        Real.exp ((Real.log C + (d : ℝ)) * Real.log (2 + packetLogWidth p)) :=
      mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg _)

theorem packetVolume_inflate_of_linear_nat {p q : Packet} {C : ℕ}
    (hvol : packetVolume q + 1 ≤ C * (packetVolume p + 1)) :
    (packetVolume q : ℝ) ≤ (packetVolume p : ℝ) *
      Real.exp (Real.log (max 1 (2 * (C : ℝ))) * Real.log (2 + packetLogWidth p)) := by
  have h2 := packetVolume_add_one_le p
  have hnat : packetVolume q ≤ 2 * C * packetVolume p := by nlinarith
  have hreal : (packetVolume q : ℝ) ≤
      max 1 (2 * (C : ℝ)) * (2 + packetLogWidth p) ^ (0 : ℕ) * (packetVolume p : ℝ) := by
    have hcast : (packetVolume q : ℝ) ≤ (2 * (C : ℝ)) * (packetVolume p : ℝ) := by
      have : (packetVolume q : ℝ) ≤ ((2 * C * packetVolume p : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_mul, mul_assoc] using this
    have hle : 2 * (C : ℝ) ≤ max 1 (2 * (C : ℝ)) := le_max_right _ _
    simpa [pow_zero, mul_one] using
      hcast.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
  simpa using packetVolume_inflate_of_poly (le_max_left 1 (2 * (C : ℝ))) hreal

/-! ## Local work/cells/stack price helpers (`prices`) -/

/-- Elementary bound absorbing any polynomial in `2 + y` into `exp((1/48) * y)`. -/
theorem poly_add_two_le_exp {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    (2 + y) ^ k ≤ ((48 * ((k : ℝ) + 1)) ^ k * Real.exp (1 / 24)) * Real.exp ((1 / 48 : ℝ) * y) := by
  let a : ℝ := 48 * ((k : ℝ) + 1)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hbase : 2 + y ≤ a * Real.exp ((2 + y) / a) := by
    have h1 := Real.add_one_le_exp ((2 + y) / a)
    have h2 : (2 + y) / a ≤ Real.exp ((2 + y) / a) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 ha_pos.le
    rwa [mul_div_cancel₀ _ ha_pos.ne'] at h3
  have hpow : (2 + y) ^ k ≤ a ^ k * Real.exp ((k : ℝ) * ((2 + y) / a)) := by
    have h1 := pow_le_pow_left₀ (by linarith : 0 ≤ 2 + y) hbase k
    rw [mul_pow, ← Real.exp_nat_mul] at h1
    exact h1
  have hexp : (k : ℝ) * ((2 + y) / a) ≤ 1 / 24 + (1 / 48 : ℝ) * y := by
    have hfrac : (k : ℝ) / a ≤ 1 / 48 := by
      dsimp [a]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hfrac (by linarith : 0 ≤ 2 + y)
    have hlhs : (k : ℝ) * ((2 + y) / a) = (k : ℝ) / a * (2 + y) := by ring
    linarith
  calc
    (2 + y) ^ k ≤ a ^ k * Real.exp ((k : ℝ) * ((2 + y) / a)) := hpow
    _ ≤ a ^ k * Real.exp (1 / 24 + (1 / 48 : ℝ) * y) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = (a ^ k * Real.exp (1 / 24)) * Real.exp ((1 / 48 : ℝ) * y) := by
        rw [Real.exp_add]; ring

/-- Choose a shift parameter `parameter ≥ 1` whose square-log setup budget fits in `(1/48) * log(2 + n)`. -/
theorem exists_parameter_for_setup (setupCoeff : ℝ) (arityDeg : ℕ) (hsetup : 0 ≤ setupCoeff) :
    ∃ parameter : ℕ, 1 ≤ parameter ∧
      4 * (setupCoeff + (arityDeg : ℝ)) * Real.log 2 ≤
        (1 / 48 : ℝ) * ((2 : ℝ) ^ parameter) ^ 2 := by
  have hC : 0 ≤ setupCoeff + (arityDeg : ℝ) := by positivity
  obtain ⟨b, hb⟩ :=
    pow_unbounded_of_one_lt (48 * (4 * (setupCoeff + (arityDeg : ℝ)) * Real.log 2))
      (show (1 : ℝ) < 4 by norm_num)
  let parameter := max 1 b
  refine ⟨parameter, le_max_left 1 b, ?_⟩
  have hpow4 : (4 : ℝ) ^ b ≤ (4 : ℝ) ^ parameter :=
    pow_le_pow_right₀ (by norm_num) (le_max_right 1 b)
  have hd : ((2 : ℝ) ^ parameter) ^ 2 = (4 : ℝ) ^ parameter := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm parameter 2]
  rw [hd]
  linarith

/-- Bound `m^arityDeg * exp(setupCoeff * (log m)^2)` by `exp((1/48) * packetLogWidth p)`. -/
theorem setup_factor_le_exp {p : Packet} {parameter arityDeg : ℕ} {setupCoeff : ℝ}
    (hcut : (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + p.n))
    (hsetup : 0 ≤ setupCoeff)
    (hbudget : 4 * (setupCoeff + (arityDeg : ℝ)) * Real.log 2 ≤
      (1 / 48 : ℝ) * ((2 : ℝ) ^ parameter) ^ 2) :
    (interchangeArity parameter p.n : ℝ) ^ arityDeg *
        Real.exp (setupCoeff * Real.log (interchangeArity parameter p.n) ^ 2) ≤
      Real.exp ((1 / 48 : ℝ) * packetLogWidth p) := by
  let m := interchangeArity parameter p.n
  have he : 0 < interchangeExponent parameter p.n := interchangeExponent_pos_of_cutoff hcut
  have hm3 : 3 ≤ m := interchangeArity_ge_three_of_cutoff hcut
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogm1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have h3 : (1 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
    have hm3' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    exact h3.trans (Real.log_le_log (by norm_num) hm3')
  have hlogm_le_sq : Real.log (m : ℝ) ≤ Real.log (m : ℝ) ^ 2 := by nlinarith
  have hpow_eq : (m : ℝ) ^ arityDeg = Real.exp ((arityDeg : ℝ) * Real.log (m : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hm_pos, mul_comm]
  rw [hpow_eq, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hC : 0 ≤ setupCoeff + (arityDeg : ℝ) := by positivity
  have hsq := interchangeArity_sq_log_mul he
  have hpos_p := width_pos_of_cutoff hcut
  have hy_eq : packetLogWidth p = Real.log (2 + (p.n : ℝ)) := packetLogWidth_eq_log hpos_p
  have hy0 : 0 ≤ packetLogWidth p := zero_le_one.trans (packetLogWidth_ge_one p)
  have hcomb : (arityDeg : ℝ) * Real.log (m : ℝ) + setupCoeff * Real.log (m : ℝ) ^ 2 ≤
      (setupCoeff + (arityDeg : ℝ)) * Real.log (m : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlogm_le_sq (Nat.cast_nonneg (α := ℝ) arityDeg)
    linarith
  have hquad : (setupCoeff + (arityDeg : ℝ)) * Real.log (m : ℝ) ^ 2 ≤
      (1 / 48 : ℝ) * packetLogWidth p := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ parameter) ^ 2)).mp
    rw [hy_eq]
    calc
      ((2 : ℝ) ^ parameter) ^ 2 * ((setupCoeff + (arityDeg : ℝ)) * Real.log (m : ℝ) ^ 2)
          = (setupCoeff + (arityDeg : ℝ)) * (((2 : ℝ) ^ parameter) ^ 2 * Real.log (m : ℝ) ^ 2) := by ring
      _ ≤ (setupCoeff + (arityDeg : ℝ)) * (4 * Real.log 2 * Real.log (2 + (p.n : ℝ))) :=
          mul_le_mul_of_nonneg_left hsq hC
      _ = (4 * (setupCoeff + (arityDeg : ℝ)) * Real.log 2) * Real.log (2 + (p.n : ℝ)) := by ring
      _ ≤ ((1 / 48 : ℝ) * ((2 : ℝ) ^ parameter) ^ 2) * Real.log (2 + (p.n : ℝ)) :=
          mul_le_mul_of_nonneg_right hbudget (hy_eq ▸ hy0)
      _ = ((2 : ℝ) ^ parameter) ^ 2 * ((1 / 48 : ℝ) * Real.log (2 + (p.n : ℝ))) := by ring
  exact hcomb.trans hquad

/-! ## Concrete emitted-frame ledger structure and proof of all five rate fields -/

/-- Ledger summary for a single adaptive interchange frame above `cutoff`.
It decomposes the emitted child list into main batch calls, reserve calls, and
optional fragment/remainder calls, and records the per-frame contraction, volume,
and local cost bounds. -/
structure AdaptiveStepLedger where
  parameter : ℕ
  parameter_pos : 1 ≤ parameter
  cutoff : ℕ
  cutoff_ge : adaptiveCutoffAt parameter ≤ cutoff + 1
  mainCalls : Packet → List Packet
  reserveCalls : Packet → List Packet
  edgeCalls : Packet → List Packet
  work : Packet → ℕ
  cells : Packet → ℕ
  stack : Packet → ℕ
  main_contract : ∀ p, cutoff < p.n → ∀ q ∈ mainCalls p,
    q.n * interchangeArity parameter p.n ≤ p.n
  reserve_contract : ∀ p, cutoff < p.n → ∀ q ∈ reserveCalls p,
    q.n * interchangeArity parameter p.n ≤ p.n
  edge_contract : ∀ p, cutoff < p.n → ∀ q ∈ edgeCalls p,
    q.n * interchangeArity parameter p.n ≤ p.n
  wordDeg : ℕ
  mainMul : ℝ
  reserveMul : ℝ
  edgeMul : ℝ
  mainMul_nonneg : 0 ≤ mainMul
  reserveMul_nonneg : 0 ≤ reserveMul
  edgeMul_nonneg : 0 ≤ edgeMul
  main_volume_sum : ∀ p, cutoff < p.n →
    ((mainCalls p).map (fun q => (packetVolume q : ℝ))).sum ≤
      (mainMul * (2 + packetLogWidth p) ^ wordDeg *
        adaptiveNativeLedgerTheta
          (adaptivePrimeForArity (interchangeArity parameter p.n))
          (interchangeArity parameter p.n)) * (packetVolume p : ℝ)
  reserve_volume_sum : ∀ p, cutoff < p.n →
    ((reserveCalls p).map (fun q => (packetVolume q : ℝ))).sum ≤
      (reserveMul * (2 + packetLogWidth p) ^ wordDeg *
        adaptiveNativeLedgerTheta
          (adaptivePrimeForArity (interchangeArity parameter p.n))
          (interchangeArity parameter p.n)) * (packetVolume p : ℝ)
  edge_volume_sum : ∀ p, cutoff < p.n →
    ((edgeCalls p).map (fun q => (packetVolume q : ℝ))).sum ≤
      (edgeMul * (2 + packetLogWidth p) ^ wordDeg *
        adaptiveNativeLedgerTheta
          (adaptivePrimeForArity (interchangeArity parameter p.n))
          (interchangeArity parameter p.n)) * (packetVolume p : ℝ)
  childVolConst : ℝ
  childVolConst_ge_one : 1 ≤ childVolConst
  childVolDeg : ℕ
  child_volume_le : ∀ p, cutoff < p.n →
    ∀ q ∈ mainCalls p ++ reserveCalls p ++ edgeCalls p,
      (packetVolume q : ℝ) ≤ childVolConst * (2 + packetLogWidth p) ^ childVolDeg * (packetVolume p : ℝ)
  localConst : ℝ
  localConst_nonneg : 0 ≤ localConst
  logDeg : ℕ
  arityDeg : ℕ
  setupCoeff : ℝ
  setupCoeff_nonneg : 0 ≤ setupCoeff
  setup_budget : 4 * (setupCoeff + (arityDeg : ℝ)) * Real.log 2 ≤
    (1 / 48 : ℝ) * ((2 : ℝ) ^ parameter) ^ 2
  local_bound : ∀ p, cutoff < p.n →
    ((max (work p) (max (cells p) (stack p)) : ℕ) : ℝ) ≤
      localConst * (packetVolume p : ℝ) * (2 + packetLogWidth p) ^ logDeg *
        (interchangeArity parameter p.n : ℝ) ^ arityDeg *
        Real.exp (setupCoeff * Real.log (interchangeArity parameter p.n) ^ 2)

namespace AdaptiveStepLedger

/-- Full emitted child list for a frame: main batch, reserves, and edges. -/
def calls (L : AdaptiveStepLedger) (p : Packet) : List Packet :=
  L.mainCalls p ++ L.reserveCalls p ++ L.edgeCalls p

theorem child_contract (L : AdaptiveStepLedger) {p : Packet} (hp : L.cutoff < p.n)
    {q : Packet} (hq : q ∈ L.calls p) :
    q.n * interchangeArity L.parameter p.n ≤ p.n := by
  simp only [calls, List.mem_append] at hq
  rcases hq with (hm | hr) | he
  · exact L.main_contract p hp q hm
  · exact L.reserve_contract p hp q hr
  · exact L.edge_contract p hp q he

/-- Field 1 (`NativePacketStep.smaller`): every emitted child has strictly smaller width. -/
theorem smaller (L : AdaptiveStepLedger) :
    ∀ p, L.cutoff < p.n → ∀ q ∈ L.calls p, q.n < p.n := by
  intro p hp q hq
  exact packet_width_lt_of_contract (cutoff_log_of_gt L.cutoff_ge hp)
    (L.child_contract hp hq)

/-- Field 2 (`NativePacketStep.drop`): every emitted child drops `packetLogWidth`
by at least `descentRate L.parameter * sqrt(packetLogWidth p)`. -/
theorem drop (L : AdaptiveStepLedger) :
    ∀ p, L.cutoff < p.n → ∀ q ∈ L.calls p,
      descentRate L.parameter * Real.sqrt (packetLogWidth p) ≤
        packetLogWidth p - packetLogWidth q := by
  intro p hp q hq
  exact packetLogWidth_drop_of_contract (cutoff_log_of_gt L.cutoff_ge hp)
    (L.child_contract hp hq)

/-- Combined volume multiplier for the three child-list components. -/
noncomputable def totalVolumeMul (L : AdaptiveStepLedger) : ℝ :=
  max 1 (L.mainMul + L.reserveMul + L.edgeMul)

/-- One-frame sharp excess constant. -/
noncomputable def excess (L : AdaptiveStepLedger) : ℝ :=
  Real.log L.totalVolumeMul + 4 * (L.wordDeg : ℝ) + selectorCoeff L.parameter

theorem excess_nonneg (L : AdaptiveStepLedger) : 0 ≤ L.excess := by
  unfold excess totalVolumeMul
  have h1 : 0 ≤ Real.log (max 1 (L.mainMul + L.reserveMul + L.edgeMul)) :=
    Real.log_nonneg (le_max_left 1 _)
  have h2 : 0 ≤ 4 * (L.wordDeg : ℝ) := by positivity
  have h3 : 0 ≤ selectorCoeff L.parameter := selectorCoeff_nonneg L.parameter
  linarith

/-- Field 3 (`NativePacketStep.charge`): normalized child-scale sum meets the sharp profile. -/
theorem charge (L : AdaptiveStepLedger) :
    ∀ p, L.cutoff < p.n → ((L.calls p).map packetScale).sum ≤
      Real.exp (L.excess * adaptiveSharpOneFrameProfile (packetLogWidth p)) * packetScale p := by
  intro p hp
  have hcut := cutoff_log_of_gt L.cutoff_ge hp
  have hvol : ((L.calls p).map (fun q => (packetVolume q : ℝ))).sum ≤
      (L.totalVolumeMul * (2 + packetLogWidth p) ^ L.wordDeg *
        adaptiveNativeLedgerTheta
          (adaptivePrimeForArity (interchangeArity L.parameter p.n))
          (interchangeArity L.parameter p.n)) * (packetVolume p : ℝ) := by
    have hsplit : ((L.calls p).map (fun q => (packetVolume q : ℝ))).sum =
        ((L.mainCalls p).map (fun q => (packetVolume q : ℝ))).sum +
        ((L.reserveCalls p).map (fun q => (packetVolume q : ℝ))).sum +
        ((L.edgeCalls p).map (fun q => (packetVolume q : ℝ))).sum := by
      simp [calls, List.map_append, List.sum_append, add_assoc]
    rw [hsplit]
    have hm := L.main_volume_sum p hp
    have hr := L.reserve_volume_sum p hp
    have he := L.edge_volume_sum p hp
    have hsum := add_le_add (add_le_add hm hr) he
    have hfactor_nonneg : 0 ≤ (2 + packetLogWidth p) ^ L.wordDeg *
        adaptiveNativeLedgerTheta
          (adaptivePrimeForArity (interchangeArity L.parameter p.n))
          (interchangeArity L.parameter p.n) * (packetVolume p : ℝ) := by
      have hy : 0 ≤ 2 + packetLogWidth p := by linarith [packetLogWidth_ge_one p]
      have ht : 0 ≤ adaptiveNativeLedgerTheta
          (adaptivePrimeForArity (interchangeArity L.parameter p.n))
          (interchangeArity L.parameter p.n) := by
        dsimp [adaptiveNativeLedgerTheta, adaptiveNativeCallFactor]
        positivity
      positivity
    have hle_mul : L.mainMul + L.reserveMul + L.edgeMul ≤ L.totalVolumeMul :=
      le_max_right 1 _
    calc
      _ ≤ (L.mainMul + L.reserveMul + L.edgeMul) *
          ((2 + packetLogWidth p) ^ L.wordDeg *
            adaptiveNativeLedgerTheta
              (adaptivePrimeForArity (interchangeArity L.parameter p.n))
              (interchangeArity L.parameter p.n) * (packetVolume p : ℝ)) := by
        linarith
      _ ≤ L.totalVolumeMul *
          ((2 + packetLogWidth p) ^ L.wordDeg *
            adaptiveNativeLedgerTheta
              (adaptivePrimeForArity (interchangeArity L.parameter p.n))
              (interchangeArity L.parameter p.n) * (packetVolume p : ℝ)) :=
        mul_le_mul_of_nonneg_right hle_mul hfactor_nonneg
      _ = _ := by ring
  exact packetScale_sum_le_of_volume_sum L.parameter_pos hcut (le_max_left 1 _)
    (fun q hq => L.child_contract hp hq) hvol

/-- Per-edge volume inflation exponent. -/
noncomputable def growth (L : AdaptiveStepLedger) : ℝ :=
  Real.log L.childVolConst + (L.childVolDeg : ℝ)

theorem growth_nonneg (L : AdaptiveStepLedger) : 0 ≤ L.growth := by
  unfold growth
  have h1 : 0 ≤ Real.log L.childVolConst := Real.log_nonneg L.childVolConst_ge_one
  have h2 : 0 ≤ (L.childVolDeg : ℝ) := Nat.cast_nonneg _
  linarith

/-- Field 4 (`NativePacketStep.inflate`): every emitted child's volume grows by at most
`exp(growth * log(2 + packetLogWidth p))`. -/
theorem inflate (L : AdaptiveStepLedger) :
    ∀ p, L.cutoff < p.n → ∀ q ∈ L.calls p, (packetVolume q : ℝ) ≤ (packetVolume p : ℝ) *
      Real.exp (L.growth * Real.log (2 + packetLogWidth p)) := by
  intro p hp q hq
  exact packetVolume_inflate_of_poly L.childVolConst_ge_one (L.child_volume_le p hp q hq)

/-- Local cost constant for `prices`. -/
noncomputable def ordinary (L : AdaptiveStepLedger) : ℝ :=
  L.localConst * ((48 * ((L.logDeg : ℝ) + 1)) ^ L.logDeg * Real.exp (1 / 24))

theorem ordinary_nonneg (L : AdaptiveStepLedger) : 0 ≤ L.ordinary := by
  unfold ordinary
  have h1 := L.localConst_nonneg
  positivity

/-- Field 5 (`NativePacketStep.prices`): local work, cells, and stack fit in
`ordinary * packetVolume p * exp((1/24) * packetLogWidth p)`. -/
theorem prices (L : AdaptiveStepLedger) :
    ∀ p, L.cutoff < p.n → ((max (L.work p) (max (L.cells p) (L.stack p)) : ℕ) : ℝ) ≤
      L.ordinary * (packetVolume p : ℝ) * Real.exp ((1 / 24 : ℝ) * packetLogWidth p) := by
  intro p hp
  have hcut := cutoff_log_of_gt L.cutoff_ge hp
  have hy0 : 0 ≤ packetLogWidth p := zero_le_one.trans (packetLogWidth_ge_one p)
  have hpoly := poly_add_two_le_exp hy0 L.logDeg
  have hsetup := setup_factor_le_exp hcut L.setupCoeff_nonneg L.setup_budget
  have hlocal := L.local_bound p hp
  have hcv : 0 ≤ L.localConst * (packetVolume p : ℝ) :=
    mul_nonneg L.localConst_nonneg (Nat.cast_nonneg _)
  have hprod : (2 + packetLogWidth p) ^ L.logDeg *
      ((interchangeArity L.parameter p.n : ℝ) ^ L.arityDeg *
        Real.exp (L.setupCoeff * Real.log (interchangeArity L.parameter p.n) ^ 2)) ≤
      ((48 * ((L.logDeg : ℝ) + 1)) ^ L.logDeg * Real.exp (1 / 24)) *
        Real.exp ((1 / 24 : ℝ) * packetLogWidth p) := by
    have hmul := mul_le_mul hpoly hsetup (by positivity) (by positivity)
    calc
      _ ≤ (((48 * ((L.logDeg : ℝ) + 1)) ^ L.logDeg * Real.exp (1 / 24)) *
            Real.exp ((1 / 48 : ℝ) * packetLogWidth p)) *
            Real.exp ((1 / 48 : ℝ) * packetLogWidth p) := hmul
      _ = ((48 * ((L.logDeg : ℝ) + 1)) ^ L.logDeg * Real.exp (1 / 24)) *
            (Real.exp ((1 / 48 : ℝ) * packetLogWidth p) *
              Real.exp ((1 / 48 : ℝ) * packetLogWidth p)) := by ring
      _ = ((48 * ((L.logDeg : ℝ) + 1)) ^ L.logDeg * Real.exp (1 / 24)) *
            Real.exp ((1 / 24 : ℝ) * packetLogWidth p) := by
        rw [← Real.exp_add]
        congr 2
        ring
  calc
    ((max (L.work p) (max (L.cells p) (L.stack p)) : ℕ) : ℝ)
        ≤ (L.localConst * (packetVolume p : ℝ)) *
            ((2 + packetLogWidth p) ^ L.logDeg *
              ((interchangeArity L.parameter p.n : ℝ) ^ L.arityDeg *
                Real.exp (L.setupCoeff * Real.log (interchangeArity L.parameter p.n) ^ 2))) := by
          linarith [show L.localConst * (packetVolume p : ℝ) * (2 + packetLogWidth p) ^ L.logDeg *
              (interchangeArity L.parameter p.n : ℝ) ^ L.arityDeg *
              Real.exp (L.setupCoeff * Real.log (interchangeArity L.parameter p.n) ^ 2) =
            (L.localConst * (packetVolume p : ℝ)) *
              ((2 + packetLogWidth p) ^ L.logDeg *
                ((interchangeArity L.parameter p.n : ℝ) ^ L.arityDeg *
                  Real.exp (L.setupCoeff * Real.log (interchangeArity L.parameter p.n) ^ 2))) by ring]
    _ ≤ (L.localConst * (packetVolume p : ℝ)) *
          (((48 * ((L.logDeg : ℝ) + 1)) ^ L.logDeg * Real.exp (1 / 24)) *
            Real.exp ((1 / 24 : ℝ) * packetLogWidth p)) :=
        mul_le_mul_of_nonneg_left hprod hcv
    _ = L.ordinary * (packetVolume p : ℝ) * Real.exp ((1 / 24 : ℝ) * packetLogWidth p) := by
        unfold ordinary; ring

/-- Bundle all five quantitative fields required by `NativePacketStep`. -/
def toRates (L : AdaptiveStepLedger) : AdaptiveStepRates where
  cutoff := L.cutoff
  calls := L.calls
  work := L.work
  cells := L.cells
  stack := L.stack
  smaller := L.smaller
  descent := descentRate L.parameter
  excess := L.excess
  growth := L.growth
  ordinary := L.ordinary
  descent_pos := descentRate_pos L.parameter
  excess_nonneg := L.excess_nonneg
  growth_nonneg := L.growth_nonneg
  ordinary_nonneg := L.ordinary_nonneg
  drop := L.drop
  charge := L.charge
  inflate := L.inflate
  prices := L.prices

end AdaptiveStepLedger

end

#print axioms AdaptiveStepLedger.smaller
#print axioms AdaptiveStepLedger.drop
#print axioms AdaptiveStepLedger.charge
#print axioms AdaptiveStepLedger.inflate
#print axioms AdaptiveStepLedger.prices
#print axioms AdaptiveStepLedger.toRates
#print axioms exists_parameter_for_setup
#print axioms reserveCalls_volume_sum_le
#print axioms packetVolume_inflate_of_linear_nat

end AdaptiveTape.InterchangeStepLedger
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
