/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptivePacketSlice
import AdaptiveInterchangeStepLedger

/-! # Rate fields for the concrete emitted reserve/edge bank schedules of one wide frame

`AdaptiveInterchangeStepLedger.lean` reduces all five quantitative fields of
`NativePacketStep` (`smaller`, `drop`, `charge`, `inflate`, `prices`) to the
bookkeeping structure `AdaptiveStepLedger`: an explicit decomposition of the
emitted child list into `mainCalls p ++ reserveCalls p ++ edgeCalls p`, a sharp
`adaptiveNativeLedgerTheta`-relative volume sum for each component, one shared
polynomial child-volume factor, and a local work/cells/stack bound in the
`poly × arity^deg × exp(setupCoeff·log² arity)` shape.

This file *discharges the reserve and edge components of that interface at the
concrete stage geometry*, i.e. for the slot bank

* `reserve := frameReserve parameter p.n = hammingReserve prime (labelRadixExponent prime arity)`,
  the exact Hamming reserve of the slot pencil, and
* `main := frameArity parameter p.n = interchangeArity parameter p.n`,
* `slotWidth parameter p.n fragment = (p.n - fragment) / (reserve + main + reserve)`
  (definitionally `AdaptiveInterchangeFrameExec.slotWidth`), and
* `slotTail parameter p.n fragment = fragment + (reserve + main + reserve) * slotWidth`,

by lifting the two concrete `AdaptivePacketSlice.Cut` schedules
`Cut.reserveCuts` and `Cut.edgeCuts` through `Cut.schedule`:

1. `reserveCalls_length` / `reserveCalls_n` : exactly `2 * reserve` calls of width `slotWidth`;
2. `edgeCalls_length` / `edgeCalls_n` : exactly `fragment + (p.n - slotTail)` calls of width `1`;
3. `reserveCalls_contract` / `edgeCalls_contract` : sharp width contraction
   `q.n * interchangeArity parameter p.n ≤ p.n` for **every** reserve and edge call,
   unconditionally in the slot geometry (no hypothesis on `fragment`);
4. `reserve_volume_sum` / `edge_volume_sum` : the sharp
   `theta`-relative volume sums with multipliers `2 * scheduleVolumeConst` and
   `2 * scheduleVolumeConst * (2 + packetLogWidth p) ^ wordDeg` respectively;
5. `child_volume_le` : one polynomial child-volume factor valid for main, reserve and
   edge calls simultaneously;
6. `FrameLedgerInputs.ledger` / `FrameLedgerInputs.rates` : assembly of a full
   `AdaptiveStepLedger` / `AdaptiveStepRates` from the frame producer's data, with
   the reserve component filled in and recursive edge certificates supplied by
   the producer (vacuous for the compiled wide frame).

## Exact remaining obligations on the frame producer

`FrameLedgerInputs` records precisely what is still missing; nothing else is.
Written out (all hypotheses are on the packet-indexed functions of
`AdaptiveInterchangeFrameExec.WideStageData`, with `parameter`, `cutoff`,
`fragment`, `wordDeg` the producer's data):

* `mainCalls`, `main_contract`, `mainMul`, `main_volume_sum`, `childVolConst`,
  `childVolDeg`, `main_volume_le` — the five main-slot sub-stages (bank split,
  source chart, pencil/predictor repair, pivot + delivery, destination chart
  restore) as **one** list, with a single contraction/volume-sum/child-volume
  certificate. Partially available elsewhere: `AdaptiveInterchangePivotHeader`
  and `AdaptiveInterchangeStreamingPredictor` prove contraction and local costs
  for individual sub-stages, but no file yet sums their volumes against
  `adaptiveNativeLedgerTheta`.
* `edgeCalls`, `edge_contract`, `edgeMul`, `edge_volume_le`, `edge_volume_sum` —
  the recursive edge calls of the frame. For the compiled wide frame this is the
  **empty** list: `compileWideFrame_calls_eq` shows the emitted child list is
  the five main-stage lists followed by `reserveCalls`. The fragment/remainder
  exchanges are ordinary work (the `edge` term of `ordinary`), so the three
  recursive edge certificates are vacuous (§1c, `empty_edges_*`). Use
  `edge_count_le_arity_pow` for the ordinary work bound. A producer that spawns
  recursive edge calls must provide a separate sharp volume-sum certificate.
* `work`, `cells`, `stack`, `localConst`, `logDeg`, `arityDeg`, `setupCoeff`,
  `setup_budget`, `local_bound` — the composed one-frame cost in the polynomial
  shape required by `AdaptiveStepLedger.prices`.
  `AdaptiveInterchangeStepLedger.exists_parameter_for_setup` discharges
  `setup_budget` as soon as `setupCoeff` and `arityDeg` are fixed.
* Fidelity with the compiled frame (`AdaptiveInterchangeFrameExec`): use the
  actual `mainRestored` packet as `reserveParent` above the cutoff, and use the
  compiled `fragment` and `frameReserve` geometry. This schedules the recursive
  reserve calls on the post-main records, as `prepareInterchangePostMain` does.
  The physical `run`/`body` fields of `NativePacketStep` are out of scope here.
-/

namespace AdaptiveTape.NativeLedger

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.InterchangeStepLedger

noncomputable section

/-! ## 1. Concrete stage parameters and slot geometry -/

/-- Slot arity of the wide frame at width `n`. -/
def frameArity (parameter n : ℕ) : ℕ := interchangeArity parameter n

/-- Slot prime of the wide frame. -/
def framePrime (parameter n : ℕ) : ℕ := adaptivePrimeForArity (frameArity parameter n)

/-- Slot label radix exponent of the wide frame. -/
def frameRadix (parameter n : ℕ) : ℕ :=
  adaptiveLabelRadixExponent (framePrime parameter n) (frameArity parameter n)

/-- The exact Hamming reserve of the slot pencil: `2 * reserve` reserve calls are
emitted, `reserve` on either side of the main slots. -/
def frameReserve (parameter n : ℕ) : ℕ := Interchange.hammingReserve (framePrime parameter n) (frameRadix parameter n)

/-- The sharp one-frame volume coefficient of the slot pencil, matching
`AdaptiveStepLedger`'s `adaptiveNativeLedgerTheta`. -/
def frameTheta (parameter n : ℕ) : ℝ :=
  adaptiveNativeLedgerTheta (framePrime parameter n) (frameArity parameter n)

theorem frameTheta_eq (parameter n : ℕ) :
    frameTheta parameter n =
      2 * (adaptiveNativeCallFactor (framePrime parameter n) (frameArity parameter n) : ℝ) +
        2 * (frameReserve parameter n : ℝ) := rfl

theorem frameTheta_nonneg (parameter n : ℕ) : 0 ≤ frameTheta parameter n := by
  rw [frameTheta_eq]
  have hcall : (0 : ℝ) ≤
      2 * (adaptiveNativeCallFactor (framePrime parameter n) (frameArity parameter n) : ℝ) := by
    positivity
  have hres : (0 : ℝ) ≤ 2 * (frameReserve parameter n : ℝ) := by positivity
  exact add_nonneg hcall hres

/-- The reserve contributes at most its own `2 * reserve` bound inside `theta`. -/
theorem two_mul_frameReserve_le_theta (parameter n : ℕ) :
    2 * (frameReserve parameter n : ℝ) ≤ frameTheta parameter n := by
  rw [frameTheta_eq]
  have h : (0 : ℝ) ≤ 2 * (adaptiveNativeCallFactor (framePrime parameter n) (frameArity parameter n) : ℝ) := by
    positivity
  linarith

/-- Total number of slot positions in the bank. -/
def slotCount (parameter n : ℕ) : ℕ :=
  frameReserve parameter n + frameArity parameter n + frameReserve parameter n

/-- Width of one slot of the bank (definitionally `AdaptiveInterchangeFrameExec.slotWidth`). -/
def slotWidth (parameter n fragment : ℕ) : ℕ :=
  (n - fragment) / (frameReserve parameter n + frameArity parameter n + frameReserve parameter n)

/-- First digit after the last main slot. -/
def slotTail (parameter n fragment : ℕ) : ℕ :=
  fragment + slotCount parameter n * slotWidth parameter n fragment

theorem frameArity_ge_two (parameter n : ℕ) : 2 ≤ frameArity parameter n := by
  have h : 1 ≤ 2 ^ interchangeExponent parameter n := Nat.one_le_pow _ 2 (by decide)
  simp only [frameArity, interchangeArity]
  omega

theorem slotCount_pos (parameter n : ℕ) : 0 < slotCount parameter n := by
  have h := frameArity_ge_two parameter n
  simp only [slotCount]
  omega

theorem slotWidth_fits {parameter n fragment : ℕ} (hfr : fragment ≤ n) :
    fragment + (frameReserve parameter n + frameArity parameter n + frameReserve parameter n) *
      slotWidth parameter n fragment ≤ n := by
  have h1 : (frameReserve parameter n + frameArity parameter n + frameReserve parameter n) *
      ((n - fragment) /
        (frameReserve parameter n + frameArity parameter n + frameReserve parameter n))
      ≤ n - fragment := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hsw : slotWidth parameter n fragment =
      (n - fragment) /
        (frameReserve parameter n + frameArity parameter n + frameReserve parameter n) := rfl
  rw [hsw]
  have hsub : fragment + (n - fragment) = n := Nat.add_sub_of_le hfr
  omega

theorem slotTail_le {parameter n fragment : ℕ} (hfr : fragment ≤ n) :
    slotTail parameter n fragment ≤ n := by
  have := slotWidth_fits (parameter := parameter) hfr
  simpa only [slotTail, slotCount] using this

theorem tail_remainder_lt {parameter n fragment : ℕ} (hfr : fragment ≤ n) :
    n - slotTail parameter n fragment < slotCount parameter n := by
  have hstep : slotTail parameter n fragment + (n - slotTail parameter n fragment) = n :=
    Nat.add_sub_of_le (slotTail_le (parameter := parameter) hfr)
  have hmod : (n - fragment) % slotCount parameter n < slotCount parameter n :=
    Nat.mod_lt (n - fragment) (slotCount_pos parameter n)
  have hsplit : slotCount parameter n * slotWidth parameter n fragment +
      (n - fragment) % slotCount parameter n = n - fragment := by
    rw [slotWidth]
    exact Nat.div_add_mod (n - fragment) (slotCount parameter n)
  simp only [slotTail] at hstep ⊢
  omega

/-- Without a leading fragment the edge block has fewer than `slotCount` calls. -/
theorem zero_fragment_edge_count_lt (parameter n : ℕ) :
    n - slotTail parameter n 0 < slotCount parameter n :=
  tail_remainder_lt (parameter := parameter) (fragment := 0) (Nat.zero_le n)

/-- Without a leading fragment the number of width-one edge calls is covered by
`theta + arity`: `theta` absorbs the `2 * reserve` reserve positions and only the
slot arity itself is left over. -/
theorem zero_fragment_edge_count_le_theta (parameter n : ℕ) :
    ((n - slotTail parameter n 0 : ℕ) : ℝ) ≤
      frameTheta parameter n + (frameArity parameter n : ℝ) := by
  have hlt := zero_fragment_edge_count_lt parameter n
  have hcast : ((n - slotTail parameter n 0 : ℕ) : ℝ) ≤ (slotCount parameter n : ℝ) := by
    have : n - slotTail parameter n 0 ≤ slotCount parameter n := by omega
    exact_mod_cast this
  have hcount : (slotCount parameter n : ℝ) =
      2 * (frameReserve parameter n : ℝ) + (frameArity parameter n : ℝ) := by
    simp only [slotCount]
    push_cast
    ring
  have htheta := two_mul_frameReserve_le_theta parameter n
  rw [hcount] at hcast
  linarith

/-! ## 1b. The exact edge-call count and where the slot arity can be paid

The edge block of one wide frame holds the leading `fragment` plus the slot
remainder `p.n - slotTail`.  By `tail_remainder_lt` that remainder is smaller
than the slot count `2 * frameReserve + frameArity`, and the reserve half
`2 * frameReserve` already sits inside the sharp charge `frameTheta`.  Hence the
edge count has the exact bound

`fragment + (p.n - slotTail) ≤ (fragment + 1) * frameArity * frameTheta`.

`edge_count_le_arity_pow` keeps the arity factor, matching the `arity ^ arityDeg`
factor of `AdaptiveStepLedger.local_bound`. The physical frame runs the
fragment/remainder exchanges with the width-one direct leaf, so this cost belongs
in ordinary work, not in the recursive call volume sum. For other producers,
`edge_count_le_of_arity_le` gives a sharp-scale count under polylogarithmic bounds
on both the arity and the fragment.

No step below assumes any comparison between the arity and the reserve. -/

/-- The native call factor is at least one. -/
theorem one_le_adaptiveNativeCallFactor (p m : ℕ) : 1 ≤ adaptiveNativeCallFactor p m := by
  simp only [adaptiveNativeCallFactor]
  omega

/-- The sharp charge is at least two. -/
theorem two_le_frameTheta (parameter n : ℕ) : 2 ≤ frameTheta parameter n := by
  rw [frameTheta_eq]
  have h1 : (1 : ℝ) ≤
      (adaptiveNativeCallFactor (framePrime parameter n) (frameArity parameter n) : ℝ) := by
    exact_mod_cast one_le_adaptiveNativeCallFactor _ _
  have h2 : (0 : ℝ) ≤ 2 * (frameReserve parameter n : ℝ) := by positivity
  linarith

theorem one_le_frameTheta (parameter n : ℕ) : 1 ≤ frameTheta parameter n :=
  le_trans (by norm_num) (two_le_frameTheta parameter n)

/-- **Exact edge-call count.** For every fragment policy the edge block costs at
most `(fragment + 1) * arity * theta` calls. -/
theorem edge_count_le_arity_mul_theta {parameter n fragment : ℕ} (hfr : fragment ≤ n) :
    ((fragment + (n - slotTail parameter n fragment) : ℕ) : ℝ) ≤
      ((fragment : ℝ) + 1) * (frameArity parameter n : ℝ) * frameTheta parameter n := by
  have hlt := tail_remainder_lt (parameter := parameter) (fragment := fragment) hfr
  have hle : fragment + (n - slotTail parameter n fragment) ≤ fragment + slotCount parameter n := by
    omega
  have hcast : ((fragment + (n - slotTail parameter n fragment) : ℕ) : ℝ) ≤
      (fragment : ℝ) + (slotCount parameter n : ℝ) := by
    have h' : ((fragment + (n - slotTail parameter n fragment) : ℕ) : ℝ) ≤
        ((fragment + slotCount parameter n : ℕ) : ℝ) := by exact_mod_cast hle
    simpa only [Nat.cast_add] using h'
  have hslot : (slotCount parameter n : ℝ) =
      2 * (frameReserve parameter n : ℝ) + (frameArity parameter n : ℝ) := by
    simp only [slotCount]
    push_cast
    ring
  rw [hslot] at hcast
  have hR : 2 * (frameReserve parameter n : ℝ) ≤ frameTheta parameter n :=
    two_mul_frameReserve_le_theta parameter n
  have hA : (2 : ℝ) ≤ (frameArity parameter n : ℝ) := by
    exact_mod_cast frameArity_ge_two parameter n
  have hT : (2 : ℝ) ≤ frameTheta parameter n := two_le_frameTheta parameter n
  have hF : (0 : ℝ) ≤ (fragment : ℝ) := Nat.cast_nonneg _
  have hAT : (frameArity parameter n : ℝ) + frameTheta parameter n ≤
      (frameArity parameter n : ℝ) * frameTheta parameter n := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (frameArity parameter n : ℝ) - 1)
      (by linarith : (0 : ℝ) ≤ frameTheta parameter n - 1)]
  have hAT1 : (1 : ℝ) ≤ (frameArity parameter n : ℝ) * frameTheta parameter n := by
    nlinarith [hA, hT]
  nlinarith [hcast, hR, hAT, hAT1, hF]

/-- The fragment-free policy: the edge block is bounded by `arity * theta`. -/
theorem zero_fragment_edge_count_le_arity_theta (parameter n : ℕ) :
    ((n - slotTail parameter n 0 : ℕ) : ℝ) ≤
      (frameArity parameter n : ℝ) * frameTheta parameter n := by
  have h := edge_count_le_arity_mul_theta (parameter := parameter) (fragment := 0)
    (Nat.zero_le n)
  have hL : ((0 + (n - slotTail parameter n 0) : ℕ) : ℝ) =
      ((n - slotTail parameter n 0 : ℕ) : ℝ) := by
    rw [Nat.zero_add]
  have hR : (((0 : ℕ) : ℝ) + 1) * (frameArity parameter n : ℝ) * frameTheta parameter n =
      (frameArity parameter n : ℝ) * frameTheta parameter n := by
    push_cast
    ring
  rw [hL, hR] at h
  exact h

/-- **Arity-scale edge count**, matching the `arity ^ arityDeg` factor of
`AdaptiveStepLedger.local_bound`.  This holds unconditionally, for every
fragment policy and every positive degree. -/
theorem edge_count_le_arity_pow {parameter n fragment arityDeg : ℕ} (hfr : fragment ≤ n)
    (hd : 1 ≤ arityDeg) :
    ((fragment + (n - slotTail parameter n fragment) : ℕ) : ℝ) ≤
      ((fragment : ℝ) + 1) * (frameArity parameter n : ℝ) ^ arityDeg *
        frameTheta parameter n := by
  have hbase := edge_count_le_arity_mul_theta (parameter := parameter) (fragment := fragment) hfr
  have hA2 : (2 : ℝ) ≤ (frameArity parameter n : ℝ) := by
    exact_mod_cast frameArity_ge_two parameter n
  have hpow : (frameArity parameter n : ℝ) ≤ (frameArity parameter n : ℝ) ^ arityDeg := by
    calc (frameArity parameter n : ℝ) = (frameArity parameter n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (frameArity parameter n : ℝ) ^ arityDeg := pow_le_pow_right₀ (by linarith) hd
  have hF1 : (0 : ℝ) ≤ (fragment : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) fragment]
  have hT0 : (0 : ℝ) ≤ frameTheta parameter n := frameTheta_nonneg parameter n
  have h1 : ((fragment : ℝ) + 1) * (frameArity parameter n : ℝ) * frameTheta parameter n ≤
      ((fragment : ℝ) + 1) * (frameArity parameter n : ℝ) ^ arityDeg *
        frameTheta parameter n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hF1) hT0
  exact le_trans hbase h1

/-- Polylogarithmic bounds `edgeMul * (2 + log) ^ wordDeg` on both the slot
arity and the leading fragment give a sharp-scale edge count with multiplier
`2 * edgeMul ^ 2` and exponent `2 * wordDeg`. -/
theorem edge_count_le_of_arity_le {parameter : ℕ} {fragment : Packet → ℕ}
    (hfits : ∀ p, fragment p ≤ p.n) {edgeMul : ℝ} (hEdgeMul : 1 ≤ edgeMul) {wordDeg : ℕ}
    (harity : ∀ p, (frameArity parameter p.n : ℝ) ≤
      edgeMul * (2 + packetLogWidth p) ^ wordDeg)
    (hfrag : ∀ p, (fragment p : ℝ) ≤ edgeMul * (2 + packetLogWidth p) ^ wordDeg) :
    ∀ p, ((fragment p + (p.n - slotTail parameter p.n (fragment p)) : ℕ) : ℝ) ≤
      (2 * edgeMul ^ 2) * (2 + packetLogWidth p) ^ (2 * wordDeg) *
        frameTheta parameter p.n := by
  intro p
  have hbase := edge_count_le_arity_mul_theta (parameter := parameter)
    (fragment := fragment p) (hfits p)
  have hL1 : (1 : ℝ) ≤ 2 + packetLogWidth p := by linarith [packetLogWidth_ge_one p]
  have hM1 : (1 : ℝ) ≤ (2 + packetLogWidth p) ^ wordDeg := one_le_pow₀ hL1
  have hE0 : (0 : ℝ) ≤ edgeMul := le_trans zero_le_one hEdgeMul
  have hEM1 : (1 : ℝ) ≤ edgeMul * (2 + packetLogWidth p) ^ wordDeg :=
    le_trans hEdgeMul (le_mul_of_one_le_right hE0 hM1)
  have hA : (frameArity parameter p.n : ℝ) ≤ edgeMul * (2 + packetLogWidth p) ^ wordDeg :=
    harity p
  have hF : (fragment p : ℝ) ≤ edgeMul * (2 + packetLogWidth p) ^ wordDeg := hfrag p
  have hF1 : (fragment p : ℝ) + 1 ≤ 2 * (edgeMul * (2 + packetLogWidth p) ^ wordDeg) := by
    linarith
  have hA0 : (0 : ℝ) ≤ (frameArity parameter p.n : ℝ) := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ frameTheta parameter p.n := frameTheta_nonneg parameter p.n
  have hsq : (2 + packetLogWidth p) ^ wordDeg * (2 + packetLogWidth p) ^ wordDeg =
      (2 + packetLogWidth p) ^ (2 * wordDeg) := by
    rw [← pow_add]
    congr 1
    omega
  have hprod : ((fragment p : ℝ) + 1) * (frameArity parameter p.n : ℝ) ≤
      (2 * (edgeMul * (2 + packetLogWidth p) ^ wordDeg)) *
        (edgeMul * (2 + packetLogWidth p) ^ wordDeg) := by
    nlinarith [hA, hF1, hEM1, hE0, hA0]
  have hstep : ((fragment p : ℝ) + 1) * (frameArity parameter p.n : ℝ) * frameTheta parameter p.n ≤
      2 * edgeMul ^ 2 * (2 + packetLogWidth p) ^ (2 * wordDeg) * frameTheta parameter p.n := by
    have h1 := mul_le_mul_of_nonneg_right hprod hT0
    have h2 : ((2 * (edgeMul * (2 + packetLogWidth p) ^ wordDeg)) *
        (edgeMul * (2 + packetLogWidth p) ^ wordDeg)) * frameTheta parameter p.n =
        2 * edgeMul ^ 2 * ((2 + packetLogWidth p) ^ wordDeg *
          (2 + packetLogWidth p) ^ wordDeg) * frameTheta parameter p.n := by ring
    rw [h2, hsq] at h1
    exact h1
  linarith [hbase, hstep]

/-- With no fragment, only the arity needs a polylogarithmic bound. -/
theorem zero_fragment_edge_count_le_of_arity_le {parameter : ℕ} {edgeMul : ℝ}
    {wordDeg : ℕ}
    (harity : ∀ p, (frameArity parameter p.n : ℝ) ≤
      edgeMul * (2 + packetLogWidth p) ^ wordDeg) :
    ∀ p, ((0 + (p.n - slotTail parameter p.n 0) : ℕ) : ℝ) ≤
      edgeMul * (2 + packetLogWidth p) ^ wordDeg * frameTheta parameter p.n := by
  intro p
  have hbase0 := zero_fragment_edge_count_le_arity_theta parameter p.n
  have hbase : ((0 + (p.n - slotTail parameter p.n 0) : ℕ) : ℝ) ≤
      (frameArity parameter p.n : ℝ) * frameTheta parameter p.n := by
    simpa only [Nat.cast_add, Nat.cast_zero, zero_add] using hbase0
  have hL1 : (1 : ℝ) ≤ 2 + packetLogWidth p := by linarith [packetLogWidth_ge_one p]
  have hM0 : (0 : ℝ) ≤ (2 + packetLogWidth p) ^ wordDeg :=
    le_trans zero_le_one (one_le_pow₀ hL1)
  have hT0 : (0 : ℝ) ≤ frameTheta parameter p.n := frameTheta_nonneg parameter p.n
  have h1 : (frameArity parameter p.n : ℝ) * frameTheta parameter p.n ≤
      edgeMul * (2 + packetLogWidth p) ^ wordDeg * frameTheta parameter p.n :=
    mul_le_mul_of_nonneg_right (harity p) hT0
  linarith [hbase, h1]

/-! ## 1c. Edge certificates for the compiled frame

`AdaptiveInterchangeFrameExec.compileWideFrame_calls_eq` identifies the emitted
recursive child list as the five main-stage lists followed by `reserveCalls`: the
fragment/remainder edge swaps are executed by the width-one **direct** leaf and
charged as ordinary work inside the frame body (the `edge` term of
`ordinary`). Consequently the edge component of `FrameLedgerInputs` is the empty
list and its three certificates are vacuous. A producer whose frame does spawn
recursive edge calls uses `edgeCalls` / `edgeCalls_contract` /
`edgeCalls_volume_le` / `edge_volume_sum` (§§3-4) instead, whose edge count is
supplied by `edge_count_le_arity_pow` (arity scale) or
`edge_count_le_of_arity_le` (sharp scale, under a polylog arity bound). -/

theorem empty_edges_contract {parameter cutoff : ℕ} :
    ∀ (p : Packet), cutoff < p.n → ∀ q ∈ ([] : List Packet),
      q.n * interchangeArity parameter p.n ≤ p.n :=
  fun _ _ q hq => absurd hq (by simp)

theorem empty_edges_volume_le {p : Packet} (Cf : ℝ) (df : ℕ) :
    ∀ q ∈ ([] : List Packet),
      (packetVolume q : ℝ) ≤ Cf * (2 + packetLogWidth p) ^ df * (packetVolume p : ℝ) :=
  fun q hq => absurd hq (by simp)

theorem empty_edges_volume_sum (parameter : ℕ) (p : Packet) {edgeMul : ℝ}
    (hEdgeMul : 0 ≤ edgeMul) (wordDeg : ℕ) :
    ((([] : List Packet).map (fun q => (packetVolume q : ℝ))).sum) ≤
      (edgeMul * (2 + packetLogWidth p) ^ wordDeg * frameTheta parameter p.n) *
        (packetVolume p : ℝ) := by
  have hL0 : (0 : ℝ) ≤ (2 + packetLogWidth p) ^ wordDeg := by
    have h : (1 : ℝ) ≤ 2 + packetLogWidth p := by linarith [packetLogWidth_ge_one p]
    exact le_trans zero_le_one (one_le_pow₀ h)
  have hT0 : (0 : ℝ) ≤ frameTheta parameter p.n := frameTheta_nonneg parameter p.n
  have hv0 : (0 : ℝ) ≤ (packetVolume p : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ edgeMul * (2 + packetLogWidth p) ^ wordDeg * frameTheta parameter p.n :=
    mul_nonneg (mul_nonneg hEdgeMul hL0) hT0
  simpa only [List.map_nil, List.sum_nil] using mul_nonneg h1 hv0

/-! ## 2. The reserve bank schedule -/

/-- The two reserve ranges around the main slots, as emitted by the reserve stage. -/
def reserveCutList (parameter : ℕ) (q : Packet) (fragment : ℕ) (hfr : fragment ≤ q.n) :
    List (Cut q.n) :=
  Cut.reserveCuts fragment (frameReserve parameter q.n) (frameArity parameter q.n)
    (slotWidth parameter q.n fragment) (slotWidth_fits (parameter := parameter) hfr)

/-- The emitted reserve calls of one wide frame. -/
def reserveCalls (parameter : ℕ) (q : Packet) (fragment : ℕ) (hfr : fragment ≤ q.n) :
    List Packet :=
  ((Cut.schedule q (reserveCutList parameter q fragment hfr)).1).map Slice.child

/-- The emitted edge calls of one wide frame: the leading fragment and the tail
remainder, all of width one. -/
def edgeCutList (parameter : ℕ) (q : Packet) (fragment : ℕ) (hfr : fragment ≤ q.n) :
    List (Cut q.n) :=
  Cut.edgeCuts (n := q.n) (head := fragment) (tail := slotTail parameter q.n fragment)
    (by show fragment ≤ fragment + slotCount parameter q.n * slotWidth parameter q.n fragment
        omega)
    (slotTail_le (parameter := parameter) hfr)

/-- The emitted edge calls of one wide frame. -/
def edgeCalls (parameter : ℕ) (q : Packet) (fragment : ℕ) (hfr : fragment ≤ q.n) :
    List Packet :=
  ((Cut.schedule q (edgeCutList parameter q fragment hfr)).1).map Slice.child

/-- One child-volume factor valid for every occurrence of a bank schedule. -/
def scheduleVolumeConst : ℕ := Classical.choose Cut.schedule_resources

theorem scheduleVolumeConst_spec (p : Packet) (cs : List (Cut p.n)) :
    ((Cut.schedule p cs).1.map Slice.child).map Packet.n = cs.map Cut.width ∧
      ∀ q ∈ (Cut.schedule p cs).1.map Slice.child,
        AdaptivePacketDirect.volume q + 1 ≤ scheduleVolumeConst * (AdaptivePacketDirect.volume p + 1) :=
  Classical.choose_spec Cut.schedule_resources p cs

theorem schedule_length {p : Packet} (cs : List (Cut p.n)) :
    ((Cut.schedule p cs).1.map Slice.child).length = cs.length := by
  have h := congrArg List.length (scheduleVolumeConst_spec p cs).1
  simpa only [List.length_map] using h

theorem schedule_widths {p : Packet} (cs : List (Cut p.n)) :
    ((Cut.schedule p cs).1.map Slice.child).map Packet.n = cs.map Cut.width :=
  (scheduleVolumeConst_spec p cs).1

theorem schedule_volume_le {p : Packet} (cs : List (Cut p.n)) {q : Packet}
    (hq : q ∈ (Cut.schedule p cs).1.map Slice.child) :
    AdaptivePacketDirect.volume q + 1 ≤
      scheduleVolumeConst * (AdaptivePacketDirect.volume p + 1) :=
  (scheduleVolumeConst_spec p cs).2 q hq

/-- A child width bound `C` gives a volume bound by `2 * C`. -/
theorem volume_le_two_mul_mul {p q : Packet} {C : ℕ}
    (h : AdaptivePacketDirect.volume q + 1 ≤ C * (AdaptivePacketDirect.volume p + 1)) :
    (packetVolume q : ℝ) ≤ (2 * (C : ℝ)) * (packetVolume p : ℝ) := by
  have h2 := packetVolume_add_one_le p
  have hnat : packetVolume q ≤ 2 * C * packetVolume p := by nlinarith
  have hcast : (packetVolume q : ℝ) ≤ ((2 * C * packetVolume p : ℕ) : ℝ) := by
    exact_mod_cast hnat
  simpa [Nat.cast_mul, mul_assoc] using hcast

/-- Length, width, contraction and volume facts for the reserve bank schedule. -/
theorem reserveCalls_length (parameter : ℕ) (q : Packet) (fragment : ℕ) (hfr : fragment ≤ q.n) :
    (reserveCalls parameter q fragment hfr).length = 2 * frameReserve parameter q.n := by
  rw [reserveCalls, schedule_length, reserveCutList, Cut.reserveCuts_length]

theorem reserveCalls_n (parameter : ℕ) (q : Packet) (fragment : ℕ) (hfr : fragment ≤ q.n)
    {r : Packet} (hr : r ∈ reserveCalls parameter q fragment hfr) :
    r.n = slotWidth parameter q.n fragment := by
  have hmem : r.n ∈ (reserveCutList parameter q fragment hfr).map Cut.width := by
    rw [← schedule_widths]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  simp only [reserveCutList, Cut.reserveCuts, List.map_append, List.map_map, List.mem_append, List.mem_map,
    Function.comp_def] at hmem
  rcases hmem with ⟨j, _, hw⟩ | ⟨j, _, hw⟩ <;> exact hw.symm

/-- Every reserve call contracts the width by the slot arity. -/
theorem reserveCalls_contract {parameter : ℕ} {q : Packet} {fragment : ℕ} (hfr : fragment ≤ q.n)
    {r : Packet} (hr : r ∈ reserveCalls parameter q fragment hfr) :
    r.n * interchangeArity parameter q.n ≤ q.n := by
  have hwidth := reserveCalls_n parameter q fragment hfr hr
  refine child_mul_arity_le_of_slot (parameter := parameter) (width := q.n) (fragment := fragment)
    (reserve := frameReserve parameter q.n) (child := r.n) ?_
  rw [hwidth]
  rfl

theorem reserveCalls_volume (parameter : ℕ) (q : Packet) (fragment : ℕ) (hfr : fragment ≤ q.n)
    {r : Packet} (hr : r ∈ reserveCalls parameter q fragment hfr) :
    AdaptivePacketDirect.volume r + 1 ≤
      scheduleVolumeConst * (AdaptivePacketDirect.volume q + 1) :=
  schedule_volume_le _ hr

theorem reserveCalls_volume_le (parameter : ℕ) (q : Packet) (fragment : ℕ) (hfr : fragment ≤ q.n)
    {r : Packet} (hr : r ∈ reserveCalls parameter q fragment hfr) :
    (packetVolume r : ℝ) ≤ (2 * (scheduleVolumeConst : ℝ)) * (packetVolume q : ℝ) :=
  volume_le_two_mul_mul (reserveCalls_volume parameter q fragment hfr hr)

/-! ## 3. The edge bank schedule -/

theorem edgeCalls_length (parameter : ℕ) (q : Packet) (fragment : ℕ) (hfr : fragment ≤ q.n) :
    (edgeCalls parameter q fragment hfr).length =
      fragment + (q.n - slotTail parameter q.n fragment) := by
  rw [edgeCalls, schedule_length, edgeCutList, Cut.edgeCuts_length]

theorem edgeCalls_n (parameter : ℕ) (q : Packet) (fragment : ℕ) (hfr : fragment ≤ q.n)
    {r : Packet} (hr : r ∈ edgeCalls parameter q fragment hfr) :
    r.n = 1 := by
  have hmem : r.n ∈ (edgeCutList parameter q fragment hfr).map Cut.width := by
    rw [← schedule_widths]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  simp only [edgeCutList, Cut.edgeCuts, List.map_append, List.map_map, List.mem_append,
    List.mem_map, Function.comp_def] at hmem
  rcases hmem with ⟨j, _, hw⟩ | ⟨j, _, hw⟩ <;> exact hw.symm

/-- Every edge call contracts the width by the slot arity. -/
theorem edgeCalls_contract {parameter : ℕ} {q : Packet} {fragment : ℕ} (hfr : fragment ≤ q.n)
    (hcut : (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + q.n))
    {r : Packet} (hr : r ∈ edgeCalls parameter q fragment hfr) :
    r.n * interchangeArity parameter q.n ≤ q.n := by
  have hwidth := edgeCalls_n parameter q fragment hfr hr
  refine child_mul_arity_le_of_le_one (parameter := parameter) (width := q.n) hcut ?_
  rw [hwidth]

theorem edgeCalls_volume (parameter : ℕ) (q : Packet) (fragment : ℕ) (hfr : fragment ≤ q.n)
    {r : Packet} (hr : r ∈ edgeCalls parameter q fragment hfr) :
    AdaptivePacketDirect.volume r + 1 ≤
      scheduleVolumeConst * (AdaptivePacketDirect.volume q + 1) :=
  schedule_volume_le _ hr

theorem edgeCalls_volume_le (parameter : ℕ) (q : Packet) (fragment : ℕ) (hfr : fragment ≤ q.n)
    {r : Packet} (hr : r ∈ edgeCalls parameter q fragment hfr) :
    (packetVolume r : ℝ) ≤ (2 * (scheduleVolumeConst : ℝ)) * (packetVolume q : ℝ) :=
  volume_le_two_mul_mul (edgeCalls_volume parameter q fragment hfr hr)

/-! ## 4. Sharp volume sums over the two bank schedules -/

/-- Sum of child volumes over a list with `C`-bounded volumes and length at most `M`. -/
theorem sum_volume_le_mul {p : Packet} {children : List Packet} {C M : ℝ}
    (hC : 0 ≤ C)
    (hcount : (children.length : ℝ) ≤ M)
    (hchild : ∀ q ∈ children, (packetVolume q : ℝ) ≤ C * (packetVolume p : ℝ)) :
    (children.map (fun q => (packetVolume q : ℝ))).sum ≤ (C * M) * (packetVolume p : ℝ) := by
  have hsum : (children.map (fun q => (packetVolume q : ℝ))).sum ≤
      (children.length : ℝ) * (C * (packetVolume p : ℝ)) := by
    have h := List.sum_le_length_nsmul (children.map (fun q => (packetVolume q : ℝ)))
      (C * (packetVolume p : ℝ)) (by
        intro x hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact hchild q hq)
    simpa [List.length_map, nsmul_eq_mul] using h
  have hvol : 0 ≤ (packetVolume p : ℝ) := Nat.cast_nonneg _
  calc (children.map (fun q => (packetVolume q : ℝ))).sum
      ≤ (children.length : ℝ) * (C * (packetVolume p : ℝ)) := hsum
    _ ≤ M * (C * (packetVolume p : ℝ)) := mul_le_mul_of_nonneg_right hcount (mul_nonneg hC hvol)
    _ = (C * M) * (packetVolume p : ℝ) := by ring

/-- The reserve block costs at most `2 * scheduleVolumeConst * theta` per unit volume. -/
theorem reserve_volume_sum (parameter : ℕ) (p : Packet) (fragment : ℕ) (hfr : fragment ≤ p.n)
    (wordDeg : ℕ) :
    ((reserveCalls parameter p fragment hfr).map (fun q => (packetVolume q : ℝ))).sum ≤
      ((2 * (scheduleVolumeConst : ℝ)) * (2 + packetLogWidth p) ^ wordDeg *
        frameTheta parameter p.n) * (packetVolume p : ℝ) := by
  have hC : (0 : ℝ) ≤ 2 * (scheduleVolumeConst : ℝ) := by positivity
  have hcount : ((reserveCalls parameter p fragment hfr).length : ℝ) ≤
      (2 + packetLogWidth p) ^ wordDeg * frameTheta parameter p.n := by
    have hlen : ((reserveCalls parameter p fragment hfr).length : ℝ) =
        2 * (frameReserve parameter p.n : ℝ) := by
      rw [reserveCalls_length]; push_cast; ring
    rw [hlen]
    have hone : (1 : ℝ) ≤ (2 + packetLogWidth p) ^ wordDeg :=
      one_le_pow₀ (by linarith [packetLogWidth_ge_one p])
    calc 2 * (frameReserve parameter p.n : ℝ) ≤ frameTheta parameter p.n :=
          two_mul_frameReserve_le_theta parameter p.n
      _ = 1 * frameTheta parameter p.n := (one_mul _).symm
      _ ≤ (2 + packetLogWidth p) ^ wordDeg * frameTheta parameter p.n :=
          mul_le_mul_of_nonneg_right hone (frameTheta_nonneg parameter p.n)
  have hchild : ∀ q ∈ reserveCalls parameter p fragment hfr,
      (packetVolume q : ℝ) ≤ (2 * (scheduleVolumeConst : ℝ)) * (packetVolume p : ℝ) :=
    fun q hq => reserveCalls_volume_le parameter p fragment hfr hq
  have hmain := sum_volume_le_mul (p := p) (C := 2 * (scheduleVolumeConst : ℝ))
    (M := (2 + packetLogWidth p) ^ wordDeg * frameTheta parameter p.n) hC hcount hchild
  simpa only [mul_assoc] using hmain

/-- Restoring modified records does not change the volume of the parent layout. -/
theorem restore_volume (s : Slice) (bits : PacketAddress s.child → List Bool)
    (width : ∀ k, (bits k).length = s.child.w) :
    packetVolume (s.restore bits width) = packetVolume s.parent := rfl

/-- The reserve schedule must be taken on the bank *after* the main-stage
permutation. Its sharp volume charge transfers to the original packet without
identifying the underlying record data or equating the resulting child packets. -/
theorem reserve_volume_sum_of_geometry (parameter : ℕ) {p restored : Packet}
    (hn : restored.n = p.n) (hv : packetVolume restored = packetVolume p)
    (fragment : ℕ) (hfr : fragment ≤ restored.n) (wordDeg : ℕ) :
    ((reserveCalls parameter restored fragment hfr).map (fun q => (packetVolume q : ℝ))).sum ≤
      ((2 * (scheduleVolumeConst : ℝ)) * (2 + packetLogWidth p) ^ wordDeg *
        frameTheta parameter p.n) * (packetVolume p : ℝ) := by
  have hlog : packetLogWidth restored = packetLogWidth p := by
    simp only [packetLogWidth, hn]
  simpa only [hn, hv, hlog] using reserve_volume_sum parameter restored fragment hfr wordDeg

/-- The edge block costs at most `2 * scheduleVolumeConst * edgeMul * (2+log)^wordDeg * theta`
per unit volume, where `edgeMul` bounds the number of edge calls polynomially. -/
theorem edge_volume_sum (parameter : ℕ) (p : Packet) (fragment : ℕ) (hfr : fragment ≤ p.n)
    (wordDeg : ℕ) {edgeMul : ℝ}
    (hcount : ((fragment + (p.n - slotTail parameter p.n fragment) : ℕ) : ℝ) ≤
      edgeMul * (2 + packetLogWidth p) ^ wordDeg * frameTheta parameter p.n) :
    ((edgeCalls parameter p fragment hfr).map (fun q => (packetVolume q : ℝ))).sum ≤
      ((2 * (scheduleVolumeConst : ℝ)) * edgeMul * (2 + packetLogWidth p) ^ wordDeg *
        frameTheta parameter p.n) * (packetVolume p : ℝ) := by
  have hC : (0 : ℝ) ≤ 2 * (scheduleVolumeConst : ℝ) := by positivity
  have hlen : ((edgeCalls parameter p fragment hfr).length : ℝ) =
      ((fragment + (p.n - slotTail parameter p.n fragment) : ℕ) : ℝ) := by
    rw [edgeCalls_length]
  have hcount' : ((edgeCalls parameter p fragment hfr).length : ℝ) ≤
      edgeMul * (2 + packetLogWidth p) ^ wordDeg * frameTheta parameter p.n := by
    rw [hlen]; exact hcount
  have hchild : ∀ q ∈ edgeCalls parameter p fragment hfr,
      (packetVolume q : ℝ) ≤ (2 * (scheduleVolumeConst : ℝ)) * (packetVolume p : ℝ) :=
    fun q hq => edgeCalls_volume_le parameter p fragment hfr hq
  have hmain := sum_volume_le_mul (p := p) (C := 2 * (scheduleVolumeConst : ℝ))
    (M := edgeMul * (2 + packetLogWidth p) ^ wordDeg * frameTheta parameter p.n) hC hcount' hchild
  simpa only [mul_assoc] using hmain

/-! ## 5. Assembly of the step ledger -/

/-- **Exact remaining obligations on the wide-frame producer.**

Everything here is data proved about the concrete emitted frame; this structure is
the interface at which this file discharges the reserve component and accepts
certificates for any recursive edges. -/
structure FrameLedgerInputs where
  parameter : ℕ
  parameter_pos : 1 ≤ parameter
  cutoff : ℕ
  cutoff_ge : adaptiveCutoffAt parameter ≤ cutoff + 1
  /-- Number of leading digits moved to the fragment (width-one edge swaps). -/
  fragment : Packet → ℕ
  fragmentFits : ∀ p, fragment p ≤ p.n
  /-- The actual packet after the main-slot stage and before reserve processing. -/
  reserveParent : Packet → Packet
  reserveParent_width : ∀ p, (reserveParent p).n = p.n
  reserveParent_volume : ∀ p, packetVolume (reserveParent p) = packetVolume p
  /-- Common scaling exponent of the sharp volume sums. -/
  wordDeg : ℕ
  /-- The five main-slot sub-stages as one child list. -/
  mainCalls : Packet → List Packet
  main_contract : ∀ p, cutoff < p.n → ∀ q ∈ mainCalls p,
    q.n * interchangeArity parameter p.n ≤ p.n
  mainMul : ℝ
  mainMul_nonneg : 0 ≤ mainMul
  main_volume_sum : ∀ p, cutoff < p.n →
    ((mainCalls p).map (fun q => (packetVolume q : ℝ))).sum ≤
      (mainMul * (2 + packetLogWidth p) ^ wordDeg * frameTheta parameter p.n) * (packetVolume p : ℝ)
  childVolConst : ℝ
  childVolConst_ge_one : 1 ≤ childVolConst
  childVolDeg : ℕ
  main_volume_le : ∀ p, cutoff < p.n → ∀ q ∈ mainCalls p,
    (packetVolume q : ℝ) ≤ childVolConst * (2 + packetLogWidth p) ^ childVolDeg * (packetVolume p : ℝ)
  /-- The recursive edge calls spawned by the frame. Empty for the compiled
  wide frame: `compileWideFrame_calls_eq` lists only the main-stage and reserve
  calls. The fragment/remainder exchanges are ordinary work. -/
  edgeCalls : Packet → List Packet
  edge_contract : ∀ p, cutoff < p.n → ∀ q ∈ edgeCalls p,
    q.n * interchangeArity parameter p.n ≤ p.n
  edgeMul : ℝ
  edgeMul_nonneg : 0 ≤ edgeMul
  edge_volume_le : ∀ p, cutoff < p.n → ∀ q ∈ edgeCalls p,
    (packetVolume q : ℝ) ≤
      childVolConst * (2 + packetLogWidth p) ^ childVolDeg * (packetVolume p : ℝ)
  edge_volume_sum : ∀ p, cutoff < p.n →
    ((edgeCalls p).map (fun q => (packetVolume q : ℝ))).sum ≤
      (edgeMul * (2 + packetLogWidth p) ^ wordDeg * frameTheta parameter p.n) *
        (packetVolume p : ℝ)
  work : Packet → ℕ
  cells : Packet → ℕ
  stack : Packet → ℕ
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

namespace FrameLedgerInputs

/-- Shared polynomial child-volume factor, covering main, reserve and edge calls. -/
def childConst (F : FrameLedgerInputs) : ℝ :=
  max F.childVolConst (2 * (scheduleVolumeConst : ℝ))

theorem one_le_childConst (F : FrameLedgerInputs) : 1 ≤ F.childConst :=
  le_trans F.childVolConst_ge_one (le_max_left _ _)

theorem main_le_childConst (F : FrameLedgerInputs) {p q : Packet}
    (h : (packetVolume q : ℝ) ≤
      F.childVolConst * (2 + packetLogWidth p) ^ F.childVolDeg * (packetVolume p : ℝ)) :
    (packetVolume q : ℝ) ≤
      F.childConst * (2 + packetLogWidth p) ^ F.childVolDeg * (packetVolume p : ℝ) := by
  have hy : (0 : ℝ) ≤ (2 + packetLogWidth p) ^ F.childVolDeg := by
    have h2y : (0 : ℝ) < 2 + packetLogWidth p := by linarith [packetLogWidth_ge_one p]
    positivity
  have hvol : (0 : ℝ) ≤ (packetVolume p : ℝ) := Nat.cast_nonneg _
  have hstep : F.childVolConst *
        ((2 + packetLogWidth p) ^ F.childVolDeg * (packetVolume p : ℝ)) ≤
      F.childConst * ((2 + packetLogWidth p) ^ F.childVolDeg * (packetVolume p : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hy hvol)
  have hstep' : F.childVolConst * (2 + packetLogWidth p) ^ F.childVolDeg * (packetVolume p : ℝ) ≤
      F.childConst * (2 + packetLogWidth p) ^ F.childVolDeg * (packetVolume p : ℝ) := by
    simpa only [mul_assoc] using hstep
  exact le_trans h hstep'

theorem bank_le_childConst (F : FrameLedgerInputs) {p q : Packet}
    (h : (packetVolume q : ℝ) ≤ (2 * (scheduleVolumeConst : ℝ)) * (packetVolume p : ℝ)) :
    (packetVolume q : ℝ) ≤
      F.childConst * (2 + packetLogWidth p) ^ F.childVolDeg * (packetVolume p : ℝ) := by
  have hy1 : (1 : ℝ) ≤ (2 + packetLogWidth p) ^ F.childVolDeg :=
    one_le_pow₀ (by linarith [packetLogWidth_ge_one p])
  have hvol : (0 : ℝ) ≤ (packetVolume p : ℝ) := Nat.cast_nonneg _
  have hstep : (2 * (scheduleVolumeConst : ℝ)) * (packetVolume p : ℝ) ≤
      F.childConst * (packetVolume p : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hvol
  refine le_trans h (le_trans hstep ?_)
  calc F.childConst * (packetVolume p : ℝ)
      = F.childConst * 1 * (packetVolume p : ℝ) := by ring
    _ ≤ F.childConst * (2 + packetLogWidth p) ^ F.childVolDeg * (packetVolume p : ℝ) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy1 (le_trans zero_le_one
          (one_le_childConst F))) hvol

/-- Schedule reserve calls on the post-main records, not on the input records. -/
def reserveChildren (F : FrameLedgerInputs) (p : Packet) : List Packet :=
  reserveCalls F.parameter (F.reserveParent p) (F.fragment p)
    (by rw [F.reserveParent_width]; exact F.fragmentFits p)

/-- The full step ledger, with the reserve and edge components filled in. -/
def ledger (F : FrameLedgerInputs) : AdaptiveStepLedger where
  parameter := F.parameter
  parameter_pos := F.parameter_pos
  cutoff := F.cutoff
  cutoff_ge := F.cutoff_ge
  mainCalls := F.mainCalls
  reserveCalls := F.reserveChildren
  edgeCalls := F.edgeCalls
  work := F.work
  cells := F.cells
  stack := F.stack
  main_contract := F.main_contract
  reserve_contract := fun p _ q hq => by
    have hfit : F.fragment p ≤ (F.reserveParent p).n := by
      rw [F.reserveParent_width]; exact F.fragmentFits p
    simpa only [F.reserveParent_width] using
      reserveCalls_contract (parameter := F.parameter) hfit hq
  edge_contract := F.edge_contract
  wordDeg := F.wordDeg
  mainMul := F.mainMul
  reserveMul := 2 * (scheduleVolumeConst : ℝ)
  edgeMul := F.edgeMul
  mainMul_nonneg := F.mainMul_nonneg
  reserveMul_nonneg := by positivity
  edgeMul_nonneg := F.edgeMul_nonneg
  main_volume_sum := fun p hp => by
    simpa only [frameTheta, framePrime, frameArity] using F.main_volume_sum p hp
  reserve_volume_sum := fun p _ => by
    simpa only [reserveChildren, frameTheta, framePrime, frameArity] using
      reserve_volume_sum_of_geometry F.parameter (F.reserveParent_width p)
        (F.reserveParent_volume p) (F.fragment p)
        (by rw [F.reserveParent_width]; exact F.fragmentFits p) F.wordDeg
  edge_volume_sum := fun p hp => by
    simpa only [frameTheta, framePrime, frameArity] using F.edge_volume_sum p hp
  childVolConst := F.childConst
  childVolConst_ge_one := F.one_le_childConst
  childVolDeg := F.childVolDeg
  child_volume_le := fun p hp q hq => by
    simp only [List.mem_append] at hq
    rcases hq with (hm | hr) | he
    · exact F.main_le_childConst (F.main_volume_le p hp q hm)
    · have hfit : F.fragment p ≤ (F.reserveParent p).n := by
        rw [F.reserveParent_width]; exact F.fragmentFits p
      apply F.bank_le_childConst
      simpa only [F.reserveParent_volume] using
        reserveCalls_volume_le F.parameter (F.reserveParent p) (F.fragment p) hfit hr
    · exact F.main_le_childConst (F.edge_volume_le p hp q he)
  localConst := F.localConst
  localConst_nonneg := F.localConst_nonneg
  logDeg := F.logDeg
  arityDeg := F.arityDeg
  setupCoeff := F.setupCoeff
  setupCoeff_nonneg := F.setupCoeff_nonneg
  setup_budget := F.setup_budget
  local_bound := F.local_bound

/-- The emitted child list of the assembled ledger is exactly
`mainCalls ++ reserveCalls ++ edgeCalls` at the concrete slot geometry. -/
theorem calls (F : FrameLedgerInputs) (p : Packet) :
    (F.ledger).calls p =
      F.mainCalls p ++ F.reserveChildren p ++ F.edgeCalls p := rfl

/-- All five quantitative fields, packaged as one-frame rates. -/
def rates (F : FrameLedgerInputs) : AdaptiveStepRates := (F.ledger).toRates

theorem rates_calls (F : FrameLedgerInputs) (p : Packet) :
    (F.rates).calls p = F.mainCalls p ++ F.reserveChildren p ++ F.edgeCalls p := rfl

/-- Field 1 (`NativePacketStep.smaller`) for the assembled frame. -/
theorem smaller (F : FrameLedgerInputs) :
    ∀ p, F.cutoff < p.n → ∀ q ∈ (F.rates).calls p, q.n < p.n :=
  (F.ledger).smaller

/-- Field 2 (`NativePacketStep.drop`) for the assembled frame. -/
theorem drop (F : FrameLedgerInputs) :
    ∀ p, F.cutoff < p.n → ∀ q ∈ (F.rates).calls p,
      descentRate F.parameter * Real.sqrt (packetLogWidth p) ≤
        packetLogWidth p - packetLogWidth q :=
  (F.ledger).drop

/-- Field 3 (`NativePacketStep.charge`) for the assembled frame. -/
theorem charge (F : FrameLedgerInputs) :
    ∀ p, F.cutoff < p.n → (((F.rates).calls p).map packetScale).sum ≤
      Real.exp ((F.rates).excess * adaptiveSharpOneFrameProfile (packetLogWidth p)) *
        packetScale p :=
  (F.ledger).charge

/-- Field 4 (`NativePacketStep.inflate`) for the assembled frame. -/
theorem inflate (F : FrameLedgerInputs) :
    ∀ p, F.cutoff < p.n → ∀ q ∈ (F.rates).calls p, (packetVolume q : ℝ) ≤
      (packetVolume p : ℝ) *
        Real.exp ((F.rates).growth * Real.log (2 + packetLogWidth p)) :=
  (F.ledger).inflate

/-- Field 5 (`NativePacketStep.prices`) for the assembled frame. -/
theorem prices (F : FrameLedgerInputs) :
    ∀ p, F.cutoff < p.n →
      ((max ((F.rates).work p) (max ((F.rates).cells p) ((F.rates).stack p)) : ℕ) : ℝ) ≤
        (F.rates).ordinary * (packetVolume p : ℝ) *
          Real.exp ((1 / 24 : ℝ) * packetLogWidth p) :=
  (F.ledger).prices

end FrameLedgerInputs

end

end AdaptiveTape.NativeLedger

#print axioms AdaptiveTape.NativeLedger.reserveCalls_length
#print axioms AdaptiveTape.NativeLedger.reserveCalls_contract
#print axioms AdaptiveTape.NativeLedger.zero_fragment_edge_count_le_theta
#print axioms AdaptiveTape.NativeLedger.two_le_frameTheta
#print axioms AdaptiveTape.NativeLedger.edge_count_le_arity_mul_theta
#print axioms AdaptiveTape.NativeLedger.zero_fragment_edge_count_le_arity_theta
#print axioms AdaptiveTape.NativeLedger.edge_count_le_arity_pow
#print axioms AdaptiveTape.NativeLedger.edge_count_le_of_arity_le
#print axioms AdaptiveTape.NativeLedger.zero_fragment_edge_count_le_of_arity_le
#print axioms AdaptiveTape.NativeLedger.empty_edges_contract
#print axioms AdaptiveTape.NativeLedger.empty_edges_volume_le
#print axioms AdaptiveTape.NativeLedger.empty_edges_volume_sum
#print axioms AdaptiveTape.NativeLedger.edgeCalls_contract
#print axioms AdaptiveTape.NativeLedger.reserve_volume_sum
#print axioms AdaptiveTape.NativeLedger.restore_volume
#print axioms AdaptiveTape.NativeLedger.reserve_volume_sum_of_geometry
#print axioms AdaptiveTape.NativeLedger.edge_volume_sum
#print axioms AdaptiveTape.NativeLedger.FrameLedgerInputs.calls
#print axioms AdaptiveTape.NativeLedger.FrameLedgerInputs.ledger
#print axioms AdaptiveTape.NativeLedger.FrameLedgerInputs.smaller
#print axioms AdaptiveTape.NativeLedger.FrameLedgerInputs.charge
#print axioms AdaptiveTape.NativeLedger.FrameLedgerInputs.drop
#print axioms AdaptiveTape.NativeLedger.FrameLedgerInputs.inflate
#print axioms AdaptiveTape.NativeLedger.FrameLedgerInputs.prices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
