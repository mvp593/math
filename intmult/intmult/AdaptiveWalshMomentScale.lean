/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentTerminal

/-! # The weighted scale of a moment row: envelope, criterion, and its failure

`Reached.MomentRowBound` is the per-column headroom of the live forward moment
sweep:

`∀ n, (∑ j : Fin (walshShiftCount k), ‖(j : ℂ) ^ l * value k (x j n)‖) + walshShiftCount k / 2 ^ (70k) ≤ 2 ^ (24k)`.

Every term of that sum carries the moment weight `j ^ l`, where `j` runs over
the whole shift bank `Fin (walshShiftCount k)` and `l < walshRepairChecks k`.
This file discharges the bound from magnitudes alone and records exactly where
that succeeds and where it cannot.

## The weighted column bound

The only data the endpoint supplies about the source bank is a magnitude
envelope. Each column of the row has `walshShiftCount k` terms, and the `j`-th
term of the column is `j ^ l` times one source magnitude, so the envelope `E`
gives the worst-case column

`∑ j, j ^ l * E = E * ∑ j, j ^ l ≤ E * (walshShiftCount k) ^ (l + 1)`

(`momentColumn_le_pow`). The last factor — `(max j) ^ s` with `s = l + 1` — is
the whole content: the column is *weighted*, and any estimate that drops `j ^ l`
understates it by the factor `(walshShiftCount k) ^ (l + 1)`.

## The discharge

`MomentScale k l E` is that explicit inequality
(`E * J ^ (l + 1) + J / 2 ^ (70k) ≤ 2 ^ (24k)`, `J = walshShiftCount k`), and
`momentRowBound_of_envelope` turns an envelope `E` on the bank plus
`MomentScale` into `MomentRowBound` — no moment bank, no child chain, no
supplied schedule. `momentRowBound_of_endpointEnvelope` instantiates the
envelope at the pinned endpoint scale `2 ^ (17k)`, and
`readyAt_level_one_of_envelope` feeds the resulting budgets to
`walshForwardMomentConversion_readyAt_level_one`, so at `s.level = 1` the
readiness charge is an explicit arithmetic inequality instead of an opaque
per-column headroom.

Two source banks are distinguished here. `EndpointSourceEnvelope` is the
*original* bank: it is the input side of the pinned node contract, whose
`RunAccurateAt` hypothesis `‖nodeValues (a+1) (fractionBits k) s x‖ ≤ 2 ^ (17k)`
bounds every active record (`activeEnvelope_of_nodeValues`). The
*predicted* bank of the repair path is not a family of fixed-point records with
a pinned envelope — its entries are the exact Hermite fractions produced by
`walshPredictorFromWindow` — so it can only be fed to the general `MomentScale`
form with its own envelope; both instantiations are the same weighted criterion,
and the file keeps them separate (`MomentScale` is stated for an arbitrary `E`).

## The failure at the pinned parameters

`walshShiftCount k = 2 ^ (6 * d ^ 2)` with `d = walshShiftDegree k`, while the
moment degree runs up to `walshRepairChecks k = walshShiftCount k / q ^ 3`. So
the weighted column is `2 ^ (6 * d ^ 2 * (l + 1))`, and it fits the `2 ^ (24k)`
check width only while `6 * d ^ 2 * (l + 1) ≲ 7k` (`momentScale_of_criterion`,
the exact criterion in the pinned parameters). At the small pinned widths this
fails by a wide margin: for `k = 1` the parameters are `walshShiftCount 1 = 2^24`
and `walshRepairChecks 1 = 621378`, so the top column is
`2 ^ (24 * 621378)`, while the whole check headroom above the `2 ^ (17k)` source
scale is `2 ^ (7k) = 2 ^ 7`. Consequently `MomentScale` is false at `k = 1`
(`momentScale_false_one`) and — more importantly — `MomentRowBound` itself is
false there for an admissible bank (`not_momentRowBound_unitBank`): a single
nonzero record at the top shift index already exceeds the width. Hence no
level-1 readiness theorem can discharge the row bound from the endpoint envelope
alone for all `k` (`not_endpointEnvelope_discharge`).

## The eventual bound

The same criterion does hold for all sufficiently large `k`, because
`6 * d ^ 2 ≤ (log₂ (2 + k)) / 2` eventually (`twelve_degree_sq_le_log`): `d` is
only polylogarithmic in `k`, while the check headroom `7k` is linear. So
`eventually_momentCriterion`, `eventually_momentScale` and finally
`eventually_readyAt_level_one` close the level-1 readiness from the endpoint
envelope and the volume bound alone, at an explicit (astronomically large)
threshold. Level `≥ 2` is not touched: at higher levels the conversion's
children are again `Ready` at the child shape, which is a recursive obligation,
not a magnitude statement.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open private asRecord from AdaptiveWalshMomentPacket

/-! ## The weighted shift column of a moment row -/

/-- Every entry of a shift column is dominated by the last entry, because the
moment weight `j ^ l` is monotone in the shift index. -/
theorem momentColumn_term_le {J l : ℕ} (j : Fin J) :
    (j.val : ℝ) ^ l ≤ (J : ℝ) ^ l := by
  have h : (j.val : ℝ) ≤ (J : ℝ) := by
    exact_mod_cast Nat.le_of_lt j.isLt
  exact pow_le_pow_left₀ (by positivity) h l

/-- The weighted column of a moment row has `J = walshShiftCount k` entries each
dominated by `J ^ l`, so it is at most `J * J ^ l`. -/
theorem momentColumn_le {J l : ℕ} :
    (∑ j : Fin J, (j.val : ℝ) ^ l) ≤ (J : ℝ) * (J : ℝ) ^ l := by
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ
    simp
  · calc (∑ j : Fin J, (j.val : ℝ) ^ l)
        ≤ ∑ _j : Fin J, (J : ℝ) ^ l :=
          Finset.sum_le_sum fun j _ => momentColumn_term_le j
      _ = (J : ℝ) * (J : ℝ) ^ l := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The column bound in the `(max j) ^ s` form, with `s = l + 1`. -/
theorem momentColumn_le_pow {J l : ℕ} :
    (∑ j : Fin J, (j.val : ℝ) ^ l) ≤ (J : ℝ) ^ (l + 1) := by
  refine (momentColumn_le (J := J) (l := l)).trans_eq ?_
  rw [pow_succ]
  ring

/-! ## From a source envelope to the weighted row -/

/-- **The weighted row from magnitudes.** A bank whose records all have value
inside `E` gives a weighted moment column inside `E * (max j) ^ (l + 1)`. -/
theorem momentRow_weighted_le {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) (n : ℕ) (E : ℝ)
    (hE0 : 0 ≤ E)
    (hE : ∀ j : Fin (walshShiftCount k),
      ‖FixedPoint.value k (asRecord width (x j n))‖ ≤ E) :
    (∑ j : Fin (walshShiftCount k),
        ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (asRecord width (x j n))‖)
      ≤ E * (walshShiftCount k : ℝ) ^ (l.val + 1) := by
  have hterm : ∀ j : Fin (walshShiftCount k),
      ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (asRecord width (x j n))‖
        = (j.val : ℝ) ^ l.val * ‖FixedPoint.value k (asRecord width (x j n))‖ := by
    intro j
    rw [norm_mul, norm_pow, Complex.norm_natCast]
  calc (∑ j : Fin (walshShiftCount k),
        ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (asRecord width (x j n))‖)
      = ∑ j : Fin (walshShiftCount k),
          (j.val : ℝ) ^ l.val * ‖FixedPoint.value k (asRecord width (x j n))‖ :=
        Finset.sum_congr rfl fun j _ => hterm j
    _ ≤ ∑ j : Fin (walshShiftCount k), (j.val : ℝ) ^ l.val * E :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hE j) (by positivity)
    _ = (∑ j : Fin (walshShiftCount k), (j.val : ℝ) ^ l.val) * E := by
        rw [Finset.sum_mul]
    _ ≤ (walshShiftCount k : ℝ) ^ (l.val + 1) * E :=
        mul_le_mul_of_nonneg_right (momentColumn_le_pow (J := walshShiftCount k)) hE0
    _ = E * (walshShiftCount k : ℝ) ^ (l.val + 1) := by ring

/-- The explicit scale condition on a moment cell: the worst admissible weighted
column plus the accumulated rounding of the row fits the check width. -/
def MomentScale (k l : ℕ) (E : ℝ) : Prop :=
  E * (walshShiftCount k : ℝ) ^ (l + 1) +
      (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) ≤ (2 : ℝ) ^ (24 * k)

/-- **The row bound from a source envelope.** No moment bank, no supplied
schedule and no child chain: the only hypotheses are the envelope on the source
bank and the explicit inequality `MomentScale`. -/
theorem momentRowBound_of_envelope {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) (E : ℝ)
    (hE0 : 0 ≤ E)
    (hE : ∀ j : Fin (walshShiftCount k), ∀ n : ℕ,
      ‖FixedPoint.value k (asRecord width (x j n))‖ ≤ E)
    (hscale : MomentScale k l.val E) :
    Reached.MomentRowBound width x l := by
  unfold MomentScale at hscale
  intro n
  have hrow := momentRow_weighted_le width x l n E hE0 fun j => hE j n
  linarith only [hrow, hscale]

/-! ## The original bank: the pinned endpoint envelope -/

/-- Decoding a record after transporting the width is the grid meaning at the
original width. -/
theorem meaning_of_cast {w w' : ℕ} (h : w = w') (p : ℕ) (y : Dusk.Grain w) :
    Grid.meaning p w' (cast (congrArg Dusk.Grain h) y) = Grid.meaning p w y := by
  cases h
  rfl

/-- The fixed-point value of a transported source record is its grid meaning. -/
theorem value_asRecord {k : ℕ} {s : Shape} (width : s.w = FixedPoint.componentBits k)
    (y : Dusk.Grain s.w) :
    FixedPoint.value k (asRecord width y) = Grid.meaning (FixedPoint.fractionBits k) s.w y :=
  meaning_of_cast width (FixedPoint.fractionBits k) y

/-- A coordinate of a total row is bounded by the ambient Euclidean norm. -/
theorem atWidth_apply_le {N : ℕ} (y : ℕ → ℂ) {n : ℕ} (hn : n < N) :
    ‖y n‖ ≤ ‖atWidth N y‖ := by
  have h := PiLp.norm_apply_le (p := 2) (WithLp.toLp 2 (fun j : Fin N => y j.val)) ⟨n, hn⟩
  rw [WithLp.ofLp_toLp] at h
  simpa only [atWidth] using h

/-- Each record of a node's active field is inside the node's norm. -/
theorem nodeValues_entry_le {A p : ℕ} {s : Shape} (x : Data s) {n : ℕ} (hn : n < count A s) :
    ‖Grid.meaning p s.w (x n)‖ ≤ ‖nodeValues A p s x‖ := by
  show ‖Grid.meaning p s.w (x n)‖ ≤
    ‖atWidth (count A s) (fun m => Grid.meaning p s.w (x m))‖
  exact atWidth_apply_le (fun m => Grid.meaning p s.w (x m)) hn

/-- **The original bank, bank by bank.** The pinned node contract bounds the
norm of every input array by `2 ^ (17k)`; hence every active record of every
shift row of the moment source bank is inside that envelope. -/
theorem activeEnvelope_of_nodeValues {a k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k)) :
    ∀ (j : Fin (walshShiftCount k)) (n : ℕ), n < count (a+1) s →
      ‖FixedPoint.value k (asRecord width (x j n))‖ ≤ (2 : ℝ) ^ (17 * k) := by
  intro j n hn
  rw [value_asRecord]
  exact (nodeValues_entry_le (x j) hn).trans (hsrc j)

/-- The source envelope of the moment sweep: every record of every shift row of
the bank is inside the pinned endpoint scale `2 ^ (17k)`. On the active field
`n < count (a+1) s` this is exactly `activeEnvelope_of_nodeValues`; the sweep's
own model of a bank is total (`Data s = ℕ → Dusk.Grain s.w`) and its row bound
quantifies over every ordinal, so the envelope is stated on all ordinals. -/
def EndpointSourceEnvelope {k : ℕ} {s : Shape} (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) : Prop :=
  ∀ j n, ‖FixedPoint.value k (asRecord width (x j n))‖ ≤ (2 : ℝ) ^ (17 * k)

/-- **The row bound from the endpoint envelope.** The weighted column of the
moment row at the pinned source scale fits the check width as soon as the
explicit inequality `MomentScale k l 2 ^ (17k)` holds. -/
theorem momentRowBound_of_endpointEnvelope {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (henv : EndpointSourceEnvelope width x)
    (hscale : MomentScale k l.val ((2 : ℝ) ^ (17 * k))) :
    Reached.MomentRowBound width x l :=
  momentRowBound_of_envelope width x l _ (by positivity) henv hscale

/-- **Level-1 readiness with the moment headroom made explicit.** At a level-1
shape the whole readiness charge of the check-width moment conversion is: the
endpoint envelope on the source bank, the explicit per-column scale inequality,
and the pinned volume bound that the endpoint already assumes. -/
theorem readyAt_level_one_of_envelope {a W k : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) {s : Shape} (hone : s.level = 1)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (henv : EndpointSourceEnvelope width x)
    (hscale : ∀ l : Fin (walshRepairChecks k), MomentScale k l.val ((2 : ℝ) ^ (17 * k)))
    (hvol : count (a+1) s ≤ 2 ^ (2 * k)) :
    Ready (walshMomentNodeOps hw parent) (walshMomentNodeGuards hw parent)
      (walshConversionPlan (a+1) (walshRepairChecks k)) s
      (walshForwardMomentPacketData (a := a) (W := W) s width x) :=
  walshForwardMomentConversion_readyAt_level_one hw parent hone width x
    (fun l => momentRowBound_of_endpointEnvelope width x l henv (hscale l)) hvol

/-! ## The exact criterion in the pinned parameters -/

/-- The shift bank is a dyadic power of the shift degree. -/
theorem shiftCount_eq_two_pow (k : ℕ) :
    walshShiftCount k = 2 ^ (6 * walshShiftDegree k ^ 2) := by
  unfold walshShiftCount walshShiftMoment
  rw [← pow_mul]
  congr 1
  ring

/-- The number of moment degrees is bounded by the number of shift rows. -/
theorem repairChecks_le_shiftCount (k : ℕ) : walshRepairChecks k ≤ walshShiftCount k :=
  Nat.div_le_self _ _

/-- The shift degree is at least `2` at every width. -/
theorem two_le_shiftDegree (k : ℕ) : 2 ≤ walshShiftDegree k := by
  unfold walshShiftDegree walshQueryCount
  have h1 : (2 : ℕ) ^ 1 < 1 + 2 ^ walshQueryExponent k := by
    have hE1 : 0 < walshQueryExponent k := Nat.two_pow_pos _
    have hle : (1 : ℕ) < 2 ^ walshQueryExponent k := by
      calc (1 : ℕ) < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ walshQueryExponent k := Nat.pow_le_pow_right (by decide) hE1
    show (2 : ℕ) < 1 + 2 ^ walshQueryExponent k
    omega
  have h2 := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (show (2 : ℕ) ^ 1 < 1 + 2 ^ walshQueryExponent k from h1)
  omega

/-- **The weighted top column fits the headroom.** In the pinned parameters the
column is `2 ^ (6 * d ^ 2 * (l + 1))` and the headroom above the `2 ^ (17k)`
source scale is `2 ^ (7k)`, so the column fits as soon as
`6 * d ^ 2 * (l + 1) + 1 ≤ 7k`. -/
theorem shiftCount_pow_le {k l : ℕ}
    (hcrit : 6 * walshShiftDegree k ^ 2 * (l + 1) + 1 ≤ 7 * k) :
    walshShiftCount k ^ (l + 1) ≤ 2 ^ (7 * k - 1) := by
  rw [shiftCount_eq_two_pow, ← pow_mul]
  refine Nat.pow_le_pow_right (by decide) ?_
  exact Nat.le_sub_one_of_lt (Nat.lt_of_add_one_le hcrit)

/-- **The exact criterion for the moment scale** at the endpoint source scale:
`6 * d ^ 2 * (l + 1) + 1 ≤ 7k`. -/
theorem momentScale_of_criterion {k l : ℕ}
    (hcrit : 6 * walshShiftDegree k ^ 2 * (l + 1) + 1 ≤ 7 * k) :
    MomentScale k l ((2 : ℝ) ^ (17 * k)) := by
  unfold MomentScale
  have hd := two_le_shiftDegree k
  have hd2 : 4 ≤ walshShiftDegree k ^ 2 := by nlinarith only [hd]
  have hlow : 24 ≤ 6 * walshShiftDegree k ^ 2 * (l + 1) := by nlinarith only [hd2]
  have h25 : 25 ≤ 7 * k := (Nat.succ_le_succ hlow).trans hcrit
  have hk : 1 ≤ k := by omega
  have hJcast : (walshShiftCount k : ℝ) = (2 : ℝ) ^ (6 * walshShiftDegree k ^ 2) := by
    rw [shiftCount_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (walshShiftCount k : ℝ) ^ (l + 1) ≤ (2 : ℝ) ^ (7 * k - 1) := by
    rw [hJcast, ← pow_mul]
    refine pow_le_pow_right₀ (by norm_num) ?_
    exact Nat.le_sub_one_of_lt (Nat.lt_of_add_one_le hcrit)
  have hstep1 : 6 * walshShiftDegree k ^ 2 ≤ 6 * walshShiftDegree k ^ 2 * (l + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hL : 6 * walshShiftDegree k ^ 2 ≤ 70 * k :=
    hstep1.trans ((Nat.le_sub_one_of_lt (Nat.lt_of_add_one_le hcrit)).trans (by omega))
  have hJle : (walshShiftCount k : ℝ) ≤ (2 : ℝ) ^ (70 * k) := by
    rw [hJcast]
    exact pow_le_pow_right₀ (by norm_num) hL
  have hslack : (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    exact hJle
  have hcomb : (2 : ℝ) ^ (17 * k) * (2 : ℝ) ^ (7 * k - 1) = (2 : ℝ) ^ (24 * k - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have h17 : (2 : ℝ) ^ (17 * k) * (walshShiftCount k : ℝ) ^ (l + 1) ≤ (2 : ℝ) ^ (24 * k - 1) := by
    calc (2 : ℝ) ^ (17 * k) * (walshShiftCount k : ℝ) ^ (l + 1)
        ≤ (2 : ℝ) ^ (17 * k) * (2 : ℝ) ^ (7 * k - 1) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 : ℝ) ^ (24 * k - 1) := hcomb
  have hstep : (2 : ℝ) ^ (24 * k - 1) + 1 ≤ (2 : ℝ) ^ (24 * k) := by
    have h2 : (2 : ℝ) ^ (24 * k) = 2 * (2 : ℝ) ^ (24 * k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h1 : 1 ≤ (2 : ℝ) ^ (24 * k - 1) := one_le_pow₀ (by norm_num)
    linarith
  linarith only [h17, hslack, hstep]

/-! ## Failure at the pinned small widths -/

/-- At the smallest pinned width the shift bank already has `2 ^ 24` rows. -/
theorem shiftCount_one : walshShiftCount 1 = 2 ^ 24 := by decide

/-- At the smallest pinned width there are `621378` moment degrees. -/
theorem repairChecks_one : walshRepairChecks 1 = 621378 := by decide

theorem shiftDegree_one : walshShiftDegree 1 = 2 := by decide

/-- **The moment scale fails at `k = 1`.** The top column weighs
`2 ^ (24 * 621378)` against a headroom of `2 ^ 7`. -/
theorem momentScale_false_one : ¬ MomentScale 1 621377 ((2 : ℝ) ^ (17 * 1)) := by
  unfold MomentScale
  intro h
  have hJ : (walshShiftCount 1 : ℝ) = (2 : ℝ) ^ 24 := by
    rw [shiftCount_one, Nat.cast_pow, Nat.cast_ofNat]
  have hcol : (2 : ℝ) ^ (24 * 621378) ≤ (walshShiftCount 1 : ℝ) ^ (621377 + 1) := by
    rw [hJ, ← pow_mul]
  have hsplit : (2 : ℝ) ^ (17 * 1) * (2 : ℝ) ^ (24 * 621378) =
      (2 : ℝ) ^ (17 + 24 * 621378) := by
    rw [← pow_add]
  have hgt : (2 : ℝ) ^ (24 * 1) < (2 : ℝ) ^ (17 * 1) * (2 : ℝ) ^ (24 * 621378) := by
    rw [hsplit]
    exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
  have hslack : 0 ≤ (walshShiftCount 1 : ℝ) * (1 / (2 : ℝ) ^ (70 * 1)) := by positivity
  have hmul : (2 : ℝ) ^ (17 * 1) * (2 : ℝ) ^ (24 * 621378) ≤
      (2 : ℝ) ^ (17 * 1) * (walshShiftCount 1 : ℝ) ^ (621377 + 1) :=
    mul_le_mul_of_nonneg_left hcol (by positivity)
  have hchain : (2 : ℝ) ^ (24 * 1) <
      (2 : ℝ) ^ (17 * 1) * (walshShiftCount 1 : ℝ) ^ (621377 + 1) :=
    hgt.trans_le hmul
  have hle : (2 : ℝ) ^ (17 * 1) * (walshShiftCount 1 : ℝ) ^ (621377 + 1) ≤ (2 : ℝ) ^ (24 * 1) :=
    (le_add_of_nonneg_right hslack).trans h
  exact absurd hchain (not_lt.mpr hle)

/-! ## The large-width implication from the pinned parameters -/

/-- The logarithm of the width dominates its own power of two. -/
theorem clog_two_add_le (k : ℕ) : 2 ^ Nat.clog 2 (2 + k) ≤ 2 * (2 + k) := by
  have hx1 : 0 < Nat.clog 2 (2 + k) := Nat.clog_pos (by decide) (by omega)
  have hlt : 2 ^ (Nat.clog 2 (2 + k) - 1) < 2 + k :=
    (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
  calc 2 ^ Nat.clog 2 (2 + k) = 2 * 2 ^ (Nat.clog 2 (2 + k) - 1) := by
        rw [← pow_succ']
        congr 1
        omega
    _ ≤ 2 * (2 + k) := Nat.mul_le_mul_left 2 hlt.le

/-- **The shift degree is only polylogarithmic in the width.** From the pinned
fifth-power estimate `E ^ 5 ≤ 4 * (log₂ (2+k)) ^ 2` (`walshQueryExponent_fifthPower`)
and `d = E + 1` (`walshQueryCount_clog`), `12 * d ^ 2` is at most `log₂ (2+k)`
once that logarithm exceeds `12 ^ 5 * 128 ^ 2`. -/
theorem twelve_degree_sq_le_log (k : ℕ) (hx : 4076863488 ≤ Nat.clog 2 (2+k)) :
    12 * walshShiftDegree k ^ 2 ≤ Nat.clog 2 (2 + k) := by
  set x := Nat.clog 2 (2+k) with hxdef
  set E := walshQueryExponent k with hEdef
  set d := walshShiftDegree k with hddef
  have hd : d = E + 1 := walshQueryCount_clog k
  have hE5 : E ^ 5 ≤ 4 * x ^ 2 := (walshQueryExponent_fifthPower k).2
  have hE1 : 1 ≤ E := Nat.one_le_two_pow
  have hx1 : 1 ≤ x := by omega
  have hd5 : d ^ 5 ≤ 128 * x ^ 2 := by
    rw [hd]
    calc (E+1)^5 ≤ (2*E)^5 := Nat.pow_le_pow_left (by omega) 5
      _ = 32 * E^5 := by ring
      _ ≤ 32 * (4 * x^2) := Nat.mul_le_mul_left 32 hE5
      _ = 128 * x^2 := by ring
  by_contra hcon
  have hlt : x < 12 * d ^ 2 := by omega
  have hpow : x^5 < (12*d^2)^5 := Nat.pow_lt_pow_left hlt (by norm_num)
  have hexp : (12 * d^2)^5 = 248832 * d^10 := by ring
  have hd10 : d^10 = (d^5)^2 := by ring
  have hb : 248832 * d^10 ≤ 4076863488 * x^4 := by
    rw [hd10]
    have hsq : (d^5)^2 ≤ (128 * x^2)^2 := Nat.pow_le_pow_left hd5 2
    calc 248832 * (d^5)^2 ≤ 248832 * (128 * x^2)^2 := Nat.mul_le_mul_left 248832 hsq
      _ = 4076863488 * x^4 := by ring
  rw [hexp] at hpow
  have hfinal : x^4 * x < x^4 * 4076863488 := by
    calc x^4 * x = x^5 := by ring
      _ < 4076863488 * x^4 := hpow.trans_le hb
      _ = x^4 * 4076863488 := by ring
  have := Nat.lt_of_mul_lt_mul_left hfinal
  omega

/-- A pure arithmetic step: if `2 ^ (2y) ≤ 4k` then `y * 2 ^ y + 1 ≤ 7k`. -/
theorem key_numeric {y k : ℕ} (hy : 2 ≤ y) (h : 2 ^ (2*y) ≤ 4*k) :
    y * 2 ^ y + 1 ≤ 7 * k := by
  set A := 2 ^ y with hAdef
  have hA4 : 4 ≤ A := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^y := Nat.pow_le_pow_right (by decide) hy
  have hsq : A * A ≤ 4*k := by
    have h2 : A * A = 2 ^ (2*y) := by
      rw [hAdef, ← pow_add]
      congr 1
      ring
    rw [h2]; exact h
  have hA2y : 2*y ≤ A := by
    have hy1 : y ≤ 2^(y-1) := by
      have hlt := Nat.lt_two_pow_self (n := y-1)
      have : 2^(y-1) = 2^(y-1) := rfl
      omega
    calc 2*y ≤ 2 * 2^(y-1) := Nat.mul_le_mul_left 2 hy1
      _ = A := by
          rw [hAdef, ← pow_succ']
          congr 1
          omega
  have hmul : 2 * (y * A) ≤ A * A := by
    have := Nat.mul_le_mul_right A hA2y
    calc 2 * (y*A) = (2*y) * A := by ring
      _ ≤ A * A := this
  have hfinal : 4 * (y * A + 1) ≤ 7 * (A * A) := by
    nlinarith only [hmul, hA4]
  have h28 : 7 * (A * A) ≤ 28 * k := by
    calc 7 * (A * A) ≤ 7 * (4*k) := Nat.mul_le_mul_left 7 hsq
      _ = 28 * k := by ring
  have : 4 * (y * 2 ^ y + 1) ≤ 28 * k := by
    rw [← hAdef]
    exact hfinal.trans h28
  omega

/-- The exponent of the width threshold `2 ^ 4076863488`: it is `12 ^ 5 * 128 ^ 2`,
the constant forced by the fifth-power estimate on the query exponent. -/
def momentExponent : ℕ := 12 ^ 5 * 128 ^ 2

theorem momentExponent_eq : momentExponent = 4076863488 := by norm_num [momentExponent]

/-- **The asymptotic criterion, from an explicit logarithmic threshold.** Once
`log₂ (2 + k)` exceeds `12 ^ 5 * 128 ^ 2 = 4076863488` (that is, once the width
`k` exceeds `2 ^ momentExponent`, an astronomically large but finite width), the
polylogarithmic cost `6 * d ^ 2` of the top moment column is below `log₂ (2+k) / 2`,
and the labelled column bound `2 ^ (2 y) ≤ 4k` for `y = log₂ (2+k) / 2` follows
from `2 ^ (log₂ (2+k)) ≤ 2 * (2+k)`. -/
theorem momentCriterion_of_log (k : ℕ)
    (hx : 4076863488 ≤ Nat.clog 2 (2 + k)) :
    6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 ≤ 7 * k := by
  have h12 : 12 * walshShiftDegree k ^ 2 ≤ Nat.clog 2 (2 + k) := twelve_degree_sq_le_log k hx
  have hL : 6 * walshShiftDegree k ^ 2 ≤ Nat.clog 2 (2 + k) / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    have he : 6 * walshShiftDegree k ^ 2 * 2 = 12 * walshShiftDegree k ^ 2 := by ring
    rw [he]
    exact h12
  set y := Nat.clog 2 (2 + k) / 2 with hydef
  have hy2 : 2 ≤ y := by
    have h9 : 24 ≤ 6 * walshShiftDegree k ^ 2 := by
      have hd := two_le_shiftDegree k
      have hd2 : 4 ≤ walshShiftDegree k ^ 2 := by nlinarith only [hd]
      nlinarith only [hd2]
    omega
  have hk2 : 2 ≤ k := by
    by_contra hcon
    have hk1 : k ≤ 1 := by omega
    have h3 : 2 + k ≤ 2 ^ 2 := by
      have : 2 + k ≤ 3 := by omega
      norm_num
      omega
    have := Nat.clog_le_of_le_pow (b := 2) (x := 2 + k) (y := 2) h3
    omega
  have hx2 : 2 ^ Nat.clog 2 (2 + k) ≤ 4 * k := by
    have h1 := clog_two_add_le k
    have h2 : 2 + k ≤ 2 * k := by omega
    calc 2 ^ Nat.clog 2 (2 + k) ≤ 2 * (2 + k) := h1
      _ ≤ 2 * (2 * k) := Nat.mul_le_mul_left 2 h2
      _ = 4 * k := by ring
  have h2y : 2 ^ (2 * y) ≤ 4 * k := by
    have hmono : 2 * y ≤ Nat.clog 2 (2 + k) := by
      rw [Nat.mul_comm 2 y, hydef]
      exact Nat.div_mul_le_self _ 2
    calc 2 ^ (2 * y) ≤ 2 ^ Nat.clog 2 (2 + k) := Nat.pow_le_pow_right (by decide) hmono
      _ ≤ 4 * k := hx2
  have hkey : y * 2 ^ y + 1 ≤ 7 * k := key_numeric hy2 h2y
  have hN : walshRepairChecks k ≤ walshShiftCount k := repairChecks_le_shiftCount k
  have hJ : (walshShiftCount k : ℕ) = 2 ^ (6 * walshShiftDegree k ^ 2) := shiftCount_eq_two_pow k
  have hstep1 : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k ≤
      6 * walshShiftDegree k ^ 2 * walshShiftCount k :=
    Nat.mul_le_mul_left _ hN
  have hstep2 : 6 * walshShiftDegree k ^ 2 * walshShiftCount k ≤ y * 2 ^ y := by
    rw [hJ]
    have hpow : 2 ^ (6 * walshShiftDegree k ^ 2) ≤ 2 ^ y :=
      Nat.pow_le_pow_right (by decide) hL
    exact Nat.mul_le_mul hL hpow
  omega

/-- **The criterion holds for every width past an explicit logarithmic
threshold.** This is the honest shape of the asymptotic statement: the width
threshold itself is `2 ^ 4076863488`, which no kernel will evaluate, so it is
recorded on the logarithm (equivalently, `k > 2 ^ 4076863487`). -/
theorem eventually_momentCriterion :
    ∃ X : ℕ, ∀ k : ℕ, X ≤ Nat.clog 2 (2 + k) →
      6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 ≤ 7 * k :=
  ⟨4076863488, fun k hx => momentCriterion_of_log k hx⟩

/-- The criterion is monotone in the width, so it can be transferred from any
width `W` whose logarithm already clears the threshold. -/
theorem momentCriterion_of_le {k W : ℕ} (hkW : W ≤ k)
    (hW : 4076863488 ≤ Nat.clog 2 (2 + W)) :
    6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 ≤ 7 * k :=
  momentCriterion_of_log k (hW.trans (Nat.clog_mono_right 2 (by omega)))

/-- **Every moment degree is in scale past the threshold.** -/
theorem eventually_momentScale :
    ∃ X : ℕ, ∀ k : ℕ, X ≤ Nat.clog 2 (2 + k) → ∀ l : Fin (walshRepairChecks k),
      MomentScale k l.val ((2 : ℝ) ^ (17 * k)) := by
  obtain ⟨X, hX⟩ := eventually_momentCriterion
  refine ⟨X, fun k hk l => momentScale_of_criterion ?_⟩
  have step : 6 * walshShiftDegree k ^ 2 * (l.val + 1) ≤
      6 * walshShiftDegree k ^ 2 * walshRepairChecks k :=
    Nat.mul_le_mul_left _ l.isLt
  have := hX k hk
  omega

set_option linter.unusedVariables false in
/-- **Level-1 readiness with no moment headroom, for every width past the
threshold.** At a level-1 shape, the readiness of the check-width moment
conversion follows from the pinned endpoint source envelope and the volume bound
alone, uniformly in the moment degree. Note the hypothesis is on `log₂ (2+k)`,
not on `k`: see `eventually_momentCriterion`. -/
theorem eventually_readyAt_level_one :
    ∃ X : ℕ, ∀ k : ℕ, X ≤ Nat.clog 2 (2 + k) →
      ∀ {a W : ℕ} (hw : 0 < W) (parent : KernelPass.Plan (a+1) W W)
        {s : Shape} (hone : s.level = 1) (width : s.w = FixedPoint.componentBits k)
        (x : Fin (walshShiftCount k) → Data s) (henv : EndpointSourceEnvelope width x)
        (hvol : count (a+1) s ≤ 2 ^ (2 * k)),
        Ready (walshMomentNodeOps hw parent) (walshMomentNodeGuards hw parent)
          (walshConversionPlan (a+1) (walshRepairChecks k)) s
          (walshForwardMomentPacketData (a := a) (W := W) s width x) := by
  obtain ⟨X, hX⟩ := eventually_momentScale
  exact ⟨X, fun k hk a W hw parent s hone width x henv hvol =>
    readyAt_level_one_of_envelope hw parent hone width x henv (hX k hk) hvol⟩
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
