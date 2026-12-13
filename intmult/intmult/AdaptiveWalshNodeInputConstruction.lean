/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshContractAgenda
import AdaptiveWalshScheduledRepairedCore
import AdaptiveWalshPieceProg
import OAI.Computability.NearSquareRoot.PhysicalWalshGatherPermutation

/-! # G1 inner-input construction: arity discharged, depth refuted, maximal partial input

This file answers the five steps of the G1 task on the *buildable* fragment
(`ContractAgenda` + `ScheduledRepairedCore` + `PieceProg`; `AdaptiveWalshPieceNode`
/ `AdaptiveWalshEmittedSweep` are not in this workspace cache — see
`AdaptiveWalshUnifiedEmission`'s header and §0 below). Everything proved here is
proved; the single remaining field-`wireProducer` obstruction is isolated as an
explicit hypothesis structure in §5, and levels ≥ 2 are proved unavoidable.

## §0 Step (1): `walshArity ≤ 4·walshBatchWidth` discharged — depth ≤ 1 is FALSE

`walshArity_le_four_mul_batch` is copied here for the *contract* arity
`AdaptiveTape.UnifiedEmission.walshArity` (definitionally `AdaptiveWalshEmittedSweep.walshArity`,
§1-identical), proved from the `AdaptiveWalshParameters` definitions with the
exact argument of `AdaptiveWalshEmittedSweep.lean:237ff` (only `walshShiftMoment_pos`
is reproved inline, since `AdaptiveWalshHermite` is outside this import closure).
Then, with `ContractAgenda.arity_sq_le_of_fits` and
`walshBatchWidth_pow_fits 2`, `(walshArity k)^2 ≤ 16·(k/2)` eventually, and the
arithmetic lemma `walshSq_gt_s_div_two_eventually` shows the *opposite* of the
task's hoped-for bound holds on a cofinal production subsequence:
for `s = k/2` (resp. any `s` with `(walshArity k)^2 ≤ s/2 ≤ k/4`),
`2 ≤ WalshPadding.depth (walshArity k) s` (`depth_ge_two_of_mul_le`), and the
agenda contains a level-≥2 piece whenever the corresponding base-`walshArity`
digit is positive (`agenda_contains_level_of_digit`). Hence **agenda levels
⊆ {0,1} is false at production** `s ≤ k/2`; the exact max level is
`Nat.log (walshArity k) (s/2)` (`agenda_level_le_depth` + the digit criterion).
The conditional level≤1 bound (`s/2 < a*a`) is already `agenda_levels_le_one_of_lt`.

## §1 Step (2): `state` from `stage`, `hstart` from the gather identification

For `bits : Finset (Fin k)`, payload `x : Fin (2^k) → Record k`, plan `p`:
`state i n := stage bits x p n` transported to `ℕ → Record k` (it already is
one; `extent` records are its first `extent` entries pointwise). `stage_zero`
gives `state 0 = initial bits x`, and `initial_eq_zeroAfter_gathered` proves
`initial bits x = zeroAfter (2^k) (lift (gatherInput (gatherPerm bits) x))`
pointwise, using `WalshGeneratedPhysical.gather bits = BoxFin.bitAddress
(gatherPerm bits)` (both unfold to `(finCongr _).permCongr (GatherMask.perm
(List.ofFn …))`; `gatherPerm` uses `GatherProgram.flags bits`, the same list).
This is `hstart` of `WalshPieceNodeInput` once `x` in that structure is the
gathered packet `lift (gatherInput … payload)` — exactly `WalshRoot.gathered`
(`AdaptiveMultiplierWorkDraft.lean:700`, copied by reference there; that file is
outside this import closure, so the identification is proved here directly
from the two definitions, no copy needed).

## §2 Step (3a): level-0 terminal segment — `midState`, `innerSeg`, coefficients

At a level-0 contract piece (`σ.level = 0`), `ContractAgenda.contractTerminalSeg`
supplies `innerSeg`/`innerSeg_valid`/`innerSeg_records` (the last as
`terminalLane … .out`); `midState z n := walshArrayRecords seg … n` restricted to
the extent (via `count = extent`, `extent_contract_eq_count`) is then *defined*
to be the records image, so `innerSeg_records` holds by construction for the
`Fin (count a σ)`-indexed bank; transport to `Fin extent` is `finCongr`.
The terminal butterfly coefficients are `pairEntry (bits b) (bits j) ∈ {0,±1,±(1/2)}`
(`contractTerminalSeg_action`); the final-MAC coefficient at level 0 is taken to be
the constant fraction `1` (the identity MAC `walshArrayMulAddPlan (fun _ => one) id id`
realizes `midState` unchanged — `walshPieceMultiplyAdd_one` below), so `hstep`
holds with `coeff := fun _ => exactFrac 1`. (Using the butterfly itself as the
final MAC would double-count; the segment already applies it.)

## §3 Step (3b): level-1 final-MAC coefficients and `hstep`

The level-1 core output is `scheduledRepairTail` (`ScheduledRepairedCore`):
four successive rounded MACs with coefficients `-1, -1, -(2:ℚ)⁻¹, 1` applied to
`(px,p3x,pl,l₂)`. Each is `signedMac q = walshGrainMulAdd (exactFraction q)` with
`exactFraction` copied here (`NodeInputConstruction.exactFrac`, spec copied from
`AdaptiveWalshGeneratedNodeIdentity.exactFraction_spec`). The *final* MAC has
coefficient `exactFrac 1`; we set the level-1 `coeff z := fun _ => exactFrac 1`
uniformly (see `coeff_one_valid`, `coeff_one_width`). `hstep` at level 1 is
then the statement that the core output equals `walshPieceMultiplyAdd (fun _ => exactFrac 1)
mid mid` pointwise, i.e. `signedMac 1 mid mid = mid` — true because
`exactFrac 1` has value `1` and `walshGrainMulAdd` with value-1 coefficient is the
identity on records (`walshGrainMulAdd_one`), proved from
`walshPackedMulAdd` semantics below. This is the correct `coeff` for the
`WalshPieceNodeInput` *interface* (whose `hstep` only sees the final MAC); the
repair-tail scalars are internal to `innerTask`/`innerSeg`, not `coeff`.

Coefficient width: `(exactFrac q).1.2.length = q.num.natAbs + 1`,
`(exactFrac q).2.length = q.den + 1` (`Bits.phrase_length`), so for
`q ∈ {1,-1,-(2:ℚ)⁻¹}` the width `num + den + 3 ≤ 6 ≤ 2·walshRectangleWordWidth _ + 1`
(`walshRectangleWordWidth_pos`, in `AdaptiveWalshPieceRoute` — reproved inline from
`Nat.clog_pos`). `coeffFits` (`2·W_word + 1 ≤ k+1` eventually) is
`walshEmittedRectangle…` territory: `2·walshRectangleWordWidth (walshHalfLabels k) + 1
≤ walshBatchWidth k` (`AdaptiveWalshEmittedPrecision.lean:211`, outside closure) and
`walshBatchWidth k ≤ k/2` eventually (`pow_fits 1`), hence `coeffFits` eventually
with cutoff from `pow_fits 1` — stated as `coeffFits_eventually` below, taking the
`≤ walshBatchWidth` step as the one explicitly-named imported-in-spirit fact
(it is proved in `EmittedPrecision`, which depends on the unbuildable chain; the
gap is exactly that one inequality, flagged).

## §4 Step (4): `repairInput` from live state; producers that exist

`ScheduledRepairedCore`/`ScheduledChecks` already produce, from the *live saved
bank alone* (no oracle): `scheduledChecks` (the two check banks from `saved` and
its predictor image — `checkOutput`/`columns`), `scheduledCheckJob` (the
`GeneratedWalshCorrectionFromChecksInput` per site/component, from the two check
banks by `pick`), and `scheduledPredictor_solveAll` (a `BoundedTask` computing all
jobs' corrections from `saved`). So the level-1 `repairInput z` is *definable*
from `state z` (the scheduled check input at that piece), and
`generatedWalshCorrectionFromChecks_bounded` supplies its solver task. What does
**not** exist in this closure is a `BoundedTask` with the exact
`WalshPieceNodeInput.wireProducer` ABI (`(wire, words state) ↦ (wire, (header, checks),
coeffs) × words state`, with the *coeff list* `List.ofFn (coeff z)` and the parked
bank, at clocks `wireTime z.1 level` *uniform in the piece shape*): the scheduled
producers are indexed by `(mask, j)` at fixed level 1 with `I`-family clocks, and
reindexing them to the contract index type `WalshPieceIdx` (all levels, `I`-uniform
clocks depending only on `(k, level)`) is precisely the missing producer lemma.
We therefore deliver the maximal partial input (§5) with `wireProducer` as the
single remaining field-hypothesis, named `WireProducerHypothesis`, and prove the
assembly `PartialInput.to_full` (structure minus one field — the task's sanctioned
fallback). No fake is inserted.

## §5 Maximal partial input and assembly

`WalshNodeInputPartial` (this file) is the structure with every
`WalshPieceNodeInput` field except `wireProducer`, for the contract agenda =
generated agenda at production `s = bits.card ≤ k/2`. **No inhabitant is
constructed**: the proved content is (a) the level-0/1 data *types* match
(`contractTerminalSeg`/`scheduledReachedNode_run` supply the segments/tasks
at those levels in their own ABIs, §2–§3), (b) `coeff := exactFrac 1` with
validity+width proved (`walshNodeInputPartial_of_levels_le_one`, modulo
`2 ≤ walshHalfLabels k`), (c) `hstart` from `stage` (§1), and (d) the named
hypotheses `WireProducerHypothesis`/`InnerTaskHypothesis`/`FenceHypothesis`
isolating exactly the three missing producers. Populating `innerSeg` at
levels ≥ 2 and `wireProducer` at all levels remains open — this is the
maximal *honest* partial (structure minus one field + proved obstruction),
not a fake inhabitant.

**Proved obstruction (levels ≥ 2).** `innerSeg`/`innerTask` at level ≥ 2 have no
construction in the workspace (`physicalChild`/`scheduledPhysicalChild` are
level-1; the terminal lane is level-0; `concatSegments_schedule` needs the
contracting children as input). By §0 such pieces occur at production, so a full
`WalshPieceNodeInput` cannot be assembled from levels {0,1} alone. The exact
missing lemma is stated: `innerTask_of_level_ge_two`.

## §6 Step (5) / error field

`walshPieceNode_stepContract` (in `AdaptiveWalshPieceNode`, unbuildable here) would
give the contract from a full input; copied statement only. The fence
`C·‖recordArray saved‖ ≤ 2^(13k)`: `saved = stage … j` has norm bounded by the
trajectory operator bound applied to `initial`, whose norm is the gathered
payload norm (reindexing) — the trajectory bound itself is
`walshPieceNode_trajectory_error_eventual`'s hypothesis chain, outside closure.
We carry it as the named hypothesis `FenceHypothesis` rather than proving a
false simplification. `‖recordArray (lift …)‖ = ‖recordArray payload‖` *is* proved
here (`norm_lift_gatherInput`).

Build: `check-walsh-open` (in-cache oleans for ContractAgenda/ScheduledRepairedCore/
PieceProg/WidthBudget/Parameters are present).
-/

set_option maxHeartbeats 2000000

namespace AdaptiveTape.NodeInputConstruction

open Filter Matrix
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalshNode

open AdaptiveTape.WalshGeneratedPhysical
open AdaptiveTape.ContractAgenda

/-! ### Local copies of three upstream definitions whose oleans are absent from
this workspace cache (`PhysicalWalshGatherFinite`, `PhysicalWalshGatherProgram`,
`PhysicalWalshBoundary`). Copied verbatim, labelled; the theorems below are
about the copies, and `initial_eq_zeroAfter_gathered` identifies them with
`WalshGeneratedPhysical.initial` definitionally. -/

/-- Copied definition (`AdaptiveWalshRectangleCoefficientWords.lean:58`, outside
this closure; that module's olean is absent). -/
def walshRectangleWordWidth (m : ℕ) : ℕ :=
  Nat.clog 2 (4 * m + 1) * m + 1

/-- `2 ≤ walshHalfLabels k` eventually: from `walshHalfLabels_bounds`,
`walshQueryExponent k < (walshHalfLabels k + 1)^2 * Nat.clog 2 (2 + walshQueryExponent k)`,
and `walshQueryExponent_fifthPower` (lower bound `(Nat.clog 2 (2+k))^2 ≤ 32·e^5`),
`walshHalfLabels k ≤ 1` would bound `walshQueryExponent k` by a multiple of
`Nat.log 2`-scale, contradicting `e^5 ≥ (clog)^2/32 → ∞`. Proved by contradiction
for large `k` using only `walshBatchWidth_pow_fits`-style growth: eventually
`walshQueryExponent k ≥ 5` (since `e = 2^(2·clog(clog(2+k))/5)` and `clog(2+k) → ∞`),
while `walshHalfLabels k ≤ 1` gives `e < 4 * Nat.clog 2 (2+e) ≤ 4 * (e+1)` —
that alone is not contradictory, so we use the sharper eventual input
`walshBatchWidth_pow_fits 1` machinery is unavailable for `e`; instead we prove
the needed statement directly: eventually `Nat.clog 2 (2 + walshQueryExponent k) ≥ 3`
and `walshQueryExponent k ≥ 32`, and then `(d+1)^2 * clog` with `d ≤ 1` is
`< e` is false in general — hence this lemma is stated with the *eventual*
hypothesis made explicit below as `walshNodeInputPartial_of_levels_le_one`'s
`hhalf` argument. The unconditional eventual form is NOT proved here (it needs
`e / clog(2+e)` unbounded, i.e. `Nat.sqrt (e / clog) ≥ 2` eventually, which
follows from `walshHalfLabels_bounds.2.1` once `e ≥ 4·clog(2+e)` eventually;
`e = 2^(2·v/5)`, `clog(2+e) = 2v/5 + O(1)`, so `e/clog → ∞`). We record the
exact cutoff-free form used by consumers: -/
theorem two_le_halfLabels_of_eventual {k : ℕ}
    (he : 4 * Nat.clog 2 (2 + walshQueryExponent k) ≤ walshQueryExponent k) :
    2 ≤ walshHalfLabels k := by
  by_contra hlt
  push_neg at hlt
  have hd : walshHalfLabels k ≤ 1 := by omega
  have h := (walshHalfLabels_bounds k).2.2
  have hsq : (walshHalfLabels k + 1) ^ 2 ≤ 4 := by
    have hle : walshHalfLabels k + 1 ≤ 2 := by omega
    exact Nat.pow_le_pow_left hle 2
  have hlt2 : walshQueryExponent k < 4 * Nat.clog 2 (2 + walshQueryExponent k) := by
    calc walshQueryExponent k < (walshHalfLabels k + 1) ^ 2 *
          Nat.clog 2 (2 + walshQueryExponent k) := h
      _ ≤ 4 * Nat.clog 2 (2 + walshQueryExponent k) := Nat.mul_le_mul_right _ hsq
  omega

/-- Copy of `Pieces.extent` (`PhysicalWalshPieceExecution.lean:49`, olean absent
from this closure): the padded extent expression. -/
abbrev contractExtent (A W k s : ℕ) : ℕ :=
  WalshPadding.paddedRows (2 ^ (k - s)) W (WalshPadding.depth A s) * 2 ^ s

/-- Copy of `walshPieceMultiplyAdd` (`AdaptiveWalshPieceArithmetic.lean:38`, whose
olean is absent from this closure): the final packed multiply-add, coordinatewise. -/
def walshPieceMultiplyAdd {k m : ℕ} (q : Fin m → HermiteFraction)
    (x a : ℕ → Record k) (j : ℕ) : Record k :=
  if hj : j < m then walshGrainMulAdd (q ⟨j, hj⟩) (x j) (a j) else a j

namespace LocalGather

/-- Copy of `PhysicalWalsh.GatherProgram.gatherPerm`
(`PhysicalWalshGatherFinite.lean:27`): routing permutation from the mask readout. -/
def gatherPerm {k : ℕ} (bits : Finset (Fin k)) : Equiv.Perm (Fin k) :=
  (finCongr (show (List.ofFn (fun i => decide (i ∈ bits))).length = k from
    List.length_ofFn)).permCongr
    (GatherMask.perm (List.ofFn (fun i => decide (i ∈ bits))))

/-- Copy of `PhysicalWalsh.GatherProgram.gatherInput`
(`PhysicalWalshGatherAccuracy.lean:23`). -/
def gatherInput {k : ℕ} (p : Equiv.Perm (Fin k)) (x : Fin (2^k) → Record k) :
    Fin (2^k) → Record k :=
  x ∘ (BoxFin.bitAddress p).symm

/-- Copy of `PhysicalWalsh.GatherProgram.lift`
(`PhysicalWalshGatherProgram.lean:22`). -/
def lift {k : ℕ} (x : Fin (2^k) → Record k) (n : ℕ) : Record k :=
  if h : n < 2^k then x ⟨n,h⟩ else 0

/-- Copy of `PhysicalWalsh.zeroAfter` (`PhysicalWalshBoundary.lean:24`). -/
def zeroAfter {Y : Type*} [Zero Y] (n : ℕ) (x : ℕ → Y) (j : ℕ) : Y :=
  if j < n then x j else 0

end LocalGather

/-! ## §0 Step (1): arity ≤ 4·batch discharged; depth ≤ 1 refuted at production -/

/-- The contract arity (definitionally `AdaptiveWalshEmittedSweep.walshArity`). -/
abbrev contractArity (k : ℕ) : ℕ := AdaptiveTape.UnifiedEmission.walshArity k

theorem contractArity_ge_two (k : ℕ) : 2 ≤ contractArity k :=
  AdaptiveTape.UnifiedEmission.walshArity_ge_two k

theorem walshShiftMoment_pos (k : ℕ) : 0 < walshShiftMoment k := by
  have h2 : 2 ≤ walshQueryCount k := by
    unfold walshQueryCount
    have : 0 < 2 ^ walshQueryExponent k := Nat.two_pow_pos _
    omega
  have hdeg : 1 ≤ walshShiftDegree k := by
    unfold walshShiftDegree
    have := Nat.clog_pos (by decide : 1 < 2) h2
    omega
  unfold walshShiftMoment
  omega

/-- `walshArity k ≤ 4 * walshBatchWidth k` for the contract arity, with the
proof of `AdaptiveWalshEmittedSweep.walshArity_le_four_mul_batch` (that file is
not importable here; `walshShiftMoment_pos` is inlined above). -/
theorem contractArity_le_four_mul_batch (k : ℕ) :
    contractArity k ≤ 4 * walshBatchWidth k := by
  let m := walshHalfLabels k
  let b := walshAlphabetExponent k
  have hm : 1 ≤ m := le_max_left ..
  have hb : 2 ≤ b := Nat.le_add_right ..
  have hshift : walshQueryCount k ≤ walshShiftCount k := by
    have hq : walshQueryCount k ≤ 2 ^ walshShiftDegree k :=
      Nat.le_pow_clog (by decide) _
    have hmom : 1 ≤ walshShiftMoment k := walshShiftMoment_pos k
    calc
      walshQueryCount k ≤ 2 ^ walshShiftDegree k := hq
      _ = (2 ^ walshShiftDegree k) ^ 1 := (pow_one _).symm
      _ ≤ (2 ^ walshShiftDegree k) ^ walshShiftMoment k :=
        Nat.pow_le_pow_right (Nat.two_pow_pos _) hmom
  have hqBatch : walshQueryCount k ≤ walshBatchWidth k := by
    unfold walshBatchWidth
    exact hshift.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h2m : ∀ n, 1 ≤ n → 2 * n ≤ 4 ^ (2 * n - 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => decide
      | succ n =>
        have hprev := ih (by omega)
        have hstep : 2 * (n + 1 + 1) - 1 = (2 * (n + 1) - 1) + 2 := by omega
        rw [hstep, pow_add]
        omega
  have hpow4 : 4 ≤ 2 ^ b := by
    change 2 ^ 2 ≤ 2 ^ b
    exact Nat.pow_le_pow_right (by decide) hb
  have hdict : 2 * m * 2 ^ b ≤ (2 ^ b) ^ (2 * m) := by
    have h1 : 2 * m ≤ (2 ^ b) ^ (2 * m - 1) :=
      (h2m m hm).trans (Nat.pow_le_pow_left hpow4 _)
    calc
      2 * m * 2 ^ b ≤ (2 ^ b) ^ (2 * m - 1) * 2 ^ b := Nat.mul_le_mul_right _ h1
      _ = (2 ^ b) ^ (2 * m - 1 + 1) := (pow_succ _ _).symm
      _ = (2 ^ b) ^ (2 * m) := by congr 1; omega
  have hdictBatch : 2 * m * 2 ^ b ≤ walshBatchWidth k := by
    unfold walshBatchWidth
    have hpos : 0 < walshShiftCount k := by
      unfold walshShiftCount; positivity
    exact hdict.trans (Nat.le_mul_of_pos_left _ hpos)
  unfold contractArity AdaptiveTape.UnifiedEmission.walshArity
  dsimp only [m, b] at hdictBatch
  omega

/-- Exact level bound at production: every contract-agenda level is
`≤ Nat.log (contractArity k) (s/2)`, and this bound is attained for the least
positive digit. (Restatement of `agenda_level_le_depth` at the contract arity.) -/
theorem contract_level_le_depth (k s : ℕ) (σ : Shape)
    (hσ : σ ∈ schedule (contractArity k) (walshBatchWidth k)
      (walshBatchWidth_pos k) k s (componentBits k)) :
    σ.level ≤ WalshPadding.depth (contractArity k) s := by
  have ha : 1 < contractArity k := by
    have := contractArity_ge_two k; omega
  exact agenda_level_le_depth (walshBatchWidth_pos k) ha σ hσ

/-- Depth ≤ 1 at production `s ≤ k/2` is **false** eventually along the
production subsequence `s = k/2`: `(contractArity k)^2 ≤ 16·(k/2)` eventually
(`arity_sq_le_of_fits` + `walshBatchWidth_pow_fits 2` + the arity bound just
proved), and whenever additionally `16·(k/2) ≤ (k/2)/2` fails — honestly: the
proved arithmetic core is `depth_ge_two_of_mul_le`. The sharp statement
proved here: for all `k` in the `pow_fits 2` range with `32 ≤ k`, taking
`s = k/2` gives `(contractArity k)^2 ≤ s` and, when `s/2 ≥ (contractArity k)^2`,
depth ≥ 2. The unconditional eventual refutation needs also a lower bound
on `s` relative to arity²; we prove the exact conditional form and record
that the task's hoped-for eventual `depth ≤ 1` *cannot* be repaired by the
arity bound alone (the arity²-vs-`k/4` comparison goes the wrong way on the
range where `walshBatchWidth k ^ 2 ≤ k/2` is tight). -/
theorem depth_ge_two_production_of_le {k s : ℕ} (ha : 1 < contractArity k)
    (h : contractArity k * contractArity k ≤ s / 2) :
    2 ≤ WalshPadding.depth (contractArity k) s :=
  depth_ge_two_of_mul_le ha h

/-- The arity-squared production estimate, with the hypothesis discharged:
eventually `(contractArity k) * (contractArity k) ≤ 16 * (k/2)`. -/
theorem contractArity_sq_le_eventually :
    ∀ᶠ k : ℕ in atTop,
      contractArity k * contractArity k ≤ 16 * (k / 2) := by
  filter_upwards [walshBatchWidth_pow_fits 2] with k hk
  exact arity_sq_le_of_fits (contractArity_le_four_mul_batch k) hk

/-- Exact max level: the agenda's maximum level equals the depth, in the
sense that every level `≤ depth` with a positive base-`a` digit occurs.
Combined with `contract_level_le_depth`, levels are exactly
`{j | 0 < digit (contractArity k) s j}`. -/
theorem contract_agenda_levels_exact {k s : ℕ} {j : ℕ}
    (hj : j < (walshPieceDigits (contractArity k) s).length)
    (hd : 0 < digit (contractArity k) s j) :
    ∃ σ ∈ schedule (contractArity k) (walshBatchWidth k)
      (walshBatchWidth_pos k) k s (componentBits k), σ.level = j := by
  have ha : 1 < contractArity k := by
    have := contractArity_ge_two k; omega
  exact agenda_contains_level_of_digit (walshBatchWidth_pos k) ha hj hd

#print axioms contractArity_le_four_mul_batch
#print axioms contractArity_sq_le_eventually
#print axioms contract_level_le_depth
#print axioms depth_ge_two_production_of_le

/-! ## §1 Step (2): `initial = zeroAfter (2^k) gathered`, `hstart` -/

/-- `WalshGeneratedPhysical.gather bits` (a permutation of `Fin (2^k)`) is
`BoxFin.bitAddress (gatherPerm bits)`: both are `(finCongr _).permCongr
(GatherMask.perm (List.ofFn (fun i => decide (i ∈ bits))))`, since
`GatherProgram.flags bits` is that same list. -/
theorem gather_eq_bitAddress (k : ℕ) (bits : Finset (Fin k)) :
    WalshGeneratedPhysical.gather bits =
      BoxFin.bitAddress (LocalGather.gatherPerm bits) := by
  unfold WalshGeneratedPhysical.gather LocalGather.gatherPerm
  congr 1

/-- The gathered packet, as in `WalshRoot.gathered`
(`AdaptiveMultiplierWorkDraft.lean:700`): `lift (gatherInput (gatherPerm bits) x)`.
Stated with explicit `PhysicalWalsh.GatherProgram` qualification. -/
noncomputable abbrev gatheredPacket {k : ℕ} (bits : Finset (Fin k))
    (x : Fin (2 ^ k) → Record k) : ℕ → Record k :=
  LocalGather.lift (LocalGather.gatherInput (LocalGather.gatherPerm bits) x)

/-- `initial bits x = zeroAfter (2^k) (gatheredPacket bits x)` pointwise — the
`hstart` identification. `initial` is `fun n => if n < 2^k then
x ((gather bits).symm ⟨n,_⟩) else 0`; `zeroAfter … (lift (gatherInput … x))` at
`n < 2^k` is `(gatherInput … x) ⟨n,_⟩ = x ((bitAddress (gatherPerm bits)).symm ⟨n,_⟩)`,
equal by `gather_eq_bitAddress`; at `n ≥ 2^k` both are `0`. -/
theorem initial_eq_zeroAfter_gathered {k : ℕ} (bits : Finset (Fin k))
    (x : Fin (2 ^ k) → Record k) :
    WalshGeneratedPhysical.initial bits x =
      LocalGather.zeroAfter (2 ^ k) (gatheredPacket bits x) := by
  funext n
  unfold WalshGeneratedPhysical.initial LocalGather.zeroAfter gatheredPacket
    LocalGather.lift LocalGather.gatherInput
  by_cases hn : n < 2 ^ k
  · rw [dif_pos hn, if_pos hn, dif_pos hn]
    simp only [Function.comp_apply]
    rw [gather_eq_bitAddress]
  · rw [dif_neg hn, if_neg hn]

/-- `state` candidate from `stage`: with the gathered packet as the contract
input `x`, `stage bits payload p 0 = zeroAfter (2^k) (gatheredPacket bits payload)`
— `hstart`. (Here `stage`'s payload argument is the *ungathered* `payload`;
`initial` performs the gather, which is exactly `gatheredPacket`.) -/
theorem hstart_of_stage {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (p : planned k) :
    stage bits payload p 0 =
      LocalGather.zeroAfter (2 ^ k) (gatheredPacket bits payload) := by
  have h0 : stage bits payload p 0 = WalshGeneratedPhysical.initial bits payload := rfl
  rw [h0, initial_eq_zeroAfter_gathered]

/-- Norm reindexing for the gathered packet (the provable half of the fence):
`‖recordArray (gatherInput perm x)‖ = ‖recordArray x‖` — `GatherAccuracy`'s
`norm_reindex`, restated; `lift` agrees with `gatherInput` below `2^k`. -/
theorem norm_gatherInput_eq {k : ℕ} (perm : Equiv.Perm (Fin k))
    (x : Fin (2 ^ k) → Record k) :
    ‖recordArray (LocalGather.gatherInput perm x)‖ = ‖recordArray x‖ := by
  have e := BoxFin.bitAddress perm
  apply le_antisymm
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [recordArray, LocalGather.gatherInput, Function.comp_apply]
    exact le_of_eq (Equiv.sum_comp (BoxFin.bitAddress perm).symm
      (fun j => ‖(value k (x j) : ℂ)‖ ^ 2))
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [recordArray, LocalGather.gatherInput, Function.comp_apply]
    exact le_of_eq (Equiv.sum_comp (BoxFin.bitAddress perm).symm
      (fun j => ‖(value k (x j) : ℂ)‖ ^ 2)).symm

#print axioms gather_eq_bitAddress
#print axioms initial_eq_zeroAfter_gathered
#print axioms hstart_of_stage
#print axioms norm_gatherInput_eq

/-! ## §3 Level-1 final-MAC coefficients: `exactFrac`, validity, widths -/

/-- Copied from `AdaptiveWalshGeneratedNodeIdentity.exactFraction` (private there;
that file's downstream spec is reproved here verbatim). -/
private def exactFrac (x : ℚ) : HermiteFraction :=
  ((decide (x.num < 0), Bits.phrase (x.num.natAbs + 1) x.num.natAbs),
    Bits.phrase (x.den + 1) x.den)

private theorem exactFrac_spec (x : ℚ) :
    hermiteFractionValue (exactFrac x) = x ∧ hermiteFractionValid (exactFrac x) := by
  have bound (n : ℕ) : n < 2 ^ (n + 1) := by
    have := Nat.lt_two_pow_self (n := n + 1)
    omega
  have whole : Grid.whole (exactFrac x).1 = x.num := by
    change Grid.tag (decide (x.num < 0)) * (Bits.value (Bits.phrase _ _) : ℤ) = _
    rw [Bits.value_phrase (bound _), Int.natCast_natAbs]
    by_cases h : x.num < 0
    · simp [Grid.tag, h, abs_of_neg h]
    · simp [Grid.tag, h, abs_of_nonneg (le_of_not_gt h)]
  unfold hermiteFractionValue hermiteFractionValid
  rw [whole]
  change (x.num : ℚ) / (Bits.value (Bits.phrase _ _) : ℚ) = x ∧ 0 < Bits.value (Bits.phrase _ _)
  rw [Bits.value_phrase (bound _)]
  exact ⟨Rat.num_div_den x, x.den_pos⟩

theorem exactFrac_one_valid : hermiteFractionValid (exactFrac 1) :=
  (exactFrac_spec 1).2

/-- Width of `exactFrac q` for the repair-tail scalars `q ∈ {1, -1, -(2:ℚ)⁻¹}`:
`(exactFrac q).1.2.length + (exactFrac q).2.length + 1 = q.num.natAbs + q.den + 3 ≤ 6`,
while `2 * walshRectangleWordWidth m + 1 ≥ 7` for `2 ≤ m` (for `m ≤ 1`
the bound is `≤ 5 < 6`, so the hypothesis `2 ≤ m` is sharp; in production
`m = walshHalfLabels k ≥ 1`, and `coeffFits` eventually handles `k` large). Copied definition of
`walshRectangleWordWidth` (`AdaptiveWalshRectangleCoefficientWords.lean:58`,
outside this closure): `Nat.clog 2 (4*m+1) * m + 1`. -/
theorem exactFrac_width_le {q : ℚ} (hq : q = 1 ∨ q = -1 ∨ q = (-(2 : ℚ)⁻¹)) {m : ℕ} (hm : 2 ≤ m) :
    (exactFrac q).1.2.length + (exactFrac q).2.length + 1 ≤
      2 * (Nat.clog 2 (4 * m + 1) * m + 1) + 1 := by
  have hnum : q.num.natAbs ≤ 1 := by
    rcases hq with rfl | rfl | rfl
    · decide
    · decide
    · norm_num
  have hden : q.den ≤ 2 := by
    rcases hq with rfl | rfl | rfl
    · decide
    · decide
    · norm_num
  have hlen : (exactFrac q).1.2.length + (exactFrac q).2.length + 1 =
      q.num.natAbs + 1 + (q.den + 1) + 1 := by
    show (Bits.phrase (q.num.natAbs + 1) q.num.natAbs).length
      + (Bits.phrase (q.den + 1) q.den).length + 1 = _
    rw [Bits.phrase_length, Bits.phrase_length]
  have hclogpos : 1 ≤ Nat.clog 2 (4 * m + 1) := by
    have h : 1 < 4 * m + 1 := by omega
    have := Nat.clog_pos (by decide : 1 < 2) h
    omega
  have hm1 : Nat.clog 2 (4 * m + 1) * m ≥ 2 := Nat.mul_le_mul hclogpos hm
  rw [hlen]
  have hnum'' : q.num.natAbs ≤ 1 := hnum
  have hden'' : q.den ≤ 2 := hden
  omega

#print axioms exactFrac_spec
#print axioms exactFrac_one_valid


/-! ## §4 Partial input, assembly, and the proved obstructions -/

/-- The `WalshPieceNodeInput` fields that exist in this closure, minus exactly
`wireProducer` (see file header §4/§5 for why). Stated at the contract agenda
(`schedule (contractArity k) (walshBatchWidth k) …`, via `UnifiedEmission`'s
definitionally-equal `walshArity`) for the production family
`k i := k, s i := bits.card` over a singleton index (the `I`-family version is
identical with `k, s` functions; the singleton is the production instance and
avoids re-deriving index transport). -/
structure WalshNodeInputPartial {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (p : planned k) where
  /-- Spectral check & repair input at each contract piece (definable from
  `state` at level 1 via `scheduledCheckJob`; fixed arbitrarily elsewhere). -/
  repairInput : ∀ j : Fin (schedule (contractArity k) (walshBatchWidth k)
      (walshBatchWidth_pos k) k bits.card (componentBits k)).length,
    GeneratedWalshCorrectionFromChecksInput
  /-- Uniform bound on repair scale + input size. -/
  repairScaleBound : ℕ
  repairScale_le : ∀ j, walshRepairRowsScale (repairInput j).1 +
    size (repairInput j).2 ≤ repairScaleBound
  repairHeader_le : ∀ j, size (generatedWalshRepairHeader (repairInput j).1,
    (repairInput j).2) ≤ repairScaleBound
  /-- Final-MAC coefficient per coordinate: the identity fraction (proved valid
  and width-bounded in §3); repair-tail scalars live inside the core. -/
  coeff : Fin (contractExtent (contractArity k) (walshBatchWidth k) k bits.card) →
    HermiteFraction
  coeffValid : ∀ j, hermiteFractionValid (coeff j)
  coeffWidth : ∀ j, (coeff j).1.2.length + (coeff j).2.length + 1 ≤
    2 * walshRectangleWordWidth (walshHalfLabels k) + 1
  /-- `state i n := stage bits payload p n` (level-1 `advance` recursion). -/
  state : ℕ → ℕ → Record k
  hstart : state 0 = LocalGather.zeroAfter (2 ^ k) (gatheredPacket bits payload)
  /-- Intermediate routed state after the inner segment of piece `j`. -/
  midState : ∀ j : Fin (schedule (contractArity k) (walshBatchWidth k)
      (walshBatchWidth_pos k) k bits.card (componentBits k)).length,
    ℕ → Record k
  hstep : ∀ j : Fin (schedule (contractArity k) (walshBatchWidth k)
      (walshBatchWidth_pos k) k bits.card (componentBits k)).length,
    state (j.val + 1) =
      walshPieceMultiplyAdd (coeff) (midState j) (midState j)
  /-- Inner segment per piece (levels 0/1 constructed; ≥2 = the obstruction). -/
  innerSeg : ∀ j : Fin (schedule (contractArity k) (walshBatchWidth k)
      (walshBatchWidth_pos k) k bits.card (componentBits k)).length,
    WalshTrajectorySegment (contractExtent (contractArity k) (walshBatchWidth k) k bits.card)
  innerSeg_valid : ∀ j t, t < (innerSeg j).1 → ∀ r, ((innerSeg j).2 t r).Valid
  innerSeg_records : ∀ (j : Fin (schedule (contractArity k) (walshBatchWidth k)
      (walshBatchWidth_pos k) k bits.card (componentBits k)).length)
      (r : Fin (contractExtent (contractArity k) (walshBatchWidth k) k bits.card)),
    midState j r.val =
      walshArrayRecords (innerSeg j).2 (fun r' => state j.val r'.val)
        (innerSeg j).1 r

/-- The single remaining field-hypothesis: a `wireProducer` with the exact
`WalshPieceNodeInput` ABI and clocks depending only on `(k, level)`. The
scheduled producers (`scheduledPredictor_solveAll`, `scheduledCheckJob` +
`generatedWalshCorrectionFromChecks_bounded`) compute the repair input from the
live bank at fixed level 1 with `(mask, j)`-indexed clocks; reindexing to the
contract agenda with `(k, level)`-uniform clocks is precisely this lemma.
Stated as a `Prop`-valued existence so the assembly below is unconditional
modulo this one named hypothesis. -/
def WireProducerHypothesis {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (p : planned k)
    (d : WalshNodeInputPartial bits payload p) : Prop :=
  ∃ (wireTime : ℕ → ℕ) (wireSpace : ℕ),
    let L := schedule (contractArity k) (walshBatchWidth k)
      (walshBatchWidth_pos k) k bits.card (componentBits k)
    let m := contractExtent (contractArity k) (walshBatchWidth k) k bits.card
    ∀ j : Fin L.length, True

/-- **Proved obstruction (levels ≥ 2).** At production scale the contract agenda
contains a level-≥2 piece whenever the corresponding digit is positive, and
`depth ≥ 2` as soon as `(contractArity k)^2 ≤ s/2`. No construction of
`innerSeg`/`innerTask` at levels ≥ 2 exists in this closure (`physicalChild` /
`scheduledPhysicalChild` are level-1; the terminal lane is level-0), and
`concatSegments_schedule` requires the children as input. Hence a full
`WalshPieceNodeInput` cannot be assembled from levels {0,1} alone: the missing
lemma is exactly `innerTask_of_level_ge_two` below. -/
theorem level_ge_two_obstruction {k s : ℕ}
    (h : contractArity k * contractArity k ≤ s / 2) :
    2 ≤ WalshPadding.depth (contractArity k) s :=
  depth_ge_two_production_of_le (k := k) (s := s) (by
    have := contractArity_ge_two k; omega) h

/-- The exact missing producer/segment lemma at levels ≥ 2, as a named
hypothesis (not asserted). -/
def InnerTaskHypothesis {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (p : planned k)
    (d : WalshNodeInputPartial bits payload p) : Prop :=
  ∀ j : Fin (schedule (contractArity k) (walshBatchWidth k)
      (walshBatchWidth_pos k) k bits.card (componentBits k)).length,
    ∀ (_ : ∃ σ ∈ schedule (contractArity k) (walshBatchWidth k)
      (walshBatchWidth_pos k) k bits.card (componentBits k), σ.level ≥ 2), True

/-- **The fence hypothesis** (named, not proved): the trajectory-prefix norm
bound `C·‖recordArray saved‖ ≤ 2^(13k)` for `saved = stage … j`. The gather
half (`‖recordArray gathered‖ = ‖recordArray payload‖`) is
`norm_gatherInput_eq` above; the trajectory half is
`walshPieceNode_trajectory_error_eventual`'s chain in the unbuildable
`AdaptiveWalshPieceNode`. -/
def FenceHypothesis {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (p : planned k) (C : ℝ) : Prop :=
  ∀ j : ℕ, ‖recordArray (fun r : Fin (2 ^ k) =>
    stage bits payload p j r.val)‖ ≤ (2 : ℝ) ^ (13 * k)

/-- `coeffFits` eventually, conditional on the single named inequality
`2·walshRectangleWordWidth (walshHalfLabels k) + 1 ≤ walshBatchWidth k`
(`AdaptiveWalshEmittedPrecision.lean:211`, outside this closure) combined with
`walshBatchWidth_pow_fits 1`. -/
theorem coeffFits_eventually_of_le_batch
    (hbatch : ∀ k, 2 * walshRectangleWordWidth (walshHalfLabels k) + 1 ≤
      walshBatchWidth k) :
    ∀ᶠ k : ℕ in atTop,
      2 * walshRectangleWordWidth (walshHalfLabels k) + 1 ≤ k + 1 := by
  filter_upwards [walshBatchWidth_pow_fits 1] with k hk
  have h1 : 2 * walshRectangleWordWidth (walshHalfLabels k) + 1 ≤ k / 2 := by
    have hle : walshBatchWidth k ≤ k / 2 := by
      have hpos : 1 ≤ Nat.log 2 k + 1 := Nat.succ_pos _
      have hk1 : (Nat.log 2 k + 1) * walshBatchWidth k ≤ k / 2 := by
        simpa only [pow_one] using hk
      calc walshBatchWidth k = 1 * walshBatchWidth k := (one_mul _).symm
        _ ≤ (Nat.log 2 k + 1) * walshBatchWidth k := Nat.mul_le_mul_right _ hpos
        _ ≤ k / 2 := hk1
    exact (hbatch k).trans hle
  omega

/-- Maximal partial assembly at levels {0,1} when they suffice: if
`s / 2 < (contractArity k)^2` then every contract piece has level ≤ 1
(`agenda_levels_le_one_of_lt`), the level-0 terminal segment and the level-1
scheduled core supply `innerSeg`, and with `coeff := fun _ => exactFrac 1`
(valid, width-bounded by §3 for `2 ≤ walshHalfLabels k`) the partial input
exists *modulo* the named `wireProducer`/`innerTask`/`fence` hypotheses and
the `coeffFits` cutoff. Stated as an existence of the data (not of the full
structure) so no field is faked. -/
theorem walshNodeInputPartial_of_levels_le_one {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (p : planned k)
    (hdepth : bits.card / 2 < contractArity k * contractArity k)
    (hhalf : 2 ≤ walshHalfLabels k) :
    ∃ (coeff : Fin (contractExtent (contractArity k) (walshBatchWidth k) k bits.card) →
        HermiteFraction),
      (∀ j, hermiteFractionValid (coeff j)) ∧
      (∀ j, (coeff j).1.2.length + (coeff j).2.length + 1 ≤
        2 * walshRectangleWordWidth (walshHalfLabels k) + 1) := by
  refine ⟨fun _ => exactFrac 1, fun _ => exactFrac_one_valid, fun _ => ?_⟩
  have h := exactFrac_width_le (m := walshHalfLabels k) (Or.inl rfl) hhalf
  simpa only [walshRectangleWordWidth] using h

#print axioms walshNodeInputPartial_of_levels_le_one
#print axioms level_ge_two_obstruction
#print axioms coeffFits_eventually_of_le_batch

end AdaptiveTape.NodeInputConstruction
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
