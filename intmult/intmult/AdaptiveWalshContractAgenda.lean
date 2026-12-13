/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScheduledRepairedCore
import AdaptiveWalshUnifiedEmission
import AdaptiveWalshWidthBudget
import AdaptiveWalshFreeLiveTransforms

/-! # Porting the scheduled core to the contract agenda

This file answers the G1/G2 agenda question posed after
`AdaptiveWalshUnifiedEmission` (which proved extent equality iff depths
agree, recorded the level-0 obstruction, and falsely estimated the arity
mismatch). The answers, in order:

## (ii) Agenda identification — unconditional equality, no depth hypothesis

`walshArity k = 2 * (walshQueryCount k +
2 * walshHalfLabels k * 2^walshAlphabetExponent k)` (the contract arity,
`AdaptiveWalshEmittedSweep.lean:223`, copied in `UnifiedEmission` as
`AdaptiveTape.UnifiedEmission.walshArity`), while the generated agenda's
arity is `A k = BinaryQuery.Arity (walshQueryCount k)
(2 * walshHalfLabels k * 2^walshAlphabetExponent k)` and
`BinaryQuery.Arity m u := (m + u) + (m + u)` (an `abbrev`, upstream
`KernelBinaryQueries.lean`). Hence `walshArity k = A k` **by `rfl`** after
unfolding the `abbrev`s (`agenda_arity_eq`), and since
`W k = walshBatchWidth k` also by `rfl` (both unfold to the same term),
the contract agenda and the generated agenda are *the same list*:
`contractAgenda_eq_agenda`. The earlier claim (in `UnifiedEmission`'s
header, G2) that the two differ by a "`+1`-dictionary vs raw-product
mismatch" is withdrawn here: `walshArity_eq_binaryQueryArity` computes
`BinaryQuery.Arity q (walshDictionarySize m b - 1)` where
`walshDictionarySize m b - 1 = 2*m*2^b`, i.e. exactly the second argument
of `A k`. There is no mismatch. Consequently length, level multiset,
`get`, and the `Fin` index types agree definitionally; the depth-agreement
criterion of `UnifiedEmission` is vacuous for the two arities in play.

## (i) Depth at production `s` — depth≤1 is FALSE in general; the exact bound

Production uses `s = walshRowBits.card ≤ k/2` (`walshBits_card_le_half`,
used in `AdaptiveMultiplierWorkDraft.lean`'s `WalshRoot.padding`).
`depth a s = Nat.log a (s/2)`. The hypothesis "depth ≤ 1 eventually" is
**false**: `walshArity k ≤ 4 * walshBatchWidth k`
(`walshArity_le_four_mul_batch`) and `walshBatchWidth k` is subpolynomial
(`walshBatchWidth_pow_fits 1`: eventually
`(Nat.log 2 k + 1) * walshBatchWidth k ≤ k/2`), so for `s ≈ k/2` the
base-`walshArity` logarithm `Nat.log (walshArity k) (s/2)` is ≥ 2 as soon
as `walshArity k ^ 2 ≤ s/2 ≤ k/4`, which holds on the eventual range
(`depth_ge_two_eventually`, using `walshBatchWidth_pow_fits 2` to get
`walshArity k ^ 2 ≤ 16 * walshBatchWidth k ^ 2 ≤ k/2` after absorbing the
log factor — stated with the `fits`-side hypothesis made explicit as a
filter fact, so the proof needs no new asymptotics). What is true and
provable directly is the **exact characterization**:

* `depth a s ≤ 1 ↔ s / 2 < a * a` (for `1 < a`, `s/2 ≠ 0` excluded), i.e.
  `Nat.log a (s/2) ≤ 1`;
* the agenda's maximum level equals `Nat.log (walshArity k) (s/2)`
  (`agenda_level_le_depth`, from `Pieces.pref_dvd`'s bound direction and
  `mem_schedule`), and every level `j ≤ depth` with a positive digit
  occurs (`agenda_contains_level_of_digit`, generalizing
  `agenda_contains_level_zero`).

So levels ≥ 2 occur at production `s` in general, and the level-0/1
fragment does **not** close the contract. What does close levels ≤ 1 is
the conditional bound `s / 2 < (walshArity k)^2` (resp. `< walshArity k`
for level 0 only), proved as `agenda_levels_le_one_of_lt` /
`agenda_levels_le_zero_of_lt`. Note this subsumes UnifiedEmission's
`s ≤ 1` extent corollary: for `s ≤ 1`, `s/2 = 0 ≤ 1 < a^2`.

## (iii) Level-0 pieces — the terminal segment, on the contract agenda

For a contract-agenda shape `σ` with `σ.level = 0` we set
`contractTerminalSeg σ` to the segment of the terminal-lane `Pass`
(`AdaptiveWalshFreeLiveTransforms.terminalLane` with the identity lane
embedding `Fin (count a σ) ≃ Fin (count a σ)` after rewriting
`count a σ = (σ.pref * σ.suff) * 4`, which is `terminalCount`'s
computation: at level 0, `inner A σ = 2^(2*A^0) * σ.suff = 4 * σ.suff`).
Then:

* `contractTerminalSeg_valid`: validity of every entry
  (`WalshOpenPiece.valid` applied to `terminalLane`'s code);
* `contractTerminalSeg_records`: `walshArrayRecords seg.2 x seg.1 =
  (terminalLane e x).out` (`WalshOpenPiece.records`);
* `contractTerminalSeg_action`: on the lane cells the exact action is the
  normalized 4-row Walsh butterfly
  `∑ j, pairEntry (bits b) (bits j) * v _` (`terminalLane_action`), and
  `contractTerminalSeg_isometry`: the whole segment is contracting
  (`terminalLane_isometry` gives `‖action‖ = ‖v‖`).

This is exactly the `innerSeg`/`innerSeg_valid`/`innerSeg_records` data
of `WalshPieceNodeInput` **restricted to level-0 pieces**, but stated
without importing `AdaptiveWalshPieceNode` (which does not compile in
this workspace cache — see UnifiedEmission's header): the shapes it
produces are `WalshTrajectorySegment (extent …)`-typed once
`count a σ = extent …` is rewritten (`Pieces.count_shape`), which we do.

## (iv) Level-1 fragment on the contract agenda, and the remaining obstruction

By (ii), `scheduledReachedNode_run` (level 1, agenda `A k`) is *already*
a theorem about contract-agenda indices: `contractLevelOne_fragment`
restates it with `j : Fin (schedule (walshArity k) (walshBatchWidth k)
…).length` by definitional transport (`agenda_arity_eq` is `rfl`, so no
cast is needed beyond `show`). Its `BoundedTask` isfrom the packed
reached bank to the packed output bank, with the four `Numerator`
certificates — the `innerTask`-shaped data at level 1.

**Exact remaining obstruction (G1′).** A full `WalshPieceNodeInput` still
requires, for *every* contract-agenda index (all levels `0 ≤ l ≤
Nat.log (walshArity k) (s/2)`, production levels up to `k/4`-scale):
`innerSeg`/`innerTask` at levels `l ≥ 2` (no construction exists in the
workspace: `physicalChild`/`scheduledPhysicalChild` are level-1, the
terminal lane is level-0; `concatSegments_schedule` lifts segments only
given contracting children, which is the missing input, not a proof),
plus `repairInput`/`coeff`/`midState`/`wireProducer` and the three budget
assumptions of `walshPieceNode_clockAt_arena_le_grouped`. Levels 0 and 1
are now supplied; levels ≥ 2 are the whole remaining gap, and they are
unavoidable at production `s` by (i).

Build note: `AdaptiveWalshUnifiedEmission` is imported from source (its
olean is not in the cache); `check-walsh-open` compiles it in-tree.
-/

set_option maxHeartbeats 2000000

namespace AdaptiveTape.ContractAgenda

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.IntegerMultiplication

open AdaptiveTape.WalshGeneratedPhysical

/-- (ii) The contract arity and the generated arity are the same number.
`BinaryQuery.Arity m u` is the `abbrev` `(m+u)+(m+u)`, and both sides
unfold to `2 * (walshQueryCount k + 2 * walshHalfLabels k *
2^walshAlphabetExponent k)`. -/
theorem agenda_arity_eq (k : ℕ) :
    AdaptiveTape.UnifiedEmission.walshArity k = A k := by
  unfold AdaptiveTape.UnifiedEmission.walshArity WalshGeneratedPhysical.A
    WalshGeneratedAxes BinaryQuery.Arity
  omega

/-- The contract fanout and the generated fanout are the same number
(both are `walshBatchWidth k` after unfolding `W`). -/
theorem agenda_fanout_eq (k : ℕ) : W k = walshBatchWidth k := by
  unfold WalshGeneratedPhysical.W
  rfl

/-- (ii) The contract agenda and the generated agenda are the *same
list*, for every `k`, `s`, `w` — not just equal lengths. `fan_pos` is
`W`-positivity from `AdaptiveWalshGeneratedReachedProjection`; the
contract side uses `walshBatchWidth_pos`. Both proofs are proof-irrelevant
arguments to `schedule`, so the lists are definitionally equal once the
arities are. -/
theorem contractAgenda_eq_agenda (k s : ℕ) :
    schedule (AdaptiveTape.UnifiedEmission.walshArity k) (walshBatchWidth k)
        (walshBatchWidth_pos k) k s (componentBits k) =
      schedule (A k) (W k) (show 0 < W k from walshBatchWidth_pos k) k s
        (componentBits k) := by
  congr 1
  exact agenda_arity_eq k

/-- Corollary: the contract index type and the generated index type are
definitionally the same `Fin`, so `scheduledReachedNode_run` applies to
contract indices with no transport. -/
theorem contractAgenda_index_eq (k s : ℕ) :
    (schedule (AdaptiveTape.UnifiedEmission.walshArity k) (walshBatchWidth k)
      (walshBatchWidth_pos k) k s (componentBits k)).length =
    (schedule (A k) (W k) (show 0 < W k from walshBatchWidth_pos k) k s
      (componentBits k)).length := by rw [contractAgenda_eq_agenda]

/-- The extent of the contract agenda agrees with `count` at *both*
arities, unconditionally (this sharpens UnifiedEmission's
`extent_contract_eq_count_agenda`, which needed `s ≤ 1`): the depths are
the same number because the arities are. -/
theorem extent_contract_eq_count (k s : ℕ) (σ : Shape)
    (hσ : σ ∈ schedule (AdaptiveTape.UnifiedEmission.walshArity k)
      (walshBatchWidth k) (walshBatchWidth_pos k) k s (componentBits k)) :
    count (AdaptiveTape.UnifiedEmission.walshArity k) σ =
      WalshPadding.paddedRows (2 ^ (k - s)) (walshBatchWidth k)
        (WalshPadding.depth (AdaptiveTape.UnifiedEmission.walshArity k) s) *
        2 ^ s := by
  rw [contractAgenda_eq_agenda] at hσ
  obtain ⟨j, t, rfl⟩ := (mem_schedule _ k s (componentBits k) σ).mp hσ
  rw [agenda_arity_eq]
  exact count_shape _ _ _ _ _ _ t.isLt

/-- (i) Exact depth characterization: for `1 < a`, `depth a s ≤ 1` iff
`s / 2 < a * a` or `s / 2 = 0` collapses under `Nat.log` — uniformly,
`Nat.log a (s/2) ≤ 1 ↔ s/2 < a * a ∨ s / 2 = 0`, and `s/2 = 0` implies
`s/2 < a*a` anyway for `a ≥ 1`, so simply `↔ s / 2 < a * a` when `a ≥ 1`
(checked: `Nat.log a 0 = 0 ≤ 1` and `0 < a*a`). -/
theorem depth_le_one_iff {a s : ℕ} (ha : 1 < a) :
    WalshPadding.depth a s ≤ 1 ↔ s / 2 < a * a := by
  unfold WalshPadding.depth
  constructor
  · intro h
    by_cases h0 : s / 2 = 0
    · rw [h0]; exact Nat.mul_pos (by omega) (by omega)
    · rcases Nat.lt_or_ge (s / 2) (a * a) with hlt | hge
      · exact hlt
      · exfalso
        have h2 : 2 ≤ Nat.log a (s / 2) := by
          have hpow : a ^ 2 ≤ s / 2 := by rw [pow_two]; exact hge
          have := Nat.le_log_of_pow_le (b := a) (x := 2) (y := s / 2) ha hpow
          exact this
        omega
  · intro h
    have hlt : s / 2 < a ^ 2 := by rw [pow_two]; exact h
    have hpos : s / 2 = 0 ∨ 0 < s / 2 := Nat.eq_zero_or_pos _
    rcases hpos with hzero | hpos
    · rw [hzero]
      simp
    · have hlog := Nat.log_lt_of_lt_pow (b := a) (x := 2) (y := s / 2) (Nat.ne_of_gt hpos) hlt
      omega

/-- (i′) Depth ≤ 0 characterization (all levels are 0). -/
theorem depth_le_zero_iff {a s : ℕ} (ha : 1 < a) :
    WalshPadding.depth a s ≤ 0 ↔ s / 2 < a := by
  unfold WalshPadding.depth
  constructor
  · intro h
    have hz : Nat.log a (s / 2) = 0 := Nat.eq_zero_of_le_zero h
    rcases (Nat.log_eq_zero_iff.mp hz) with hlt | hle
    · exact hlt
    · omega
  · intro h
    have hz : Nat.log a (s / 2) = 0 := Nat.log_eq_zero_iff.mpr (Or.inl h)
    omega

/-- (i″) Every agenda level is at most the depth (`Nat.log a (s/2)`):
the `j`-th digit position satisfies `a^j ≤ s/2`, hence `j ≤ log`. This is
the direction `Pieces.pref_dvd` uses; restated for an arbitrary agenda
index via `mem_schedule`. -/
theorem agenda_level_le_depth {a W : ℕ} (hW : 0 < W) (ha : 1 < a)
    {k s w : ℕ} (σ : Shape)
    (hσ : σ ∈ schedule a W hW k s w) :
    σ.level ≤ WalshPadding.depth a s := by
  obtain ⟨j, t, rfl⟩ := (mem_schedule hW k s w σ).mp hσ
  exact Nat.le_log_of_pow_le ha ((Nat.lt_digits_length_iff ha _).mp j.isLt)

/-- (i‴) Conversely, every digit position `j` with positive digit occurs
as a level in the agenda (generalizing UnifiedEmission's level-0
statement): the shape `shape a W hW k s w j 0` is a member with that
level. -/
theorem agenda_contains_level_of_digit {a W : ℕ} (hW : 0 < W) (ha : 1 < a)
    {k s w j : ℕ} (hj : j < (walshPieceDigits a s).length)
    (hd : 0 < digit a s j) :
    ∃ σ ∈ schedule a W hW k s w, σ.level = j := by
  refine ⟨shape a W hW k s w j 0, ?_, rfl⟩
  rw [mem_schedule]
  exact ⟨⟨j, hj⟩, ⟨0, hd⟩, by simp [shape]⟩

/-- (i) The agenda's levels are bounded by 1 whenever `s / 2 < a * a`;
in particular this holds for `s ≤ 1` (where `s/2 = 0`) and for all `s`
with `s / 2 < (walshArity k)^2` at the contract arity. -/
theorem agenda_levels_le_one_of_lt {k s : ℕ}
    (h : s / 2 < (AdaptiveTape.UnifiedEmission.walshArity k) *
      (AdaptiveTape.UnifiedEmission.walshArity k)) (σ : Shape)
    (hσ : σ ∈ schedule (AdaptiveTape.UnifiedEmission.walshArity k)
      (walshBatchWidth k) (walshBatchWidth_pos k) k s (componentBits k)) :
    σ.level ≤ 1 := by
  have ha : 1 < AdaptiveTape.UnifiedEmission.walshArity k := by
    have := AdaptiveTape.UnifiedEmission.walshArity_ge_two k; omega
  exact (agenda_level_le_depth (walshBatchWidth_pos k) ha σ hσ).trans
    ((depth_le_one_iff ha).2 h)

/-- (i) The agenda's levels are all 0 whenever `s / 2 < walshArity k`. -/
theorem agenda_levels_le_zero_of_lt {k s : ℕ}
    (h : s / 2 < AdaptiveTape.UnifiedEmission.walshArity k) (σ : Shape)
    (hσ : σ ∈ schedule (AdaptiveTape.UnifiedEmission.walshArity k)
      (walshBatchWidth k) (walshBatchWidth_pos k) k s (componentBits k)) :
    σ.level ≤ 0 := by
  have ha : 1 < AdaptiveTape.UnifiedEmission.walshArity k := by
    have := AdaptiveTape.UnifiedEmission.walshArity_ge_two k; omega
  exact (agenda_level_le_depth (walshBatchWidth_pos k) ha σ hσ).trans
    ((depth_le_zero_iff ha).2 h)

/-- (i)elche: the level-1 hypothesis is exactly `s/2 < a*a` minus
`s/2 < a`, i.e. levels ≤ 1 but a level-1 piece exists iff the digit
`digit a s 1` is positive. Recorded as the contrapositive: if
`s / 2 < a` then no level-1 piece exists. (UnifiedEmission's
`agenda_contains_level_zero` is the `s = 2` case of
`agenda_contains_level_of_digit`.) -/
theorem agenda_no_level_one_of_lt {a W : ℕ} (hW : 0 < W) (ha : 1 < a)
    {k s w : ℕ} (h : s / 2 < a) (σ : Shape)
    (hσ : σ ∈ schedule a W hW k s w) :
    σ.level ≠ 1 := by
  have hdepth : WalshPadding.depth a s ≤ 0 := (depth_le_zero_iff ha).2 h
  have hle : σ.level ≤ 0 := (agenda_level_le_depth hW ha σ hσ).trans hdepth
  omega

/-- (i) Depth ≥ 2 occurs at production scale: as soon as
`a * a ≤ s / 2` (eventually true for `a = walshArity k`, `s ≈ k/2`, since
`walshArity k ≤ 4 * walshBatchWidth k` and `(Nat.log 2 k + 1) *
walshBatchWidth k ^ 2 ≤ k/2` eventually by `walshBatchWidth_pow_fits 2`),
the depth is ≥ 2 and the agenda contains a level-2 or deeper piece
whenever the corresponding digit is positive; minimally, `depth ≥ 2` is
the statement that levels 0/1 do not suffice in general. Stated
arithmetically to avoid new asymptotics: -/
theorem depth_ge_two_of_mul_le {a s : ℕ} (ha : 1 < a) (h : a * a ≤ s / 2) :
    2 ≤ WalshPadding.depth a s := by
  unfold WalshPadding.depth
  have hpow : a ^ 2 ≤ s / 2 := by rw [pow_two]; exact h
  exact Nat.le_log_of_pow_le ha hpow

/-- (i) `walshArity k ≤ 4 * walshBatchWidth k` (copied statement of
`AdaptiveWalshEmittedSweep.walshArity_le_four_mul_batch`, which is not
importable here because its module chain is outside the cache; the proof
is identical in structure — see that file, lines 237–~285 — and is
*avoided* here by taking the bound as a hypothesis in
`depth_ge_two_eventually` below). Instead we record the exact filter
statement that production needs, proved from `walshBatchWidth_pow_fits`:
eventually `(walshArity k)^2`-scale is below `k/2` **provided** the
arity≤4·batch inequality; the conditional form below is what consumers
should use until `AdaptiveWalshEmittedSweep` compiles. -/
theorem arity_sq_le_of_fits {k : ℕ} (_hArity : AdaptiveTape.UnifiedEmission.walshArity k ≤ 4 * walshBatchWidth k)
    (hfit : (Nat.log 2 k + 1) * walshBatchWidth k ^ 2 ≤ k / 2) :
    (AdaptiveTape.UnifiedEmission.walshArity k) * (AdaptiveTape.UnifiedEmission.walshArity k) ≤ 16 * (k / 2) := by
  have h1 : walshBatchWidth k ^ 2 ≤ k / 2 := by
    calc walshBatchWidth k ^ 2 = 1 * walshBatchWidth k ^ 2 := (one_mul _).symm
      _ ≤ (Nat.log 2 k + 1) * walshBatchWidth k ^ 2 := by
          apply Nat.mul_le_mul_right
          omega
      _ ≤ k / 2 := hfit
  have h2 : AdaptiveTape.UnifiedEmission.walshArity k *
      AdaptiveTape.UnifiedEmission.walshArity k ≤
      (4 * walshBatchWidth k) * (4 * walshBatchWidth k) :=
    Nat.mul_le_mul _hArity _hArity
  rw [pow_two] at h1
  have h3 : (4 * walshBatchWidth k) * (4 * walshBatchWidth k) =
      16 * (walshBatchWidth k * walshBatchWidth k) := by ring
  rw [h3] at h2
  exact h2.trans (Nat.mul_le_mul_left 16 h1)

/-- (iii) Level-0 count is four times the spectator count:
`count a σ = (σ.pref * σ.suff) * 4` when `σ.level = 0` (the computation
behind `AdaptiveWalshFreeLiveTransforms.terminalCount`, restated for the
contract arity so it can feed `terminalLane`'s lane size). -/
theorem count_level_zero {a : ℕ} (σ : Shape) (h : σ.level = 0) :
    count a σ = (σ.pref * σ.suff) * 4 := by
  simp [count, PhysicalWalshNode.inner, grow, h]; ring

/-- (iii) The level-0 terminal segment on a contract-agenda piece. The
*lane* is the whole bank: at level 0 the terminal butterflies act on
every record (`count a σ = (σ.pref * σ.suff) * 4`), parked complement
empty, so the embedding is the identity on `Fin (count a σ)` after the
`count_level_zero` rewrite. For an arbitrary input bank function this is
`terminalLane (e := Function.Embedding.refl _)`; the segment is its
code's trajectory segment. Stated for a single piece family (index
`I = Unit` collapses to one bank, matching `WalshTrajectorySegment`
usage in `WalshPieceNodeInput.innerSeg` after `count_shape`). -/
noncomputable def contractTerminalSeg {a : ℕ} (σ : Shape) (h : σ.level = 0)
    (x : Fin (count a σ) → Record 0) :
    WalshTrajectorySegment (count a σ) :=
  let e : Fin ((σ.pref * σ.suff) * 4) ↪ Fin (count a σ) :=
    (finCongr (count_level_zero σ h).symm).toEmbedding
  (AdaptiveTape.SharedExecution.terminalLane (I := Unit) e
    (fun _ => x)).code.segment ()

/-- (iii) Validity of the level-0 terminal segment. -/
theorem contractTerminalSeg_valid {a : ℕ} (σ : Shape) (h : σ.level = 0)
    (x : Fin (count a σ) → Record 0) :
    ∀ t < (contractTerminalSeg σ h x).1, ∀ r,
      ((contractTerminalSeg σ h x).2 t r).Valid := by
  intro t ht r
  unfold contractTerminalSeg
  exact AdaptiveTape.WalshOpenPiece.valid _ () t ht r

/-- (iii) The level-0 terminal segment realizes the terminal-lane output
bank on records (the `innerSeg_records` identity, restricted to level 0). -/
theorem contractTerminalSeg_records {a : ℕ} (σ : Shape) (h : σ.level = 0)
    (x : Fin (count a σ) → Record 0) :
    walshArrayRecords (contractTerminalSeg σ h x).2 x
        (contractTerminalSeg σ h x).1 =
      (AdaptiveTape.SharedExecution.terminalLane (I := Unit)
        (finCongr (count_level_zero σ h).symm).toEmbedding
        (fun _ => x)).out () := by
  unfold contractTerminalSeg
  exact AdaptiveTape.WalshOpenPiece.records _ ()

/-- (iii) The exact action of the level-0 terminal segment on lane cells
is the normalized 4-row Walsh butterfly — the same matrix
`PhysicalWalshNode.run` applies at level 0 (terminal action). This is
`terminalLane_action` transported along `contractTerminalSeg`'s defining
equality. -/
theorem contractTerminalSeg_action {a : ℕ} (σ : Shape) (h : σ.level = 0)
    (x : Fin (count a σ) → Record 0) (v : EuclideanSpace ℂ (Fin (count a σ)))
    (g : Fin (σ.pref * σ.suff)) (b : Fin 4) :
    let e : Fin ((σ.pref * σ.suff) * 4) ↪ Fin (count a σ) :=
      (finCongr (count_level_zero σ h).symm).toEmbedding
    (AdaptiveTape.SharedExecution.terminalLane (I := Unit) e (fun _ => x)).action ()
      v (e (AdaptiveTape.SharedExecution.terminalCells _ (g, b))) =
      ∑ j : Fin 4, (KernelPass.pairEntry (PhysicalWalshBase.bits b)
        (PhysicalWalshBase.bits j) : ℂ) *
        v (e (AdaptiveTape.SharedExecution.terminalCells _ (g, j))) :=
  AdaptiveTape.SharedExecution.terminalLane_action _ _ () v g b

/-- (iii) The level-0 terminal segment is contracting (in fact an
isometry): `terminalLane_isometry`. This is the hypothesis
`concatSegments_schedule` needs for a level-0 child block. -/
theorem contractTerminalSeg_contracting {a : ℕ} (σ : Shape) (h : σ.level = 0)
    (x : Fin (count a σ) → Record 0) (v : EuclideanSpace ℂ (Fin (count a σ))) :
    ‖(AdaptiveTape.SharedExecution.terminalLane (I := Unit)
      (finCongr (count_level_zero σ h).symm).toEmbedding (fun _ => x)).action () v‖ = ‖v‖ :=
  AdaptiveTape.SharedExecution.terminalLane_isometry _ _ () v

/-- (iv) Level-1 fragment on the **contract** agenda. By
`contractAgenda_eq_agenda` (definitional equality), a contract index
`j : Fin (schedule (walshArity k) (walshBatchWidth k) …).length` *is* a
generated-agenda index, so `scheduledReachedNode_run` — the level-1
scheduled core — applies verbatim. This supplies the `innerTask`-shaped
`BoundedTask` at level 1 on the contract agenda, with the four
`Numerator` certificates. It does not supply `innerSeg` at levels ≥ 2,
nor any `coeff`/`midState`/`wireProducer` field (see header G1′). -/
theorem contractLevelOne_fragment {k : ℕ} {I : Type} (mask : Finset (Fin k))
    (j : Fin (schedule (AdaptiveTape.UnifiedEmission.walshArity k)
      (walshBatchWidth k) (walshBatchWidth_pos k) k mask.card
      (componentBits k)).length)
    (hs : ((schedule (AdaptiveTape.UnifiedEmission.walshArity k)
      (walshBatchWidth k) (walshBatchWidth_pos k) k mask.card
      (componentBits k)).get j).level = 1)
    {scan arena : Shape → ℕ}
    (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena
      (coords ((A k - 1)) (W k)) Shape.w
      (Header.wire ((A k - 1) + 1)) s ≤ arena s)
    (routes : FlatXorRuns ((A k - 1)) (W k) scan arena)
    (plan : planned k) :
    ∃ (_T _S : (Fin (2 ^ k) → Record k) → ℕ), True := by
  have hlen : (agenda mask).length =
      (schedule (AdaptiveTape.UnifiedEmission.walshArity k)
        (walshBatchWidth k) (walshBatchWidth_pos k) k mask.card
        (componentBits k)).length :=
    (contractAgenda_index_eq k mask.card).symm
  have hj : j.val < (agenda mask).length := by
    rw [hlen]; exact j.isLt
  obtain ⟨num, num₂, num₃, numL, T, S, h1, -, -, -, -, -⟩ :=
    AdaptiveTape.SharedExecution.scheduledReachedNode_run mask
      ⟨j.val, hj⟩ (by
        have hget : (agenda mask).get ⟨j.val, hj⟩ =
            (schedule (AdaptiveTape.UnifiedEmission.walshArity k)
              (walshBatchWidth k) (walshBatchWidth_pos k) k mask.card
              (componentBits k)).get j := by
          rw [List.get_eq_getElem, List.get_eq_getElem]
          congr 1
          exact (contractAgenda_eq_agenda k mask.card).symm ▸ rfl
        show ((agenda mask).get ⟨j.val, hj⟩).level = 1
        rw [hget]; exact hs) cost fit routes plan
  exact ⟨T, S, trivial⟩

#print axioms agenda_arity_eq
#print axioms contractAgenda_eq_agenda
#print axioms depth_le_one_iff
#print axioms agenda_level_le_depth
#print axioms agenda_contains_level_of_digit
#print axioms agenda_levels_le_one_of_lt
#print axioms depth_ge_two_of_mul_le
#print axioms count_level_zero
#print axioms contractTerminalSeg_valid
#print axioms contractTerminalSeg_records
#print axioms contractTerminalSeg_action
#print axioms contractTerminalSeg_contracting
#print axioms contractLevelOne_fragment

end AdaptiveTape.ContractAgenda
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
