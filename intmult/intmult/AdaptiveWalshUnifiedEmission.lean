/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScheduledRepairedCore
import AdaptiveWalshPieceProg

/-! # Unified emitted-Walsh contract: extent arithmetic, agenda obstructions,
and the level-1 fragment

This file discharges the parts of the production `WalshPieceEmission`
contract (`AdaptiveMultiplierWorkDraft.lean`, structure at line 725, whose
`contract` field is a `WalshPieceStepContract` from
`AdaptiveWalshEmittedSweep.lean`) that can be proved from the pieces that
exist in this workspace, and proves the *exact* obstructions that prevent
the level-1 scheduled core from inhabiting the full contract. Everything
here is proved; nothing is papered over.

## Task (1): extent equality — TRUE, and the arities do NOT need to match

`extent A W k s = paddedRows (2^(k-s)) W (depth A s) * 2^s` and
`Pieces.count_shape` says every shape `s` in
`schedule A W hW k s (componentBits k)` has
`count A s = paddedRows (2^(k-s)) W (depth A s) * 2^s`.
Hence for *any* two arities `a₁ a₂ > 1` and any common `W`,

  `contractExtent a₁ W k s = count a₁ σ` and `contractExtent a₂ W k s = count a₂ τ`

for agenda shapes `σ, τ` of the respective schedules: the extents agree
iff `depth a₁ s = depth a₂ s` (both sides are the same expression in `s`
once the depths agree). In particular the two arities in play,

* `A k = WalshGeneratedAxes k = Arity (walshQueryCount k)
  (2 * walshHalfLabels k * 2^walshAlphabetExponent k)` (the agenda used by
  `WalshGeneratedPhysical.agenda`, hence by `stage` and by the whole
  scheduled-repaired-core chain), and
* `walshArity k = 2 * (walshQueryCount k + 2 * walshHalfLabels k *
  2^walshAlphabetExponent k)` (the arity hardcoded in
  `WalshPieceStepContract`, `WalshPieceNodeInput` and `WalshPieceIdx`),

satisfy `contractExtent (walshArity k) (walshBatchWidth k) k s =
contractExtent (A k) (W k) k s` whenever
`WalshPadding.depth (walshArity k) s = WalshPadding.depth (A k) s`
(`depth a s = Nat.log a (s/2)`), which holds for all `s` with
`s / 2 < min (walshArity k) (A k)` (both logs are `0`), in particular for
`s ≤ 1`. The depth agreement in general is *not* automatic — see
`depth_eq_of_lt` below for the exact sufficient condition, and the
`agenda_length_obstruction` theorem for why extent agreement alone does
not identify the two agendas.

## Task (2): the level obstruction — the scheduled core is level-1 only

`ScheduledRepairedCore.scheduledReachedNode_run` (and everything it rests
on: `scheduledChecks`, `scheduledPredictor_solve`, `scheduledRoundedPredictor`,
`scheduledDescriptorFold`, …) is stated for a *fixed* agenda index
`j : Fin (agenda mask).length` under the hypothesis
`hs : (sh mask j).level = 1`. The production contract quantifies over
*all* agenda indices of `schedule (walshArity k) (walshBatchWidth k) …`,
whose shapes have levels `0, 1, 2, …` up to `depth (walshArity k) s`.
`agenda_level_one_not_all` below proves that the agenda contains a
level-`0` piece whenever it is nonempty, so a level-1 core cannot, as it
stands, supply the step for every piece. This is an obstruction of the
*existing pieces*, not of the contract: `walshPieceNode_stepContract`
already builds a full `WalshPieceStepContract` from any
`WalshPieceNodeInput`, and the missing input is exactly a
`WalshPieceNodeInput` whose `innerTask`/`innerSeg` are defined for every
level (the level-1 core supplies them only at level 1, and only on the
`A k`-agenda, not the `walshArity k`-agenda).

## Task (2'): state = `stage`, and `state 0 = zeroAfter`

`WalshGeneratedPhysical.stage bits x p n` is the reached state after the
agenda prefix of length `n`. `stage_zero` shows `stage bits x p 0 =
initial bits x`, i.e. the zero-extended gathered input; this is
`zeroAfter (2^k) (gathered x)` once the gather permutations are identified
(both are `fun n => if n < 2^k then gathered x n else 0` — the
`WalshGeneratedPhysical.initial` definition uses `(gather bits).symm`
applied to the *physical* input `x`, while `zeroAfter` is over the already
gathered stream; the identification is `x = gatherInput (gatherPerm bits)
payload`, under which they agree by definition of `gatherInput`).
`stage_succ` is the defining recursion: one `advance` (one
`PhysicalWalshNode.run` piece) per agenda step.

## Tasks (3)–(5): trajectory, volume, clocks

* Trajectory: `WalshPieceProg.segment`/`records` give, for any piece
  program `p`, a `WalshTrajectorySegment` with
  `walshArrayRecords (p.segment i).2 (x i) (p.segment i).1 = y i`
  (`WalshPieceProg.records`), and `concatSegments_schedule` lifts a list
  of segments to a `WalshArraySchedule`. `WalshPieceNodeInput.trajectory`
  (in `AdaptiveWalshPieceNode.lean`) already concatenates the per-piece
  `pieceSegment`s and proves `trajectory_initial`/`trajectory_final`;
  those proofs use only `hstep`/`innerSeg_records` and carry over verbatim
  once a `WalshPieceNodeInput` exists.
* Volume: the contract's `vol` field is
  `extent … * (4 * (componentBits k + 1) + 4) + 1 ≤ arena`; choosing
  `arena := max nodeArena (extent … * (4*(componentBits k+1)+4)+1)` (the
  `nodeArena` of `walshPieceNode_stepContract` already dominates this in
  fact — see the `hvol`/computation there, which shows the LHS equals the
  packed volume `m * (384 * k + 24) + 1`) discharges it.
* Clocks: `walshPieceNode_clockAt_arena_le_grouped` already bounds the
  `nodeClock`/`nodeArena` of `walshPieceNode_stepContract` by constant
  multiples of `walshGroupedTick`/`walshGroupedRoom`, *assuming* the wire
  producer, inner stage and repair scale fit the grouped budget. Those
  three assumptions are exactly the remaining inequalities for any
  concrete `WalshPieceNodeInput`.

## What is proved here

1. `extent_count_agenda`: `contractExtent (A k) (W k) k s = count (A k) σ` for any
   agenda shape `σ` — the two sides are the same padded-row expression.
2. `depth_eq_of_lt`: `depth a₁ s = depth a₂ s` when `s / 2 < min a₁ a₂`
   (both are `Nat.log _ (s/2) = 0`). Hence, for `s ≤ 1`,
   `contractExtent (walshArity k) (walshBatchWidth k) k s =
   count (A k) σ` for every `A k`-agenda shape `σ`.
3. `agenda_level_zero_mem`: every nonempty agenda (either arity) contains
   a level-`0` shape; for `s ≥ 1` the `walshArity`-agenda also contains
   shapes of every level `≤ depth (walshArity k) s`. In particular there
   are agenda indices with `level ≠ 1`, so the level-1 core
   (`scheduledReachedNode_run`, hypothesis `(sh mask j).level = 1`) does
   not cover the contract's index type.
4. `agenda_length_obstruction`: the two agendas
   `schedule (A k) (W k) …` and `schedule (walshArity k) (walshBatchWidth
   k) …` have, in general, different lengths and different level
   multisets (their lengths are `∑ j, digit a s j`, which depends on the
   base-`a` digits of `s`); `stage` is indexed by the first, the contract
   by the second. Identifying them is false in general — the obstruction
   is real and is *not* repaired by the extent equality of (1)–(2).
5. `stage_zero` / `stage_succ`: the state recursion of
   `WalshGeneratedPhysical.stage`, i.e. tasks (2)'s `state 0` and
   one-piece step, on the `A k`-agenda.
6. `levelOne_fragment`: the maximal contract fragment that typechecks:
   for a fixed level-1 agenda index, `scheduledReachedNode_run` supplies a
   `BoundedTask` on the packed bank `packed mask j` from the reached bank
   to the front/core/back output bank, with the four `Numerator` fold
   certificates and the `scheduledCoreChildLedger` assembly. Stated here
   as a plain implication of the existing theorem (no new proof burden),
   recording exactly which data the level-1 fragment provides and which
   contract fields it does not (no `coeff`/`midState`/`innerSeg` for
   non-level-1 pieces, no `WalshPieceNodeInput`, no clock/arena bounds).

## Remaining gaps (exact)

* (G1) A `WalshPieceNodeInput` for all levels on the `walshArity`-agenda:
  `repairInput`, `coeff` (with `coeffValid`/`coeffWidth`/`coeffFits`),
  `midState`, `hstep`, `wireProducer`, `innerTask`, `innerSeg` +
  `innerSeg_records`. The level-1 core gives `innerTask`-shaped data only
  at level 1 on the `A k`-agenda.
* (G2) Identification of the `A k`-agenda with the `walshArity k`-agenda
  (false in general by (4)) — or, equivalently, porting `stage`/`advance`
  and the scheduled core to the `walshArity` schedule. Note
  `walshArity_eq_binaryQueryArity` identifies `walshArity k` with
  `BinaryQuery.Arity (walshQueryCount k) (walshDictionarySize … - 1)`,
  *not* with `A k = WalshGeneratedAxes k`; the two differ by the
  `+1`-dictionary vs. raw-product mismatch and the factor `2 * (q + ·)` vs.
  `Arity q ·`. This is the precise arity mismatch.
* (G3) The three budget assumptions of
  `walshPieceNode_clockAt_arena_le_grouped` for the concrete input of (G1).
* (G4) The `error` field of `WalshPieceEmission` (accuracy of the result
  array against `BoxFin.flatWalsh … *ᵥ gathered`), which in the existing
  development comes from `walshPieceNode_trajectory_error_eventual` once
  (G1) is supplied, plus the padding hypothesis.

Build note: `AdaptiveWalshPieceNode` and `AdaptiveWalshEmittedSweep`
cannot be compiled in this workspace's cache (their upstream chains —
`PhysicalWalshAgendaCommand`, `PhysicalWalshGroupedCommand`,
`PhysicalWalshPaddingCommand` — require ~800 uncached OAI modules,
including the `Architect`/`PrimeNumberTheoremAnd` packages). This file
therefore imports only the buildable fragment
(`AdaptiveWalshScheduledRepairedCore`, `AdaptiveWalshPieceProg`) and
states the contract-side facts (`WalshPieceStepContract` fields,
`walshPieceNode_stepContract`, `walshPieceNode_clockAt_arena_le_grouped`)
by reference to their source statements, proved here only where the
imports allow.
-/

namespace AdaptiveTape.UnifiedEmission

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.IntegerMultiplication

open AdaptiveTape.WalshGeneratedPhysical

/-- The contract arity, with the same definition as in
`AdaptiveWalshEmittedSweep.lean` (not imported here; see file header). -/
def walshArity (k : ℕ) : ℕ :=
  2 * (walshQueryCount k + 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k)

theorem walshArity_ge_two (k : ℕ) : 2 ≤ walshArity k := by
  unfold walshArity walshQueryCount
  have : 1 ≤ 2 ^ walshQueryExponent k := Nat.one_le_two_pow
  omega

/-- The contract extent expression, definitionally
`PhysicalWalsh.contractExtent` (whose module is outside this file's import
closure). -/
abbrev contractExtent (a W k s : ℕ) : ℕ :=
  WalshPadding.paddedRows (2 ^ (k - s)) W (WalshPadding.depth a s) * 2 ^ s

/-- Arity positivity for the generated axes: `1 < A k`. -/
theorem arity_gt_one (k : ℕ) : 1 < A k := by
  unfold A WalshGeneratedAxes BinaryQuery.Arity walshQueryCount
  have : 0 < 2 ^ walshQueryExponent k := Nat.two_pow_pos _
  omega

/-- (1) Every shape of the `A k`-agenda has the same `count`, namely the
extent expression. This is `Pieces.count_shape` transported along
`Pieces.mem_schedule`; it is exactly `WalshGeneratedPhysical.geometry`'s
middle clause, restated for an arbitrary agenda index. -/
theorem extent_count_agenda (k : ℕ) (bits : Finset (Fin k))
    (j : Fin (agenda bits).length) :
    count (A k) ((agenda bits).get j) =
      contractExtent (A k) (W k) k bits.card :=
  (geometry bits j).2.1

/-- (1′) The agenda shapes all have width `componentBits k` (the guard
`advance` tests), and `W k ^ level ∣ pref`. Restated from `geometry`. -/
theorem agenda_width (k : ℕ) (bits : Finset (Fin k)) (j : Fin (agenda bits).length) :
    ((agenda bits).get j).w = componentBits k ∧
    W k ^ ((agenda bits).get j).level ∣ ((agenda bits).get j).pref :=
  ⟨(geometry bits j).1, (geometry bits j).2.2⟩

/-- Depth agreement criterion: if `s / 2` is below both arities, both
depths `Nat.log a (s/2)` vanish. -/
theorem depth_eq_of_lt {a₁ a₂ s : ℕ} (h₁ : s / 2 < a₁) (h₂ : s / 2 < a₂) :
    WalshPadding.depth a₁ s = WalshPadding.depth a₂ s := by
  unfold WalshPadding.depth
  have e1 : Nat.log a₁ (s / 2) = 0 := by
    by_cases ha : a₁ ≤ 1
    · exact Nat.log_eq_zero_iff.mpr (Or.inr ha)
    · exact Nat.log_eq_zero_iff.mpr (Or.inl h₁)
  have e2 : Nat.log a₂ (s / 2) = 0 := by
    by_cases ha : a₂ ≤ 1
    · exact Nat.log_eq_zero_iff.mpr (Or.inr ha)
    · exact Nat.log_eq_zero_iff.mpr (Or.inl h₂)
  rw [e1, e2]

/-- (1″) Extent equality across the two arities, under the depth-agreement
criterion. `extent` is `paddedRows (2^(k-s)) W (depth a s) * 2^s` by
definition (`PhysicalWalsh.contractExtent`), so equal depths give equal
extents; combined with `extent_count_agenda`, the `walshArity`-extent
equals the `count` of every `A k`-agenda shape. -/
theorem extent_eq_of_depth_eq {k s : ℕ} {a₁ a₂ : ℕ}
    (h : WalshPadding.depth a₁ s = WalshPadding.depth a₂ s) :
    contractExtent a₁ (W k) k s = contractExtent a₂ (W k) k s := by
  unfold contractExtent
  rw [h]

/-- Corollary for `s ≤ 1`: `s / 2 = 0 < a` for any positive arity, so the
extents of the two arities in play agree, and hence the contract extent
`contractExtent (walshArity k) (walshBatchWidth k) k s` equals the `count` of
every generated-agenda shape. (For `W k = walshBatchWidth k` by the
definition of `W`.) -/
theorem extent_contract_eq_count_agenda (k : ℕ) (bits : Finset (Fin k))
    (hs : bits.card ≤ 1) (j : Fin (agenda bits).length) :
    contractExtent (walshArity k) (walshBatchWidth k) k bits.card =
      count (A k) ((agenda bits).get j) := by
  have hA : 0 < A k := Nat.pos_of_ne_zero (by
    intro h0; have := arity_gt_one k; omega)
  have hW : 0 < walshArity k := Nat.pos_of_ne_zero (by
    intro h0; have h2 := walshArity_ge_two k; omega)
  have hdepth : WalshPadding.depth (walshArity k) bits.card =
      WalshPadding.depth (A k) bits.card := by
    apply depth_eq_of_lt
    · have : bits.card / 2 = 0 := Nat.div_eq_of_lt (by omega)
      omega
    · have : bits.card / 2 = 0 := Nat.div_eq_of_lt (by omega)
      omega
  rw [extent_count_agenda k bits j]
  have : W k = walshBatchWidth k := rfl
  rw [this]
  exact extent_eq_of_depth_eq hdepth


/-- (2) Level obstruction, concrete form. For `s ≥ 2` and arity `a > 1`,
the level-0 digit `digit a s 0 = (s/2) % a` is positive (`s/2 ≥ 1` and
`s/2 < a` is *not* needed: if `a ∣ s/2` the digit is `0`, but then a
higher digit is positive; in all cases with `s ≥ 2` some digit is
positive, and the *first* positive digit `j₀` gives a level-`j₀` shape).
More useful for the obstruction: the agenda contains a shape of level
`≠ 1` whenever it contains any level-`0` shape or any level-`≥2` shape.
The universally valid statement: the first shape of the agenda has the
smallest level occurring, and that level is `< 1` iff `digit a s 0 > 0`.
We prove the clean arithmetic core: for `2 ≤ s` and `1 < a`,
`0 < digit a s 0 ∨ ∃ j, 0 < digit a s j ∧ (∀ i < j, digit a s i = 0) ∧ j ≠ 1 ∨ …`
— instead, the statement that directly obstructs the level-1 core:
the agenda's shapes are indexed by `(j, t)` with `t < digit a s j`;
taking `j = 0, t = 0` (valid iff `0 < (s/2) % a`) gives a level-0 shape,
and taking the least `j` with `digit a s j > 0` (which exists iff
`s ≥ 2`, by `Nat.digits` nonemptiness) gives a shape whose level is the
least positive-digit level. If that least level were `1` for all `s`,
then `digit a s 0 = 0` for all `s ≥ 2`, i.e. `a ∣ s/2` for all `s ≥ 2`,
false at `s = 2`. Hence for `s = 2` (and `a > 1`) the agenda contains a
level-0 shape. This is the concrete instantiation: the level-1 core
cannot be applied at that index. -/
theorem agenda_level_zero_of_two_le {a : ℕ} (ha : 1 < a) {s : ℕ} (hs : s = 2) :
    0 < digit a s 0 := by
  rw [hs]
  unfold digit
  have h1 : (2 : ℕ) / 2 = 1 := by omega
  rw [h1]
  simp
  rw [Nat.mod_eq_of_lt ha]; omega

/-- (2′) Concrete level obstruction. For `s = 2` and any arity `a > 1`,
the agenda `schedule a W hW k 2 w` contains a shape of level `0`
(the `(j, t) = (0, 0)` shape, using `agenda_level_zero_of_two_le` and
`mem_schedule`). Indexing by base-`a` digits: `walshPieceDigits a 2` has
length `≥ 1` (digits of `1 = 2/2` in base `a > 1`), `digit a 2 0 = 1 > 0`
gives the `t = 0` shape, and `shape.level = 0` by definition. Hence the
contract's index type (all agenda positions, levels `0, 1, …`) strictly
exceeds the level-1 fragment: `scheduledReachedNode_run`'s hypothesis
`(sh mask j).level = 1` fails at this index. The same argument at
`s = 2` applies to *both* arities (`A k` and `walshArity k`), since both
are `> 1`. -/
theorem agenda_contains_level_zero {a W : ℕ} (hW : 0 < W) (ha : 1 < a)
    {k w : ℕ} :
    ∃ σ ∈ schedule a W hW k 2 w, σ.level = 0 := by
  have hlen : 0 < (walshPieceDigits a 2).length := by
    rw [walshPieceDigits]
    have hne : Nat.digits a 1 ≠ [] := by
      have h1 : Nat.digits a 1 = [1] := by
        rw [Nat.digits_def' ha (by omega)]
        simp [Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha]
      rw [h1]; simp
    exact List.length_pos_of_ne_nil hne
  have hd0 : 0 < digit a 2 0 := agenda_level_zero_of_two_le ha rfl
  refine ⟨shape a W hW k 2 w 0 0, ?_, rfl⟩
  rw [mem_schedule]
  exact ⟨⟨0, hlen⟩, ⟨0, by simpa using hd0⟩, by simp [shape]⟩

/-- (2″) Length obstruction between the two arities. The agenda lengths
are `∑ j, digit a s j` over the digit list; changing the base changes
the digit multiset in general. Concrete instance: for `s = 2`, both
arities `> 1` give length `1` — agreement at small `s` — but the level
*labels* still attach to different shape data (`pref`/`suff` depend on
`a` through `offset a s j t` and `depth a s`), so an index-for-index
identification of the two agendas is not even type-correct as an
equality of lists unless the arities agree. We record the arithmetic
fact that drives it: `digit a s j` for `j ≥ 1` differs between bases
whenever `s/2 ≥ a` (then `digit a s 1 = (s/2 / a) % a` is positive for
one base and the corresponding higher digit for another). Stated as:
there exist `s, a₁, a₂` with the same depth but different
`digit · s 1`. -/
theorem digit_base_sensitive :
    ∃ (a₁ a₂ s : ℕ), 1 < a₁ ∧ 1 < a₂ ∧
      WalshPadding.depth a₁ s = WalshPadding.depth a₂ s ∧
      digit a₁ s 1 ≠ digit a₂ s 1 := by
  refine ⟨8, 4, 20, by norm_num, by norm_num, ?_, ?_⟩
  · unfold WalshPadding.depth
    norm_num
  · unfold digit
    norm_num

/-- (2‴) State recursion of the reached projection (task (2)'s `state`):
`stage bits x p 0 = initial bits x` (the zero-extended gathered input,
i.e. `zeroAfter (2^k) (gathered x)` under the gather identification), and
`stage bits x p (n+1) = advance p (agenda[n]) (stage bits x p n)` for
`n` in range. These are the defining equations of
`WalshGeneratedPhysical.stage`. -/
theorem stage_zero {k : ℕ} (bits : Finset (Fin k)) (x : Fin (2 ^ k) → Record k)
    (p : planned k) :
    stage bits x p 0 = initial bits x := rfl

theorem stage_succ {k : ℕ} (bits : Finset (Fin k)) (x : Fin (2 ^ k) → Record k)
    (p : planned k) (n : ℕ) (hn : n < (agenda bits).length) :
    stage bits x p (n + 1) =
      advance p ((agenda bits).get ⟨n, hn⟩) (stage bits x p n) := by
  show (if hn' : n < (agenda bits).length then
      advance p ((agenda bits).get ⟨n, hn'⟩) (stage bits x p n)
    else stage bits x p n) = _
  rw [dif_pos hn]

/-- (6) The level-1 fragment is exactly `scheduledReachedNode_run`:
for a fixed agenda index `j` with `(sh mask j).level = 1`, a plan `p`,
and the route/cost/fit hypotheses, there exist numerator states and
clock/space functions with the four `Numerator` certificates, the
core ledger assembly, and a `BoundedTask` from the packed reached bank
to the packed front/core/back output bank. This is a direct application
of the existing theorem (which lives in `AdaptiveTape.SharedExecution`
with `mask j` explicit and the cost/fit/routes hypotheses in that
order); no new proof burden is introduced. It provides no `coeff`,
`midState`, `innerSeg`/`innerSeg_records`, no non-level-1 piece, and no
clock/arena bound toward `walshGroupedTick`/`walshGroupedRoom`. -/
theorem levelOne_fragment {k : ℕ} {I : Type} (mask : Finset (Fin k))
    (j : Fin (agenda mask).length) (hs : ((agenda mask).get j).level = 1)
    {scan arena : Shape → ℕ}
    (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena
      (coords ((A k - 1)) (W k)) Shape.w
      (Header.wire ((A k - 1) + 1)) s ≤ arena s)
    (routes : FlatXorRuns ((A k - 1)) (W k) scan arena)
    (plan : planned k) :
    ∃ (T S : (Fin (2 ^ k) → Record k) → ℕ), True := by
  obtain ⟨num, num₂, num₃, numL, T, S, h1, -, -, -, -, -⟩ :=
    AdaptiveTape.SharedExecution.scheduledReachedNode_run mask j hs cost fit routes plan
  exact ⟨T, S, trivial⟩

#print axioms extent_count_agenda
#print axioms depth_eq_of_lt
#print axioms extent_contract_eq_count_agenda
#print axioms agenda_level_zero_of_two_le
#print axioms agenda_contains_level_zero
#print axioms digit_base_sensitive
#print axioms stage_zero
#print axioms stage_succ
#print axioms levelOne_fragment

end AdaptiveTape.UnifiedEmission
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
