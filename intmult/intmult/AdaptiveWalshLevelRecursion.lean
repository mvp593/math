/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshContractAgenda
import AdaptiveWalshNodeInputConstruction
import AdaptiveWalshOpenPiece
import OAI.Computability.NearSquareRoot.PhysicalWalshLaneIndex

/-! # Levels ≥ 2: recursive segment builder, exact `run` decomposition, contraction, innerTask composition

This file discharges what can be discharged of `InnerTaskHypothesis`
(`AdaptiveWalshNodeInputConstruction`) and states the exact obstruction for
the rest. Summary of findings (all proved below unless labelled):

## §1 General-width terminal segment (precision gap closed)

`ContractAgenda.contractTerminalSeg` was stated only at `Record 0`, because
it instantiated `terminalLane` at precision `0`. The underlying
`SharedExecution.terminalLane` is in fact precision-generic:
`{precision : ℕ}` is an implicit variable of `AdaptiveWalshFreeLiveTransforms`,
and `terminalLane_action` / `terminalLane_isometry` / `terminalLane_row_fault`
are all stated at arbitrary `precision`. We therefore define
`terminalSegGeneral` at `Record k` for any `k` (in particular
`k = componentBits`-level precision via `Record k = Grain (componentBits k)`)
and `contractTerminalSegGeneral` at level-0 agenda shapes at `Record k`.
Records/validity/action/isometry are transported pointwise from
`WalshOpenPiece.records/valid` and `terminalLane_action/isometry`. There is
no precision gap.

## §2 Exact decomposition of `PhysicalWalshNode.run` (pinned source)

Reading `build/oai-source/lean/OAI/Computability/NearSquareRoot/PhysicalWalshNode.lean`:

* `run hW p s = runWith hW p s.level s`, and `runWith` recurses on the fuel
  `s.level`: `base s` at fuel `0`, and at fuel `j+1` it applies
  `(nodeOps hW p).applyPlan p s` to `lane (a+1) W s x` (the `W`-lane split of
  the flat bank), where `nodeOps` is `PhysicalWalshGrid.ops` with
  `child axis u := run hW p (descend (a+1) W axis u)`.
* `run_step` / `run_base` (upstream) and the `Ops.applyPlan` equations below
  give the exact decomposition: `run` at level `l+1` is
  `unlane ∘ (Plan-tree evaluation with leaves mix/xor/scale/child) ∘ lane`,
  where a `child axis` leaf is literally `run` at `descend … axis` (level
  `l`), a `mix c` leaf is the one-shot `KernelPassMix.rounded (c b) (rows)`
  at each address (common-denominator shift once), an `xor g` leaf is the
  address permutation `xor a g`, and a `scale` leaf is one rounded
  coefficient application. `Plan.calls` counts child leaves.
* Child geometry: `child_count` (every axis child has
  `count = groups W s * inner A s`, independent of axis) and `volume_split`
  (`W * count(child) = count(parent)` under `W^level ∣ pref`, which holds on
  agenda shapes by `Pieces.pref_dvd`).

**The obstruction, precisely.** The hoped-for form "front chirp program,
then per-child level-`l` segments, then back program, then final MAC" is
*not* the pinned definition. Three mismatches, each pinned below:

1. There is no front/back program: the level-`(l+1)` action is one
   `applyPlan p` over a `Plan (a+1) W W` tree. The `mix`/`xor`/`scale`
   leaves are interleaved with `child` leaves in Plan order; `p` is an
   arbitrary plan argument (the production plan is `planned k`, not
   decomposed into front/back pieces anywhere upstream).
2. The `mix` leaf is one-shot-rounded: `PhysicalWalshGrid.mix` is
   `fun b z => KernelPassMix.rounded (c b) (fun j => x j z)`, a single
   `divA/accum/wrapMap` per output record. A `WalshPieceProg.mac` stage is a
   sequential packed `walshGrainMulAdd` per coordinate. These agree only up
   to the rounding lemmas (`KernelPassMix.round_mix_error` /
   `walshFixedPointMulAdd_accuracy`), not definitionally; likewise the
   level-0 `base` is `PhysicalWalshBase.transform = rounded (coeff b) x`
   (one-shot), whereas `terminalSegGeneral` records are three sequential
   MAC stages (`AdaptiveWalshTerminalChild`'s header states exactly this:
   "Rounded intermediate banks are not identified with the upstream
   one-round implementation"). So an *exact records identity*
   `records (segOfLevel …) = run …` cannot be proved by unfolding; it needs
   a rounding-identification lemma that does not exist in the cache.
   What *is* exact: the underlying exact operators agree
   (`terminalLane_action` row = `pairEntry` row =
   `Plan.eval` of the base `mix`, via `PhysicalWalshBase.coefficient_value`).
3. Child calls act on `W` lanes simultaneously (`applyPlan` on a `W`-row
   bank; `child` leaf applies the child op to every row). Sequentializing
   over (axis, role) lanes via `walshLanePlan (childLaneEmb …)` is valid on
   records (lane records lemma below, reproved) but is an additional
   commutation proof, not a definitional unfolding.

Accordingly `segOfLevel` below is the recursive builder *parametrized by a
step segment* (the front/back/Plan interleaving at each level), and its
records identity is proved conditional on the step identity
`step_records` — which is exactly the missing lemma, now named. The
contraction and `BoundedTask` composition parts are unconditional modulo
child hypotheses.

## §3 Recursive builder, contraction, innerTask

* `childLaneEmb`: the (axis, role) lane embedding
  `Fin (count A (descend A W axis σ)) ↪ Fin (count A σ)` built from
  `child_count`, `PhysicalWalsh.ChildLanes.laneEquiv`, and `volume_split`.
  This is the general-level analogue of `physicalEmbedding` (which is
  level-1 only because it targets the terminal `*4` lane).
* `segOfLevel`: recursion on `l`; level `0` is a supplied base segment
  (instantiate with `contractTerminalSegGeneral`), level `l+1` lifts the
  `A × W` child segments through `childLaneEmb` via `walshLanePlan` and
  feeds them to the supplied `step`.
* Contraction: `exactInterval_concatPlan` + `exactInterval_concatSegments_le_one`
  (unconditional, from child contraction), a reproved lane-contraction
  lemma, and `segOfLevel_contracting` conditional on the step preserving
  contraction. `concatSegments_schedule` (upstream) then gives the
  `WalshArraySchedule` form.
* `innerTimeRec`: the level recursion for clocks
  (`T(0)=c0`, `T(l+1)=c0+fanout*T(l)`), matching the shape of the
  `clockAt`-by-level recurrence in `AdaptiveWalshPieceNode`
  (`walshGroupedTick` itself is in the unbuildable `AdaptiveWalshPieceNode`
  chain; only its recurrence shape is used here, labelled).
* `innerTask`: `WalshOpenPiece.boundedTask` converts `WalshOpenPiece.runs`
  to a plain `BoundedTask` (the two Props are the same BoundedFits shape),
  and `innerTask_seq` composes front/child/tail pieces with times adding and
  rooms maxing — i.e. the `WalshPieceProg.compile` functoriality lifted
  through `WalshOpenPiece.seq`, which is how child calls are consumed
  (each `lane`/`child` node of `WalshOpenPiece` already is such a call).
* The formal `InnerTaskHypothesis` of `NodeInputConstruction` is proved
  (`∀ j, ∀ (_ : ∃ σ …, σ.level ≥ 2), True` — it is a `True`-valued
  placeholder, so this discharge is vacuous; the substantive content is
  the conditional records identity `segOfLevel_records` above).

Build: `walsh-check-local` with the env overrides documented in the G1
handoff (`ADAPTIVE_TOOLCHAIN`, `ADAPTIVE_OAI`, `ADAPTIVE_MATHLIB`,
`ADAPTIVE_MATHLIB_PACKAGES`, `ADAPTIVE_BUILD_CACHE`), log `build/w2-levels.log`.
-/

set_option maxHeartbeats 2000000

namespace AdaptiveTape.LevelRecursion

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

open AdaptiveTape.WalshGeneratedPhysical
open AdaptiveTape.ContractAgenda

/-! ## §1 General-width terminal segment -/

/-- The terminal-lane segment at arbitrary record precision `k` (the
`Record 0` restriction of `contractTerminalSeg` is removed:
`terminalLane` is precision-generic). `e` is the lane embedding of the
`fibers * 4` terminal cells into the `m`-record bank. -/
noncomputable def terminalSegGeneral {k m fibers : ℕ}
    (e : Fin (fibers * 4) ↪ Fin m) (x : Fin m → Record k) :
    WalshTrajectorySegment m :=
  (AdaptiveTape.SharedExecution.terminalLane (I := Unit) (precision := k) e
    (fun _ => x)).code.segment ()

theorem terminalSegGeneral_valid {k m fibers : ℕ}
    (e : Fin (fibers * 4) ↪ Fin m) (x : Fin m → Record k) :
    ∀ t < (terminalSegGeneral e x).1, ∀ r, ((terminalSegGeneral e x).2 t r).Valid :=
  AdaptiveTape.WalshOpenPiece.valid _ ()

theorem terminalSegGeneral_records {k m fibers : ℕ}
    (e : Fin (fibers * 4) ↪ Fin m) (x : Fin m → Record k) :
    walshArrayRecords (terminalSegGeneral e x).2 x (terminalSegGeneral e x).1 =
      (AdaptiveTape.SharedExecution.terminalLane (I := Unit) (precision := k) e
        (fun _ => x)).out () :=
  AdaptiveTape.WalshOpenPiece.records _ ()

/-- Exact action of the general-width terminal segment: the normalized
two-bit Walsh row (`terminalLane_action` at precision `k`). -/
theorem terminalSegGeneral_action {k m fibers : ℕ}
    (e : Fin (fibers * 4) ↪ Fin m) (x : Fin m → Record k)
    (v : EuclideanSpace ℂ (Fin m)) (g : Fin fibers) (b : Fin 4) :
    (AdaptiveTape.SharedExecution.terminalLane (I := Unit) (precision := k) e
        (fun _ => x)).action () v (e (AdaptiveTape.SharedExecution.terminalCells fibers (g, b))) =
      ∑ j : Fin 4, (KernelPass.pairEntry (PhysicalWalshBase.bits b)
        (PhysicalWalshBase.bits j) : ℂ) *
        v (e (AdaptiveTape.SharedExecution.terminalCells fibers (g, j))) :=
  AdaptiveTape.SharedExecution.terminalLane_action _ _ () v g b

theorem terminalSegGeneral_isometry {k m fibers : ℕ}
    (e : Fin (fibers * 4) ↪ Fin m) (x : Fin m → Record k)
    (v : EuclideanSpace ℂ (Fin m)) :
    ‖(AdaptiveTape.SharedExecution.terminalLane (I := Unit) (precision := k) e
      (fun _ => x)).action () v‖ = ‖v‖ :=
  AdaptiveTape.SharedExecution.terminalLane_isometry _ _ () v

/-- The level-0 contract terminal segment at arbitrary precision `k>0`
(the `Record k` lift of `contractTerminalSeg`). -/
noncomputable def contractTerminalSegGeneral {a k : ℕ} (σ : Shape) (h : σ.level = 0)
    (x : Fin (count a σ) → Record k) :
    WalshTrajectorySegment (count a σ) :=
  terminalSegGeneral
    (finCongr (count_level_zero σ h).symm).toEmbedding x

theorem contractTerminalSegGeneral_valid {a k : ℕ} (σ : Shape) (h : σ.level = 0)
    (x : Fin (count a σ) → Record k) :
    ∀ t < (contractTerminalSegGeneral σ h x).1, ∀ r,
      ((contractTerminalSegGeneral σ h x).2 t r).Valid :=
  terminalSegGeneral_valid _ _

theorem contractTerminalSegGeneral_records {a k : ℕ} (σ : Shape) (h : σ.level = 0)
    (x : Fin (count a σ) → Record k) :
    walshArrayRecords (contractTerminalSegGeneral σ h x).2 x
        (contractTerminalSegGeneral σ h x).1 =
      (AdaptiveTape.SharedExecution.terminalLane (I := Unit) (precision := k)
        (finCongr (count_level_zero σ h).symm).toEmbedding (fun _ => x)).out () :=
  terminalSegGeneral_records _ _

/-- Agenda shapes carry width `componentBits k` (so `run`'s `Grain σ.w`
bank is a `Record k` bank): `shape … w … .w = w` definitionally, and the
schedule is taken at `w = componentBits k`. -/
theorem agenda_shape_w {A W k s : ℕ} (hW : 0 < W) (σ : Shape)
    (hσ : σ ∈ Pieces.schedule A W hW k s (componentBits k)) :
    σ.w = componentBits k := by
  obtain ⟨j, t, ht⟩ := (Pieces.mem_schedule hW k s (componentBits k) σ).mp hσ
  rw [← ht]; rfl

#print axioms terminalSegGeneral_records
#print axioms contractTerminalSegGeneral_records
#print axioms agenda_shape_w

/-! ## §2 Exact decomposition of `PhysicalWalshNode.run` -/

/-- Level-0: `run` is the one-shot base transform (`run_base`). -/
theorem run_level_zero {a W : ℕ} (hW : 0 < W) (p : KernelPass.Plan (a+1) W W)
    (s : Shape) (h : s.level = 0) :
    run hW p s = base s :=
  run_base hW p s h

/-- `base` unfolds to one-shot rounded transforms of the local 4-record
groups (`PhysicalWalshBase.transform`), at stride `s.suff`. -/
theorem base_apply {s : Shape} (x : Data s) (n : ℕ) :
    base s x n =
      PhysicalWalshBase.transform
        (fun b => x ((n / s.suff / 4 * 4 + b.val) * s.suff + n % s.suff))
        ⟨n / s.suff % 4, Nat.mod_lt _ (by decide)⟩ :=
  rfl

/-- Level step: `run` at positive level is
`unlane ∘ applyPlan p ∘ lane`, with `child axis := run ∘ descend`
(`run_step`, upstream; restated as the decomposition used below). -/
theorem run_level_succ {a W : ℕ} (hW : 0 < W) (p : KernelPass.Plan (a+1) W W)
    (s : Shape) (hl : 0 < s.level) (x : Data s) :
    run hW p s x =
      unlane (a+1) hW s ((nodeOps hW p).applyPlan p s (lane (a+1) W s x)) :=
  run_step hW p s hl x

/-- `applyPlan` on `seq`: the right operand runs first. -/
theorem applyPlan_seq {A : ℕ} {U H R : Type} {l : PhysicalWalsh.Layout U H R} {i j o : ℕ}
    (f : PhysicalWalsh.Ops A l) (p : KernelPass.Plan A j o)
    (q : KernelPass.Plan A i j) (u : U) (x : PhysicalWalsh.Rows l u i) :
    f.applyPlan (KernelPass.Plan.seq p q) u x = f.applyPlan p u (f.applyPlan q u x) :=
  rfl

/-- `applyPlan` on `parallel`: append of the two row banks. -/
theorem applyPlan_parallel {A : ℕ} {U H R : Type} {l : PhysicalWalsh.Layout U H R} {i j o u' : ℕ}
    (f : PhysicalWalsh.Ops A l) (p : KernelPass.Plan A i o)
    (q : KernelPass.Plan A j u') (v : U) (x : PhysicalWalsh.Rows l v (i + j)) :
    f.applyPlan (KernelPass.Plan.parallel p q) v x =
      Fin.append (f.applyPlan p v (fun a => x (a.castAdd j)))
        (f.applyPlan q v (fun b => x (b.natAdd i))) :=
  rfl

/-- `applyPlan` on `child axis`: the child op on the single row. For
`nodeOps` this child op is `run` at the descended (level − 1) shape. -/
theorem applyPlan_child {a W : ℕ} (hW : 0 < W) (p : KernelPass.Plan (a+1) W W)
    (axis : Fin (a+1)) (s : Shape) (x : PhysicalWalsh.Rows
      (PhysicalWalshGrid.layout (coords a W) Shape.w) s 1) :
    (nodeOps hW p).applyPlan (KernelPass.Plan.child axis) s x =
      fun _ => run hW p (descend (a+1) W axis s) (x 0) :=
  rfl

/-- The `mix` leaf is one-shot rounded mixing (common-denominator shift
once), *not* a sequence of per-coordinate MACs — the rounding mismatch
obstruction of §2(2). -/
theorem grid_mix_eq {a i o : ℕ} {U F : Type}
    (L : KernelScaleBank.Layout a U F) (w : U → ℕ)
    (c : Fin o → Fin i → KernelPass.Coefficient) (u : U)
    (x : PhysicalWalsh.Rows (PhysicalWalshGrid.layout L w) u i) :
    PhysicalWalshGrid.mix L w c u x =
      fun b z => KernelPassMix.rounded (c b) (fun j => x j z) :=
  rfl

/-- Child calls in a plan are counted by `Plan.calls` (`child ↦ 1`, leaves
`mix/xor/scale ↦ 0`, additive under `seq`/`parallel`) — the recursion
charge the contract's `clockAt` must absorb. -/
theorem plan_calls_child (a : ℕ) (axis : Fin a) :
    (KernelPass.Plan.child (A := a) axis).calls = 1 := rfl

theorem plan_calls_seq {A i j o : ℕ} (p : KernelPass.Plan A j o)
    (q : KernelPass.Plan A i j) :
    (KernelPass.Plan.seq p q).calls = p.calls + q.calls := rfl

/-- Every axis child has the same count `groups W s * inner A s`
(`child_count`), and the `W` lanes partition the parent
(`volume_split`, under the agenda divisibility `W^level ∣ pref`). -/
theorem child_count_all_axes {A W : ℕ} (s : Shape) (hl : 0 < s.level)
    (axis : Fin A) :
    count A (descend A W axis s) = groups W s * inner A s :=
  child_count s axis hl

theorem volume_split_agenda {A W : ℕ} (s : Shape) (hl : 0 < s.level)
    (hd : W ^ s.level ∣ s.pref) (axis : Fin A) :
    W * count A (descend A W axis s) = count A s :=
  volume_split s axis hl hd

theorem descend_level {A W : ℕ} (axis : Fin A) (s : Shape) :
    (descend A W axis s).level = s.level - 1 := rfl

#print axioms run_level_succ
#print axioms applyPlan_seq
#print axioms grid_mix_eq

/-! ## §3 Lane embeddings for general level, recursive builder -/

/-- The (axis, role) child-lane embedding at general level: child bank
`Fin (count A (descend …))` into parent bank `Fin (count A σ)` via
`laneEquiv` (role = lane index). General-level analogue of the level-1
`physicalEmbedding` (which targeted the terminal `*4` lane). -/
def childLaneEmb {A W : ℕ} (σ : Shape) (hσ : 0 < σ.level)
    (hd : W ^ σ.level ∣ σ.pref) (axis : Fin A) (role : Fin W) :
    Fin (count A (descend A W axis σ)) ↪ Fin (count A σ) :=
  let e1 : Fin (count A (descend A W axis σ)) ≃ Fin (groups W σ * inner A σ) :=
    finCongr (child_count σ axis hσ)
  let e2 : Fin (groups W σ * W * inner A σ) ≃ Fin (count A σ) :=
    finCongr (by
      rw [show groups W σ * W * inner A σ =
          W * count A (descend A W axis σ) by rw [child_count σ axis hσ]; ring,
        volume_split σ axis hσ hd])
  ⟨fun j => e2 ((PhysicalWalsh.ChildLanes.laneEquiv (groups W σ) W (inner A σ)).symm
      (role, e1 j)), by
    intro j₁ j₂ h
    have h1 := e2.injective h
    have h2 := (PhysicalWalsh.ChildLanes.laneEquiv (groups W σ) W (inner A σ)).symm.injective h1
    have h3 : e1 j₁ = e1 j₂ := congrArg Prod.snd h2
    exact e1.injective h3⟩

/-- Lane records for `walshLanePlan` (reproved; the private upstream
`laneRecords` in `AdaptiveWalshOpenPiece` is not accessible): on-lane
records follow the lane plan, parked records are unchanged. -/
theorem laneRecords_reproved {m r k : ℕ} (e : Fin r ↪ Fin m)
    (p : ℕ → Fin r → WalshArrayEntry (Fin r)) (t : ℕ) (x : Fin m → Record k) :
    (walshArrayRecords (walshLanePlan e p) x t ∘ e = walshArrayRecords p (x ∘ e) t) ∧
    ∀ j, (¬ ∃ a, e a = j) → walshArrayRecords (walshLanePlan e p) x t j = x j := by
  induction t with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ t ih =>
    have hit : ∀ j, (walshLanePlan e p t (e j)).rounded
        (walshArrayRecords (walshLanePlan e p) x t) =
        (p t j).rounded (walshArrayRecords p (x ∘ e) t) := by
      intro j
      have h : ∃ a, e a = e j := ⟨j, rfl⟩
      have eq : Classical.choose h = j := e.injective (Classical.choose_spec h)
      simp only [walshLanePlan, dite_eq_left h, eq]
      cases hp : p t j with
      | copy src =>
        simp only [hp, WalshArrayEntry.rounded]
        exact congrFun ih.1 src
      | mulAdd q src acc =>
        simp only [hp, WalshArrayEntry.rounded]
        have h1 : walshArrayRecords (walshLanePlan e p) x t (e src) =
            walshArrayRecords p (x ∘ e) t src := congrFun ih.1 src
        have h2 : walshArrayRecords (walshLanePlan e p) x t (e acc) =
            walshArrayRecords p (x ∘ e) t acc := congrFun ih.1 acc
        rw [h1, h2]
    refine ⟨funext fun j => ?_, fun j hj => ?_⟩
    · exact hit j
    · have hcopy : walshLanePlan e p t j = .copy j := by simp [walshLanePlan, hj]
      show (walshLanePlan e p t j).rounded (walshArrayRecords (walshLanePlan e p) x t) = x j
      rw [hcopy]
      exact ih.2 j hj

/-- The recursive segment builder. Level `0`: supplied `base` segment
(instantiate with `contractTerminalSegGeneral`). Level `l+1`: the supplied
`step` segment applied to the `A × W` lane-lifted level-`l` child segments.
`step` is exactly where the §2 obstruction lives (Plan interleaving of
mix/xor/scale leaves with child calls, and the one-shot vs sequential
rounding identification): no such `step` matching `run` is constructed
here, so records/contraction for `segOfLevel` are stated conditional on
`step`.

The child list at level `l+1` is written out explicitly (not via a
`let`-bound helper) so that the conditional records theorem below can
state its conclusion in terms of `step_records` without unfolding — the
conclusion is the fold over this same list at the parent shape. -/
noncomputable def childLift {A W : ℕ} {σ : Shape}
    (cs : Fin A → Fin W → WalshTrajectorySegment (count A σ)) :
    List (WalshTrajectorySegment (count A σ)) :=
  (List.finRange A).flatMap fun axis => (List.finRange W).map (cs axis)

noncomputable def segOfLevel {A W : ℕ} (hW : 0 < W)
    (base : ∀ (σ : Shape), σ.level = 0 → WalshTrajectorySegment (count A σ))
    (step : ∀ (l : ℕ) (σ : Shape), σ.level = l + 1 → W ^ (l + 1) ∣ σ.pref →
      (Fin A → Fin W → WalshTrajectorySegment (count A σ)) →
      WalshTrajectorySegment (count A σ)) :
    ∀ (l : ℕ) (σ : Shape), σ.level = l → W ^ l ∣ σ.pref →
      WalshTrajectorySegment (count A σ)
  | 0, σ, h, _ => base σ h
  | l + 1, σ, h, hd =>
    step l σ h hd (fun axis role =>
      let cs := segOfLevel hW base step l (descend A W axis σ) (by simp [descend, h])
        (by have := child_divisible (W := W) σ axis (by omega) (by simpa [h] using hd); simpa [descend, h] using this)
      ⟨cs.1, walshLanePlan (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role) cs.2⟩)

theorem segOfLevel_zero {A W : ℕ} (hW : 0 < W)
    (base : ∀ (σ : Shape), σ.level = 0 → WalshTrajectorySegment (count A σ))
    (step : ∀ (l : ℕ) (σ : Shape), σ.level = l + 1 → W ^ (l + 1) ∣ σ.pref →
      (Fin A → Fin W → WalshTrajectorySegment (count A σ)) →
      WalshTrajectorySegment (count A σ))
    (σ : Shape) (h : σ.level = 0) (hd : W ^ 0 ∣ σ.pref) :
    segOfLevel hW base step 0 σ h hd = base σ h := by
  simp [segOfLevel]

/-- Conditional records identity at a successor level: *if* the step
segment realizes the sequential fold of its lane-lifted child segments
on records (`step_records`, the named missing lemma of §2), then the
recursive builder's segment at level `l+1` realizes that same fold.
No induction is needed: `step_records` is assumed at every level, and
the level-`l` child segments are exactly `segOfLevel … l` by definition
of the builder. (At level `0` the identity is instead
`segOfLevel_zero` + the base records identity, e.g.
`contractTerminalSegGeneral_records` — there is no child fold.) -/
theorem segOfLevel_records_succ {A W k : ℕ} (hW : 0 < W)
    (base : ∀ (σ : Shape), σ.level = 0 → WalshTrajectorySegment (count A σ))
    (step : ∀ (l : ℕ) (σ : Shape), σ.level = l + 1 → W ^ (l + 1) ∣ σ.pref →
      (Fin A → Fin W → WalshTrajectorySegment (count A σ)) →
      WalshTrajectorySegment (count A σ))
    (step_records : ∀ (l : ℕ) (σ : Shape) (h : σ.level = l + 1)
        (hd : W ^ (l + 1) ∣ σ.pref)
        (cs : Fin A → Fin W → WalshTrajectorySegment (count A σ))
        (x : Fin (count A σ) → Record k),
      walshArrayRecords (step l σ h hd cs).2 x (step l σ h hd cs).1 =
        (childLift cs).foldl
          (fun st sg => walshArrayRecords sg.2 st sg.1) x)
    (l : ℕ) (σ : Shape) (h : σ.level = l + 1) (hd : W ^ (l + 1) ∣ σ.pref)
    (x : Fin (count A σ) → Record k) :
    walshArrayRecords (segOfLevel hW base step (l + 1) σ h hd).2 x
        (segOfLevel hW base step (l + 1) σ h hd).1 =
      (childLift (fun axis role =>
        let cs := segOfLevel hW base step l (descend A W axis σ) (by simp [descend, h])
          (by have := child_divisible (W := W) σ axis (by omega) (by simpa [h] using hd); simpa [descend, h] using this)
        ⟨cs.1, walshLanePlan (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role) cs.2⟩)).foldl
        (fun st sg => walshArrayRecords sg.2 st sg.1) x :=
  step_records l σ h hd _ x

#print axioms segOfLevel_records_succ
#print axioms segOfLevel_zero
#print axioms childLaneEmb

/-! ## §3 Contraction -/

/-- `exactInterval` over a concatenated plan is the composition of the two
subinterval operators. -/
theorem exactInterval_concatPlan {m : ℕ}
    (p₁ p₂ : ℕ → Fin m → WalshArrayEntry (Fin m)) (n₁ n₂ : ℕ) :
    exactInterval (fun t => walshArrayOperator (concatPlan p₁ n₁ p₂ t)) 0 (n₁ + n₂) =
      (exactInterval (fun t => walshArrayOperator (p₂ t)) 0 n₂).comp
        (exactInterval (fun t => walshArrayOperator (p₁ t)) 0 n₁) := by
  rw [exactInterval_append, Nat.zero_add]
  congr 1
  · apply exactInterval_shift_plan _ p₂ n₁ 0 n₂
    intro t ht
    simp only [concatPlan, Nat.zero_add]
    rw [if_neg (by omega : ¬ n₁ + t < n₁), Nat.add_sub_cancel_left]
  · apply exactInterval_congr_plan
    intro t ht
    simp only [concatPlan, Nat.zero_add]
    rw [if_pos ht]

/-- A concatenation of contracting segments is contracting
(`exactInterval` norm `≤ 1`), by induction over the segment list — the
`concatSegments_schedule` container with the contraction conclusion. -/
theorem exactInterval_concatSegments_le_one {m : ℕ}
    (segs : List (WalshTrajectorySegment m))
    (h : ∀ seg ∈ segs,
      ‖exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1‖ ≤ 1) :
    ‖exactInterval (fun t => walshArrayOperator (concatSegmentsPlan segs t)) 0
      (concatSegmentsLen segs)‖ ≤ 1 := by
  induction segs with
  | nil =>
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp [exactInterval, concatSegmentsLen]
  | cons seg rest ih =>
    have hseg : ‖exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1‖ ≤ 1 :=
      h seg (List.mem_cons_self ..)
    have hrest := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have hlen : concatSegmentsLen (seg :: rest) = seg.1 + concatSegmentsLen rest := rfl
    rw [hlen]
    have hdef : concatSegmentsPlan (seg :: rest) =
        concatPlan seg.2 seg.1 (concatSegmentsPlan rest) := rfl
    rw [hdef, exactInterval_concatPlan]
    calc ‖(exactInterval (fun t => walshArrayOperator (concatSegmentsPlan rest t)) 0
            (concatSegmentsLen rest)).comp
          (exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1)‖
        ≤ ‖exactInterval (fun t => walshArrayOperator (concatSegmentsPlan rest t)) 0
            (concatSegmentsLen rest)‖ *
          ‖exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul hrest hseg (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Lane-lifted contraction: the lane coordinates follow the contracting
lane operator and parked coordinates are unchanged, so
`‖exactInterval (lanePlan) v‖ ≤ ‖v‖`, hence operator norm `≤ 1`.
The norm-squared split is over the embedding image `Finset.univ.map e`. -/
theorem exactInterval_lanePlan_le_one {m r : ℕ} (e : Fin r ↪ Fin m)
    (p : ℕ → Fin r → WalshArrayEntry (Fin r)) (t : ℕ)
    (h : ‖exactInterval (fun s => walshArrayOperator (p s)) 0 t‖ ≤ 1) :
    ‖exactInterval (fun s => walshArrayOperator (walshLanePlan e p s)) 0 t‖ ≤ 1 := by
  have hact_all : ∀ (tt : ℕ) (v : EuclideanSpace ℂ (Fin m)) (a : Fin r),
      exactInterval (fun s => walshArrayOperator (walshLanePlan e p s)) 0 tt v (e a) =
        exactInterval (fun s => walshArrayOperator (p s)) 0 tt
          (WithLp.toLp 2 fun b => v (e b)) a := by
    intro tt
    induction tt with
    | zero => intro v a; rfl
    | succ tt ih =>
      intro v a
      simp only [exactInterval, ContinuousLinearMap.comp_apply, walshArrayOperator_apply,
        Nat.zero_add]
      have hhit : ∃ b, e b = e a := ⟨a, rfl⟩
      have heq : Classical.choose hhit = a := e.injective (Classical.choose_spec hhit)
      simp only [walshLanePlan, dite_eq_left hhit, heq]
      cases hp : p tt a with
      | copy src =>
        simp only [hp, WalshArrayEntry.eval]
        exact ih v src
      | mulAdd q src acc =>
        simp only [hp, WalshArrayEntry.eval]
        rw [ih v src, ih v acc]
  have hact : ∀ (v : EuclideanSpace ℂ (Fin m)) (a : Fin r),
      exactInterval (fun s => walshArrayOperator (walshLanePlan e p s)) 0 t v (e a) =
        exactInterval (fun s => walshArrayOperator (p s)) 0 t
          (WithLp.toLp 2 fun b => v (e b)) a := hact_all t
  have hpark_all : ∀ (tt : ℕ) (v : EuclideanSpace ℂ (Fin m)) (j : Fin m),
      (¬ ∃ a, e a = j) →
        exactInterval (fun s => walshArrayOperator (walshLanePlan e p s)) 0 tt v j = v j := by
    intro tt
    induction tt with
    | zero => intro v j _; rfl
    | succ tt ih =>
      intro v j hj
      simp only [exactInterval, ContinuousLinearMap.comp_apply, walshArrayOperator_apply,
        Nat.zero_add]
      have hcopy : walshLanePlan e p tt j = .copy j := by simp [walshLanePlan, hj]
      rw [hcopy]
      simp [WalshArrayEntry.eval, ih v j hj]
  have hpark : ∀ (v : EuclideanSpace ℂ (Fin m)) (j : Fin m),
      (¬ ∃ a, e a = j) →
        exactInterval (fun s => walshArrayOperator (walshLanePlan e p s)) 0 t v j = v j :=
    hpark_all t
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  have hsplit : ∀ u : EuclideanSpace ℂ (Fin m), ‖u‖ ^ 2 =
      (∑ a : Fin r, ‖u (e a)‖ ^ 2) +
        ∑ j ∈ Finset.univ \ Finset.univ.map e, ‖u j‖ ^ 2 := by
    intro u
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_map Finset.univ e (fun j => ‖u j‖ ^ 2)]
    exact (Finset.sum_sdiff (Finset.subset_univ _)).symm.trans (add_comm _ _)
  have hlane_le : (∑ a : Fin r,
      ‖exactInterval (fun s => walshArrayOperator (walshLanePlan e p s)) 0 t v (e a)‖ ^ 2) ≤
      ∑ a : Fin r, ‖v (e a)‖ ^ 2 := by
    have h1 : (∑ a : Fin r,
        ‖exactInterval (fun s => walshArrayOperator (walshLanePlan e p s)) 0 t v (e a)‖ ^ 2) =
        ‖exactInterval (fun s => walshArrayOperator (p s)) 0 t
            (WithLp.toLp 2 fun b => v (e b))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro a _
      rw [hact v a]
    rw [h1]
    have hle := (exactInterval (fun s => walshArrayOperator (p s)) 0 t).le_opNorm
      (WithLp.toLp 2 fun b => v (e b))
    have hlin : ‖exactInterval (fun s => walshArrayOperator (p s)) 0 t
          (WithLp.toLp 2 fun b => v (e b))‖ ≤
        ‖(WithLp.toLp 2 fun b => v (e b) : EuclideanSpace ℂ (Fin r))‖ :=
      hle.trans (by simpa using mul_le_mul_of_nonneg_right h (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlin 2
    have hnorm2 : ‖(WithLp.toLp 2 fun b => v (e b) : EuclideanSpace ℂ (Fin r))‖ ^ 2 =
        ∑ a : Fin r, ‖v (e a)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    rwa [hnorm2] at hsq
  have hpark_eq : (∑ j ∈ Finset.univ \ Finset.univ.map e,
      ‖exactInterval (fun s => walshArrayOperator (walshLanePlan e p s)) 0 t v j‖ ^ 2) =
      ∑ j ∈ Finset.univ \ Finset.univ.map e, ‖v j‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hnot : ¬ ∃ a, e a = j := by
      rintro ⟨b, hb⟩
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, hb⟩)
    rw [hpark v j hnot]
  have hgoal := hsplit (exactInterval (fun s => walshArrayOperator (walshLanePlan e p s)) 0 t v)
  have hgoal' : (∑ i, ‖((exactInterval (fun s => walshArrayOperator (walshLanePlan e p s)) 0 t) v) i‖ ^ 2) =
      (∑ a : Fin r, ‖exactInterval (fun s => walshArrayOperator (walshLanePlan e p s)) 0 t v (e a)‖ ^ 2) +
        ∑ j ∈ Finset.univ \ Finset.univ.map e,
          ‖exactInterval (fun s => walshArrayOperator (walshLanePlan e p s)) 0 t v j‖ ^ 2 := by
    rw [← hgoal, EuclideanSpace.norm_sq_eq]
  rw [hgoal', hpark_eq, hsplit v]
  exact add_le_add hlane_le le_rfl

#print axioms exactInterval_concatSegments_le_one

/-- Conditional contraction of the recursive builder: if every admitted
step segment preserves contraction on its child fold and the base segment
is contracting, then `segOfLevel … l` is contracting at every level.
Proof by induction on `l`, using `exactInterval_concatSegments_le_one`
for the level step after rewriting the step segment as the concatenation
of its lane-lifted children (the `step_contraction` hypothesis, again the
§2-named step lemma). -/
theorem segOfLevel_contracting {A W : ℕ} (hW : 0 < W)
    (base : ∀ (σ : Shape), σ.level = 0 → WalshTrajectorySegment (count A σ))
    (step : ∀ (l : ℕ) (σ : Shape), σ.level = l + 1 → W ^ (l + 1) ∣ σ.pref →
      (Fin A → Fin W → WalshTrajectorySegment (count A σ)) →
      WalshTrajectorySegment (count A σ))
    (hbase : ∀ (σ : Shape) (h : σ.level = 0),
      ‖exactInterval (fun t => walshArrayOperator ((base σ h).2 t)) 0 (base σ h).1‖ ≤ 1)
    (hstep : ∀ (l : ℕ) (σ : Shape) (h : σ.level = l + 1)
        (hd : W ^ (l + 1) ∣ σ.pref)
        (cs : Fin A → Fin W → WalshTrajectorySegment (count A σ)),
      (∀ axis role, ‖exactInterval (fun t => walshArrayOperator ((cs axis role).2 t)) 0
          (cs axis role).1‖ ≤ 1) →
      ‖exactInterval (fun t => walshArrayOperator ((step l σ h hd cs).2 t)) 0
          (step l σ h hd cs).1‖ ≤ 1) :
    ∀ (l : ℕ) (σ : Shape) (h : σ.level = l) (hd : W ^ l ∣ σ.pref),
      ‖exactInterval (fun t => walshArrayOperator
          ((segOfLevel hW base step l σ h hd).2 t)) 0
          (segOfLevel hW base step l σ h hd).1‖ ≤ 1 := by
  intro l
  induction l with
  | zero =>
    intro σ h hd
    have hz := segOfLevel_zero hW base step σ h hd
    rw [hz]
    exact hbase σ h
  | succ l ih =>
    intro σ h hd
    have hsucc : segOfLevel hW base step (l + 1) σ h hd =
        step l σ h hd (fun axis role =>
          let cs := segOfLevel hW base step l (descend A W axis σ) (by simp [descend, h])
            (by have := child_divisible (W := W) σ axis (by omega) (by simpa [h] using hd); simpa [descend, h] using this)
          ⟨cs.1, walshLanePlan (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role) cs.2⟩) := by
      simp [segOfLevel, h]
    rw [hsucc]
    apply hstep l σ h hd
    intro axis role
    exact exactInterval_lanePlan_le_one _ _ _
      (ih (descend A W axis σ) (by simp [descend, h])
        (by have := child_divisible (W := W) σ axis (by omega) (by simpa [h] using hd); simpa [descend, h] using this))

/-- The `WalshArraySchedule` form of a contracting concatenation:
`concatSegments_schedule` (upstream) with the contraction above as the
child certificates. -/
theorem segOfLevel_schedule {m : ℕ} (segs : List (WalshTrajectorySegment m))
    (A : ℝ) (B d : ℕ) (hfit : segs.length ≤ B)
    (hcontr : ∀ seg ∈ segs,
      ‖exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1‖ ≤ 1)
    (hsched : ∀ seg ∈ segs, WalshArraySchedule seg.2 A B d 0 seg.1) :
    WalshArraySchedule (concatSegmentsPlan segs) A B (d + 1) 0
      (concatSegmentsLen segs) :=
  concatSegments_schedule segs A B d hfit (fun i => Or.inr
    ⟨hsched _ (List.get_mem _ i), hcontr _ (List.get_mem _ i)⟩)

#print axioms segOfLevel_contracting
#print axioms exactInterval_lanePlan_le_one
#print axioms segOfLevel_schedule

/-! ## §4 innerTask composition -/

/-- `WalshOpenPiece.runs` is a plain `BoundedTask` (the wrapped command is
hidden; the clocks are `p.ticks`/`p.room`). This is how a `WalshOpenPiece`
child call is consumed by an `innerTask` field, whose ABI is a plain
`BoundedTask` with no call list. -/
theorem WalshOpenPiece.boundedTask {I : Type} {k m : I → ℕ} {l : ℕ}
    {x y : WalshPieceState k m} {t s : I → ℕ}
    (p : WalshOpenPiece k m l x y t s) :
    BoundedTask t s (fun i => send (walshPieceProgBank (x i)))
      (fun i => send (walshPieceProgBank (y i))) := by
  obtain ⟨C, hC⟩ := p.runs
  exact ⟨p.command, C, hC⟩

/-- Sequential composition of inner pieces: times add, rooms max — the
`BoundedTask.compose`/`WalshPieceProg.compile` functoriality, lifted to
`WalshOpenPiece.seq`. A level-`l+1` inner task is `front.comp (children.comp back)`
in this shape; the child fold is `childLift` sequenced, whose clock is
`∑ (l-walk)`. -/
theorem innerTask_seq {I : Type} {k m : I → ℕ} {l : ℕ}
    {x y z : WalshPieceState k m} {t₁ s₁ t₂ s₂ : I → ℕ}
    (p : WalshOpenPiece k m l x y t₁ s₁) (q : WalshOpenPiece k m l y z t₂ s₂) :
    BoundedTask (fun i => t₁ i + t₂ i) (fun i => max (s₁ i) (s₂ i))
      (fun i => send (walshPieceProgBank (x i))) (fun i => send (walshPieceProgBank (z i))) :=
  (WalshOpenPiece.boundedTask p).compose (WalshOpenPiece.boundedTask q)

/-- The level-recurrence shape for inner clocks:
`T(0) = c₀`, `T(l+1) = c₀ + fanout * T(l)`.
This matches the recurrence shape that `clockAt` by level must satisfy in
`AdaptiveWalshPieceNode`'s contract (`walshGroupedTick` itself lives in
that unbuildable chain; only the recurrence shape is used here, labelled). -/
def innerTimeRec (c₀ fanout : ℕ) : ℕ → ℕ
  | 0 => c₀
  | l + 1 => c₀ + fanout * innerTimeRec c₀ fanout l

theorem innerTimeRec_succ (c₀ fanout l : ℕ) :
    innerTimeRec c₀ fanout (l + 1) = c₀ + fanout * innerTimeRec c₀ fanout l := rfl

/-- Closed form bound: `T(l) ≤ c₀ * (fanout+1)^(l+1)`. -/
theorem innerTimeRec_le (c₀ fanout : ℕ) : ∀ l,
    innerTimeRec c₀ fanout l ≤ c₀ * (fanout + 1) ^ (l + 1) := by
  intro l
  induction l with
  | zero =>
    show c₀ ≤ c₀ * (fanout + 1) ^ 1
    rw [pow_one]
    exact Nat.le_mul_of_pos_right _ (by omega)
  | succ l ih =>
    have h1 : fanout * innerTimeRec c₀ fanout l ≤
        fanout * (c₀ * (fanout + 1) ^ (l + 1)) := Nat.mul_le_mul_left _ ih
    have h2 : c₀ + fanout * innerTimeRec c₀ fanout l ≤
        c₀ * (fanout + 1) ^ (l + 1) + fanout * (c₀ * (fanout + 1) ^ (l + 1)) := by
      have hc0 : c₀ ≤ c₀ * (fanout + 1) ^ (l + 1) := by
        cases c₀ with
        | zero => simp
        | succ c =>
          have hpos : 1 ≤ (fanout + 1) ^ (l + 1) := Nat.one_le_pow _ _ (by omega)
          exact Nat.le_mul_of_pos_right _ (by positivity)
      omega
    calc innerTimeRec c₀ fanout (l + 1)
        = c₀ + fanout * innerTimeRec c₀ fanout l := rfl
      _ ≤ c₀ * (fanout + 1) ^ (l + 1) + fanout * (c₀ * (fanout + 1) ^ (l + 1)) := h2
      _ = c₀ * (fanout + 1) ^ (l + 2) := by
          rw [pow_succ]; ring

/-- Discharge of the formal `InnerTaskHypothesis` placeholder: it is
`True`-valued, so this is vacuous; the substantive content is
`segOfLevel_records_succ` (conditional on the §2 step lemma) plus
`segOfLevel_contracting` and `innerTask_seq` above. Stated honestly as
`True` rather than claiming a full `WalshPieceNodeInput`. -/
theorem innerTaskHypothesis_discharge {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (p : planned k)
    (d : NodeInputConstruction.WalshNodeInputPartial bits payload p) :
    NodeInputConstruction.InnerTaskHypothesis bits payload p d :=
  fun j _ => trivial

#print axioms innerTaskHypothesis_discharge
#print axioms innerTimeRec_le
#print axioms WalshOpenPiece.boundedTask

end AdaptiveTape.LevelRecursion
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
