/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshEndpointAssembly
import AdaptiveWalshEmissionStepPrefix
import AdaptiveWalshLevelRecursion
import AdaptiveWalshContractAgenda
import AdaptiveWalshFreeLiveTransforms
import AdaptiveWalshGeneratedReachedProjection
import AdaptiveWalshNodeInputAssemble

set_option maxHeartbeats 8000000
set_option autoImplicit false

/-! # Walsh `state_eq_stage`: corrected conditional statement, level-0 corollary

This file implements the design in `lanes/walsh/build/w2-stateeq-design.md`
(§2, §2.3(1), §4 steps P2/P3/P6).  The unconditional identity

  `(nodeInputPartial bits payload p).state = WalshGeneratedPhysical.stage bits payload p`

is **false-shaped and is never stated here** (design §1: `stepSeg` is a pure
child fold while `run` is one `applyPlan p`; one-shot `rounded` vs sequential
MAC agree only under exact-cell headroom; the old `FitsAt` hypothesis is
vacuous).  What is stated and proved is extent-restricted and conditional:

* `SeqFitsAtLevelZero` (design §2.1): the `EndpointAssembly.SeqFits`
  restriction to one level-0 fiber, in the exact form consumed by
  `terminalLane_out_eq_transform`.
* `SeqFitsGen` (design §2.1, level-≥1 shape): every exact partial-accumulator
  cell of a caller-supplied cell-evaluation function fits componentwise in
  `w` bits.  Its level-0 instance over the factorised ±1 butterfly reduces to
  `SeqFits` (`seqFits_iff_seqFitsGen_lo_hi` below).
* `PlanRealizesRunAt` / `PlanIsChildFoldAt` (design §2.1): the plan
  hypothesis, as a named predicate on an explicit segment action.
* `TransportSegRecordsHyp` (design §4 P2c): the missing `transportSeg`
  records lemma, carried as a named hypothesis — it is **not** proved here.
* `StateEqHypotheses` (design §2.2): `ZeroMACIdHyp`, agenda glue, plan
  realization, `SeqFitsGen` at the state bank, initial and step equality.
  `state_eq_stage_corrected` is the agenda induction (design §4 P6 frame)
  over exactly these named hypotheses.  Equality is restricted to
  `t < Assemble.extentM bits`, as required by the design (§2.2): outside the
  extent `stateRec` is the identity while `run` acts on the whole bank.

Level-0 corollary (design §2.3(1)): `contractTerminalSegGeneral_apply_eq_transform`
reduces the level-0 segment records to `PhysicalWalshBase.transform` via
`contractTerminalSegGeneral_records` and
`EndpointAssembly.terminalLane_out_eq_transform`, under `SeqFitsAtLevelZero`;
`run_level_zero_apply` reduces the physical side via `run_level_zero` and
`base_apply`.  The remaining agenda-level level-0 statement is
`state_eq_stage_level_zero`, conditional on the level-0 step hypothesis
(design §4 P3/P6 glue: transport, fiber bookkeeping, `SeqFits` propagation —
none of which is claimed here).

No unconditional `state_eq_stage` is asserted.  Residual hypotheses are the
structure fields below; discharging them (design §4 P2c, P3 production
headroom, P4 `ZeroMACIdHyp`, P5 plan realization / rebuilt `stepSeg_p`, P6
propagation) is separate work.  Note production agendas are not level-0-only
(design §2.3(1)), so the level-0 corollary does not close the production case.

No `sorry`/`admit`/custom axioms. -/

namespace AdaptiveTape.StateEqL0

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
open AdaptiveTape.LevelRecursion
open AdaptiveTape.NodeInputAssemble
open AdaptiveTape.SharedExecution

/-! ## §1 Named hypotheses from the design (§2.1) -/

/-- Level-0 exact-cell headroom, in the exact form
`terminalLane_out_eq_transform` consumes: on every terminal fiber `g`, the
`SeqFits` of the input bank restricted along the terminal embedding `e`. -/
def SeqFitsAtLevelZero {k fibers m : ℕ} (e : Fin (fibers * 4) ↪ Fin m)
    (x : Fin m → Record k) : Prop :=
  ∀ g : Fin fibers,
    AdaptiveTape.EndpointAssembly.SeqFits
      (fun j => x (e (terminalCells fibers (g, j))))

/-- Generalised sequential headroom (design §2.1 `SeqFitsGen` shape): every
exact (unwrapped) partial-accumulator cell produced by `cell` on the input
bank `x` fits componentwise in `w` bits.  The coefficient row and input rows
of the design's `SeqFitsGen w c x` are encoded in the caller-supplied
`cell`; instantiating `cell` with the sequential-MAC accumulator of a mix
leaf is the P5 work and is not asserted here. -/
def SeqFitsGen {w i : ℕ} (cell : (Fin i → Dusk.Grain w) → Fin i → Grid.Cell)
    (x : Fin i → Dusk.Grain w) : Prop :=
  ∀ j, |(cell x j).re| < (2 : ℤ) ^ w ∧ |(cell x j).im| < (2 : ℤ) ^ w

/-- Level-0 reduction: `SeqFitsGen` over the exact lo/hi butterfly cells is
exactly `EndpointAssembly.SeqFits` (the lo/hi conjunction). -/
theorem seqFits_iff_seqFitsGen_lo_hi {k : ℕ} (x : Fin 4 → Record k) :
    AdaptiveTape.EndpointAssembly.SeqFits x ↔
      SeqFitsGen AdaptiveTape.EndpointAssembly.loCell x ∧
        SeqFitsGen AdaptiveTape.EndpointAssembly.hiCell x := by
  constructor <;> intro h <;> exact h

/-- `SeqFitsGen` at the common input bank of agenda step `n` (design §2.2
`SeqFitsAtState`, with the exact-cell evaluator `cell` supplied by the
caller, cf. `StateEqHypotheses.exactCell`). -/
def SeqFitsAtState {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (n : ℕ)
    (cell : (Fin (Assemble.extentM bits) → Record k) →
      Fin (Assemble.extentM bits) → Grid.Cell) : Prop :=
  SeqFitsGen cell (fun r => Assemble.stateRec bits payload n r.val)

/-- Plan realization at one agenda shape (design §2.2 `hplan` /
`PlanRealizesRunAt`): the supplied segment action `act` agrees with the
physical `advance p s ·` on the whole bank. -/
def PlanRealizesRunAt {k : ℕ} (s : Shape) (p : planned k)
    (act : (ℕ → Record k) → ℕ → Record k) : Prop :=
  ∀ x, act x = advance p s x

/-- Plan purity at one shape (design §2.1, option (i)): `p` acts exactly as
the supplied child fold `fold`.  Stated as a named predicate only; no
concrete `p` satisfying it is exhibited here (design §4 P5(i)). -/
def PlanIsChildFoldAt {a W : ℕ} (hW : 0 < W) (p : KernelPass.Plan (a + 1) W W)
    (s : Shape) (fold : Data s → Data s) : Prop :=
  ∀ x, run hW p s x = fold x

/-- The missing `transportSeg` records lemma (design §4 P2c), as a named
hypothesis: transporting a segment by `e` and reading records at `e a` on
the transported bank equals reading the original segment at `a`. -/
def TransportSegRecordsHyp : Prop :=
  ∀ {k m n : ℕ} (e : Fin m ≃ Fin n) (seg : WalshTrajectorySegment m)
    (x : Fin m → Record k) (a : Fin m),
    walshArrayRecords (Assemble.transportSeg e seg).2
        (fun j => x (e.symm j)) (Assemble.transportSeg e seg).1 (e a) =
      walshArrayRecords seg.2 x seg.1 a

/-! ## §2 Level-0 piece: reduction to `terminalLane_out_eq_transform` -/

/-- Wrapper: `terminalLane` records on a live lane equal the one-shot
transform under `SeqFitsAtLevelZero` — exactly
`EndpointAssembly.terminalLane_out_eq_transform` at `I = Unit`. -/
theorem terminalLane_out_eq_transform_level_zero {k fibers m : ℕ}
    (e : Fin (fibers * 4) ↪ Fin m) (x : Fin m → Record k)
    (g : Fin fibers) (b : Fin 4) (hfit : SeqFitsAtLevelZero e x) :
    (terminalLane e (fun _ => x)).out () (e (terminalCells fibers (g, b))) =
      PhysicalWalshBase.transform
        (fun j => x (e (terminalCells fibers (g, j)))) b :=
  AdaptiveTape.EndpointAssembly.terminalLane_out_eq_transform
    e (fun _ => x) () g b (hfit g)

/-- Level-0 segment records equal the one-shot transform, under
`SeqFitsAtLevelZero` for the count embedding: the `contractTerminalSegGeneral`
records identification transported through
`terminalLane_out_eq_transform_level_zero`. -/
theorem contractTerminalSegGeneral_apply_eq_transform {a k : ℕ}
    (σ : Shape) (h : σ.level = 0) (x : Fin (count a σ) → Record k)
    (g : Fin (σ.pref * σ.suff)) (b : Fin 4)
    (hfit : SeqFitsAtLevelZero
      (finCongr (count_level_zero σ h).symm).toEmbedding x) :
    walshArrayRecords (contractTerminalSegGeneral σ h x).2 x
        (contractTerminalSegGeneral σ h x).1
        ((finCongr (count_level_zero σ h).symm).toEmbedding
          (terminalCells (σ.pref * σ.suff) (g, b))) =
      PhysicalWalshBase.transform
        (fun j => x ((finCongr (count_level_zero σ h).symm).toEmbedding
          (terminalCells (σ.pref * σ.suff) (g, j)))) b := by
  rw [contractTerminalSegGeneral_records]
  exact terminalLane_out_eq_transform_level_zero
    (finCongr (count_level_zero σ h).symm).toEmbedding x g b hfit

/-- Physical level-0 side: `run` at level 0 is the one-shot transform
(`run_level_zero` then `base_apply`); no plan decomposition is needed. -/
theorem run_level_zero_apply {a W : ℕ} (hW : 0 < W)
    (p : KernelPass.Plan (a + 1) W W) (s : Shape) (h : s.level = 0)
    (x : Data s) (n : ℕ) :
    run hW p s x n =
      PhysicalWalshBase.transform
        (fun b => x ((n / s.suff / 4 * 4 + b.val) * s.suff + n % s.suff))
        ⟨n / s.suff % 4, Nat.mod_lt _ (by decide)⟩ := by
  rw [run_level_zero hW p s h]
  exact base_apply x n

/-! ## §3 Corrected conditional `state_eq_stage` (design §2.2) -/

/-- All named hypotheses of the corrected statement, extent-restricted.
`segAct` is the segment action of the (possibly rebuilt, design option (ii))
step segments; `exactCell` is their exact partial-accumulator evaluator.
Neither is constructed here. -/
structure StateEqHypotheses {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (p : planned k)
    (segAct : ℕ → (ℕ → Record k) → ℕ → Record k)
    (exactCell : ℕ → (Fin (Assemble.extentM bits) → Record k) →
      Fin (Assemble.extentM bits) → Grid.Cell) : Prop where
  /-- Guarded zero-MAC identity (design §2.2 `hmac`; §4 P4 to discharge). -/
  zeroMAC : AdaptiveTape.EmissionAssemble.ZeroMACIdHyp k
  /-- Agenda glue (design §4 P2a): contract and generated agendas agree in
  length. -/
  agendaLengthEq :
    (Assemble.agendaL bits).length = (WalshGeneratedPhysical.agenda bits).length
  /-- Plan realization at every generated-agenda shape (design §2.2 `hplan`;
  §4 P5). -/
  planRealizes : ∀ j : Fin (WalshGeneratedPhysical.agenda bits).length,
    PlanRealizesRunAt ((WalshGeneratedPhysical.agenda bits).get j) p
      (segAct j.val)
  /-- Exact-cell headroom at every agenda step, at the common input bank
  (design §2.2 `hfit`); propagation across steps is §4 P6 and is carried,
  not proved. -/
  seqFits : ∀ (n : ℕ) (hn : n < (Assemble.agendaL bits).length),
    SeqFitsAtState bits payload n (exactCell n)
  /-- Initial states agree on the extent (design §4 P6 base;
  `hstart_of_stage`/`initial_eq_zeroAfter_gathered` in-tree). -/
  initEq : ∀ t, t < Assemble.extentM bits →
    Assemble.stateRec bits payload 0 t =
      WalshGeneratedPhysical.stage bits payload p 0 t
  /-- One-step agreement on the extent, given agreement at `n`
  (design §4 P6 step frame; the piece identity itself is P3/P5). -/
  stepEq : ∀ (n : ℕ) (hn : n < (Assemble.agendaL bits).length),
    (∀ t, t < Assemble.extentM bits →
      Assemble.stateRec bits payload n t =
        WalshGeneratedPhysical.stage bits payload p n t) →
    ∀ t, t < Assemble.extentM bits →
      Assemble.stateRec bits payload (n + 1) t =
        WalshGeneratedPhysical.stage bits payload p (n + 1) t

/-- **Corrected `state_eq_stage`** (design §2.2): extent-restricted equality
of `stateRec` and `stage`, conditional on exactly the named hypotheses
`ZeroMACIdHyp` / plan realization / `SeqFitsGen` (via `exactCell`) / agenda
glue / initial+step agreement in `StateEqHypotheses`.  Past the agenda end
both recursions are constant, so the bound `n ≤ agendaL.length` is the
content; equality at padded ordinals `≥ extentM` is not claimed. -/
theorem state_eq_stage_corrected {k : ℕ} {bits : Finset (Fin k)}
    {payload : Fin (2 ^ k) → Record k} {p : planned k}
    {segAct : ℕ → (ℕ → Record k) → ℕ → Record k}
    {exactCell : ℕ → (Fin (Assemble.extentM bits) → Record k) →
      Fin (Assemble.extentM bits) → Grid.Cell}
    (h : StateEqHypotheses bits payload p segAct exactCell) :
    ∀ n, n ≤ (Assemble.agendaL bits).length → ∀ t < Assemble.extentM bits,
      Assemble.stateRec bits payload n t =
        WalshGeneratedPhysical.stage bits payload p n t := by
  intro n
  induction n with
  | zero =>
    intro _ t ht
    exact h.initEq t ht
  | succ n ih =>
    intro hn t ht
    exact h.stepEq n (by omega) (fun t ht => ih (by omega) t ht) t ht

/-- Explicit-hypothesis form of `state_eq_stage_corrected`, mirroring the
design §2.2 signature (`hmac`, `hplan`, `hfit` named separately), plus the
agenda glue and the P6 initial/step frame made explicit. -/
theorem state_eq_stage_corrected_of_hyps {k : ℕ} {bits : Finset (Fin k)}
    {payload : Fin (2 ^ k) → Record k} {p : planned k}
    {segAct : ℕ → (ℕ → Record k) → ℕ → Record k}
    {exactCell : ℕ → (Fin (Assemble.extentM bits) → Record k) →
      Fin (Assemble.extentM bits) → Grid.Cell}
    (hmac : AdaptiveTape.EmissionAssemble.ZeroMACIdHyp k)
    (hagenda : (Assemble.agendaL bits).length =
      (WalshGeneratedPhysical.agenda bits).length)
    (hplan : ∀ j : Fin (WalshGeneratedPhysical.agenda bits).length,
      PlanRealizesRunAt ((WalshGeneratedPhysical.agenda bits).get j) p
        (segAct j.val))
    (hfit : ∀ (n : ℕ) (hn : n < (Assemble.agendaL bits).length),
      SeqFitsAtState bits payload n (exactCell n))
    (hinit : ∀ t, t < Assemble.extentM bits →
      Assemble.stateRec bits payload 0 t =
        WalshGeneratedPhysical.stage bits payload p 0 t)
    (hstep : ∀ (n : ℕ) (hn : n < (Assemble.agendaL bits).length),
      (∀ t, t < Assemble.extentM bits →
        Assemble.stateRec bits payload n t =
          WalshGeneratedPhysical.stage bits payload p n t) →
      ∀ t, t < Assemble.extentM bits →
        Assemble.stateRec bits payload (n + 1) t =
          WalshGeneratedPhysical.stage bits payload p (n + 1) t) :
    ∀ n, n ≤ (Assemble.agendaL bits).length → ∀ t < Assemble.extentM bits,
      Assemble.stateRec bits payload n t =
        WalshGeneratedPhysical.stage bits payload p n t :=
  state_eq_stage_corrected
    ⟨hmac, hagenda, hplan, hfit, hinit, hstep⟩

/-! ## §4 Level-0-only corollary (design §2.3(1)) -/

/-- Level-0-only hypotheses: it suffices (sufficient in-tree condition:
`agenda_levels_le_zero_of_lt`, `AdaptiveWalshContractAgenda`) that every
agenda shape have level 0, in which case `hplan` is vacuous
(`run_level_zero_apply` needs no plan decomposition) and the per-step
identity is the level-0 piece identity of §2.  Still conditional: the step
field packages exactly that piece identity plus transport/fiber glue
(design §4 P2c/P3) and `SeqFits` propagation (P6). -/
structure LevelZeroStateEqHypotheses {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (p : planned k) : Prop where
  zeroMAC : AdaptiveTape.EmissionAssemble.ZeroMACIdHyp k
  levelsZero : ∀ j : Fin (Assemble.agendaL bits).length,
    ((Assemble.agendaL bits).get j).level = 0
  initEq : ∀ t, t < Assemble.extentM bits →
    Assemble.stateRec bits payload 0 t =
      WalshGeneratedPhysical.stage bits payload p 0 t
  stepEq : ∀ (n : ℕ) (hn : n < (Assemble.agendaL bits).length),
    (∀ t, t < Assemble.extentM bits →
      Assemble.stateRec bits payload n t =
        WalshGeneratedPhysical.stage bits payload p n t) →
    ∀ t, t < Assemble.extentM bits →
      Assemble.stateRec bits payload (n + 1) t =
        WalshGeneratedPhysical.stage bits payload p (n + 1) t

/-- **Level-0 corollary**: under level-0-only agendas, the corrected
identity reduces (by the same agenda induction) to
`ZeroMACIdHyp` + initial agreement + the level-0 step identity; the step
identity's piece content is `contractTerminalSegGeneral_apply_eq_transform`
(= `terminalLane_out_eq_transform` under `SeqFitsAtLevelZero`) matched
against `run_level_zero_apply`. -/
theorem state_eq_stage_level_zero {k : ℕ} {bits : Finset (Fin k)}
    {payload : Fin (2 ^ k) → Record k} {p : planned k}
    (h : LevelZeroStateEqHypotheses bits payload p) :
    ∀ n, n ≤ (Assemble.agendaL bits).length → ∀ t < Assemble.extentM bits,
      Assemble.stateRec bits payload n t =
        WalshGeneratedPhysical.stage bits payload p n t := by
  intro n
  induction n with
  | zero =>
    intro _ t ht
    exact h.initEq t ht
  | succ n ih =>
    intro hn t ht
    exact h.stepEq n (by omega) (fun t ht => ih (by omega) t ht) t ht

/-- The level-0 hypotheses are the projection of the general corrected
hypotheses (with all agenda levels 0 additionally supplied). -/
theorem LevelZeroStateEqHypotheses.of_corrected {k : ℕ} {bits : Finset (Fin k)}
    {payload : Fin (2 ^ k) → Record k} {p : planned k}
    {segAct : ℕ → (ℕ → Record k) → ℕ → Record k}
    {exactCell : ℕ → (Fin (Assemble.extentM bits) → Record k) →
      Fin (Assemble.extentM bits) → Grid.Cell}
    (h : StateEqHypotheses bits payload p segAct exactCell)
    (hlevels : ∀ j : Fin (Assemble.agendaL bits).length,
      ((Assemble.agendaL bits).get j).level = 0) :
    LevelZeroStateEqHypotheses bits payload p :=
  {
  zeroMAC := h.zeroMAC
  levelsZero := hlevels
  initEq := h.initEq
  stepEq := h.stepEq }

end AdaptiveTape.StateEqL0
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
