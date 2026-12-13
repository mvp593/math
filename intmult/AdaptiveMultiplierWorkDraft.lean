/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSignedScanWorkDraft
import AdaptiveWalshPackedRow
import AdaptiveWalshPieceNode
import AdaptiveWalshWidthBudget
import AdaptivePermutationRates
import OAI.Computability.NearSquareRoot.FixedCandidateThreshold
import OAI.Computability.NearSquareRoot.SynchronizedBoxLayout
import OAI.Computability.NearSquareRoot.FixedCandidateCRTEffectiveHalfStage
import OAI.Computability.NearSquareRoot.FixedCandidateCRTKernelCases
import OAI.Computability.NearSquareRoot.FixedCandidateCRTBatchEffective
import OAI.Computability.NearSquareRoot.FixedLayerPermutationRunData
import OAI.Computability.NearSquareRoot.SynchronizedPermutationSweepEffectiveChoice
import OAI.Computability.NearSquareRoot.SynchronizedPermutationSweepEffectivePlaced
import OAI.Computability.NearSquareRoot.SynchronizedPermutationSweepFootprint

/-!
# Adaptive multiplication proof draft

This file is an elaboration target for the unproved part of FULL-PROOF.md.
Each `sorry` is a named handoff. It is an open proof obligation even when
Lean accepts the module. The checked assembly uses the same width, sample
bank, tape task and budget at both sides of each handoff.

## Walsh endpoint wiring (2026, `emittedWalshGrouped`)

The former `sorry` in `emittedWalshGrouped` is replaced by a direct
assembly at `I := WalshRoot extra crt` (the EndpointDischarge spec),
NOT via `EmissionResiduals`/`exists_emission_data`: that bundle's
`hrep` hypothesis quantifies over all repair constants (uninhabitable
except against a constant choice) and its `savedId`/`initTransport`
fields quantify over all plans/initials (false as stated).  Instead:

* node input: `WalshEndpointPieceStages.toNode` over the zero-
  coefficient `Assemble.stateRec` node (the node `emission_error_field`
  is about; NOT the endpoint-coefficient TierMin node), with
  `defaultRepair`, `repairBound`, `innerSeg`/`midStateAt` laws
  (`Assemble.hstep_proof`, `innerSeg_records_proof`,
  `tier_innerSeg_records`, `repairScale_le_proof`,
  `repairHeader_le_proof`, `exactFrac2_zero_valid`, `coeffWidth_zero`);
* contract: `walshPieceNode_stepContract` (repair constants read off,
  not assumed); clocks `nodeClockG`/`nodeArenaG`;
* bounds: `walshPieceNode_clockAt_arena_le_grouped` at `s := halfSel`
  (BudgetProd `hNclock_uniform`/`hNarena_uniform` give the uniform
  threshold form; all-selector form is the residual below);
* error: local copy of `emission_error_field`'s proof (bridge
  `lvlFoldEqIdealFold_proved`, `hexactFold_prod`, ZeroMAC
  `zeroMACIdHyp_all`, `localContract_of_stateRec`/`traj_final`);
* fence: `fence_saved_i` with `SavedIdent.savedIdentification_prod`
  and `initialNormTransport_prod` (both discharged at production).

Remaining named blockers (fields of `WalshEmissionResiduals` below;
each is a genuine missing producer/lemma, none faked):

1. `scanAttach` entry emission (TierMin §6 / EPW): plain `(wire,bank)`
   to augmented `(wire, endpointWords, tally, bank)`; not constructible
   from the plain packet alone.
2. Wire/inner rates R4/R5 (`ProdBudgetResiduals.hwt/hws/hit/his`):
   EPW clock rates (`epw_wireTime_rate` needs uniform poly bounds +
   determination) and SEG exec rates (`segExecTask_rates` needs
   `SegUniformResidual` + `lenBound`).
3. R3 live repair scale (vacuous here: `defaultRepair` scale is
   `hrepScale_default`).
4. `lenBound`: `(innerSeg bits j).1 ≤ 2^(12k)` (no length lemma in cache).
5. `hpieceSched`: per-piece `WalshArraySchedule` disjunction for
   `innerSeg` (only conditional `segOfLevel_contracting` exists).
6. `hBatchGrowth`: `(log k + 1) * 4 * batch ≤ batch^2` eventually
   (batchWidth lower-bound growth vs log not in cache).
7. `coeffFits` eventual width fit is discharged; the repair-scale
   *uniform-in-width* bound `repairScaleBoundG` is `defaultScaleBound`
   (const), so R3-live is the only scale residual if live repair is used.
8. Horner bank identification `N mask j = m` (joint fence): the
   `SavedIdentification` at the *final* time is discharged
   (`savedIdentification_prod_final`); the consumer-side mask
   identification `N mask j = m` for the Horner bank remains the
   named joint-fence residual (see `hornerBankMask` field shape in
   `AdaptiveWalshFence12k`/`SavedIdent` headers).
-/

namespace AdaptiveTape.MultiplierWorkDraft

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

open Filter Asymptotics
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open FixedCandidate FixedLayer FixedPoint DigitPacking ShortFourier.BatchWord Space SynchronizedLayers
open AdaptiveTape.MultiplierDraft

/-! ## Section 6. The raw stage directory and tape budgets -/

/-- The fixed fallback covers small inputs and all widths below the
address limit used by the emitted passes. -/
private noncomputable def rawCutoff (extra : ℕ) : ℕ :=
  widthGuard 2 (CoprimeBox.eventually_valid.choose + extra)

/-- Accounting clocks are proof bounds. The tape program executes the
emitted commands without evaluating these bounds. -/
noncomputable def rawParameters (extra : ℕ) (crt row room : ℕ → ℕ) : RawParameters where
  cutoff := rawCutoff extra
  cutoff_ge := (widthGuard_ge 2 _).1
  directory i := CoprimeBox.eventually_valid.choose_spec _ (by
    have h := widthGuard_addressBits i.property
    omega)
  box_ge i := by
    have h := widthGuard_addressBits i.property
    have hd := CoprimeBox.eventually_valid.choose_spec (addressBits i.val.width) (by omega)
    exact SynchronizedBlocks.four_le_length hd (SynchronizedBlocks.three_width_lt (by omega))
  address_ge i := by have h := widthGuard_addressBits i.property; omega
  arena := rawArena room
  crtTick := crt
  rowTick n := max (rawArena room n) (max (phaseClock n) (row n))
  inputFits n := by unfold rawArena; omega
  parkFits _ := le_max_left _ _
  phaseFits _ := (le_max_left _ _).trans (le_max_right _ _)

abbrev CRTInput (p : RawParameters) := (i : LargeInput p.cutoff) × Array i.val.width

/-- Both directions of the concrete CRT sweep at the same admitted widths.
Its budgets include batched layout, selectors, copies and rewinds. -/
def CRTDirectionTask (p : RawParameters) (inv : Bool) : Prop :=
  BoundedTask (fun j : CRTInput p => p.crtTick j.1.val.width)
    (fun j => p.arena j.1.val.width)
    (fun j => framed j.2)
    (fun j => framed (if inv then afterInverseCRT (p.directory j.1) j.2 else route (p.directory j.1) j.2))

/-- Expose each chronological row as one bounded task over all eligible
inputs. The output in the accuracy statement is the command's output. -/
abbrev RowInputAt (p : RawParameters) (dir : Bool) (kind : Kind) :=
  {e : RowInput (fun i : LargeInput p.cutoff => i.val.width) p.directory (fun _ => dir) //
    HasKind (fun i : LargeInput p.cutoff => i.val.width) p.directory (fun _ => dir) kind e}

def RowTaskAt (p : RawParameters) (dir : Bool) (kind : Kind) : Prop :=
  ∃ y : ∀ e : RowInputAt p dir kind, Array e.val.instanceIndex.val.width,
    BoundedTask
      (fun e : RowInputAt p dir kind => p.rowTick e.val.instanceIndex.val.width)
      (fun e : RowInputAt p dir kind => p.arena e.val.instanceIndex.val.width)
      (fun e : RowInputAt p dir kind => send (encodedInput (fun i : LargeInput p.cutoff => i.val.width)
        p.directory (fun _ => dir) e.val))
      (fun e => framed (y e)) ∧
    ∀ e : RowInputAt p dir kind, rowError (fun i : LargeInput p.cutoff => i.val.width)
      p.directory (fun _ => dir) p.box_ge e.val (y e)

private theorem RowTaskAt.effective {p : RawParameters} {dir : Bool} {kind : Kind}
    (row : RowTaskAt p dir kind) :
    EffectiveImplementsAt (P := Unit) (fun _ (i : LargeInput p.cutoff) => i.val.width)
      (fun _ => p.directory) (fun _ _ => dir) (fun _ => p.box_ge)
      (fun _ => p.arena) (fun _ => p.rowTick) kind := by
  obtain ⟨y, run, exactRow⟩ := row
  exact ⟨fun _ => y, EffectiveBoundedTask.Family.joint
    (run.on (fun e : Sigma (fun _ : Unit => RowInputAt p dir kind) => e.2)), fun _ => exactRow⟩

open Adic Strip Loom Controlled PhysicalWalsh.GatherProgram in
/-- Run the same native position command on the fixed-point bit cloth of a
CRT batch. The film width is unchanged through each placement. -/
private theorem nativeRecordPlacement (p : InterchangeProgram) {I : Type}
    (k w : I → ℕ) (large : ∀ i, 1024 ≤ k i) (film : ∀ i, w i = componentBits (k i))
    (π : ∀ i, Equiv.Perm (Fin (k i)))
    (g : ∀ i, Block 2 (k i) → Dusk.Grain (w i)) :
    EffectiveBoundedTask.Runs p.native (fun i => p.time (k i)) (fun i => p.space (k i))
      (fun i => .fork (send (Reflections.table (π i)))
        (recordCloth (fun i => line 2 (k i)) w g i))
      (recordCloth (fun i => line 2 (k i)) w (fun i a => g i (flatBitPullback (π i) a))) := by
  let retype (i : I) (a : Block 2 (k i)) : Record (k i) :=
    cast (congrArg Dusk.Grain (film i)) (g i a)
  let arg (i : I) : NativeInput 1024 :=
    ⟨⟨k i, π i, retype i ∘ (flatAddress 2 (k i)).symm⟩, large i⟩
  have recordEq (i : I) {u : ℕ} (h : u = componentBits (k i))
      (f : Block 2 (k i) → Dusk.Grain u) :
      recordCloth (fun _ : Unit => line 2 (k i)) (fun _ => componentBits (k i))
        (fun _ a => cast (congrArg Dusk.Grain h) (f a)) () =
      recordCloth (fun _ : Unit => line 2 (k i)) (fun _ => u) (fun _ => f) () := by
    subst u
    rfl
  have run := p.run.on arg
  apply PhysicalWalsh.AgendaOps.conform run (fun _ => rfl) (fun _ => rfl)
  · intro i
    apply congrArg (Tree.fork (send (Reflections.table (π i))))
    change recordCloth (fun _ : Unit => line 2 (k i)) (fun _ => componentBits (k i))
      (fun _ a => retype i ((flatAddress 2 (k i)).symm (flatAddress 2 (k i) a))) () = _
    simp only [Equiv.symm_apply_apply, retype]
    exact recordEq i (film i) (g i)
  · intro i
    change recordCloth (fun _ : Unit => line 2 (k i)) (fun _ => componentBits (k i))
      (fun _ a => retype i ((flatAddress 2 (k i)).symm
        (flatAddress 2 (k i) (flatBitPullback (π i) a)))) () = _
    simp only [Equiv.symm_apply_apply, retype]
    exact recordEq i (film i) (g i ∘ flatBitPullback (π i))

open CRTStream CRTDispatch in
/-- Each request in the prepared sweep gives one admitted native batch. Its
values are the actual array after the preceding partial switch permutation. -/
private noncomputable def crtBatchSite {I : Type} (n : I → ℕ) (valid : ∀ i, Directory (n i))
    (inv : Bool) (cap : ∀ i, 0 < Cap (addressBits (n i)))
    (K : ℕ) (large : ∀ i, K ≤ addressBits (n i))
    (admission : ∀ k ≥ K, ∀ {b n j Q : ℕ}
      (sel : Fin b → Fin (CRTTable.targetOrder (CoprimeBox.box k).length n).length),
      b ≤ Controlled.blocksPerBatch k 4 (CRTBudget.stride k) → Q ≤ (k+1)^1 →
      CRTBudget.NativeAdmission sel k j (k/16) 0 Q 0)
    (z : Half.KernelIndex n inv) : Site 0 inv where
  n := n z.1.1
  valid := valid z.1.1
  stage := z.1.2.1.val
  generated := z.1.2.1.property
  β := z.2.1
  admission := admission _ (large z.1.1) _ (selected_count (cap z.1.1) _ _ _) (by simp)
  values := Benes.scatter z.2.2 (pack (valid z.1.1) z.1.2.1.val z.1.2.2)

open CRTStream CRTKernel Adic Strip Loom in
/-- Compile an admitted physical CRT batch with the native placement command
in both directions. The input to the middle task is the actual placed group,
and the prepared native seed is retained for the inverse relocation. -/
private theorem crtBatchesFromMasks (p : InterchangeProgram) (inv : Bool) :
    ∃ K, ∀ {I : Type} (site : I → Site 0 inv) (tick arena : I → ℕ),
      (∀ i, max K 1024 ≤ (site i).k) →
      (∀ i, max (p.time (site i).k) (CRTBudget.volume (site i).n) ≤ tick i) →
      (∀ i, max (p.space (site i).k) (CRTBudget.volume (site i).n) ≤ arena i) →
      BoundedTask tick arena
        (fun i => .fork (send (site i).actual.seed) (group Site.actual Site.u (placed Site.actual Site.f) (site i)))
        (fun i => group Site.actual Site.u (switched Site.actual Site.f) (site i)) →
      BoundedTask tick arena
        (fun i => .fork (send (site i).actual.seed) (array Site.actual Site.u Site.f (site i)))
        (fun i => result Site.actual Site.u Site.f (site i)) := by
  let batch := Site.actual (ρ := 0) (inv := inv)
  let payload := Site.u (ρ := 0) (inv := inv)
  let beads := Site.f (ρ := 0) (inv := inv)
  obtain ⟨K, liftBatch⟩ := effectiveAt batch payload beads Site.sizeDom
    (fun x => by simp [payload, Site.u, Site.filmWidth])
  refine ⟨K, ?_⟩
  intro I site tick arena large htime hspace mask
  let pick (_ : Unit) := site
  have address (i : I) : 1024 ≤ (batch (site i)).k := by
    rw [Site.actual_k]
    exact (le_max_right K 1024).trans (large i)
  have width (i : I) : componentBits (site i).k = componentBits (batch (site i)).k := by
    rw [Site.actual_k]
  have price (i : I) : p.time (batch (site i)).k ≤ tick i := by
    rw [Site.actual_k]
    exact (le_max_left ..).trans (htime i)
  have room (i : I) : p.space (batch (site i)).k ≤ arena i := by
    rw [Site.actual_k]
    exact (le_max_left ..).trans (hspace i)
  have move (π : ∀ i, Equiv.Perm (Fin (batch (site i)).k))
      (g : ∀ i, Block 2 (batch (site i)).k → Record (site i).k) :=
    EffectiveBoundedTask.Family.fixed_run (P := Unit) p.native
      (fun _ => (nativeRecordPlacement p _ _ address width π g).mono price room)
  have place := move (fun i => (batch (site i)).placement.symm)
    (fun i a => (site i).values ((batch (site i)).view a))
  have unplace := move (fun i => (batch (site i)).placement)
    (fun i a => (site i).values ((batch (site i)).view
      (((Controlled.PositionProgram.permuteNative (batch (site i)).placement).symm)
        (Controlled.flatMask (H := (batch (site i)).G-1)
          (batch (site i)).A 0 (batch (site i)).low (batch (site i)).controller a))))
  have kernel := liftBatch (P := Unit) pick (fun _ => tick) (fun _ => arena)
    (fun _ i => by rw [Site.actual_k]; exact (le_max_left K 1024).trans (large i))
    (fun _ i => by rw [Site.actual_k]; exact le_rfl)
    (fun _ i => (Site.volume_eq (site i)).le.trans ((le_max_right ..).trans (htime i)))
    (fun _ i => (Site.volume_eq (site i)).le.trans ((le_max_right ..).trans (hspace i)))
    place (EffectiveBoundedTask.Family.joint (mask.on (fun v : Sigma (fun _ : Unit => I) => v.2))) unplace
  obtain ⟨c, _, _, _, h⟩ := kernel
  exact (h ()).2.task

open CRTStream in
/-- Execute the complete balanced CRT sweep on its original framed array,
counting each batch in the emitted depth and half-stage directory. -/
private theorem crtSweepFromBatches (extra : ℕ) (batchTick row room : ℕ → ℕ) (inv : Bool) :
    let p := rawParameters extra (crtSweepClock batchTick) row room
    let n (i : LargeInput p.cutoff) := i.val.width
    (∀ i, 0 < CRTDispatch.Cap (addressBits (n i))) →
    BoundedTask (fun z : Half.KernelIndex n inv => batchTick (n z.1.1))
      (fun z => room (n z.1.1)) (Half.before n p.directory inv) (Half.after n p.directory inv) →
    CRTDirectionTask p inv := by
  intro p n cap kernel
  let I (_ : Unit) := LargeInput p.cutoff
  have hn (i : LargeInput p.cutoff) : 2 ≤ n i := p.cutoff_ge.trans i.property
  have family := EffectiveBoundedTask.Family.joint
    (I := fun _ : Unit => Half.KernelIndex n inv)
    (t := fun _ z => batchTick (n z.1.1))
    (s := fun _ z => room (n z.1.1))
    (u := fun _ => Half.before n p.directory inv)
    (v := fun _ => Half.after n p.directory inv)
    (kernel.on (fun z : Sigma (fun _ : Unit => Half.KernelIndex n inv) => z.2))
  have sweep := Half.fullSweep (I := I) (fun _ => n) (fun _ => p.directory)
    (fun _ => hn) (fun _ => cap) inv (fun _ => batchTick) (fun _ => room) family
  obtain ⟨c, _, _, _, h⟩ := sweep
  have run := (h ()).2.task
  apply run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  intro j
  cases inv <;> rfl

open CRTStream CRTKernel in
/-- The remaining native CRT operation, with placement handled by the shared
position program and the exact record group preserved at its boundary. -/
private def CRTPlacedMask (extra : ℕ) (inv : Bool) (tick arena : ℕ → ℕ) : Prop :=
  let I := {x : Site 0 inv // rawCutoff extra ≤ x.n}
  BoundedTask (fun i : I => tick i.val.n) (fun i => arena i.val.n)
    (fun i => .fork (send i.val.actual.seed) (group Site.actual Site.u (placed Site.actual Site.f) i.val))
    (fun i => group Site.actual Site.u (switched Site.actual Site.f) i.val)

open CRTStream CRTDispatch in
/-- Above one fixed cutoff, the generated directory supplies legal native
batches in either direction. Apply the controlled mask between two calls to
the shared native position command and sweep the original framed array. -/
private theorem crtDirectionFromMasks (p : InterchangeProgram) (inv : Bool) :
    ∃ K, ∀ extra ≥ K, ∀ tick row room : ℕ → ℕ,
      (∀ n ≥ rawCutoff extra, max (p.time (addressBits n)) (CRTBudget.volume n) ≤ tick n) →
      (∀ n ≥ rawCutoff extra, max (p.space (addressBits n)) (CRTBudget.volume n) ≤ room n) →
      CRTPlacedMask extra inv tick room → CRTDirectionTask (rawParameters extra (crtSweepClock tick) row room) inv := by
  obtain ⟨K₁, batch⟩ := crtBatchesFromMasks p inv
  obtain ⟨K₂, capacity⟩ := eventually_atTop.mp CRTBudget.eventually_capacity_pos
  obtain ⟨K₃, admission⟩ := eventually_atTop.mp
    (CRTBudget.eventually_fixedLow_native_admission 0 1 (ρ := 0) le_rfl zero_le_one)
  refine ⟨max K₁ (max K₂ K₃), ?_⟩
  intro extra hextra tick row room ht hs mask
  let q := rawParameters extra (crtSweepClock tick) row room
  let N (i : LargeInput q.cutoff) := i.val.width
  have large (i : LargeInput q.cutoff) : max K₁ (max K₂ K₃) ≤ addressBits (N i) := by
    have bound := widthGuard_addressBits i.property
    change 1024 + (CoprimeBox.eventually_valid.choose + extra) ≤ addressBits (N i) at bound
    exact hextra.trans (by omega)
  have cap (i : LargeInput q.cutoff) : 0 < Cap (addressBits (N i)) :=
    capacity _ ((le_max_left K₂ K₃).trans ((le_max_right ..).trans (large i)))
  let site := crtBatchSite N q.directory inv cap K₃
    (fun i => (le_max_right K₂ K₃).trans ((le_max_right ..).trans (large i))) admission
  let narrow (z : Half.KernelIndex N inv) : {x : Site 0 inv // rawCutoff extra ≤ x.n} :=
    ⟨site z, z.1.1.property⟩
  have run := batch site (fun z => tick (N z.1.1)) (fun z => room (N z.1.1))
    (fun z => max_le ((le_max_left ..).trans (large z.1.1)) (by
      have bound := widthGuard_addressBits z.1.1.property
      change 1024 + (CoprimeBox.eventually_valid.choose + extra) ≤ addressBits (N z.1.1) at bound
      change 1024 ≤ addressBits (N z.1.1)
      omega))
    (fun z => ht _ z.1.1.property) (fun z => hs _ z.1.1.property) (mask.on narrow)
  apply crtSweepFromBatches extra tick row room inv cap
  apply run.conform (fun _ => rfl) (fun _ => rfl)
  · intro z
    rw [Site.actual_seed, Site.array_eq]
    rfl
  · intro z
    rw [Site.result_eq]
    rfl

#print axioms crtDirectionFromMasks

open Benes.PackedBatchHeader in
private abbrev FourierMaskInput (extra D : ℕ) :=
  {z : ℕ × PassPoint.Input // rawCutoff extra ≤ z.1 ∧
    z.2.1.k = addressBits z.1 ∧ z.2.1.D = D}

open Loom Benes.PackedBatchHeader PassPoint in
/-- The middle command reads the emitted Fourier descriptor on the placed bit cloth. -/
private def FourierPlacedMask (extra D : ℕ) (tick room : ℕ → ℕ) : Prop :=
  let X := FourierMaskInput extra D
  BoundedTask (fun z : X => tick z.val.1) (fun z : X => room z.val.1)
    (fun z => .fork (send z.val.2.1.descriptor) (cloth charts grain placedPayload z.val.2))
    (fun z => cloth charts grain switchedPayload z.val.2)

open Adic Strip Loom Controlled Controlled.PermutationLayout Benes.PackedBatchHeader PassPoint in
/-- Use the native position command twice on the literal tables in each
Fourier descriptor, leaving the interpretation of its mask to the middle command. -/
private theorem fourierNativeFromMasks (p : InterchangeProgram) (extra D : ℕ) (tick room : ℕ → ℕ)
    (ht : ∀ n ≥ rawCutoff extra, max (p.time (addressBits n)) (PhysicalWalsh.GatherProgram.nativeVolume (addressBits n)) ≤ tick n)
    (hs : ∀ n ≥ rawCutoff extra, max (p.space (addressBits n)) (PhysicalWalsh.GatherProgram.nativeVolume (addressBits n)) ≤ room n)
    (mask : FourierPlacedMask extra D tick room) :
    let X := FourierMaskInput extra D
    BoundedTask (fun z : X => tick z.val.1) (fun z : X => room z.val.1)
      (fun z => .fork (send z.val.2.1.descriptor) (beads z.val.2))
      (fun z => beads (move z.val.2)) := by
  dsimp only
  let X := FourierMaskInput extra D
  let src (z : X) := z.val.2
  let point (z : X) := (src z).1
  let k (z : X) := (point z).nativeWidth
  let w (z : X) := componentBits (point z).k
  let route (z : X) := (point z).placement.route
  let flag (z : X) := (point z).placement.flag
  let r := regime point
  let A (z : X) := (point z).high
  let G (z : X) := guardWidth (point z).k
  let i (z : X) := (point z).count
  let B (z : X) := (point z).suffix
  let u (z : X) := grain (src z)
  let g (z : X) (a : Block 2 (k z)) : Dusk.Grain (w z) :=
    (src z).2 ((point z).rank (castWord (point z).placement.width a))
  have nativeWidth (z : X) : k z = addressBits z.val.1 :=
    (point z).placement.width.trans z.property.2.1
  have large (z : X) : 1024 ≤ k z := by
    rw [nativeWidth]
    have bound := widthGuard_addressBits z.property.1
    change 1024 + (CoprimeBox.eventually_valid.choose + extra) ≤ addressBits z.val.1 at bound
    omega
  have film (z : X) : w z = componentBits (k z) :=
    congrArg componentBits (point z).placement.width.symm
  have vol (z : X) : 2^(k z)*(u z).count = volumeB (point z) := by
    dsimp only [k, u]
    simp [(point z).placement.width, grain, volumeB, point]
  have ripe : r.ripe (fun z => ((2^(k z)*(u z).count : ℕ) : ℝ)) := by
    simp only [vol]
    apply ripeOfPolyScale r (fun z => (point z).k) (fun z => volumeB (point z)) (Dom.base _)
    intro z
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (Nat.succ_pos _))
  have vt (z : X) : 2^(k z)*(u z).count ≤ tick z.val.1 := by
    rw [vol]
    change PhysicalWalsh.GatherProgram.nativeVolume z.val.2.1.k ≤ tick z.val.1
    rw [z.property.2.1]
    exact (le_max_right ..).trans (ht _ z.property.1)
  have vs (z : X) : 2^(k z)*(u z).count ≤ room z.val.1 := by
    rw [vol]
    change PhysicalWalsh.GatherProgram.nativeVolume z.val.2.1.k ≤ room z.val.1
    rw [z.property.2.1]
    exact (le_max_right ..).trans (hs _ z.property.1)
  let t (_ : Unit) (z : X) := tick z.val.1
  let s (_ : Unit) (z : X) := room z.val.1
  let pick (_ : Unit) (z : X) := z
  have place (π : ∀ z, Equiv.Perm (Fin (k z)))
      (v : ∀ z, Block 2 (k z) → Dusk.Grain (w z)) :=
    EffectiveBoundedTask.Family.fixed_run (P := Unit) p.native
      (fun _ => (nativeRecordPlacement p k w large film π v).mono (t' := t ()) (s' := s ())
        (fun z => by rw [nativeWidth]; exact (le_max_left ..).trans (ht _ z.property.1))
        (fun z => by rw [nativeWidth]; exact (le_max_left ..).trans (hs _ z.property.1)))
  let switched (z : X) (a : Block 2 (k z)) := g z
    ((PositionProgram.permuteNative (route z)).symm
      (flatMask (H := G z - 1) (A z) 0 (B z) (flag z) a))
  obtain ⟨forward, backward⟩ := placementHas point
  have maskFamily : EffectiveBoundedTask.Family t s
      (fun _ z => .fork (send (point z).descriptor) (cloth charts grain placedPayload (src z)))
      (fun _ z => cloth charts grain switchedPayload (src z)) :=
    EffectiveBoundedTask.Family.joint (mask.on (fun z : Sigma (fun _ : Unit => X) => z.2))
  obtain ⟨c, _, _, _, h⟩ := effectiveNaturalBatchAt A G i B route flag u
    (fun z a => Dusk.stock (g z a)) forward backward ripe pick t s
    (fun _ => vt) (fun _ => vs) (place (fun z => (route z).symm) g)
    maskFamily (place route switched)
  exact (h ()).2.task.conform (fun _ => rfl) (fun _ => rfl)
    (fun z => congrArg (Tree.fork (send (point z).descriptor)) (initialBeads (src z)))
    (fun z => finalBeads (src z))

#print axioms fourierNativeFromMasks

open SynchronizedPermutationBudget in
/-- Convert the actual batch records to bit cloth and run the emitted ticket
directory, returning the chronological Fourier row in the original record ABI. -/
private theorem fourierRowsFromMasks (p : InterchangeProgram) (extra D : ℕ)
    (crt tick room : ℕ → ℕ)
    (ht : ∀ n ≥ rawCutoff extra, max (p.time (addressBits n)) (PhysicalWalsh.GatherProgram.nativeVolume (addressBits n)) ≤ tick n)
    (hs : ∀ n ≥ rawCutoff extra, max (p.space (addressBits n)) (PhysicalWalsh.GatherProgram.nativeVolume (addressBits n)) ≤ room n) :
    let q := rawParameters extra crt (fourierRowClock tick room) room
    (∀ i : LargeInput q.cutoff, BoxPasses (addressBits i.val.width) D 2) →
    FourierPlacedMask extra D tick room → ∀ dir, RowTaskAt q dir .permutation := by
  intro q big mask dir
  let X (_ : Unit) := LargeInput q.cutoff
  let n (_ : Unit) (i : LargeInput q.cutoff) := i.val.width
  let direction (_ : Unit) (_ : LargeInput q.cutoff) := dir
  let directory (_ : Unit) := q.directory
  let hd (_ : Unit) := q.box_ge
  let Z (u : Unit) := PermutationBatch (n u) (directory u) (direction u)
  let N (u : Unit) (z : Z u) := n u z.1.val.instanceIndex
  have hn (u : Unit) (i : X u) : 2 ≤ n u i := q.cutoff_ge.trans i.property
  let pick (z : Sigma Z) : FourierMaskInput extra D :=
    ⟨⟨N z.1 z.2, z.2.input (hd z.1) big⟩, z.2.1.val.instanceIndex.property, rfl, rfl⟩
  let header (u : Unit) (z : Z u) := send (z.descriptor D)
  let rank (u : Unit) (z : Z u) := z.rank (hd u)
  let x (u : Unit) (z : Z u) := z.current (hd u)
  let y (u : Unit) (z : Z u) := z.after (hd u)
  have native := fourierNativeFromMasks p extra D tick room ht hs mask
  have inner : EffectiveBoundedTask.Family (fun u z => tick (N u z)) (fun u z => room (N u z))
      (fun u z => .fork (header u z) (batchCloth (N u) (rank u) (x u) z))
      (fun u => batchCloth (N u) (rank u) (y u)) := by
    apply EffectiveBoundedTask.Family.joint (I := Z)
    apply (native.on pick).conform (fun _ => rfl) (fun _ => rfl)
    · intro z
      exact congrArg (Tree.fork (header z.1 z.2)) (PermutationBatch.input_beads z.2 (hd z.1) big)
    · intro z
      exact PermutationBatch.move_beads z.2 (hd z.1) big
  obtain ⟨K, hK⟩ := PermutationBatch.descriptor_size (n ()) (directory ()) (direction ()) (hn ()) D
  have raw := fromNativeBatchFamily N
    (fun u z => hn u z.1.val.instanceIndex) rank header (fun _ => K) (fun _ => hK)
    x y (fun u z => tick (N u z)) (fun u z => room (N u z)) inner
  have placed : PlacedBatchFamily n directory direction (fun _ => D) hd
      (fun _ => q.arena) (fun _ n => tick n + n) :=
    raw.mono (fun _ _ => le_rfl) (fun u z => by
      change max (room (N u z)) (N u z) ≤ rawArena room (N u z)
      unfold rawArena
      omega)
  have fits (u : Unit) (i : X u) : n u i ≤ q.arena (n u i) := q.inputFits _
  have linear (u : Unit) (i : X u) : n u i ≤ q.rowTick (n u i) :=
    (fits u i).trans (q.parkFits _)
  have rows := effectivePermutationFromPlacedBatchesAt n directory direction
    (fun _ => D) (Computable.const D) hd hn (fun _ i => (big i).fits)
    (fun _ => q.arena) (fun _ => q.rowTick) (fun _ n => tick n + n)
    fits linear (fun _ => 1) (fun _ i => by
      have pay : fourierRowClock tick room i.val.width ≤ q.rowTick i.val.width :=
        (le_max_right ..).trans (le_max_right ..)
      simp only [Nat.one_mul]
      exact (Nat.le_add_left ..).trans (pay.trans (Nat.le_succ _))) placed
  obtain ⟨result, runs, accurate⟩ := rows
  obtain ⟨c, _, _, _, h⟩ := runs
  exact ⟨result (), (h ()).2.task, accurate ()⟩

#print axioms fourierRowsFromMasks

open CRTStream Benes.PackedBatchHeader SynchronizedPermutationBudget PhysicalWalsh.GatherProgram in
/-- Both permutation networks share the arena. The CRT clock is based on
the actual grouped-site mask and the two position calls. -/
private theorem emittedPermutationKernels (p : InterchangeProgram) (K : ℕ) :
    let tick := crtBatchClock p
    let perm := fourierBatchClock p
    let room := permutationArena p
    ∃ D extra, K ≤ extra ∧ (∀ k ≥ extra, BoxPasses k D 2) ∧
      (∀ n ≥ rawCutoff extra, max (p.time (addressBits n)) (CRTBudget.volume n) ≤ tick n) ∧
      (∀ n ≥ rawCutoff extra, max (p.space (addressBits n)) (CRTBudget.volume n) ≤ room n) ∧
      (∀ inv, CRTPlacedMask extra inv tick room) ∧
      (∀ n ≥ rawCutoff extra, max (p.time (addressBits n)) (nativeVolume (addressBits n)) ≤ perm n) ∧
      (∀ n ≥ rawCutoff extra, max (p.space (addressBits n)) (nativeVolume (addressBits n)) ≤ room n) ∧
      FourierPlacedMask extra D perm room := by
  intro tick perm room
  choose crtCut crtRun using p.crtMasksOnSites
  obtain ⟨D, mask⟩ := p.fourierMasksOnInputs
  obtain ⟨L, box⟩ := eventually_atTop.mp (eventually_box_passes D 2)
  let extra := max K (max L (max (crtCut false) (crtCut true)))
  have hcut (inv) : crtCut inv ≤ extra := by
    have h : max (crtCut false) (crtCut true) ≤ extra := (le_max_right ..).trans (le_max_right ..)
    cases inv
    · exact (le_max_left ..).trans h
    · exact (le_max_right ..).trans h
  refine ⟨D, extra, le_max_left .., fun k hk => box k ((le_max_left ..).trans ((le_max_right ..).trans hk)),
    (fun _ _ => le_max_left ..), ?_, ?_, (fun _ _ => le_max_left ..), (fun _ _ => le_max_left ..), ?_⟩
  · intro n _
    exact max_le ((le_max_left ..).trans (le_max_left ..))
      ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))
  · intro inv
    unfold CRTPlacedMask
    let I := {x : Site 0 inv // rawCutoff extra ≤ x.n}
    have good (i : I) : crtCut inv ≤ i.val.k := by
      have bound := widthGuard_addressBits i.property
      change 1024 + (CoprimeBox.eventually_valid.choose + extra) ≤ i.val.k at bound
      exact (hcut inv).trans (by omega)
    exact (crtRun inv (fun i : I => i.val) good).mono
      (fun _ => le_max_right ..) (fun _ => (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  · unfold FourierPlacedMask
    let pick (z : FourierMaskInput extra D) := z.val.2
    have task := mask pick (fun z => (z.property.2.2).ge)
    apply task.mono
    · intro z
      change p.fourierMaskClock z.val.2.1.k ≤ perm z.val.1
      rw [z.property.2.1]
      exact le_max_right ..
    · intro z
      change p.fourierMaskArena z.val.2.1.k ≤ room z.val.1
      rw [z.property.2.1]
      exact (le_max_left ..).trans (le_max_right ..)

#print axioms emittedPermutationKernels

/-- Feed the controlled masks through the emitted CRT directory and reuse
their certified width budgets for chronological Fourier permutation rows. -/
theorem routedPermutationPasses (p : InterchangeProgram) (K : ℕ) :
    let crt := crtSweepClock (crtBatchClock p)
    let room := permutationArena p
    let row := fourierRowClock (fourierBatchClock p) room
    ∃ extra ≥ K,
      (∀ inv, CRTDirectionTask (rawParameters extra crt row room) inv) ∧
      (∀ dir, RowTaskAt (rawParameters extra crt row room) dir .permutation) := by
  intro crt room row
  let tick := crtBatchClock p
  let perm := fourierBatchClock p
  obtain ⟨F, forward⟩ := crtDirectionFromMasks p false
  obtain ⟨B, reverse⟩ := crtDirectionFromMasks p true
  obtain ⟨D, extra, wide, big, ht, hs, mask, hp, hr, fourierMask⟩ :=
    emittedPermutationKernels p (max K (max F B))
  have core : max F B ≤ extra := (le_max_right ..).trans wide
  have ready : ∀ i : LargeInput (rawCutoff extra),
      SynchronizedPermutationBudget.BoxPasses (addressBits i.val.width) D 2 := by
    intro i
    apply big
    have bound := widthGuard_addressBits i.property
    change 1024 + (CoprimeBox.eventually_valid.choose + extra) ≤ addressBits i.val.width at bound
    omega
  refine ⟨extra, (le_max_left ..).trans wide, ?_,
    fourierRowsFromMasks p extra D crt perm room hp hr ready fourierMask⟩
  intro inv
  cases inv
  · exact forward extra ((le_max_left ..).trans core) tick row room ht hs (mask false)
  · exact reverse extra ((le_max_right ..).trans core) tick row room ht hs (mask true)

#print axioms routedPermutationPasses

theorem widenRow (extra : ℕ) (crt perm row room room' : ℕ → ℕ)
    (hr : ∀ n, perm n ≤ row n) (hs : ∀ n, room n ≤ room' n) (dir : Bool) (kind : Kind)
    (p : RowTaskAt (rawParameters extra crt perm room) dir kind) :
    RowTaskAt (rawParameters extra crt row room') dir kind := by
  obtain ⟨y, task, hy⟩ := p
  refine ⟨y, task.mono ?_ ?_, hy⟩
  · intro e
    have ha (n : ℕ) : rawArena room n ≤ rawArena room' n :=
      Nat.add_le_add_right (Nat.add_le_add_right (hs n) n) n
    exact max_le_max (ha _) (max_le_max le_rfl (hr _))
  · intro e
    exact Nat.add_le_add_right (Nat.add_le_add_right (hs _) _) _

private theorem rawArena_max (u v : ℕ → ℕ) (n : ℕ) :
    rawArena (fun i => max (u i) (v i)) n = max (rawArena u n) (rawArena v n) := by
  change max (u n) (v n) + n + n = max (u n + n + n) (v n + n + n)
  rcases le_total (u n) (v n) with h | h
  · rw [max_eq_right h, max_eq_right (Nat.add_le_add_right (Nat.add_le_add_right h n) n)]
  · rw [max_eq_left h, max_eq_left (Nat.add_le_add_right (Nat.add_le_add_right h n) n)]

/-- Assemble the dispatcher rates from the checked permutation schedules and
the Walsh row's own measured resource functions. -/
theorem combinedRawRates (p : InterchangeProgram) (extra : ℕ) (tick room : ℕ → ℕ)
    {C S : ℝ} (hC : 0 < C) (hS : 0 ≤ S)
    (htick : ∀ᶠ n in atTop, (tick n : ℝ) ≤ sharpTime C n)
    (hspace : ∀ᶠ n in atTop, (rawArena room n : ℝ) ≤
      S * n * (sampleLogWidth n : ℝ) ^ (1/6 : ℝ)) :
    let crt := crtSweepClock (crtBatchClock p)
    let base := permutationArena p
    RawRates (rawParameters extra crt
      (fun n => max (fourierRowClock (fourierBatchClock p) base n) (tick n))
      (fun n => max (base n) (room n))) := by
  intro crt base
  let room' n := max (base n) (room n)
  let row n := max (fourierRowClock (fourierBatchClock p) base n) (tick n)
  let q := rawParameters extra crt row room'
  obtain ⟨T, hT, hperm⟩ := permutationClocks_sharp p
  obtain ⟨B, hB, hbase⟩ := permutationRawArena_space p
  let K := max B S
  have hK : 0 ≤ K := hS.trans (le_max_right ..)
  have arena : ∀ᶠ n in atTop, (q.arena n : ℝ) ≤
      K * n * (sampleLogWidth n : ℝ) ^ (1/6 : ℝ) := by
    filter_upwards [hbase, hspace] with n hb hs
    change (rawArena (fun i => max (base i) (room i)) n : ℝ) ≤ _
    rw [rawArena_max, Nat.cast_max, max_le_iff]
    exact ⟨hb.trans (by gcongr; exact le_max_left ..), hs.trans (by gcongr; exact le_max_right ..)⟩
  obtain ⟨U, hU, hroom⟩ := sharpBound_of_sampleSpace q.arena hK arena
  let D := max T (max C U)
  have hTD : T ≤ D := le_max_left ..
  have hCD : C ≤ D := (le_max_left ..).trans (le_max_right ..)
  have hUD : U ≤ D := (le_max_right ..).trans (le_max_right ..)
  have bound : ∀ᶠ n in atTop, (q.crtTick n : ℝ) ≤ sharpTime D n ∧
      (q.rowTick n : ℝ) ≤ sharpTime D n ∧ (q.arena n : ℝ) ≤ sharpTime D n := by
    filter_upwards [hperm, htick, hroom, eventually_ge_atTop (1 : ℕ),
      sharpLogWidth_tendsto.eventually_ge_atTop 1] with n hp ht hr hn hx
    obtain ⟨hcrt, hfourier, _, hphase, _⟩ := hp
    have htimeT := sharpTime_le_of_const_le hT.le hTD hn hx
    have htimeC := sharpTime_le_of_const_le hC.le hCD hn hx
    have ha := hr.trans (sharpTime_le_of_const_le hU.le hUD hn hx)
    refine ⟨hcrt.trans htimeT, ?_, ha⟩
    change ((max (q.arena n) (max (phaseClock n)
      (max (fourierRowClock (fourierBatchClock p) base n) (tick n))) : ℕ) : ℝ) ≤ _
    push_cast only [Nat.cast_max]
    exact max_le ha (max_le (hphase.trans htimeT) (max_le (hfourier.trans htimeT) (ht.trans htimeC)))
  exact ⟨⟨D, hT.trans_le hTD, bound.mono (fun _ h => h.1), bound.mono (fun _ h => h.2.1),
    bound.mono (fun _ h => h.2.2)⟩, ⟨K, hK, arena⟩⟩

#print axioms combinedRawRates

section WalshDispatch

open PhysicalWalsh PhysicalWalsh.GatherProgram Matrix SynchronizedLayers.ScheduleProgram FixedLayerTickets

abbrev WalshInputAt (q : RawParameters) (dir : Bool) := RowInputAt q dir .walsh

abbrev walshWidth {q : RawParameters} {dir : Bool} (e : WalshInputAt q dir) :=
  e.val.instanceIndex.val.width

noncomputable def walshRowBits {q : RawParameters} {dir : Bool} (e : WalshInputAt q dir) :
    Finset (Fin (addressBits (walshWidth e))) :=
  walshBits (q.directory e.val.instanceIndex) dir e.val.position.val e.val.position.isLt

/-- The grouped executor takes the packet after the selected fields have
been gathered, with its width and selected-bit count. Its error is measured
against the exact low-field transform on that same packet. -/
structure WalshGroupedRun (q : RawParameters) (dir : Bool) (tick room : ℕ → ℕ) where
  result : (e : WalshInputAt q dir) → Array (walshWidth e)
  task : BoundedTask (fun e => tick (walshWidth e)) (fun e => room (walshWidth e))
    (fun e =>
      let k := addressBits (walshWidth e)
      let bits := walshRowBits e
      send ((tally k, tally bits.card),
        Pieces.words (2^k) (lift (gatherInput (gatherPerm bits) e.val.payload))))
    (fun e => send (Odd.words (result e)))
  error : ∀ e,
    let k := addressBits (walshWidth e)
    let bits := walshRowBits e
    ‖recordArray (ι := Fin (2^k)) e.val.payload‖ ≤ (2 : ℝ)^(13*k) →
    ‖recordArray (ι := Fin (2^k)) (result e) - WithLp.toLp 2
      (BoxFin.flatWalsh (FlatWalshWindow.bits k bits.card 0 (by
        simpa using bits.card_le_univ)) *ᵥ
        (fun j => value k (gatherInput (gatherPerm bits) e.val.payload j)))‖ ≤
      1 / (2 : ℝ)^(50*k)

/-- Run the grouped arithmetic between the two native permutations and
enter the dispatcher with its original ticket and array framing. -/
private theorem WalshGroupedRun.rowTask (p : InterchangeProgram) (dir : Bool)
    {extra : ℕ} {crt tick room : ℕ → ℕ} :
    let q := rawParameters extra crt (walshFramedClock p tick) (walshFramedRoom p room)
    WalshGroupedRun q dir tick room → RowTaskAt q dir .walsh := by
  intro q g
  let E := WalshInputAt q dir
  let n (e : E) := walshWidth e
  let k (e : E) := addressBits (n e)
  let bits (e : E) := walshRowBits e
  let x (e : E) := e.val.payload
  let y (e : E) : Array (n e) := g.result e ∘ BoxFin.bitAddress (gatherPerm (bits e))
  have norm (e : E) : ‖recordArray (ι := Fin (2^k e)) (x e)‖ ≤ (2 : ℝ)^(13*k e) := by
    let v := q.directory e.val.instanceIndex
    let _ := BoxFin.modulus_neZero v
    exact ((ProductRecovery.pull (index v)).norm_map (recordArray (x e))).symm.le.trans e.val.inRange
  have gather := gatheredTaskAt k bits x g.result
    (fun j => p.time j + Odd.volume j) (fun j => p.space j + Odd.volume j)
    (fun e => tick (n e)) (fun e => room (n e))
    (fun e => q.address_ge e.val.instanceIndex) p.positionTask g.task
  have tag (e : E) :
      ((directedPlan (dir, tally (k e)))[e.val.position.val]'(e.val.position.isLt)).2.1 =
        kindCode .walsh := by
    have opcode : (FixedLayerTickets.header ((dir, tally (k e)), tally e.val.position.val)).1 =
        kindCode .walsh := e.property
    exact (congrArg Prod.fst (FixedLayerTickets.header_at (dir, tally (k e)) e.val.position)).symm.trans opcode
  obtain ⟨row, correct⟩ := walshRowBranchWithBudgets n
    (fun e => e.val.position.val) (fun _ => dir)
    (fun e => q.cutoff_ge.trans e.val.instanceIndex.property)
    (fun e => q.directory e.val.instanceIndex) (fun e => q.box_ge e.val.instanceIndex)
    (fun e => e.val.position.isLt) tag x y _ _ gather
    (fun e => gatheredRowAccuracy (bits e) (x e) (g.result e) (g.error e (norm e)))
  refine ⟨y, ?_, correct⟩
  have timeFits (e : E) : walshFramedClock p tick (n e) ≤ q.rowTick (n e) :=
    (le_max_right ..).trans (le_max_right ..)
  have spaceFits (e : E) : walshFramedRoom p room (n e) ≤ q.arena (n e) :=
    (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  apply (row.mono timeFits spaceFits).conform (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl)
  intro e
  change Tree.fork (send _) (framed (x e)) =
    Tree.fork (send (e.val.ticket _ _ _)) (framed (x e))
  exact congrArg (fun t : Ticket => Tree.fork (send t) (framed (x e)))
    (FixedLayerTickets.header_at _ e.val.position).symm

#print axioms WalshGroupedRun.rowTask

/-- Use a joint index for the piece command. The command itself only sees the
width, selector count, and gathered packet, not the dispatcher direction. -/
abbrev WalshRoot (extra : ℕ) (crt : ℕ → ℕ) :=
  (dir : Bool) × WalshInputAt (rawParameters extra crt (fun _ => 0) (fun _ => 0)) dir

noncomputable abbrev WalshRoot.width {extra : ℕ} {crt : ℕ → ℕ}
    (z : WalshRoot extra crt) : ℕ := walshWidth z.2

noncomputable def WalshRoot.selector {extra : ℕ} {crt : ℕ → ℕ}
    (z : WalshRoot extra crt) : Fin (addressBits z.width + 1) :=
  ⟨(walshRowBits z.2).card, Nat.lt_succ_of_le (by simpa using (walshRowBits z.2).card_le_univ)⟩

noncomputable def WalshRoot.gathered {extra : ℕ} {crt : ℕ → ℕ}
    (z : WalshRoot extra crt) : ℕ → Record (addressBits z.width) :=
  lift (gatherInput (gatherPerm (walshRowBits z.2)) z.2.val.payload)

theorem WalshRoot.padding {padFrom extra : ℕ} {crt : ℕ → ℕ}
    (pad : ∀ k ≥ padFrom, ∀ a s, 1 < a + 1 → s ≤ k / 2 →
      PaddingHeader.extra (a + 1) (walshBatchWidth k) k s ≤ 2 ^ k)
    (large : padFrom ≤ extra) (z : WalshRoot extra crt) :
    PaddingHeader.extra (walshArity (addressBits z.width)) (walshBatchWidth (addressBits z.width))
      (addressBits z.width) z.selector.val ≤ 2 ^ addressBits z.width := by
  let q := rawParameters extra crt (fun _ => 0) (fun _ => 0)
  let e := z.2.val
  let k := addressBits z.width
  have hk : 2 ≤ k := (by decide : 2 ≤ 1024).trans (q.address_ge e.instanceIndex)
  have hcut : 1024 + (CoprimeBox.eventually_valid.choose + extra) ≤ k :=
    widthGuard_addressBits e.instanceIndex.property
  have hk' : padFrom ≤ k := by omega
  have hs : z.selector.val ≤ k / 2 :=
    walshBits_card_le_half (q.directory e.instanceIndex) hk z.1 e.position.val e.position.isLt
  have hA := walshArity_ge_two k
  simpa only [Nat.sub_add_cancel (show 1 ≤ walshArity k by omega)] using
    (pad k hk' (walshArity k - 1) z.selector.val (by omega) hs)

/-- `WalshRoot` packet data at the node-input ABI.  `kRoot` is the
address width, `sRoot` the selector value, `xRoot` the gathered packet. -/
noncomputable abbrev kRoot {extra : ℕ} {crt : ℕ → ℕ} (z : WalshRoot extra crt) : ℕ :=
  addressBits z.width

noncomputable abbrev sRoot {extra : ℕ} {crt : ℕ → ℕ} (z : WalshRoot extra crt) : ℕ :=
  z.selector.val

/-- One emitted piece command and the certificates needed by the grouped
wrapper. The resource bounds are for the pieces, not the whole sweep. -/
structure WalshPieceEmission (p : InterchangeProgram) (extra : ℕ) (crt : ℕ → ℕ) where
  contract : WalshPieceStepContract (fun z : WalshRoot extra crt => addressBits z.width)
    (fun z => z.selector.val) WalshRoot.gathered
  padC : ℕ
  padDeg : ℕ
  repairC : ℕ
  repairDeg : ℕ
  stackPow : ℕ
  K_c : ℕ
  K_a : ℕ
  clockAt : (v : ℕ) → Fin (addressBits v + 1) → ℕ → ℕ
  arena : (v : ℕ) → Fin (addressBits v + 1) → ℕ
  hc : ∀ z j, contract.clockAt z j ≤ clockAt z.width z.selector j
  ha : ∀ z, contract.arena z ≤ arena z.width z.selector
  hclock : ∀ᶠ v : ℕ in atTop, ∀ t j,
    clockAt v t j ≤ K_c * walshGroupedTick p padC padDeg repairC repairDeg stackPow v
  harena : ∀ᶠ v : ℕ in atTop, ∀ t,
    arena v t ≤ K_a * walshGroupedRoom p padC padDeg repairC repairDeg stackPow v
  error : ∀ z : WalshRoot extra crt,
      let k := addressBits z.width
      let bits := walshRowBits z.2
      ‖recordArray (ι := Fin (2^k)) z.2.val.payload‖ ≤ (2 : ℝ)^(13*k) →
      ‖recordArray (ι := Fin (2^k)) (contract.result z) - WithLp.toLp 2
        (BoxFin.flatWalsh (FlatWalshWindow.bits k bits.card 0 (by
          simpa using bits.card_le_univ)) *ᵥ
          (fun j => value k (gatherInput (gatherPerm bits) z.2.val.payload j)))‖ ≤
          1 / (2 : ℝ)^(50*k)

/-- Install one joint piece execution in the grouped interface for each
orientation. The returned clocks and arenas include the outer wrapper. -/
theorem installGroupedRun (p : InterchangeProgram) {extra : ℕ} {crt : ℕ → ℕ}
    (occ : ∀ z : WalshRoot extra crt,
      PaddingHeader.extra (walshArity (addressBits z.width)) (walshBatchWidth (addressBits z.width))
        (addressBits z.width) z.selector.val ≤ 2 ^ addressBits z.width)
    (em : WalshPieceEmission p extra crt) :
    ∃ tick room : ℕ → ℕ,
      (∀ dir, Nonempty (WalshGroupedRun
        (rawParameters extra crt (walshFramedClock p tick) (walshFramedRoom p room)) dir tick room)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (tick n : ℝ) ≤ sharpTime C n) ∧
      ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ n in atTop,
        (room n : ℝ) ≤ S * n * (sampleLogWidth n : ℝ) ^ (1/6 : ℝ) := by
  obtain ⟨tick, room, task, rates⟩ := emittedWalshGroupedTask_widthBudget p
    WalshRoot.width WalshRoot.selector WalshRoot.gathered occ em.contract
    em.padC em.padDeg em.repairC em.repairDeg em.stackPow em.K_c em.K_a
    em.clockAt em.arena em.hc em.ha em.hclock em.harena
  refine ⟨tick, room, ?_, rates⟩
  intro dir
  let q := rawParameters extra crt (walshFramedClock p tick) (walshFramedRoom p room)
  let root (e : WalshInputAt q dir) : WalshRoot extra crt := ⟨dir, e⟩
  exact ⟨⟨fun e => em.contract.result (root e), task.on root, fun e => em.error (root e)⟩⟩

#print axioms installGroupedRun
end WalshDispatch
end AdaptiveTape.MultiplierWorkDraft
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
