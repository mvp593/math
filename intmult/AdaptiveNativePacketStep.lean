/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterchangeStepLedger
import AdaptivePacketNative
import AdaptivePacketDirect
import OAI.Computability.NearSquareRoot.CRTControlledReserveCompiler
import OAI.Computability.NearSquareRoot.InterchangeROMBinaryInterface

/-!
# Upstream packet step: `NativePacketStep` + `nativeStep_of_main`, de-cycled

**NEW MODULE (exclusive writer).** This file extracts, upstream of
`AdaptiveInterchangeWorkDraft`, the two declarations whose current
placement causes the FrameExec→WorkDraft import cycle:

* `AdaptiveTape.InterchangeNativePacketStep.Step` — a field-for-field,
  verbatim copy of the *private* `NativePacketStep`
  (`AdaptiveInterchangeWorkDraft.lean:1457`, namespace
  `AdaptiveTape.MultiplierWorkDraft`), re-homed in a fresh namespace.
  The three quantitative vocabulary functions are redefined with
  *identical bodies* (`packetVolume`, `packetLogWidth`, `packetScale`;
  cf. WorkDraft:30 and :1251–1253), so every field type below is
  definitionally equal to the corresponding `NativePacketStep` field.
* `AdaptiveTape.InterchangeNativePacketStep.step_of_main_upstream` —
  the upstream analogue of `NativeFrame.nativeStep_of_main`
  (`AdaptiveNativeReserve.lean:470`), i.e. the proof that assembles
  `Nonempty NativePacketStep` from a compiled physical frame plus a
  sharp ledger-rates certificate. That proof is short (one constructor
  application plus four transports along a call-list equality); what
  is *downstream* about it is only its inputs:
  `F.compiled : CompiledWideFrame` (FrameExec, which imports
  WorkDraft) and `(F.ledgerOfMain M).rates : AdaptiveStepRates`
  (StepLedger, already upstream) with
  `ledgerOfMain_calls : F.compiled.calls p = rates.calls p`
  (Reserve:447, via `compileWideFrame_calls_eq_ledger`).

## What `nativeStep_of_main` actually needs (field audit)

Reading `AdaptiveNativeReserve.nativeStep_of_main` (L470–488) and
`ledgerOfMain` (L361–445): the constructor consumes exactly

1. from the **compiled frame** (`CompiledWideFrame`, FrameExec:575):
   `cutoff`, `body`, `calls`, `work`, `cells`, `stack`, and the
   `run` BoundedFits certificate — nothing else (no stage lists, no
   `WideStageData`, no geometry/front/pivot/dest specs of
   `NativeFrame`, AdaptiveNativeFrame:188);
2. from the **certificate** (`MainSlotCertificate`, Reserve:325):
   *only through `ledgerOfMain`*, namely the resulting
   `AdaptiveStepRates` scalars (`descent/excess/growth/ordinary` +
   nonnegativity) and its five quantitative fields
   (`smaller/drop/charge/inflate/prices`), plus the call-list
   identification `compiled.calls p = rates.calls p` and the
   definitional identification of `work/cells/stack` (in
   `ledgerOfMain` they are *set* to `F.compiled.work` etc., so
   `ledgerOfMain_prices` needs no rewrite; here that identification
   is carried as explicit fields `rates_work/cells/stack`).

Hence the minimal upstream hypothesis bundle is `PacketStepData`
below: the physical fields of (1) with the exact `run` signature of
`NativePacketStep`/`CompiledWideFrame`, an `AdaptiveStepRates`
(StepLedger — already in the low closure: it imports only
`AdaptivePacketDirect`, `AdaptiveSharperLedger`, `AdaptiveWidth`,
`InterchangeAdaptiveTemplate`, *not* WorkDraft), and the three
identifications of (2). The theorem `step_of_main_upstream` then
reproduces `nativeStep_of_main`'s proof verbatim in shape.

## Import closure / cycle breaking

Imports are only `AdaptiveInterchangeStepLedger` and
`AdaptivePacketNative` (the former supplies `AdaptiveStepRates` and
the packet vocabulary; the latter supplies `AdaptivePacketNative.input/
output` used in `run`). Neither imports `AdaptiveInterchangeWorkDraft`;
in particular this file does **not** import `AdaptiveInterchangeFrameExec`
(which imports WorkDraft at its line 2) — that is the edge that made
`NativePacketStep` unreferenceable upstream. Once WorkDraft imports
this module, FrameExec's downstream consumers
(`NativeFrame.compiled`, `ledgerOfMain`, `nativeStep_of_main`) can be
re-pointed at `Step`/`step_of_main_upstream` with no field changes,
and `emitNativeStep` itself becomes a three-line application (see the
module-end comment).

## What deliberately stays downstream

`NativePacketStep.compile` (WorkDraft:1498) is *not* reproduced here:
it consumes `PacketFrames.fromNative/sharpClock/sharpArena`, which are
defined in WorkDraft itself. It needs no change once `Step` replaces
the private `NativePacketStep` in WorkDraft, because its proof only
projects the fields copied below (`cutoff/body/calls/work/cells/stack/
smaller/run/descent_pos/excess_nonneg/growth_nonneg/ordinary_nonneg/
drop/charge/inflate/prices`), all of which keep their names and types.
Likewise no concrete `PacketStepData` is constructed here: producing
one unconditionally (a concrete compiled frame at a concrete datum
plus its `MainSlotCertificate`, transported to `AdaptiveStepRates`)
is the remaining `FrameDatumProd` content. This file proves only the
assembly `PacketStepData → Nonempty Step`.
-/

namespace AdaptiveTape.InterchangeNativePacketStep

open Filter
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space Controlled Controlled.Reflections
open InterchangeROMBinary

noncomputable section

/-! ## Packet vocabulary (identical bodies to WorkDraft's, hence defeq) -/

/-- Packet volume, verbatim body of WorkDraft's private
`packetVolume` abbrev (WorkDraft:30) and of
`InterchangeStepLedger.packetVolume`. -/
abbrev packetVolume := AdaptivePacketDirect.volume

/-- Log-width rank, verbatim body of WorkDraft's `packetLogWidth`
(WorkDraft:1251) and of `InterchangeStepLedger.packetLogWidth`. -/
noncomputable def packetLogWidth (p : Packet) : ℝ := max 1 (Real.log (2 + p.n))

/-- Width-normalized packet scale, verbatim body of WorkDraft's private
`packetScale` (WorkDraft:1253) and of `InterchangeStepLedger.packetScale`. -/
noncomputable def packetScale (p : Packet) : ℝ :=
  (packetVolume p : ℝ) * Real.sqrt (2 + p.n)

/-! ## `Step`: the upstream `NativePacketStep` -/

/-- **Upstream `NativePacketStep`** (WorkDraft:1457–1489), field-for-field
verbatim, with this file's defeq-identical `packetVolume`/`packetLogWidth`/
`packetScale`. This is the structure `emitNativeStep` must produce once
WorkDraft aliases its private `NativePacketStep` to this `Step`. -/
structure Step where
  cutoff : ℕ
  body : Cmd
  calls : Packet → List Packet
  work : Packet → ℕ
  cells : Packet → ℕ
  stack : Packet → ℕ
  smaller : ∀ p, cutoff < p.n → ∀ q ∈ calls p, q.n < p.n
  run : ∀ p, cutoff < p.n → ∀ parent env (time data depth : Packet → ℕ),
    (∀ q ∈ calls p, ∀ d b, DeckCap b d →
      BoundedFits (parent :: env) parent (pile 0 q.input d) (pile 0 q.output d)
        (time q) (b + data q) (depth q)) →
    ∀ deck base, DeckCap base deck →
      BoundedFits (parent :: env) body
        (pile 0 (AdaptivePacketNative.input p) deck)
        (pile 0 (AdaptivePacketNative.output p) deck) (work p + ((calls p).map time).sum)
        (base + (cells p + InterchangeSpace.childPeak data (calls p)))
        (stack p + InterchangeSpace.childPeak depth (calls p))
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
    ordinary * (packetVolume p : ℝ) * Real.exp ((1/24:ℝ)*packetLogWidth p)

/-! ## `PacketStepData`: the minimal frame+cert bundle `nativeStep_of_main` needs -/

/-- The exact hypothesis bundle consumed by `nativeStep_of_main`
(AdaptiveNativeReserve:470), stated in upstream vocabulary only:

* `body/calls/work/cells/stack/run` are the `CompiledWideFrame` fields
  (FrameExec:575) with the `NativePacketStep.run` signature — in the
  downstream assembly these come from `F.compiled = compileWideFrame
  F.base`, here they are fields;
* `rates` is the `AdaptiveStepRates` produced downstream by
  `(F.ledgerOfMain M).rates` (StepLedger:36); its scalars and five
  quantitative fields are exactly what `nativeStep_of_main` projects;
* `rates_cutoff`, `rates_calls` are the cutoff and call-list
  identifications (`ledgerOfMain_calls`, Reserve:447) needed to
  transport `smaller/drop/charge/inflate` from `rates.calls` to
  `calls`;
* `rates_work/cells/stack` are the identifications that in
  `ledgerOfMain` hold definitionally (`work := F.compiled.work`, …)
  and are needed to transport `prices`.

No `NativeFrame`, `WideStageData`, `MainSlotCertificate`,
`FrameLedgerInputs`, or `CompiledWideFrame` appears — those are
precisely the downstream types this bundle replaces. -/
structure PacketStepData where
  cutoff : ℕ
  body : Cmd
  calls : Packet → List Packet
  work : Packet → ℕ
  cells : Packet → ℕ
  stack : Packet → ℕ
  run : ∀ p, cutoff < p.n → ∀ parent env (time data depth : Packet → ℕ),
    (∀ q ∈ calls p, ∀ d b, DeckCap b d →
      BoundedFits (parent :: env) parent (pile 0 q.input d) (pile 0 q.output d)
        (time q) (b + data q) (depth q)) →
    ∀ deck base, DeckCap base deck →
      BoundedFits (parent :: env) body
        (pile 0 (AdaptivePacketNative.input p) deck)
        (pile 0 (AdaptivePacketNative.output p) deck) (work p + ((calls p).map time).sum)
        (base + (cells p + InterchangeSpace.childPeak data (calls p)))
        (stack p + InterchangeSpace.childPeak depth (calls p))
  rates : AdaptiveTape.InterchangeStepLedger.AdaptiveStepRates
  rates_cutoff : rates.cutoff = cutoff
  rates_calls : ∀ p, cutoff < p.n → calls p = rates.calls p
  rates_work : ∀ p, rates.work p = work p
  rates_cells : ∀ p, rates.cells p = cells p
  rates_stack : ∀ p, rates.stack p = stack p

namespace PacketStepData

variable (d : PacketStepData)

/-- Assemble the upstream `Step` from the bundle. This is
`nativeStep_of_main`'s constructor application, with the four
transports along `rates_calls` (its `ledgerOfMain_calls`) and the
`prices` transport along `rates_work/cells/stack` (definitional in
`ledgerOfMain`, explicit here). The quantitative fields of
`AdaptiveStepRates` are stated with StepLedger's `packetLogWidth`/
`packetScale`/`packetVolume`, whose bodies are identical to the ones
above, so they apply to `Step`'s fields by definitional equality. -/
def toStep : Step where
  cutoff := d.cutoff
  body := d.body
  calls := d.calls
  work := d.work
  cells := d.cells
  stack := d.stack
  smaller := by
    intro p hp q hq
    rw [d.rates_calls p hp] at hq
    exact d.rates.smaller p (by rw [d.rates_cutoff]; exact hp) q hq
  run := d.run
  descent := d.rates.descent
  excess := d.rates.excess
  growth := d.rates.growth
  ordinary := d.rates.ordinary
  descent_pos := d.rates.descent_pos
  excess_nonneg := d.rates.excess_nonneg
  growth_nonneg := d.rates.growth_nonneg
  ordinary_nonneg := d.rates.ordinary_nonneg
  drop := by
    intro p hp q hq
    rw [d.rates_calls p hp] at hq
    exact d.rates.drop p (by rw [d.rates_cutoff]; exact hp) q hq
  charge := by
    intro p hp
    rw [d.rates_calls p hp]
    exact d.rates.charge p (by rw [d.rates_cutoff]; exact hp)
  inflate := by
    intro p hp q hq
    rw [d.rates_calls p hp] at hq
    exact d.rates.inflate p (by rw [d.rates_cutoff]; exact hp) q hq
  prices := by
    intro p hp
    have h := d.rates.prices p (by rw [d.rates_cutoff]; exact hp)
    rw [d.rates_work p, d.rates_cells p, d.rates_stack p] at h
    exact h

end PacketStepData

/-! ## The extracted `nativeStep_of_main` -/

/-- **Upstream `nativeStep_of_main`.** From a `PacketStepData` (a compiled
physical frame's fields plus a sharp `AdaptiveStepRates` certificate
identifying its call list and local costs), the upstream step exists.
This is the statement `emitNativeStep` needs; its proof is the
`nativeStep_of_main` constructor (Reserve:470–488) with downstream
inputs replaced by `PacketStepData` fields. -/
theorem step_of_main_upstream (d : PacketStepData) : Nonempty Step :=
  ⟨d.toStep⟩

/-- Datum form, mirroring `NativeFrame.nativeStep_of_main`'s
`(F) (M : MainSlotCertificate F)` two-argument shape: the physical
frame fields and the rates certificate are supplied separately and
bundled on the spot. -/
theorem step_of_main_upstream' (cutoff : ℕ) (body : Cmd)
    (calls : Packet → List Packet) (work cells stack : Packet → ℕ)
    (run : ∀ p, cutoff < p.n → ∀ parent env (time data depth : Packet → ℕ),
      (∀ q ∈ calls p, ∀ d b, DeckCap b d →
        BoundedFits (parent :: env) parent (pile 0 q.input d) (pile 0 q.output d)
          (time q) (b + data q) (depth q)) →
      ∀ deck base, DeckCap base deck →
        BoundedFits (parent :: env) body
          (pile 0 (AdaptivePacketNative.input p) deck)
          (pile 0 (AdaptivePacketNative.output p) deck)
          (work p + ((calls p).map time).sum)
          (base + (cells p + InterchangeSpace.childPeak data (calls p)))
          (stack p + InterchangeSpace.childPeak depth (calls p)))
    (rates : AdaptiveTape.InterchangeStepLedger.AdaptiveStepRates)
    (rates_cutoff : rates.cutoff = cutoff)
    (rates_calls : ∀ p, cutoff < p.n → calls p = rates.calls p)
    (rates_work : ∀ p, rates.work p = work p)
    (rates_cells : ∀ p, rates.cells p = cells p)
    (rates_stack : ∀ p, rates.stack p = stack p) :
    Nonempty Step :=
  step_of_main_upstream ⟨cutoff, body, calls, work, cells, stack, run, rates,
    rates_cutoff, rates_calls, rates_work, rates_cells, rates_stack⟩

/-! ## Upstream `compile` (field packaging only) -/

/-- Package an upstream `Step` back into the `PacketStepData` bundle
(the rates half is the `Step`'s own quantitative fields, read as an
`AdaptiveStepRates`; the identifications are definitional). This is
the upstream analogue of `NativePacketStep.compile`'s *packaging*
half; the `PacketFrames` recurrence half (`PacketFrames.fromNative`,
`sharpClock`, `sharpArena`) remains in WorkDraft, unchanged, and
applies to `Step` once WorkDraft aliases `NativePacketStep` to it,
since it only projects the fields above. -/
def Step.toPacketStepData (s : Step) : PacketStepData where
  cutoff := s.cutoff
  body := s.body
  calls := s.calls
  work := s.work
  cells := s.cells
  stack := s.stack
  run := s.run
  rates :=
    { cutoff := s.cutoff
      calls := s.calls
      work := s.work
      cells := s.cells
      stack := s.stack
      smaller := s.smaller
      descent := s.descent
      excess := s.excess
      growth := s.growth
      ordinary := s.ordinary
      descent_pos := s.descent_pos
      excess_nonneg := s.excess_nonneg
      growth_nonneg := s.growth_nonneg
      ordinary_nonneg := s.ordinary_nonneg
      drop := s.drop
      charge := s.charge
      inflate := s.inflate
      prices := s.prices }
  rates_cutoff := rfl
  rates_calls := fun _ _ => rfl
  rates_work := fun _ => rfl
  rates_cells := fun _ => rfl
  rates_stack := fun _ => rfl

end

end AdaptiveTape.InterchangeNativePacketStep

/-!
## Final wiring (NOT done in this file; no downstream file edited)

Once a `PacketStepData` is available unconditionally at the concrete
datum (`FrameDatumProd`), `AdaptiveInterchangeWorkDraft.emitNativeStep`
(WorkDraft:1491) becomes, after replacing its private `NativePacketStep`
structure (WorkDraft:1457) by an import + alias of the upstream `Step`
above (field names/types unchanged, so `NativePacketStep.compile` at
WorkDraft:1498 is untouched):

```lean
private theorem emitNativeStep : Nonempty NativePacketStep :=
  AdaptiveTape.InterchangeNativePacketStep.step_of_main_upstream
    FrameDatumProd.packetStepData
```

i.e. three lines: the alias makes `NativePacketStep` *be* `Step`, and
`step_of_main_upstream` supplies the `Nonempty`. Remaining downstream
work, outside this file: (1) construct `FrameDatumProd : PacketStepData`
unconditionally (compiled frame fields from `compileWideFrame` at a
concrete `WideStageData` datum + `(ledgerOfMain M).rates` +
`ledgerOfMain_calls`/`ledgerOfMain_prices` identifications — the only
genuinely remaining mathematical content); (2) add
`import AdaptiveNativePacketStep` to WorkDraft and delete its private
`NativePacketStep` block; (3) optionally re-point
`AdaptiveNativeReserve.nativeStep_of_main` at `step_of_main_upstream`
by exhibiting `F.compiled`+`F.ledgerOfMain M` as a `PacketStepData`
(rates identifications are `rfl` there). No `sorry` anywhere above.
-/
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
