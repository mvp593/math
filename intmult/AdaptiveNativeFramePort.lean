/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFrame
import AdaptiveNativeFrameLedger
import AdaptiveNativePacketStep

/-!
# Direct port: `CompiledWideFrame` + `FrameLedgerInputs` → `PacketStepData`

This module imports *only* `AdaptiveNativeFrame`,
`AdaptiveNativeFrameLedger` and `AdaptiveNativePacketStep` (in particular
not `AdaptiveInterchangeWorkDraft`, and not `AdaptiveNativeReserve`, where
`NativeFrame.nativeStep_of_main` / `ledgerOfMain_calls` /
`ledgerOfMain_prices` live downstream).

Inspection of `nativeStep_of_main` (AdaptiveNativeReserve:505-525) shows its
constructor consumes exactly:

* the compiled frame `F.compiled : CompiledWideFrame F.cutoff`: `body`,
  `calls`, `work`, `cells`, `stack`, and the `run` certificate; and
* the rates `(F.ledgerOfMain M).rates : AdaptiveStepRates`, transported to
  `F.compiled.calls` along `ledgerOfMain_calls`:
  `F.compiled.calls p = (F.ledgerOfMain M).rates.calls p`
  (above the cutoff), with `work/cells/stack` identified definitionally
  because `ledgerOfMain` *sets* them to `F.compiled.work/cells/stack`
  (which is why `ledgerOfMain_prices` is just `(ledgerOfMain M).prices`).

`PacketStepData` (AdaptiveNativePacketStep) is precisely that bundle with
the identifications made explicit field-wise
(`rates_cutoff/rates_calls/rates_work/rates_cells/rates_stack`).
This file therefore proves the direct constructor for an *arbitrary*
compiled frame (not only `NativeFrame.compiled`): given any
`C : CompiledWideFrame cutoff` and any
`L : NativeLedger.FrameLedgerInputs` (which supplies `L.rates`), plus the
explicit identifications, it builds a `PacketStepData`, and hence a
`Nonempty InterchangeNativePacketStep.Step` via `step_of_main_upstream`.
The `prices` identification is proved as a standalone theorem
(`prices_ofCompiledRates`), mirroring `ledgerOfMain_prices`.

A second, specialised constructor derives the call identification from
`compileWideFrame_calls_eq_ledger` (AdaptiveNativeFrameLedger) for the
frame `compileWideFrame S` of an arbitrary `WideStageData S`, from the
same explicit field hypotheses that theorem takes (parameter, fragment,
reserve, reserve-parent, empty edge calls, and the five-stage main-call
decomposition), mirroring the arguments fed to it in `ledgerOfMain_calls`.
-/

namespace AdaptiveTape.InterchangeNativeFramePort

open Filter
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space Controlled Controlled.Reflections
open InterchangeROMBinary
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.NativeLedger

noncomputable section

/-! ## Rates projections are definitional in `FrameLedgerInputs.rates` -/

/-- `rates.cutoff` is definitionally the ledger-input cutoff. -/
theorem rates_cutoff_eq (L : NativeLedger.FrameLedgerInputs) :
    L.rates.cutoff = L.cutoff := rfl

/-- `rates.work` is definitionally the ledger-input work function. -/
theorem rates_work_eq (L : NativeLedger.FrameLedgerInputs) :
    L.rates.work = L.work := rfl

/-- `rates.cells` is definitionally the ledger-input cells function. -/
theorem rates_cells_eq (L : NativeLedger.FrameLedgerInputs) :
    L.rates.cells = L.cells := rfl

/-- `rates.stack` is definitionally the ledger-input stack function. -/
theorem rates_stack_eq (L : NativeLedger.FrameLedgerInputs) :
    L.rates.stack = L.stack := rfl

/-! ## The direct constructor -/

/-- **Direct `PacketStepData` constructor from a compiled frame and a
ledger.** Accepts an arbitrary `C : CompiledWideFrame cutoff` together
with `L : NativeLedger.FrameLedgerInputs` and the explicit
identifications that `nativeStep_of_main` obtains from
`ledgerOfMain_calls` (call list) and from the definitional settings in
`ledgerOfMain` (local costs):

* `hcutoff : L.cutoff = cutoff` — the ledger cutoff is the compiled
  frame's cutoff (this is `rates_cutoff` of `PacketStepData`, via the
  definitional `rates_cutoff_eq`);
* `hcalls` — compiled calls agree with ledger rates calls above the
  cutoff (the `ledgerOfMain_calls` identification);
* `hwork/hcells/hstack` — ledger local costs agree with the compiled
  frame's (definitional in `ledgerOfMain`, explicit here).

The physical fields (`body/calls/work/cells/stack/run`) are taken from
`C`; the rates are `L.rates`. -/
def packetStepDataOfCompiled {cutoff : ℕ} (C : CompiledWideFrame cutoff)
    (L : NativeLedger.FrameLedgerInputs)
    (hcutoff : L.cutoff = cutoff)
    (hcalls : ∀ p, cutoff < p.n → C.calls p = L.rates.calls p)
    (hwork : ∀ p, L.work p = C.work p)
    (hcells : ∀ p, L.cells p = C.cells p)
    (hstack : ∀ p, L.stack p = C.stack p) :
    AdaptiveTape.InterchangeNativePacketStep.PacketStepData where
  cutoff := cutoff
  body := C.body
  calls := C.calls
  work := C.work
  cells := C.cells
  stack := C.stack
  run := C.run
  rates := L.rates
  rates_cutoff := hcutoff
  rates_calls := hcalls
  rates_work := hwork
  rates_cells := hcells
  rates_stack := hstack

/-- **Prices match, `ledgerOfMain_prices` form.** Under the same explicit
local-cost identifications, the compiled frame's local costs satisfy the
ledger's ordinary-price bound. (`L.prices` is stated for `L.rates.work`
etc., which are definitionally `L.work` etc.; transport along
`hwork/hcells/hstack`.) -/
theorem prices_ofCompiledRates {cutoff : ℕ} (C : CompiledWideFrame cutoff)
    (L : NativeLedger.FrameLedgerInputs)
    (hcutoff : L.cutoff = cutoff)
    (hwork : ∀ p, L.work p = C.work p)
    (hcells : ∀ p, L.cells p = C.cells p)
    (hstack : ∀ p, L.stack p = C.stack p) (p : Packet) (hp : cutoff < p.n) :
    ((max (C.work p) (max (C.cells p) (C.stack p)) : ℕ) : ℝ) ≤
      L.rates.ordinary * (AdaptivePacketDirect.volume p : ℝ) *
        Real.exp ((1 / 24 : ℝ) *
          AdaptiveTape.InterchangeStepLedger.packetLogWidth p) := by
  have h := L.prices p (hcutoff.symm ▸ hp)
  rw [rates_work_eq, rates_cells_eq, rates_stack_eq, hwork p, hcells p, hstack p] at h
  exact h

/-- **Target connection:** an arbitrary compiled frame with a ledger and
the explicit identifications yields a native packet step. This is
`nativeStep_of_main` with `F.compiled` replaced by an arbitrary `C` and
`(F.ledgerOfMain M).rates` replaced by an arbitrary `L.rates`, assembled
through the upstream `step_of_main_upstream`. -/
theorem nonempty_step_ofCompiled {cutoff : ℕ} (C : CompiledWideFrame cutoff)
    (L : NativeLedger.FrameLedgerInputs)
    (hcutoff : L.cutoff = cutoff)
    (hcalls : ∀ p, cutoff < p.n → C.calls p = L.rates.calls p)
    (hwork : ∀ p, L.work p = C.work p)
    (hcells : ∀ p, L.cells p = C.cells p)
    (hstack : ∀ p, L.stack p = C.stack p) :
    Nonempty AdaptiveTape.InterchangeNativePacketStep.Step :=
  AdaptiveTape.InterchangeNativePacketStep.step_of_main_upstream
    (packetStepDataOfCompiled C L hcutoff hcalls hwork hcells hstack)

/-! ## Specialisation: calls derived from `compileWideFrame_calls_eq_ledger` -/

/-- Direct `PacketStepData` for `compileWideFrame S`, where the call
identification is the conclusion of `compileWideFrame_calls_eq_ledger`
(AdaptiveNativeFrameLedger) under its explicit field hypotheses (the
same arguments `ledgerOfMain_calls` supplies), and the local-cost
identifications are explicit. -/
def packetStepDataOfWideStage (S : WideStageData)
    (L : NativeLedger.FrameLedgerInputs)
    (hcutoff : L.cutoff = S.cutoff)
    (hwork : ∀ p, L.work p = (compileWideFrame S).work p)
    (hcells : ∀ p, L.cells p = (compileWideFrame S).cells p)
    (hstack : ∀ p, L.stack p = (compileWideFrame S).stack p)
    (hparameter : L.parameter = S.parameter)
    (hfragment : ∀ (p : Packet) (hp : S.cutoff < p.n),
      L.fragment p = S.fragment ⟨p, hp⟩)
    (hreserve : ∀ (p : Packet) (hp : S.cutoff < p.n),
      S.reserve ⟨p, hp⟩ = NativeLedger.frameReserve S.parameter p.n)
    (hparent : ∀ (p : Packet) (hp : S.cutoff < p.n),
      L.reserveParent p = mainRestored S.parameter p (S.fragment ⟨p, hp⟩)
        (S.reserve ⟨p, hp⟩) (S.fragmentFits ⟨p, hp⟩))
    (hedge : ∀ p, L.edgeCalls p = [])
    (hmain : ∀ (p : Packet) (hp : S.cutoff < p.n),
      L.mainCalls p = S.bankSplit.calls ⟨p, hp⟩ ++
        (S.sourceChart.calls ⟨p, hp⟩ ++ (S.predictorRepair.calls ⟨p, hp⟩ ++
          (S.pivotStage.calls ⟨p, hp⟩ ++ S.destChartRestore.calls ⟨p, hp⟩)))) :
    AdaptiveTape.InterchangeNativePacketStep.PacketStepData :=
  packetStepDataOfCompiled (compileWideFrame S) L hcutoff
    (fun p hp => compileWideFrame_calls_eq_ledger S L hparameter p hp
      (hfragment p hp) (hreserve p hp) (hparent p hp) (hedge p) (hmain p hp))
    hwork hcells hstack

/-- Native-step existence for `compileWideFrame S` with a ledger, in the
`ledgerOfMain_calls` form: the calls identification is proved by
`compileWideFrame_calls_eq_ledger`, not assumed. -/
theorem nonempty_step_ofWideStage (S : WideStageData)
    (L : NativeLedger.FrameLedgerInputs)
    (hcutoff : L.cutoff = S.cutoff)
    (hwork : ∀ p, L.work p = (compileWideFrame S).work p)
    (hcells : ∀ p, L.cells p = (compileWideFrame S).cells p)
    (hstack : ∀ p, L.stack p = (compileWideFrame S).stack p)
    (hparameter : L.parameter = S.parameter)
    (hfragment : ∀ (p : Packet) (hp : S.cutoff < p.n),
      L.fragment p = S.fragment ⟨p, hp⟩)
    (hreserve : ∀ (p : Packet) (hp : S.cutoff < p.n),
      S.reserve ⟨p, hp⟩ = NativeLedger.frameReserve S.parameter p.n)
    (hparent : ∀ (p : Packet) (hp : S.cutoff < p.n),
      L.reserveParent p = mainRestored S.parameter p (S.fragment ⟨p, hp⟩)
        (S.reserve ⟨p, hp⟩) (S.fragmentFits ⟨p, hp⟩))
    (hedge : ∀ p, L.edgeCalls p = [])
    (hmain : ∀ (p : Packet) (hp : S.cutoff < p.n),
      L.mainCalls p = S.bankSplit.calls ⟨p, hp⟩ ++
        (S.sourceChart.calls ⟨p, hp⟩ ++ (S.predictorRepair.calls ⟨p, hp⟩ ++
          (S.pivotStage.calls ⟨p, hp⟩ ++ S.destChartRestore.calls ⟨p, hp⟩)))) :
    Nonempty AdaptiveTape.InterchangeNativePacketStep.Step :=
  AdaptiveTape.InterchangeNativePacketStep.step_of_main_upstream
    (packetStepDataOfWideStage S L hcutoff hwork hcells hstack
      hparameter hfragment hreserve hparent hedge hmain)

/-- Thin `NativeFrame` corollary: `F.compiled` is an arbitrary compiled
frame, so the direct constructor applies to it verbatim (this is the
instantiation `nativeStep_of_main` uses, with the call/cost
identifications explicit instead of coming from a `MainSlotCertificate`
via `ledgerOfMain`). -/
theorem nonempty_step_ofNativeFrame
    (F : AdaptiveTape.InterchangeNativeFrame.NativeFrame)
    (L : NativeLedger.FrameLedgerInputs)
    (hcutoff : L.cutoff = F.cutoff)
    (hcalls : ∀ p, F.cutoff < p.n → F.compiled.calls p = L.rates.calls p)
    (hwork : ∀ p, L.work p = F.compiled.work p)
    (hcells : ∀ p, L.cells p = F.compiled.cells p)
    (hstack : ∀ p, L.stack p = F.compiled.stack p) :
    Nonempty AdaptiveTape.InterchangeNativePacketStep.Step :=
  nonempty_step_ofCompiled F.compiled L hcutoff hcalls hwork hcells hstack

end

end AdaptiveTape.InterchangeNativeFramePort

#print axioms AdaptiveTape.InterchangeNativeFramePort.packetStepDataOfCompiled
#print axioms AdaptiveTape.InterchangeNativeFramePort.prices_ofCompiledRates
#print axioms AdaptiveTape.InterchangeNativeFramePort.nonempty_step_ofCompiled
#print axioms AdaptiveTape.InterchangeNativeFramePort.packetStepDataOfWideStage
#print axioms AdaptiveTape.InterchangeNativeFramePort.nonempty_step_ofWideStage
#print axioms AdaptiveTape.InterchangeNativeFramePort.nonempty_step_ofNativeFrame
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
