/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePacketStep
import AdaptiveNativeShiftEntry
import AdaptiveNativeMakeSpectral
import AdaptiveNativeCapacity
import AdaptiveNativeProjected
import AdaptiveNativeAstraFourierPlan
import AdaptiveNativeThinCommands
import AdaptiveNativeThinComplete
import AdaptiveNativePencilExact

namespace AdaptiveTape.MultiplierWorkDraft

open Filter
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
private abbrev NativePacketStep := AdaptiveTape.InterchangeNativePacketStep.Step

/-- Conditional form of `emitNativeStep`: given upstream packet-step data
(a compiled frame's fields plus an `AdaptiveStepRates` certificate with
the cutoff/call/work/cells/stack identifications), the native packet step
exists. Constructing such data unconditionally at the concrete datum
remains the downstream `PacketStepData` wiring. -/
private theorem emitNativeStep_of_packetData
    (h : AdaptiveTape.InterchangeNativePacketStep.PacketStepData) :
    Nonempty NativePacketStep :=
  AdaptiveTape.InterchangeNativePacketStep.step_of_main_upstream h

/-- Consume the physical forward split, interleaved repair and its actual
call ledger. This path is upstream of the sharp recurrence and does not
import the downstream wrappers in `AdaptiveNativeReserve`. -/
private theorem emitNativeStep_of_live {cutoff parameter : ℕ}
    {G : AdaptiveTape.InterchangeNativeFrame.NativeGeometry cutoff parameter}
    (E : AdaptiveTape.NativeLiveFrame.Entry G) (r : E.Repair)
    (M : AdaptiveTape.InterchangeNativeFrame.NativeFrame.MainSlotCertificate (E.frame r)) :
    Nonempty NativePacketStep :=
  emitNativeStep_of_packetData (E.packetData r M)

#print axioms emitNativeStep_of_live

private theorem emitNativeStep_of_repair
    (h : ∃ (cutoff parameter : ℕ) (D : AdaptiveTape.NativeLiveFrame.Radices cutoff parameter),
      AdaptiveTape.InterchangeStepLedger.adaptiveCutoffAt parameter ≤ cutoff + 1 ∧
      ∃ r : D.entry.Repair, Nonempty (D.Charge r)) : Nonempty NativePacketStep := by
  obtain ⟨_,_,D,cut,r,⟨ch⟩⟩ := h
  obtain ⟨M⟩ := D.certificate r cut ch
  exact emitNativeStep_of_live D.entry r M

#print axioms emitNativeStep_of_repair

private theorem emitNativeStep_of_clock
    (h : ∃ (cutoff parameter : ℕ) (c : AdaptiveTape.NativeLiveFrame.Clock cutoff parameter)
      (r : c.radices.entry.MarkedRepair),
      Nonempty (c.radices.Charge (c.radices.entry.closeMarked r))) : Nonempty NativePacketStep := by
  obtain ⟨cutoff,parameter,c,r,ch⟩ := h
  exact emitNativeStep_of_repair ⟨cutoff,parameter,c.radices,
    (AdaptiveTape.NativeShiftGuard.adaptiveCutoffAt_le_shiftGateCutoff_succ parameter).trans
      (Nat.succ_le_succ c.gate),c.radices.entry.closeMarked r,ch⟩

#print axioms emitNativeStep_of_clock

private theorem emitNativeStep_of_loaded
    (h : ∃ (cutoff parameter : ℕ) (c : AdaptiveTape.NativeLiveFrame.Clock cutoff parameter)
      (r : c.radices.Loaded), Nonempty (c.radices.Measured r)) : Nonempty NativePacketStep := by
  obtain ⟨cutoff,parameter,c,r,⟨hr⟩⟩ := h
  exact emitNativeStep_of_clock ⟨cutoff,parameter,c,c.radices.restore r,
    c.radices.charge_loaded r hr⟩

#print axioms emitNativeStep_of_loaded

private theorem emitNativeStep_of_interleave
    (h : ∃ (cutoff parameter : ℕ) (c : AdaptiveTape.NativeLiveFrame.Clock cutoff parameter)
      (r : c.radices.Interleave), Nonempty (c.radices.Measured r)) : Nonempty NativePacketStep := by
  obtain ⟨cutoff,parameter,c,r,⟨hr⟩⟩ := h
  exact emitNativeStep_of_loaded ⟨cutoff,parameter,c,c.radices.loaded r,
    c.radices.measured_loaded r hr⟩

#print axioms emitNativeStep_of_interleave

private theorem emitNativeStep_of_field
    (h : ∃ (cutoff parameter : ℕ) (c : AdaptiveTape.NativeLiveFrame.Clock cutoff parameter)
      (r : c.radices.FieldStage),
      Nonempty (AdaptiveTape.NativeLiveFrame.Radices.FieldMeter r parameter)) :
    Nonempty NativePacketStep := by
  obtain ⟨cutoff,parameter,c,r,⟨hr⟩⟩ := h
  exact emitNativeStep_of_interleave ⟨cutoff,parameter,c,c.radices.joinField r,
    c.radices.field_meter r hr⟩

#print axioms emitNativeStep_of_field

private theorem emitNativeStep_of_quartet
    (h : ∃ (cutoff parameter : ℕ) (c : AdaptiveTape.NativeLiveFrame.Clock cutoff parameter)
      (B : AdaptiveTape.NativeLiveFrame.Radices.Quartet (cutoff := cutoff))
      (r : c.radices.BeforeRepair B),
      c.radices.Repairable AdaptiveTape.NativeLabelWire.Repair.Data.exponent B ∧
      Nonempty (AdaptiveTape.NativeLiveFrame.Radices.FieldMeter r parameter)) :
    Nonempty NativePacketStep := by
  obtain ⟨cutoff,parameter,c,B,r,hs,⟨hr⟩⟩ := h
  obtain ⟨s,hfield⟩ := c.radices.finish_repair hs r hr
  exact emitNativeStep_of_field ⟨cutoff,parameter,c,s,hfield⟩

#print axioms emitNativeStep_of_quartet

private theorem emitNativeStep_of_passes
    (h : ∃ (cutoff parameter : ℕ) (c : AdaptiveTape.NativeLiveFrame.Clock cutoff parameter)
      (a : AdaptiveTape.NativeLiveFrame.Radices.RunData c.radices), a.Passes) :
    Nonempty NativePacketStep := by
  obtain ⟨cutoff,parameter,c,a,p⟩ := h
  obtain ⟨r,hr⟩ := a.before p
  exact emitNativeStep_of_quartet ⟨cutoff,parameter,c,a.b,r,a.valid,hr⟩

#print axioms emitNativeStep_of_passes

open AdaptiveTape.NativeLiveFrame.Radices in
private theorem emitNativeStep_of_values
    (h : ∃ (cutoff parameter : ℕ) (c : AdaptiveTape.NativeLiveFrame.Clock cutoff parameter)
      (v : (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) → Values c i)
      (hs : ∀ i, Values.Reads (v i)), (Values.measured v hs).Passes) :
    Nonempty NativePacketStep := by
  obtain ⟨cutoff,parameter,c,v,hs,p⟩ := h
  exact emitNativeStep_of_passes ⟨cutoff,parameter,c,Values.measured v hs,p⟩

#print axioms emitNativeStep_of_values

open AdaptiveTape.NativeLiveFrame AdaptiveTape.NativeLiveFrame.Radices in
private theorem emitNativeStep_of_capacity
    (h : ∀ᶠ parameter : ℕ in atTop, ∀ᶠ cutoff : ℕ in atTop, ∀ H : Ready cutoff parameter,
      ∃ (v : (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) → Values H.clock i)
        (hs : ∀ i, Values.Reads (v i)), (Values.measured v hs).Passes) :
    Nonempty NativePacketStep := by
  obtain ⟨parameter,hp,hpar⟩ := (h.and (eventually_ge_atTop 40000)).exists
  obtain ⟨cutoff,hc,H⟩ := (hp.and (ready_eventually hpar)).exists
  obtain ⟨v,hs,passes⟩ := hc H
  exact emitNativeStep_of_values ⟨cutoff,parameter,H.clock,v,hs,passes⟩

#print axioms emitNativeStep_of_capacity

/- Projection of the solved corrections is necessary: the off-exceptional
entries of the extension lift need not themselves belong to the base field. -/
open AdaptiveTape.NativeLiveFrame AdaptiveTape.NativeLiveFrame.Radices in
private theorem emitNativeStep_of_projected
    (h : ∀ᶠ parameter : ℕ in atTop, ∀ᶠ cutoff : ℕ in atTop, ∀ H : Ready cutoff parameter,
      ∃ (v : (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) → Values H.clock i)
        (hs : ∀ i, Values.ProjectedReads (v i)), (Values.projectedRun v hs).Passes) :
    Nonempty NativePacketStep := by
  obtain ⟨parameter,hp,hpar⟩ := (h.and (eventually_ge_atTop 40000)).exists
  obtain ⟨cutoff,hc,H⟩ := (hp.and (ready_eventually hpar)).exists
  obtain ⟨v,hs,passes⟩ := hc H
  exact emitNativeStep_of_passes ⟨cutoff,parameter,H.clock,Values.projectedRun v hs,passes⟩

#print axioms emitNativeStep_of_projected

/- The six banks are generated by the compiled predictor and the retraction
of the actual searched odd-field presentation. Only the ordinal geometry
and the metered executions remain as inputs. -/
open AdaptiveTape.NativeLiveFrame AdaptiveTape.NativeFourier in
private theorem emitNativeStep_of_plan
    (h : ∀ᶠ parameter : ℕ in atTop, ∀ᶠ cutoff : ℕ in atTop, ∀ H : Ready cutoff parameter,
      ∃ l : (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) → Plan H.clock i,
        (Plan.run l).Passes) : Nonempty NativePacketStep := by
  apply emitNativeStep_of_projected
  exact h.mono fun _ hp => hp.mono fun _ hc H => by
    obtain ⟨l,passes⟩ := hc H
    exact ⟨fun i => (l i).values,fun i => (l i).projected,passes⟩

#print axioms emitNativeStep_of_plan

open AdaptiveTape.NativeLiveFrame AdaptiveTape.NativeFourier in
private theorem emitNativeStep_of_physical
    (h : ∀ᶠ parameter : ℕ in atTop, ∀ᶠ cutoff : ℕ in atTop, ∀ H : Ready cutoff parameter,
      (physicalRun H).Passes) : Nonempty NativePacketStep := by
  apply emitNativeStep_of_plan
  exact h.mono fun _ hp => hp.mono fun _ hc H => ⟨physicalPlan H,hc H⟩

#print axioms emitNativeStep_of_physical

open AdaptiveTape.NativeLiveFrame AdaptiveTape.NativeFourier in
private theorem emitNativeStep_of_operators
    (h : ∀ᶠ parameter : ℕ in atTop, ∀ᶠ cutoff : ℕ in atTop, ∀ H : Ready cutoff parameter,
      Plan.Predicts (physicalPlan H) ∧ Plan.Solves (physicalPlan H)) : Nonempty NativePacketStep := by
  apply emitNativeStep_of_physical
  exact h.mono fun _ hp => hp.mono fun _ hc H => Plan.passes _ (hc H).1 (hc H).2

#print axioms emitNativeStep_of_operators

open AdaptiveTape.NativeLiveFrame AdaptiveTape.NativeFourier in
private theorem emitNativeStep_of_commands
    (h : ∀ᶠ parameter : ℕ in atTop, ∀ᶠ cutoff : ℕ in atTop, ∀ H : Ready cutoff parameter,
      Plan.RunsSweep (physicalPlan H) ∧ Plan.RunsRepair (physicalPlan H)) : Nonempty NativePacketStep := by
  apply emitNativeStep_of_operators
  exact h.mono fun _ hp => hp.mono fun _ hc H =>
    ⟨Plan.predicts_of_sweep _ (hc H).1,Plan.solves_of_repair _ (hc H).2 (physical_prime H)⟩

#print axioms emitNativeStep_of_commands

open AdaptiveTape.NativeLiveFrame AdaptiveTape.NativeFourier in
private theorem emitNativeStep_of_visits
    (pred : ∀ᶠ parameter : ℕ in atTop, ∀ᶠ cutoff : ℕ in atTop, ∀ H : Ready cutoff parameter,
      Plan.RunsSweep (physicalPlan H))
    (localRuns : ThinRun.Locals) (visits : ∀ b, Nonempty (ThinRun.Script b)) :
    Nonempty NativePacketStep := by
  apply emitNativeStep_of_commands
  filter_upwards [pred,ThinRun.repair localRuns visits] with parameter hp hr
  filter_upwards [hp,hr] with cutoff p r H
  exact ⟨p H,r H⟩

#print axioms emitNativeStep_of_visits

open AdaptiveTape.NativeLiveFrame AdaptiveTape.NativeFourier in
private theorem emitNativeStep_of_controls
    (pred : ∀ᶠ parameter : ℕ in atTop, ∀ᶠ cutoff : ℕ in atTop, ∀ H : Ready cutoff parameter,
      Plan.RunsSweep (physicalPlan H))
    (localRuns : ThinRun.Locals) (controls : ∀ b, ThinRun.Event.Controls b) :
    Nonempty NativePacketStep :=
  emitNativeStep_of_visits pred localRuns (fun b => ThinRun.Event.run (controls b))

#print axioms emitNativeStep_of_controls

open AdaptiveTape.NativeLiveFrame AdaptiveTape.NativeFourier in
private theorem emitNativeStep_of_local
    (pred : ∀ᶠ parameter : ℕ in atTop, ∀ᶠ cutoff : ℕ in atTop, ∀ H : Ready cutoff parameter,
      Plan.RunsSweep (physicalPlan H)) (localRuns : ThinRun.Locals) : Nonempty NativePacketStep :=
  emitNativeStep_of_controls pred localRuns ThinRun.Event.controls

#print axioms emitNativeStep_of_local

open AdaptiveTape.NativeFourier AdaptiveTape.NativeSite.AstraMint ThinRun in
private theorem emitNativeStep_of_stages (s : Stages)
    (enter : Fast Case.R Case.N Case.source (fun v => v.beginLoop false))
    (leave : Fast Case.R Case.N (fun v => v.endLoop true) Case.target) : Nonempty NativePacketStep :=
  emitNativeStep_of_local s.sweep (localParts enter leave)

#print axioms emitNativeStep_of_stages

open AdaptiveTape.NativeFourier in
theorem emitNativeStep_of_predictor (s : Stages) : Nonempty AdaptiveTape.InterchangeNativePacketStep.Step :=
  emitNativeStep_of_stages s ThinRun.enter ThinRun.leave

#print axioms emitNativeStep_of_predictor
end AdaptiveTape.MultiplierWorkDraft
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
