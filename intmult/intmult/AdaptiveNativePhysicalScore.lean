/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintPhysical
import AdaptiveNativeThinRecoverPass
import AdaptiveNativeAstraFourierSignBank
import AdaptiveNativeThinExecute

namespace AdaptiveTape.NativeFourier
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec
open NativeSite.AstraMint NativeSite.AstraMint.ReadyMint Filter
open OAI.Computability.NearSquareRoot InterchangeROMBinary
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

/-- One uniform command on the actual stage inputs. Its trace is the list
of calls made by that command, including repetitions. -/
def Plays {cutoff parameter : ℕ} (H : Ready cutoff parameter) (e : ℕ) :=
  ∃ t : Score.Stroke (score H) → List Packet,
    (score H).Rows (budget parameter e) t ∧ (score H).Tariff parameter t

def Stages := ∃ e, ∀ᶠ parameter : ℕ in atTop, ∀ᶠ cutoff : ℕ in atTop,
  ∀ H : Ready cutoff parameter, Plays H e

theorem Stages.sweep (h : Stages) :
    ∀ᶠ parameter : ℕ in atTop, ∀ᶠ cutoff : ℕ in atTop, ∀ H : Ready cutoff parameter,
      Plan.RunsSweep (physicalPlan H) := by
  obtain ⟨e,h⟩ := h
  obtain ⟨a,f⟩ := ReadyMint.physical
  filter_upwards [h,eventually_ge_atTop (a+e)] with parameter g hp
  filter_upwards [g] with cutoff k H
  obtain ⟨t,r,p⟩ := k H
  exact f e H hp t r p

namespace ThinRun

theorem middle : Fast Case.R Case.N (fun v => v.endLoop false) (fun v => v.beginLoop true) :=
  RecoverPass.recover_pass Mask.ctx_fits Mask.signs

theorem localParts (a : Fast Case.R Case.N Case.source (fun v => v.beginLoop false))
    (z : Fast Case.R Case.N (fun v => v.endLoop true) Case.target) : Locals :=
  ⟨a,middle,z⟩

#print axioms Stages.sweep
#print axioms localParts
end ThinRun
end
end AdaptiveTape.NativeFourier
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
