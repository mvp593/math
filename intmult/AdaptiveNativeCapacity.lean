/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeClockPower
import AdaptiveNativeGateAbsorb
import AdaptiveNativeLargeVolume

namespace AdaptiveTape.NativeLiveFrame
open Filter NativeLarge InterchangeFrameExec InterchangePivotHeader NativeShiftGuard
open NativeShiftFigure NativeRectFromDyadic
noncomputable section
variable {parameter cutoff : ℕ}

theorem width_eventually (hpar : 40000 ≤ parameter) :
    ∀ᶠ n in atTop, Width parameter n := by
  filter_upwards [gate_absorb_nat (parameter_gate_budget parameter hpar) (eventual_hcut hpar),
    stageReserve_add_interchangeArity_add_stageReserve_le_half_eventually hpar] with n h k
  unfold Width
  exact (Nat.add_le_add k h).trans (by omega)

structure Ready (cutoff parameter : ℕ) : Prop where
  large : 40000 ≤ parameter
  gate : shiftGateCutoff parameter ≤ cutoff
  room : ∀ i : WidePacket cutoff, Width parameter i.1.n

theorem ready_eventually (hpar : 40000 ≤ parameter) :
    ∀ᶠ cutoff in atTop, Ready cutoff parameter := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (width_eventually hpar)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop (shiftGateCutoff parameter)] with k hk hg
  exact ⟨hpar,hg,fun i => hn i.1.n (hk.trans i.2.le)⟩

def Ready.clock (H : Ready cutoff parameter) : Clock cutoff parameter where
  gate := H.gate
  large := H.large
  coeff := powerCoeff parameter (fun i => capacity (interchangeArity parameter i.1.n))
  count := fun i => powerCoeff_shifts _ i
  figure := by
    let C := fun i : WidePacket cutoff => capacity (interchangeArity parameter i.1.n)
    rw [show (fun i => dyadicClocks (powerCoeff parameter C i)) = C from funext (powerCoeff_clocks C)]
    exact capacity_mint H.large H.room
  pos := fun i => by rw [powerCoeff_clocks]; exact capacity_pos _
  bits := Or.inr ⟨fun i => by rw [powerCoeff_stride]; exact capacity_header H.large _, H.room⟩

theorem Ready.clock_C (H : Ready cutoff parameter) (i : WidePacket cutoff) :
    H.clock.radices.C i = capacity (interchangeArity parameter i.1.n) :=
  powerCoeff_clocks (parameter := parameter) (fun j => capacity (interchangeArity parameter j.1.n)) i

#print axioms width_eventually
#print axioms ready_eventually
#print axioms Ready.clock
#print axioms Ready.clock_C
end
end AdaptiveTape.NativeLiveFrame
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
