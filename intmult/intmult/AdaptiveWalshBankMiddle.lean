/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankChart
import AdaptiveWalshBankStreams
import AdaptiveWalshStrokePeakReady

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint
open WalshGeneratedPhysical VisitSplice VisitSplice.Root.BankAgenda.Scale
noncomputable section
set_option maxHeartbeats 370000
variable {p : Parent} {M N D ε : ℝ} (w : Wiring p) (x : p.Bank)

theorem clear_middle (f : RepairCaps p ε) (s : Streams p M N ε D) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hp : Small (w.forecast x)) (hx : Small x) (hpx : Peak (w.forecast x) M) (hxx : Peak x N)
    (h : Pending D ε (circuit w x).middle) : Cleared D ε (circuit w x).middle := by
  change Pending D ε (w.firstPair x ++ back w x) at h
  obtain ⟨front, rear⟩ := h.split
  unfold Wiring.firstPair pairJobs at front
  unfold back serialJobs at rear
  have px := clear_serial w.d.px .checkPX (formed (w.forecast x)) (by positivity) f.nonneg s.first
    (formed_relative f.log hm hpx hp) front.split.1
  have xs := clear_serial w.d.x .checkX (formed x) (by positivity) f.nonneg s.second
    (formed_relative f.log hn hxx hx) front.split.2
  have hu := checked_within f.log w.d.px .checkPX (w.forecast x) hp (serial_jobs _ _ _ px.close)
  have hv := checked_within f.log w.d.x .checkX x hx (serial_jobs _ _ _ xs.close)
  have fit := input_relative f hp hx hu hv hm hn hpx hxx
  have z := clear_serial w.d.z .inverseZ (raised (w.solve x false)) s.nn f.nonneg s.third
    (fit false) rear.split.1
  have fz := clear_serial w.d.fz .inverseFZ (raised (w.solve x true)) s.nn f.nonneg s.third
    (fit true) rear.split.2
  exact (px.append xs).append (z.append fz)

theorem middle_relative (f : RepairCaps p ε) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hp : Small (w.forecast x)) (hx : Small x) (hpx : Peak (w.forecast x) M) (hxx : Peak x N)
    (h : Job.Close ε (circuit w x).middle) :
    Peak (circuit w x).z (legAt p ε M N) ∧ Peak (circuit w x).fz (legAt p ε M N) := by
  have e := middle_error f w x hp hx h
  exact ⟨leg_relative hm hn hpx hxx false (fun a b => (e a b).1),
    leg_relative hm hn hpx hxx true (fun a b => (e a b).2)⟩

#print axioms clear_middle
#print axioms middle_relative
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
