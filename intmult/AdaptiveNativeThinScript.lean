/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinInterface

namespace AdaptiveTape.NativeFourier.ThinRun
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec InterchangeStepLedger
open NativeSite.AstraMint
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

structure Event (b : Bool) where
  cutoff : ℕ
  parameter : ℕ
  H : Ready cutoff parameter
  edge : Edge H b

variable {b : Bool}
namespace Event
variable (v : Event b)
abbrev c := atCase v.H v.edge.packet
abbrev R := v.c.R
abbrev N := v.c.N
def input := (v.edge.ticket,v.edge.input)
def output := v.edge.output
end Event

abbrev Command (b : Bool) := FrameStage (Event b) (fun v => send v.input) (fun v => send v.output)

/-- Single-visit obligations, with an exponent uniform in every arity and
packet. The real charge uses the thin volume saving, not the setup budget. -/
structure Script (b : Bool) where
  cmd : Command b
  short : ∀ v q, q ∈ cmd.calls v →
    q.n * interchangeArity v.parameter v.edge.packet.val.n ≤ v.edge.packet.val.n
  charge : ∃ K : ℝ, 1 ≤ K ∧ ∀ v,
    (v.c.batch.m : ℝ) * ((cmd.calls v).map (fun q => (packetVolume q : ℝ))).sum ≤
      K * (packetVolume v.edge.packet.val : ℝ)
  price : Cost Event.R Event.N (fun v : Event b =>
    100*(size v.edge.ticket + size v.edge.input + cmd.localCost v + 1) + 10 + size v.output)

variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)
abbrev visit (e : Edge H b) : Event b := ⟨cutoff,parameter,H,e⟩

namespace Script
variable (s : Script b)

def gate : Gate H b where
  cmd := s.cmd.cmd
  calls e := s.cmd.calls (visit H e)
  work e := s.cmd.work (visit H e)
  cells e := s.cmd.cells (visit H e)
  stack e := s.cmd.stack (visit H e)
  run e := s.cmd.run (visit H e)

theorem paid_of_bill {C d L : ℕ} (price : ∀ v : Event b,
    100*(size v.edge.ticket + size v.edge.input + s.cmd.localCost v + 1) + 10 + size v.output ≤
      C * bill Event.R Event.N d v)
    (major : ∀ i, ((B H i).m+1)*((B H i).N+1)*((B H i).R+1)^d ≤ L * Entry.allowance parameter i) :
    Paid (s.gate H) := by
  refine ⟨fun e q h => s.short (visit H e) q h,?_,?_⟩
  · obtain ⟨K,hK,h⟩ := s.charge
    exact ⟨K,hK,fun e => h (visit H e)⟩
  · refine ⟨C*L,fun e => ?_⟩
    have h : NativeAstraChart.OpenFold.bill (s.gate H) e + 10 + size e.output ≤
        C * (((B H e.packet).N+1)*((B H e.packet).R+1)^d) := price (visit H e)
    refine (Nat.mul_le_mul_left _ h).trans ?_
    rw [Nat.mul_left_comm,Nat.mul_assoc C L,← Nat.mul_assoc (B H e.packet).m]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans
      (major e.packet))

end Script
#print axioms Script.paid_of_bill
end
end AdaptiveTape.NativeFourier.ThinRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
