/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintBank
import AdaptiveNativeStageResidue

/-! The exact packet-facing canonical-word ABI for one coefficient on all
numbered shifts, in physical bank order at both ends. -/
namespace AdaptiveTape.NativeSite.AstraMint.BankCall
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
open NativeLiveFrame.Radices NativeFourier
noncomputable section
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 512

def header (a : BankCall) : Ticket :=
  (((binary a.B.P,binary a.B.S),tally a.p,tally a.B.m),tally a.s.val,tally a.q.val)

def cost (e : ℕ) (a : BankCall) := (a.n+1)*(a.B.R+1)^e

theorem residue_task : ∃ e, BoundedTask (cost e) (cost e)
    (fun a => send (a.header,residueBuffer a.x))
    (fun a => send (residueBuffer (a.B.push a.length (fun i =>
      Pencil.coeff (a.B.pencil a.p i) 0 a.s.val a.q.val (a.B.pull a.length a.x i))))) :=
  BankCall.action

#print axioms residue_task
end
end AdaptiveTape.NativeSite.AstraMint.BankCall
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
