/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintResidue
import AdaptiveNativeAstraFourierSweep

/-! Explicit command for the physical response, taking the *actual*
routed query bank (including q=0), not a list of permuted shift inputs. -/
namespace AdaptiveTape.NativeSite.AstraMint.BankCall
open OAI.Computability.IntegerMultiplication Code Bits Carry
open OAI.Computability.NearSquareRoot Space
open NativeLiveFrame.Radices NativeFourier
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 512
variable (a : BankCall)

def routed : BankCall := {a with x := a.B.queryBank a.length a.x a.q.val}

def reply := a.B.answer a.length a.x a.s.val a.q.val

theorem answer_coeff (B : NativeFourier.Batch) {n p : ℕ} [Fact p.Prime] (h : B.N = n)
    (x : Fin n → ZMod p) (s q : ℕ) :
    B.push h (fun i => Pencil.coeff (B.pencil p i) 0 s q (B.pull h (B.queryBank h x q) i)) =
      B.answer h x s q := by
  unfold Batch.answer
  congr 1
  funext i
  erw [B.queryBank_pull h x q i,B.response_eq h s q x i]

theorem reply_eq : a.routed.result = a.reply :=
  answer_coeff a.B a.length a.x a.s.val a.q.val

theorem answer_task : Fast (fun a : BankCall => a.B.R) n
    (fun a => (a.header,residueBuffer (a.B.queryBank a.length a.x a.q.val)))
    (fun a => residueBuffer (a.B.answer a.length a.x a.s.val a.q.val)) := by
  have h : Fast (fun a : BankCall => a.B.R) n (fun a => (a.header,residueBuffer a.routed.x))
      (fun a => residueBuffer a.routed.result) := action.on routed
  exact h.eq (fun a => congrArg residueBuffer a.reply_eq)

#print axioms answer_task
end
end AdaptiveTape.NativeSite.AstraMint.BankCall
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
