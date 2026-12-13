/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintAnswer
import AdaptiveNativeAstraPivotRoll

/-! Exact links to the compressed label script. The local command acts
on arbitrary banks, including preprocessed rows, not just a full input. -/
namespace AdaptiveTape.NativeSite.AstraMint
open NativeFourier NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 512

namespace BankCall
variable (a : BankCall)

theorem on_clock (i : Fin a.B.R) (u : Fin (a.B.pencil a.p i).layout.pre) (v : Fin a.B.S) :
    AstraPivot.Clock.row (a.B.pencil a.p i) u v (a.B.pull a.length a.result i) =
      AstraPivot.Clock.coeff (a.B.pencil a.p i) a.s.val a.q.val
        (AstraPivot.Clock.row (a.B.pencil a.p i) u v (a.B.pull a.length a.x i)) := by
  have hs : a.s.val < (a.B.pencil a.p i).tree.stageLen :=
    a.s.isLt.trans_eq (a.B.stages_eq a.p i)
  unfold result
  erw [a.B.pull_push]
  exact AstraPivot.Clock.coeff_eq _ _ hs _ _ _ a.q.isLt _

theorem pivot_task : ∃ e, BoundedTask (cost e) (cost e)
    (fun a => send (a.header,residueBuffer a.x)) (fun a => send (residueBuffer a.result)) :=
  residue_task
end BankCall

theorem tick_pivot {B : NativeFourier.Batch} {n p k : ℕ} [Fact p.Prime]
    (M : AstraPivot.Grouping B p k) (hp : 2 < p) (hn : B.N = n)
    (s : Fin B.stages) (x : Fin n → ZMod p) :
    B.push hn (fun i => AstraPivot.step (B.pencil p i) M.W hp (AstraPivot.Grouping.extend M.head)
      (B.pull hn x i) s.val) = B.tick hn x s.val := by
  apply B.ext_block hn
  intro i r
  unfold Batch.block
  have hs : s.val < (B.pencil p i).tree.stageLen := s.isLt.trans_eq (B.stages_eq p i)
  erw [B.pull_push,B.pull_tick,AstraPivot.step_eq _ _ _ _ _ hs]

#print axioms BankCall.on_clock
#print axioms BankCall.pivot_task
#print axioms tick_pivot
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
