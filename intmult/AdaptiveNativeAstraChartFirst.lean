/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartBanks

namespace AdaptiveTape.NativeAstraChart.Input
open OAI.Computability.IntegerMultiplication Code Bits Carry
open NativeLabelWire NativeTileInject NativeStrideGather NativeLiveFrame NativeMergeDims InterchangeFrameExec
open InterchangeStepLedger Layout NativeLiveFrame.Radices
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ}

variable (D : Radices cutoff parameter)

theorem fromFirst {D : Radices cutoff parameter} (T : Ticket.Family D)
    (b : Stock cutoff parameter TapeBuffer)
    (hk : ∀ i, ((T i).k.val + 1) = 1)
    (hx : ∀ i, b.get i = serialize (T i).x) :
    (D.metaStock.pair b).Acts (Ticket.input T) := by
  refine Stock.route _ _ (fun z => (z.1,tally 1,z.2)) (by fun_prop) (fun i => ?_)
  exact (congrArg (Prod.mk (D.context i)) (congrArg₂ Prod.mk (congrArg tally (hk i).symm) (hx i))).trans
    (Ticket.input_eq T i).symm

private theorem init_bits (j : StrideStage cutoff parameter) (k : Fin (m j)) :
    inject (bits (strideLabels j)) = serialize (initialTicket j k).x := (serialize_bits _).symm

private theorem init_all (J : WidePacket cutoff → StrideStage cutoff parameter)
    (k : (i : WidePacket cutoff) → Fin (m (J i))) :
    (fun i => inject (bits (strideLabels (J i)))) = fun i => serialize (initialTicket (J i) (k i)).x :=
  funext (fun _ => init_bits _ _)

private theorem getMk (X : WidePacket cutoff → TapeBuffer)
    (h : ∃ K, ∀ i, size (X i) ≤ K * Entry.scale parameter i 100000) :
    (⟨X,h⟩ : Stock cutoff parameter TapeBuffer).get = X := rfl

theorem base : D.xStock.get = D.initial := getMk (parameter := parameter) D.initial (by
  obtain ⟨K,h⟩ := D.input_paid; exact ⟨K,fun i => (Nat.le_add_left _ _).trans (h i)⟩)

theorem initial : D.initial = (fun i => inject (bits (strideLabels (D.job i)))) := rfl

theorem outputs (k : Slots D) : (fun i => serialize (initialTicket (D.job i) (k i)).x) =
    fun i => serialize (bitsTicket D k i).x := by unfold bitsTicket; rfl

theorem inputs (k : Slots D) : D.xStock.get = fun i => serialize (bitsTicket D k i).x :=
  (base D).trans ((initial D).trans ((init_all D.job k).trans (outputs D k)))

theorem issue_first : (D.metaStock.pair D.xStock).Acts (Ticket.input (bitsTicket D (first D))) :=
  fromFirst (bitsTicket D (first D)) D.xStock (fun _ => rfl) (congrFun (inputs D (first D)))

theorem query_first : (D.metaStock.pair D.xStock).Acts (Ticket.output (bitsTicket D (first D))) :=
  (issue_first D).thenDo (Ticket.acts _)

#print axioms query_first
end
end AdaptiveTape.NativeAstraChart.Input
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
