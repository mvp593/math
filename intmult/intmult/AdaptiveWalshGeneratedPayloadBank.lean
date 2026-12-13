/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshGeneratedSchedule
import AdaptiveWalshPairedCheckBankPayloadDyn
import OAI.Computability.NearSquareRoot.BoundedProductRight

/-! # Generate the schedule and run the transposed paired bank -/
namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.FixedPoint
open TapeDeck

abbrev WalshGeneratedPayload := WalshPayloadRect × (Tally × Tally)

def walshGeneratedPayloadOutput (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (p : WalshGeneratedPayload) : List (List Dusk.Pair) :=
  walshPreparedBankOut k sign
    (walshPayloadBankSetup (p.1, walshRuntimeSchedule p.2))

def walshGeneratedScheduleTime (t : (Tally × Tally) → ℕ) (p : WalshGeneratedPayload) : ℕ :=
  size p.1.val + t p.2

def walshGeneratedScheduleSpace (t : (Tally × Tally) → ℕ) (p : WalshGeneratedPayload) : ℕ :=
  ((send p.2).count + t p.2) + (send p.1.val).count

/-- On a guarded payload rectangle and runtime tally pair, run the generated schedule and then the
charged transpose/bank. The schedule producer's time function is retained as an existential bound. -/
theorem walshGeneratedPayloadBank_bounded (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) :
    ∃ (t : Tally × Tally → ℕ) (C e : ℕ),
      Dom size t ∧
      BoundedTask
        (fun p : WalshGeneratedPayload =>
          walshGeneratedScheduleTime t p + (walshPayloadTransposeWork p.1 +
            walshPayloadBankRunWork k C e sign (p.1, walshRuntimeSchedule p.2)))
        (fun p => max (walshGeneratedScheduleSpace t p)
          (max (((send p.1.val).count + walshPayloadTransposeWork p.1) +
              (send (walshRuntimeSchedule p.2)).count)
            (size (walshPayloadBankSetup (p.1, walshRuntimeSchedule p.2)) +
              walshPayloadBankRunWork k C e sign (p.1, walshRuntimeSchedule p.2))))
        (fun p => send (p.1.val, p.2))
        (fun p => send (walshGeneratedPayloadOutput k sign p)) := by
  obtain ⟨t, htDom, ht⟩ := walshRuntimeSchedule_task
  obtain ⟨C,e,bank⟩ := walshPayloadBank_bounded k sign
  have sched0 := (BoundedTask.of_time ht).on
    (fun p : WalshGeneratedPayload => p.2)
  have sched := sched0.right (fun p : WalshGeneratedPayload => send p.1.val)
  have sched' : BoundedTask (walshGeneratedScheduleTime t) (walshGeneratedScheduleSpace t)
      (fun p => send (p.1.val, p.2))
      (fun p => send (p.1.val, walshRuntimeSchedule p.2)) :=
    sched.conform (fun _ => rfl) (fun _ => rfl) (fun p => (send_prod (p.1.val, p.2)).symm)
      (fun p => (send_prod (p.1.val, walshRuntimeSchedule p.2)).symm)
  exact ⟨t, C, e, htDom, sched'.compose (bank.on (fun p : WalshGeneratedPayload =>
    (p.1, walshRuntimeSchedule p.2)))⟩

#print axioms walshGeneratedPayloadBank_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
