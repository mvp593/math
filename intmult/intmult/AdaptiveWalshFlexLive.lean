/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexRates
import AdaptiveWalshFlexAgenda
import AdaptiveWalshBankStep

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint PhysicalWalsh Space
open WalshGeneratedPhysical Matrix GatherProgram MultiplierWorkDraft BankTask BankAgenda
open DigitPacking FixedCandidate Filter
noncomputable section
set_option maxHeartbeats 450000

def Live (d : Budget) (f : BranchRule) (extra : ℕ) (crt : ℕ → ℕ) :=
  Runs (fun z : WalshRoot extra crt => addressBits z.width) (fun z => z.selector.val)
    (stream f) (fun z => d.price z.width z.selector) (fun z => d.peak z.width z.selector)

theorem play (d : Budget) : ∃ k₀, ∀ {f : BranchRule} {ok : Node → Prop} {cmd : Cmd},
    Node.Step ok d.M d.D cmd → Terminal k₀ ok →
    ∀ {extra : ℕ} {crt : ℕ → ℕ}, k₀ ≤ extra →
    (∀ z : WalshRoot extra crt, Covers f ok (addressBits z.width) z.selector.val) →
    d.Live f extra crt := by
  obtain ⟨k₀,h⟩ := d.agendaTask
  refine ⟨k₀,?_⟩
  intro f ok cmd step term extra crt hk covered
  let I := WalshRoot extra crt
  let k (z : I) := addressBits z.width
  let s (z : I) := z.selector.val
  let J := (z : I) × Fin (exactSchedule (k z) (s z)).length
  have valid (z : I) (j : Fin (agenda (k z) (s z)).length) :
      Eligible k₀ ok ⟨k z,s z,stream f z,j⟩ :=
    ⟨hk.trans (large z).1,WalshRoot_selector_le_half z,(root z (covered z)).1 j⟩
  let contact : J → {o // Eligible k₀ ok o} := fun a =>
    ⟨exactOccurrence (k a.1) (s a.1) (stream f a.1) a.2,valid a.1 _⟩
  unfold Live BankTask.Runs
  refine ((h step term).on contact).conform ?_ ?_ ?_ ?_
  · intro a
    exact congrArg (fun j => d.time (k a.1) * guardedClock d.K (k a.1) (s a.1) j)
      (exactOccurrence_level _ _ (stream f a.1) a.2)
  · intro a; exact congrArg (d.room (k a.1) * ·) (guardedArena_walshRoot_eq_arena a.1).symm
  · intro a; exact exactOccurrence_input _ _ (stream f a.1) a.2
  · intro a; exact exactOccurrence_output _ _ (stream f a.1) a.2

#print axioms play
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
