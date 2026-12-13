/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootRun
import AdaptiveWalshVisitLinkWords
import AdaptiveWalshEmittedSweep

namespace AdaptiveTape.SharedExecution.VisitSplice.Root
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
noncomputable section
set_option maxHeartbeats 1600000

/-- Transfer the single recursive command to every position of the exact sweep.
The trajectory, words and final result all refer to the same state stream. -/
theorem contract_of_funded (K : ℕ) : ∃ k₀ : ℕ, ∀ {I : Type} (k s : I → ℕ)
    (x : (i : I) → ℕ → Record (k i)) {ok : Node → Prop} {cmd : Cmd},
    Node.Step ok (Node.fundedM K) (Node.fundedD K) cmd → Terminal k₀ ok →
    ∀ d : (i : I) → AgendaTrajectoryData (k := k i) (σ := s i),
    (∀ i, (d i).x = x i) →
    (∀ i pos, Eligible k₀ ok ⟨k i,s i,(d i).state,pos⟩) →
    ∃ c : WalshPieceStepContract k s x,
      (∀ i j, c.clockAt i j = guardedClock K (k i) (s i) j) ∧
      (∀ i, c.arena i = arena (k i) (s i)) ∧
      ∀ i, c.result i = Odd.finish (s i)
        (fun j => (d i).state (agenda (k i) (s i)).length j.val) := by
  obtain ⟨k₀,h⟩ := funded_agenda K
  refine ⟨k₀,?_⟩
  intro I k s x ok cmd step term d hx hel
  let J := (i : I) × Fin (exactSchedule (k i) (s i)).length
  let o : J → {o // Eligible k₀ ok o} := fun z =>
    ⟨exactOccurrence (k z.1) (s z.1) (d z.1).state z.2,hel z.1 _⟩
  have run : BoundedTask
      (fun z : J => guardedClock K (k z.1) (s z.1) (((exactSchedule (k z.1) (s z.1)).get z.2).level))
      (fun z => arena (k z.1) (s z.1))
      (fun z => send (Header.wire (walshArity (k z.1)) ((exactSchedule (k z.1) (s z.1)).get z.2),
        words (span (k z.1) (s z.1)) ((d z.1).state z.2.val)))
      (fun z => send (Header.wire (walshArity (k z.1)) ((exactSchedule (k z.1) (s z.1)).get z.2),
        words (span (k z.1) (s z.1)) ((d z.1).state (z.2.val+1)))) := by
    refine ((h step term).on o).conform ?_ (fun _ => rfl) ?_ ?_
    · intro z; exact congrArg (guardedClock K (k z.1) (s z.1))
        (exactOccurrence_level _ _ (d z.1).state z.2)
    · intro z; exact exactOccurrence_input _ _ (d z.1).state z.2
    · intro z; exact exactOccurrence_output _ _ (d z.1).state z.2
  obtain ⟨c,hc⟩ := run
  let w : WalshPieceStepContract k s x := {
    step := c
    state := fun i => (d i).state
    hstart := fun i => by rw [← hx i]; exact funext (d i).hstart
    clockAt := fun i => guardedClock K (k i) (s i)
    arena := fun i => arena (k i) (s i)
    vol := fun _ => le_rfl
    runs := hc
    trajectory := fun i => (d i).trajectory
    trajectory_initial := fun i j => by rw [← hx i]; exact (d i).trajectory_initial j
    trajectory_final := fun i => (d i).trajectory_final_contract }
  refine ⟨w,fun _ _ => rfl,fun _ => rfl,fun i => ?_⟩
  rw [agenda_length_eq_exactSchedule_length]
  rfl

#print axioms contract_of_funded
end
end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
