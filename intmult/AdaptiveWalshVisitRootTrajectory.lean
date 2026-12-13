/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootABI

/-! # Agenda states as `WalshEmittedTrajectory` (minimal hypotheses)

`WalshEmittedTrajectory m k` (AdaptiveWalshTrajectory) is exactly the data
`steps`, `plan`, `initial`, and `valid : ∀ i < steps, ∀ r, (plan i r).Valid`.
For the contract-shaped trajectory fields of `WalshPieceStepContract`
(AdaptiveWalshEmittedSweep), namely

* `trajectory_initial : traj.initial j = zeroAfter (2^k) (x i) j.val`, and
* `trajectory_final : state i (L i).length j.val = traj.final j`,

the *only* additional content needed is that the agenda-indexed array
transitions are each realized by a `WalshTrajectorySegment` on
`Fin (span k σ)`.  This file proves that concatenation statement for any
such state, with hypotheses minimized to those three realization fields
(`seg_valid`, `seg_records`) plus the initial padding (`hstart`).

Exact `WalshPieceStepContract` fields **not** supplied here (still missing
from any agenda-trajectory data of this shape): `step : Cmd`, `clockAt`,
`arena`, `vol`, and `runs`.  `hstart` is supplied here because
`trajectory_initial` forces it; `trajectory`/`trajectory_initial`/
`trajectory_final` are exactly what is constructed/delivered below. -/

namespace AdaptiveTape.SharedExecution.VisitSplice.Root

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0

noncomputable section

variable {k σ : ℕ}

/-- The actual agenda list is the contract schedule list: `A k = walshArity k`
(`A_eq_walshArity`) and `W k = walshBatchWidth k` definitionally, so the two
`schedule` calls agree (proof arguments are proof-irrelevant). -/
theorem agenda_eq_contract_schedule :
    agenda k σ =
      schedule (walshArity k) (walshBatchWidth k) (walshBatchWidth_pos k)
        k σ (componentBits k) := by
  show schedule (A k) (W k) (show 0 < W k from walshBatchWidth_pos k)
      k σ (componentBits k) = _
  rw [A_eq_walshArity]

/-- Minimal per-occurrence realization data: one trajectory segment per
agenda occurrence, each valid and realizing the corresponding array
transition of `state`, plus the zero-padded initial state.  Nothing about
`Cmd`, clocks, arenas or budgets is assumed. -/
structure AgendaTrajectoryData where
  state : ℕ → ℕ → Record k
  x : ℕ → Record k
  seg : Fin (agenda k σ).length → WalshTrajectorySegment (span k σ)
  seg_valid : ∀ j t, t < (seg j).1 → ∀ r, ((seg j).2 t r).Valid
  seg_records : ∀ (j : Fin (agenda k σ).length)
      (r : Fin (span k σ)),
    state (j.val + 1) r.val =
      walshArrayRecords (seg j).2 (fun r' => state j.val r'.val) (seg j).1 r
  hstart : ∀ j, state 0 j = zeroAfter (2 ^ k) x j

namespace AgendaTrajectoryData

variable (d : AgendaTrajectoryData (k := k) (σ := σ))

/-- Concatenation of the per-occurrence segments, with the agenda initial
state.  This is the candidate `WalshEmittedTrajectory (span k σ) k`. -/
def trajectory : WalshEmittedTrajectory (span k σ) k where
  steps := concatSegmentsLen (List.ofFn d.seg)
  plan := concatSegmentsPlan (List.ofFn d.seg)
  initial := fun r => d.state 0 r.val
  valid := concatSegments_valid (List.ofFn d.seg) (fun s hs => by
    obtain ⟨j, -, rfl⟩ := List.mem_ofFn.mp hs
    exact d.seg_valid j)

/-- The constructed trajectory has the contract's `trajectory_initial`
shape, from `hstart` alone. -/
theorem trajectory_initial (j : Fin (span k σ)) :
    d.trajectory.initial j = zeroAfter (2 ^ k) d.x j.val :=
  d.hstart j.val

/-- The full agenda state equals the concatenated trajectory's final array:
fold induction over agenda prefixes, using `seg_records` at each step. -/
theorem trajectory_final (r : Fin (span k σ)) :
    d.state (agenda k σ).length r.val = d.trajectory.final r := by
  have hfold : ∀ (n : ℕ) (hn : n ≤ (agenda k σ).length),
      ((List.ofFn d.seg).take n).foldl
          (fun st seg => walshArrayRecords seg.2 st seg.1)
          (fun r' => d.state 0 r'.val) =
        fun r' => d.state n r'.val := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hn' : n < (agenda k σ).length := by omega
      have htake : (List.ofFn d.seg).take (n + 1) =
          (List.ofFn d.seg).take n ++ [d.seg ⟨n, hn'⟩] := by
        have h1 := List.take_append_getElem (l := List.ofFn d.seg) (i := n)
          (by simpa using hn')
        rw [← h1]
        simp
      rw [htake, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      funext r'
      exact (d.seg_records ⟨n, hn'⟩ r').symm
  have hfull := hfold (agenda k σ).length le_rfl
  rw [List.take_of_length_le (by simp)] at hfull
  change d.state (agenda k σ).length r.val =
    walshArrayRecords (concatSegmentsPlan (List.ofFn d.seg))
      (fun r' => d.state 0 r'.val) (concatSegmentsLen (List.ofFn d.seg)) r
  rw [walshArrayRecords_concatSegments]
  exact (congrFun hfull r).symm

/-- **Any agenda array-transition state is a `WalshEmittedTrajectory`.**
Under exactly the realization hypotheses in `AgendaTrajectoryData`
(per-occurrence valid segments realizing the transitions, and the padded
initial state), there is a trajectory over `Fin (span k σ)` with the
contract's initial and final arrays.  No `Cmd`, clock, arena or `runs`
hypotheses are used or produced. -/
theorem exists_trajectory :
    ∃ traj : WalshEmittedTrajectory (span k σ) k,
      (∀ j, traj.initial j = zeroAfter (2 ^ k) d.x j.val) ∧
      (∀ r, d.state (agenda k σ).length r.val = traj.final r) :=
  ⟨d.trajectory, d.trajectory_initial, d.trajectory_final⟩

/-- Contract-shaped final equality: with the agenda identified with the
contract schedule, the final state at the schedule length equals the
trajectory final array — the `trajectory_final` field shape of
`WalshPieceStepContract` at `s = σ`. -/
theorem trajectory_final_contract (r : Fin (span k σ)) :
    d.state (schedule (walshArity k) (walshBatchWidth k) (walshBatchWidth_pos k)
        k σ (componentBits k)).length r.val
      = d.trajectory.final r := by
  rw [← agenda_eq_contract_schedule]
  exact d.trajectory_final r

/-- The same statement for an actual `Occurrence` of the root agenda: its
`state` stream, once each occurrence transition is realized by a valid
segment, is represented by a `WalshEmittedTrajectory` with the contract
initial/final shapes. -/
theorem occurrence_exists_trajectory (o : Occurrence)
    (seg : Fin (agenda o.k o.σ).length → WalshTrajectorySegment (span o.k o.σ))
    (seg_valid : ∀ j t, t < (seg j).1 → ∀ r, ((seg j).2 t r).Valid)
    (seg_records : ∀ (j : Fin (agenda o.k o.σ).length) (r : Fin (span o.k o.σ)),
      o.state (j.val + 1) r.val =
        walshArrayRecords (seg j).2 (fun r' => o.state j.val r'.val) (seg j).1 r)
    (x : ℕ → Record o.k)
    (hstart : ∀ j, o.state 0 j = zeroAfter (2 ^ o.k) x j) :
    ∃ traj : WalshEmittedTrajectory (span o.k o.σ) o.k,
      (∀ j, traj.initial j = zeroAfter (2 ^ o.k) x j.val) ∧
      (∀ r, o.state (agenda o.k o.σ).length r.val = traj.final r) :=
  (⟨o.state, x, seg, seg_valid, seg_records, hstart⟩ :
    AgendaTrajectoryData (k := o.k) (σ := o.σ)).exists_trajectory

#print axioms agenda_eq_contract_schedule
#print axioms AgendaTrajectoryData.exists_trajectory
#print axioms AgendaTrajectoryData.trajectory_final_contract
#print axioms AgendaTrajectoryData.occurrence_exists_trajectory

end AgendaTrajectoryData
end
end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
