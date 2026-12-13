/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartGates

/-! Compile the whole paid alphabet of the pinned scripts. The tape is
visited in schedule order, so the address pullback is a reverse run.
This does not silently erase free gates: the input alphabet consists only
of the two paid primitives, `.across` and `.pair`. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 470000
set_option synthInstance.maxSize 512
variable {cutoff parameter p k : ℕ} {j : StrideStage cutoff parameter}

abbrev Paid (p k : ℕ) (j : StrideStage cutoff parameter) := AstraPivot.Slot p k (m j)

def gate (j : StrideStage cutoff parameter) : Paid p k j → AstraPivot.Gate p k (2^f j) (m j)
  | .inl b => .across b
  | .inr i => .pair i

def move (ha : a j = hammingReserve p k) : Paid p k j → Move j
  | .inl b => cross ha b
  | .inr i => (main j i,main j i)

theorem obligations (l : List (Paid p k j)) : AstraPivot.Gate.trace (l.map (gate j)) = l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> exact congrArg (List.cons _) ih

private theorem fold {Y : Type} (h : slack j) (l : List Y) (run : Y → Land j p k → Land j p k)
    (slot : Y → Move j) (coord : Land j p k → Col j)
    (step : ∀ t z, act h (slot t).1 (slot t).2 (coord z) = coord (run t z))
    (row : Row j) (z : Land j p k) :
    (answer h row (l.map slot)).x (coord z) = row.x (coord (l.reverse.foldl (fun x g => run g x) z)) := by
  induction l generalizing row with
  | nil => rfl
  | cons t l ih =>
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine (ih (perform h row (slot t))).trans ?_
    exact congrArg row.x (step _ _)

namespace Group
variable (H : Ready cutoff parameter) (i : WidePacket cutoff)
  (b : BatchIx H i) (u : Fin (pre (Jb H i))) (v : Lab parameter i)
  (r : Fin (B H i).R) (c : Fin (B H i).C) (g : Fin (G (Jb H i))) (s : Fin (S (Jb H i)))

abbrev Letter := Paid (Mod (parameter := parameter) i) (AstraPivot.Physical.k parameter i) (Jb H i)

include b v in
theorem step (t : Letter H i) (z : LandAt H i) :
    let m := move (reserve_eq H i) t
    act (job_slack H.clock.radices i) m.1 m.2 (place H i u r c g s z) =
      place H i u r c g s ((gate (Jb H i) t).step z) := by
  cases t with
  | inl a => exact action (reserve_eq H i) (job_slack H.clock.radices i) a (sub H i u r c) g s z.1 z.2.2 z.2.1
  | inr x => exact main_eq H i b u v r c g s x z

include b v in
theorem script (l : List (Letter H i)) (row : Row (Jb H i)) (z : LandAt H i) :
    (answer (job_slack H.clock.radices i) row (l.map (move (reserve_eq H i)))).x (place H i u r c g s z) =
    row.x (place H i u r c g s (AstraPivot.Gate.run (l.reverse.map (gate (Jb H i))) z)) := by
  rw [AstraPivot.Gate.run,List.foldl_map]
  exact fold (job_slack H.clock.radices i) l (fun t => (gate (Jb H i) t).step)
    (move (reserve_eq H i)) (place H i u r c g s) (step H i b u v r c g s) row z

#print axioms obligations
#print axioms step
#print axioms script
end Group
end
end AdaptiveTape.NativeAstraChart.Slab.Wing
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
