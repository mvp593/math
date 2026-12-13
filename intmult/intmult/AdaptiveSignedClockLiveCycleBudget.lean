/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSignedClockLiveLoop

namespace AdaptiveTape.PackedSignedClock.Stream

open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space

structure CycleInput where
  g : Geometry
  positive : g.side ≠ 0
  controls : @Coord g → RawHeader
  initial : Bank g Signed

instance (p : CycleInput) : NeZero p.g.side := ⟨p.positive⟩

def cycleState (p : CycleInput) (j : ℕ) : LiveWire :=
  rawClockWire p.g (liveCycle p.g p.controls p.initial j) p.controls

def cycleRoom (p : CycleInput) :=
  max (size (tally p.g.side))
    (max (((List.range (p.g.side + 1)).map (fun j => size (cycleState p j))).foldr max 0)
      (((List.range p.g.side).map (fun j => loopPeak (cycleState p j))).foldr max 0))

private theorem maxList (xs : List ℕ) (x : ℕ) (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with h | h
    · subst a; exact le_max_left ..
    · exact (ih h).trans (le_max_right ..)

def cycleWork (p : CycleInput) := (∑ j ∈ Finset.range p.g.side, (loopTime (cycleState p j) + 2)) + 1

/-- Unary geometry clock, constant descriptors, exact per-tick summation,
and reusable peak across the sequence. The only initial payload is slab zero. -/
theorem liveCycle_bounded : BoundedTask cycleWork cycleRoom
    (fun p => send (tally p.g.side, cycleState p 0)) (fun p => send (cycleState p p.g.side)) := by
  let table (_ : CycleInput) (_ : ℕ) : Tree := send ()
  let state (p : CycleInput) (j : ℕ) : Tree := send (cycleState p j)
  let select (z : (p : CycleInput) × Fin p.g.side) :=
    liveClockWire z.1.g (liveCycle z.1.g z.1.controls z.1.initial z.2.val) z.1.controls
  have discard : Easy (Prod.snd : Unit × LiveWire → LiveWire) := Easy.snd
  have init := (BoundedTask.of_time discard).on (fun z : (p : CycleInput) × Fin p.g.side =>
    ((), cycleState z.1 z.2.val))
  have consume := (loopStep_bounded.on select).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun z => by change send (loopStep (cycleState z.1 z.2.val)) = send (cycleState z.1 (z.2.val + 1))
                 rw [cycleState, rawClockWire_loop]; rfl)
  let time (p : CycleInput) (j : ℕ) := size ((), cycleState p j) + loopTime (cycleState p j)
  let space (p : CycleInput) (j : ℕ) := max (2 * size ((), cycleState p j)) (loopPeak (cycleState p j))
  let room (p : CycleInput) := 6 * cycleRoom p
  have step : BoundedTask (fun z : (p : CycleInput) × Fin p.g.side => time z.1 z.2.val)
      (fun z => space z.1 z.2.val) (fun z => .fork (table z.1 z.2.val) (state z.1 z.2.val))
      (fun z => state z.1 (z.2.val + 1)) := by
    exact (init.compose consume).conform (fun _ => rfl)
      (fun z => by simp only [space, two_mul]; rfl) (fun _ => rfl) (fun _ => rfl)
  have forest (p : CycleInput) : Task.forest (table p) (List.range p.g.side) = send (tally p.g.side) := by
    have aux (xs : List ℕ) : Task.forest (table p) xs = send (tally xs.length) := by
      induction xs with
      | nil => rfl
      | cons j xs ih =>
        change (send ()).fork (Task.forest (table p) xs) = send (() :: tally xs.length)
        rw [send_cons, ih]
    simpa using aux (List.range p.g.side)
  have hs (p : CycleInput) (j : ℕ) (hj : j ≤ p.g.side) : size (cycleState p j) ≤ cycleRoom p := by
    apply le_trans (maxList _ _ (List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩))
    exact (le_max_left ..).trans (le_max_right ..)
  have hw (p : CycleInput) (j : ℕ) (hj : j < p.g.side) : loopPeak (cycleState p j) ≤ cycleRoom p := by
    apply le_trans (maxList _ _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
    exact (le_max_right ..).trans (le_max_right ..)
  have hpos (p : CycleInput) : 1 ≤ cycleRoom p := by
    have : size (tally p.g.side) ≤ cycleRoom p := le_max_left ..
    rw [size_tally] at this
    omega
  have run := BoundedTask.indexedPasses (fun p : CycleInput => p.g.side) table state time space room step
    (fun p => by rw [forest]; change size (tally p.g.side) ≤ _; have : size (tally p.g.side) ≤ cycleRoom p := le_max_left ..; unfold room; omega)
    (fun p j hj => by change size (cycleState p j) ≤ _; have := hs p j hj; unfold room; omega)
    (fun p j hj => by
      have a := hs p j hj.le
      have b := hw p j hj
      have c := hpos p
      rw [size_prod] at a
      simp only [space, room, max_le_iff, size_prod, show size () = 1 from rfl]
      omega)
  have compiled := run.conform (fun _ => rfl) (fun _ => rfl)
    (fun p => by rw [forest]) (fun _ => rfl)
  refine compiled.bound 2 6 ?_ ?_
  · intro p
    have hsum : (∑ j ∈ Finset.range p.g.side, (time p j + (table p j).count + 1)) ≤
        ∑ j ∈ Finset.range p.g.side, 2 * (loopTime (cycleState p j) + 2) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [time, loopTime, size_prod, table, show size () = 1 from rfl,
        show (send ()).count = 1 from rfl]
      omega
    rw [← Finset.mul_sum] at hsum
    unfold cycleWork
    omega
  · intro p; unfold room; omega

#print axioms liveCycle_bounded

end AdaptiveTape.PackedSignedClock.Stream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
