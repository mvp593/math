/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationFold

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open private interpolationFoldAcc interpolationFoldState interpolationForestRangeSend
  from AdaptiveInterpolationFold

/-- Charge a shared-bank fold by a uniform per-node clock on the caller's
input family. Workspace is reused across the prefix states. -/
theorem sharedListAccumulatorFold_uniform_bounded
    {I Node D C : Type*} [Codec Node] [Codec D] [Codec C] [Inhabited Node]
    (time space : Node × (D × C) → ℕ) (initial : C) (update : D → Node → C → C)
    (consume : BoundedTask time space
      (fun p => (send p.1).fork (send (p.2.1, p.2.2)))
      (fun p => send (p.2.1, update p.2.1 p.1 p.2.2)))
    (args : I → List Node × D) (tick room : I → ℕ)
    (tableBound : ∀ p, size (args p).1 ≤ room p)
    (frameBound : ∀ p j, j ≤ (args p).1.length →
      size ((args p).2, ((args p).1.take j).foldl
        (fun acc node => update (args p).2 node acc) initial) ≤ room p)
    (stepBound : ∀ p j, j < (args p).1.length →
      let node := (args p).1[j]?.getD default
      let frame := ((args p).2, ((args p).1.take j).foldl
        (fun acc node => update (args p).2 node acc) initial)
      time (node, frame) + size node + 1 ≤ tick p ∧ space (node, frame) ≤ room p) :
    BoundedTask (fun p => size (args p) + ((args p).1.length * tick p + 1 + room p))
      (fun p => 2 * max (size (args p)) (room p))
      (fun p => send (args p))
      (fun p => send ((args p).2, (args p).1.foldl
        (fun acc node => update (args p).2 node acc) initial)) := by
  let family (p : List Node × D) := max (size p.1)
    (max (Finset.sup (Finset.range (p.1.length + 1)) (fun j =>
      (interpolationFoldState p.1 p.2 initial update j).count))
    (Finset.sup (Finset.range p.1.length) (fun j => space (p.1[j]?.getD default,
      (p.2, (p.1.take j).foldl (fun acc node => update p.2 node acc) initial)))))
  have table (p : List Node × D) :
      (Task.forest (fun j => send (p.1[j]?.getD default)) (List.range p.1.length)).count ≤
        family p := by
    rw [interpolationForestRangeSend]
    exact Nat.le_max_left _ _
  have states (p : List Node × D) (j : ℕ) (hj : j ≤ p.1.length) :
      (interpolationFoldState p.1 p.2 initial update j).count ≤ family p := by
    have hmem : j ∈ Finset.range (p.1.length + 1) := Finset.mem_range.mpr (by omega)
    unfold family
    refine le_trans ?_ ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
    exact Finset.le_sup (f := fun k => (interpolationFoldState p.1 p.2 initial update k).count) hmem
  have workspace (p : List Node × D) (j : ℕ) (hj : j < p.1.length) :
      space (p.1[j]?.getD default,
        (p.2, (p.1.take j).foldl (fun acc node => update p.2 node acc) initial)) ≤ family p := by
    unfold family
    refine le_trans ?_ ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
    exact Finset.le_sup (f := fun k => space (p.1[k]?.getD default,
      (p.2, (p.1.take k).foldl (fun acc node => update p.2 node acc) initial)))
      (Finset.mem_range.mpr hj)
  have sweep := sharedInterpolationFold_bounded time space initial update consume family
    table states workspace
  have prepare : Easy (fun p : List Node × D => (p.1, (p.2, initial))) := by fun_prop
  have full := ((BoundedTask.of_time prepare).compose sweep).on args
  have volume (p : I) : family (args p) ≤ room p := by
    apply max_le (tableBound p) (max_le ?_ ?_)
    · exact Finset.sup_le (fun j hj => frameBound p j (by have := Finset.mem_range.mp hj; omega))
    · exact Finset.sup_le (fun j hj => (stepBound p j (Finset.mem_range.mp hj)).2)
  have final (p : I) : size ((args p).2, interpolationFoldAcc (args p).1 (args p).2 initial update) ≤
      room p := by
    simpa only [List.take_length, interpolationFoldAcc] using frameBound p (args p).1.length le_rfl
  refine full.mono (fun p => ?_) (fun p => ?_)
  · have scan : ∑ j ∈ Finset.range (args p).1.length,
        (time ((args p).1[j]?.getD default,
          ((args p).2, ((args p).1.take j).foldl
            (fun acc node => update (args p).2 node acc) initial)) +
            size ((args p).1[j]?.getD default) + 1) ≤ (args p).1.length * tick p := by
      calc
        _ ≤ ∑ _j ∈ Finset.range (args p).1.length, tick p :=
          Finset.sum_le_sum (fun j hj => (stepBound p j (Finset.mem_range.mp hj)).1)
        _ = _ := by simp
    exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right scan 1) (final p)) _
  · change max (size (args p) + size (args p)) (max (family (args p))
      (size ((args p).2, interpolationFoldAcc (args p).1 (args p).2 initial update) +
        size ((args p).2, interpolationFoldAcc (args p).1 (args p).2 initial update))) ≤ _
    have peak (a : ℕ) (ha : a ≤ max (size (args p)) (room p)) :
        a + a ≤ 2 * max (size (args p)) (room p) := by omega
    exact max_le (peak _ (Nat.le_max_left _ _))
      (max_le ((volume p).trans (by omega)) (peak _ ((final p).trans (Nat.le_max_right _ _))))

#print axioms sharedListAccumulatorFold_uniform_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
