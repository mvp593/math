/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshColumnSweep
import OAI.Computability.NearSquareRoot.PrecisionGridPassSpace

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

/-- The sweep's resident rows and accumulated columns share one volume bound.
The sweep repeats a bounded step, not a growing number of parked copies. -/
theorem columnSweep_peak {A : Type} [Codec A] [Inhabited A] :
    let I := {p : Tally × List (List A) // ∀ r ∈ p.2, r.length = p.1.length}
    BoundedTask (fun p : I => 4 * (p.val.1.length + 1) * (size p.val + 1))
      (fun p => 2 * (size p.val + 3))
      (fun p => send p.val) (fun p => send (columnSweep p.val)) := by
  intro I
  let n (p : I) := p.val.1.length
  let table (_ : I) (_ : ℕ) := send ()
  let st (p : I) (j : ℕ) := columnSweepRun j (p.val.2, [])
  let state (p : I) (j : ℕ) := send (st p j)
  let cost (p : I) (j : ℕ) := size ((), st p j)
  let scratch (p : I) (j : ℕ) := 2 * cost p j
  let volume (p : I) := 2 * (size p.val + 3)
  have hs (p : I) (j : ℕ) (hj : j ≤ n p) : size (st p j) ≤ size p.val + 1 := by
    have h := (columnSweepRun_bound j (n p) (p.val.2, []) hj p.property).1
    rw [size_prod (p.val.2, ([] : List (List A))), size_nil] at h
    have ht := size_tally p.val.1
    have hv := size_prod p.val
    change j ≤ p.val.1.length at hj
    unfold st
    change size (columnSweepRun j (p.val.2, [])) = size p.val.2 + 1 + 1 + 2*j at h
    omega
  have step : BoundedTask (fun q : (p : I) × Fin (n p) => cost q.1 q.2.val)
      (fun q => scratch q.1 q.2.val)
      (fun q => .fork (table q.1 q.2.val) (state q.1 q.2.val))
      (fun q => state q.1 (q.2.val + 1)) := by
    have easy : Easy (fun q : Unit × ColumnSweepState A => columnSweepStep q.2) :=
      Easy.snd.compose columnSweepStep_easy
    refine ((BoundedTask.of_time easy).on (fun q : (p : I) × Fin (n p) => ((),st q.1 q.2.val))).conform
      (fun _ => rfl) (fun q => by change cost q.1 q.2.val + cost q.1 q.2.val = 2 * cost q.1 q.2.val; omega) (fun _ => send_prod _) ?_
    intro q
    simp only [state,st,columnSweepRun_step]
  have forest (p : I) : Task.forest (table p) (List.range (n p)) = send p.val.1 := by
    rw [← Task.forest_map, Task.forest_send]
    congr 1
    apply List.ext_getElem
    · simp [n]
    · intro j h₁ h₂
      exact Subsingleton.elim _ _
  have sweep := BoundedTask.indexedPasses n table state cost scratch volume step
    (fun p => by rw [forest]; change size p.val.1 ≤ _; have h := size_prod p.val; unfold volume; omega)
    (fun p j hj => by change size (st p j) ≤ _; have h := hs p j hj; unfold volume; omega)
    (fun p j hj => by have h := hs p j hj.le; unfold scratch cost volume; rw [size_prod]; change 2*(1+size (st p j)+1) ≤ _; omega)
  have prep : Easy (fun p : Tally × List (List A) => (p.1, (p.2, ([] : List (List A))))) := by fun_prop
  have finish : Easy (fun s : ColumnSweepState A => s.2.reverse) := Easy.snd.compose Easy.reverse
  have start : BoundedTask (fun p : I => size p.val) (fun p => size p.val + size p.val)
      (fun p => send p.val) (fun p => .fork (Task.forest (table p) (List.range (n p))) (state p 0)) := ((BoundedTask.of_time prep).on (fun p : I => p.val)).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun p => by rw [forest]; rfl)
  have run := (start.compose sweep).compose ((BoundedTask.of_time finish).on (fun p : I => st p (n p)))
  refine run.mono ?_ ?_
  · intro p
    have hsum : (∑ j ∈ Finset.range (n p), (cost p j + (table p j).count + 1)) ≤ n p * (size p.val + 5) := by
      calc
        _ ≤ ∑ _j ∈ Finset.range (n p), (size p.val + 5) := by
          apply Finset.sum_le_sum
          intro j hj
          have h := hs p j (Finset.mem_range.mp hj).le
          unfold cost table
          rw [size_prod]
          change 1 + size (st p j) + 1 + 1 + 1 ≤ _
          omega
        _ = _ := by simp
    have h := hs p (n p) le_rfl
    have hmul := Nat.mul_le_mul_left (n p) (show size p.val + 5 ≤ 4 * (size p.val + 1) by
      have hp := size_prod p.val; omega)
    change size p.val + (_ + 1) + size (st p (n p)) ≤ 4 * (n p + 1) * (size p.val + 1)
    rw [show 4 * (n p + 1) * (size p.val + 1) = n p * (4 * (size p.val + 1)) + 4 * (size p.val + 1) by ring]
    omega
  · intro p
    have h := hs p (n p) le_rfl
    change max (max (size p.val + size p.val) (volume p)) (size (st p (n p)) + size (st p (n p))) ≤ _
    unfold volume
    simp only [max_le_iff]
    omega

#print axioms columnSweep_peak
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
