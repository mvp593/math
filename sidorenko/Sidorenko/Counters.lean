/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Sidorenko.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Sidorenko

/-- The elementary triangular number in integer units. -/
def triangle : Nat → Int
  | 0 => 0
  | n+1 => triangle n + n

theorem triangle_succ (n : Nat) : triangle (n+1) = triangle n + n := rfl

theorem triangle_bump (a m : Nat) (hm : m ≤ 2) :
    triangle (a + m) = triangle a + (m : Int) * a + if m = 2 then 1 else 0 := by
  have h : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases h with rfl | rfl | rfl
  · simp
  · simp [triangle_succ]
  · rw [show a + 2 = (a + 1) + 1 by omega, triangle_succ, triangle_succ]
    push_cast
    norm_num
    ring

/-- Sum the counter just before each marked slot, in chronological order.
The counter increases exactly at the slots marked by `inc`. -/
def markedRankSum {α : Type*} (inc mark : α → Bool) : List α → Nat → Int
  | [], _ => 0
  | x :: xs, c => (if mark x then (c : Int) else 0) +
    markedRankSum inc mark xs (c + if inc x then 1 else 0)

theorem markedRankSum_eq_triangle {α : Type*} (inc : α → Bool) (xs : List α) (c : Nat) :
    markedRankSum inc inc xs c = triangle (xs.countP inc) + (xs.countP inc : Int) * c := by
  induction xs generalizing c with
  | nil => simp [markedRankSum, triangle]
  | cons x xs ih =>
    cases h : inc x with
    | false => simp [markedRankSum, List.countP_cons, h, ih]
    | true =>
      simp [markedRankSum, List.countP_cons, h, ih, triangle_succ]
      ring

/-- Distinct local dimensions saving. The marked steps (type 011 at a vertex)
are among the rank increments, so they cannot all reach the same cap. -/
theorem markedRankSum_upper {α : Type*} (inc mark : α → Bool) (xs : List α)
    (hmark : ∀ x ∈ xs, mark x = true → inc x = true) (c : Nat) (cap : Int)
    (hc : (c : Int) + xs.countP inc ≤ cap) :
    markedRankSum inc mark xs c + triangle (xs.countP mark) ≤
      (xs.countP mark : Int) * (cap - 1) := by
  induction xs generalizing c with
  | nil => simp [markedRankSum, triangle]
  | cons x xs ih =>
    have htail : ∀ y ∈ xs, mark y = true → inc y = true :=
      fun y hy => hmark y (by simp [hy])
    cases hm : mark x with
    | true =>
      have hi := hmark x (by simp) hm
      simp [List.countP_cons, hi] at hc
      have hcount : xs.countP mark ≤ xs.countP inc :=
        List.countP_mono_left (fun y hy hmy => htail y hy hmy)
      have ht := ih htail (c+1) (by omega)
      have hcm : (c : Int) + (xs.countP mark : Int) ≤ cap - 1 := by omega
      simp [markedRankSum, List.countP_cons, hm, hi, triangle_succ]
      push_cast
      nlinarith only [ht, hcm]
    | false =>
      cases hi : inc x <;> simp [markedRankSum, List.countP_cons, hm, hi] at hc ⊢
      · exact ih htail c hc
      · exact ih htail (c+1) (by omega)

end Sidorenko
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
