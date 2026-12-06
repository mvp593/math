/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CofactorTraversalMachine
import ToTuring.Lib.Nat2

namespace IntegerFactoring

open Groundwork

/-- Expand a proper divisor to the two cofactors, checking the result before
putting either child on the pending stack. -/
def checkedChildren (n : ℕ) (result : Option ℕ) : Option (ℕ × ℕ) :=
  result.elim none fun d =>
    if 2 ≤ d ∧ d < n ∧ n % d = 0 then some (d, n / d) else none

theorem checkedChildren_width {n a b : ℕ} {result : Option ℕ}
    (h : checkedChildren n result = some (a, b)) : a ≤ n ∧ b ≤ n := by
  cases result with
  | none => simp [checkedChildren] at h
  | some d =>
    by_cases hd : 2 ≤ d ∧ d < n ∧ n % d = 0
    · have he : d = a ∧ n / d = b := by simpa [checkedChildren, hd] using h
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hd.2.1.le, Nat.div_le_self _ _⟩
    · simp [checkedChildren, hd] at h

theorem checkedChildren_correct (n : ℕ) (result : Option ℕ)
    (h : result.elim n.Prime (fun d => 2 ≤ d ∧ d < n ∧ d ∣ n)) :
    (checkedChildren n result).elim n.Prime
      (fun ab => 2 ≤ ab.1 ∧ 2 ≤ ab.2 ∧ ab.1 * ab.2 = n) := by
  cases result with
  | none => exact h
  | some d =>
    obtain ⟨h₂, hlt, hdiv⟩ := h
    have hprod : d * (n / d) = n := by
      rw [Nat.mul_comm, Nat.div_mul_cancel hdiv]
    have hquot : 2 ≤ n / d := by
      generalize n / d = q at hprod ⊢
      by_contra! hsmall
      have hcases : q = 0 ∨ q = 1 := by omega
      rcases hcases with hq | hq <;> rw [hq] at hprod <;> simp at hprod <;> omega
    have hcheck : 2 ≤ d ∧ d < n ∧ n % d = 0 := ⟨h₂, hlt, Nat.mod_eq_zero_of_dvd hdiv⟩
    simpa only [checkedChildren, Option.elim, if_pos hcheck] using
      (show 2 ≤ d ∧ 2 ≤ n / d ∧ d * (n / d) = n from ⟨h₂, hquot, hprod⟩)

private theorem checkedChildren_polyT : PolyT (fun p : ℕ × Option ℕ => checkedChildren p.1 p.2) := by
  unfold checkedChildren
  exact PolyT.optionElim (by fun_prop) (by fun_prop) (by fun_prop)

/-- Complete the traversal from a routine that returns a divisor or certifies that
the cofactor is prime. Its input context can carry a unary search budget. -/
def minimumFromDivisor (divisor : ℕ → Option ℕ) (n : ℕ) : ℕ :=
  cofactorMinimum (fun m => checkedChildren m (divisor m)) n

theorem minimumFromDivisor_correct_on (divisor : ℕ → Option ℕ) (n : ℕ)
    (spec : ∀ m, 2 ≤ m → m ≤ n → (divisor m).elim m.Prime (fun d => 2 ≤ d ∧ d < m ∧ d ∣ m)) :
    minimumFromDivisor divisor n = n.minFac :=
  cofactorMinimum_correct_on _ n (fun m hm hle => checkedChildren_correct m (divisor m) (spec m hm hle))

theorem minimumFromDivisor_correct (divisor : ℕ → Option ℕ)
    (spec : ∀ m, 2 ≤ m → (divisor m).elim m.Prime (fun d => 2 ≤ d ∧ d < m ∧ d ∣ m))
    (n : ℕ) : minimumFromDivisor divisor n = n.minFac :=
  minimumFromDivisor_correct_on divisor n (fun m hm _ => spec m hm)

theorem minimumFromDivisor_polyT {α : Type} [Enc α]
    (divisor : α → ℕ → Option ℕ) (hdivisor : PolyT (fun p : α × ℕ => divisor p.1 p.2)) :
    PolyT (fun p : α × ℕ => minimumFromDivisor (divisor p.1) p.2) := by
  let cut (c : α) (n : Nat) := checkedChildren n (divisor c n)
  have hi : PolyT (fun p : α × Nat => (p.2, divisor p.1 p.2)) :=
    PolyT.prodMk (PolyT.snd PolyT.id') hdivisor
  have hchildren : PolyT (fun p : α × Nat => cut p.1 p.2) :=
    PolyT.comp checkedChildren_polyT hi
  have hwidth (c : α) (n a b : Nat) (h : cut c n = some (a, b)) : a ≤ n ∧ b ≤ n :=
    checkedChildren_width h
  exact cofactorMinimum_polyT cut hchildren hwidth

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
