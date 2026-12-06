/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.ModularArithmetic

namespace IntegerFactoring

/-- The first natural indices supplied by a unary budget. -/
def cappedRange (fuel : List Unit) (n : Nat) : List Nat := List.range (fuel.take n).length

theorem cappedRange_eq {fuel : List Unit} {n : Nat} (h : n ≤ fuel.length) :
    cappedRange fuel n = List.range n := by
  simp only [cappedRange, List.length_take, Nat.min_eq_left h]

/-- Absolute distance computed using natural subtraction. -/
def baseDistance (a m : Nat) : Nat := a - m + (m - a)

theorem baseDistance_eq_natAbs (a m : Nat) : baseDistance a m = ((a : Int) - (m : Int)).natAbs := by
  unfold baseDistance
  by_cases h : m ≤ a
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, ← Int.ofNat_sub h, Int.natAbs_natCast]
  · have ha : a ≤ m := by omega
    rw [Nat.sub_eq_zero_of_le ha, Nat.zero_add,
      show (a : Int) - (m : Int) = -((m : Int) - (a : Int)) by omega,
      Int.natAbs_neg, ← Int.ofNat_sub ha, Int.natAbs_natCast]

/-- Try the index range first, followed by distances from the common base. -/
def boundedPresieve (n m cutoff width : Nat) : Option Nat :=
  ((List.range' 1 cutoff).findSome? (properGcd n)).orElse fun _ =>
    (List.range' 1 width).findSome? (fun a => properGcd n (baseDistance a m))

theorem boundedPresieve_sound {n m cutoff width d : Nat}
    (h : boundedPresieve n m cutoff width = some d) : 2 ≤ d ∧ d < n ∧ d ∣ n := by
  cases hs : (List.range' 1 cutoff).findSome? (properGcd n) with
  | none =>
    have ha : (List.range' 1 width).findSome? (fun a => properGcd n (baseDistance a m)) = some d := by
      simpa only [boundedPresieve, hs, Option.orElse_none] using h
    obtain ⟨a, _, hg⟩ := List.exists_of_findSome?_eq_some ha
    exact properGcd_sound hg
  | some d₀ =>
    obtain ⟨a, _, hg⟩ := List.exists_of_findSome?_eq_some hs
    have hd : d₀ = d := by simpa [boundedPresieve, hs] using h
    exact properGcd_sound (hd ▸ hg)

theorem boundedPresieve_eq_none_iff {n m cutoff width : Nat} :
    boundedPresieve n m cutoff width = none ↔
      (∀ a, 1 ≤ a → a ≤ cutoff → properGcd n a = none) ∧
      (∀ a, 1 ≤ a → a ≤ width → properGcd n (baseDistance a m) = none) := by
  have mem (a w : Nat) : a ∈ List.range' 1 w ↔ 1 ≤ a ∧ a ≤ w := by
    rw [List.mem_range'_1]
    omega
  have left : (List.range' 1 cutoff).findSome? (properGcd n) = none ↔
      ∀ a, 1 ≤ a → a ≤ cutoff → properGcd n a = none := by
    simp only [List.findSome?_eq_none_iff, mem, and_imp]
  have right : (List.range' 1 width).findSome? (fun a => properGcd n (baseDistance a m)) = none ↔
      ∀ a, 1 ≤ a → a ≤ width → properGcd n (baseDistance a m) = none := by
    simp only [List.findSome?_eq_none_iff, mem, and_imp]
  rw [← left, ← right]
  cases hs : (List.range' 1 cutoff).findSome? (properGcd n) <;> simp [boundedPresieve, hs]

theorem boundedPresieve_forces_large {n m cutoff width d : Nat}
    (h : boundedPresieve n m cutoff width = none) (hd : 2 ≤ d) (hlt : d < n) (hdiv : d ∣ n) :
    cutoff < d := by
  apply Nat.lt_of_not_ge
  intro hle
  have hg := (boundedPresieve_eq_none_iff.mp h).1 d (by omega) hle
  simp [properGcd, Nat.gcd_eq_right hdiv, hd, hlt] at hg

theorem boundedPresieve_eq_from_two (n m cutoff width : Nat) :
    boundedPresieve n m cutoff width =
      ((List.range' 2 (cutoff - 1)).findSome? (properGcd n)).orElse fun _ =>
        (List.range' 1 width).findSome? (fun a : Nat => properGcd n ((a : Int) - (m : Int)).natAbs) := by
  unfold boundedPresieve
  simp only [baseDistance_eq_natAbs]
  cases cutoff with
  | zero => rfl
  | succ c =>
    have h : properGcd n 1 = none := by simp [properGcd]
    simp [List.range'_succ, h]

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
