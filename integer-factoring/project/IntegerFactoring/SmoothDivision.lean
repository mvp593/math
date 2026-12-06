/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Lean

namespace IntegerFactoring

/-- Divide one time when a valid factor still divides the positive residual. -/
def stripStep (d : Nat) (s : Nat × Nat) : Nat × Nat :=
  if 2 ≤ d ∧ 0 < s.1 ∧ s.1 % d = 0 then (s.1 / d, s.2 + 1) else s

def stripFactor (d : Nat) (ticks : List Bool) (s : Nat × Nat) : Nat × Nat :=
  ticks.foldl (fun state _ => stripStep d state) s

theorem stripStep_invariant (d : Nat) (s : Nat × Nat) :
    d ^ (stripStep d s).2 * (stripStep d s).1 = d ^ s.2 * s.1 := by
  unfold stripStep
  split
  · rename_i h
    change d ^ (s.2 + 1) * (s.1 / d) = d ^ s.2 * s.1
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2.2)]
  · rfl

theorem stripFactor_invariant (d : Nat) (ticks : List Bool) (s : Nat × Nat) :
    d ^ (stripFactor d ticks s).2 * (stripFactor d ticks s).1 = d ^ s.2 * s.1 := by
  induction ticks generalizing s with
  | nil => rfl
  | cons _ _ ih =>
    exact (ih (stripStep d s)).trans (stripStep_invariant d s)

theorem stripFactor_bounds (d : Nat) (ticks : List Bool) (s : Nat × Nat) :
    (stripFactor d ticks s).1 ≤ s.1 ∧ (stripFactor d ticks s).2 ≤ s.2 + ticks.length := by
  induction ticks generalizing s with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons _ rest ih =>
    have h := ih (stripStep d s)
    have hb : (stripStep d s).1 ≤ s.1 ∧ (stripStep d s).2 ≤ s.2 + 1 := by
      unfold stripStep
      split
      · exact ⟨Nat.div_le_self _ _, Nat.le_refl _⟩
      · exact ⟨Nat.le_refl _, by omega⟩
    change (stripFactor d rest (stripStep d s)).1 ≤ s.1 ∧ _
    refine ⟨Nat.le_trans h.1 hb.1, ?_⟩
    change (stripFactor d rest (stripStep d s)).2 ≤ s.2 + (rest.length + 1)
    omega

private theorem stripFactor_fixed {d : Nat} {s : Nat × Nat} (h : ¬ d ∣ s.1) (ticks : List Bool) :
    stripFactor d ticks s = s := by
  have hs : stripStep d s = s := by
    unfold stripStep
    split
    · rename_i ha
      exact (h (Nat.dvd_of_mod_eq_zero ha.2.2)).elim
    · rfl
  induction ticks with
  | nil => rfl
  | cons _ rest ih =>
    change stripFactor d rest (stripStep d s) = s
    rw [hs, ih]

/-- At one slot per input bit, exact division by a base of at least two
must exhaust its valuation. -/
theorem stripFactor_exhausted {d : Nat} (hd : 2 ≤ d) (ticks : List Bool) (s : Nat × Nat)
    (hs : 0 < s.1) (hlen : s.1 < 2 ^ ticks.length) :
    0 < (stripFactor d ticks s).1 ∧ ¬ d ∣ (stripFactor d ticks s).1 := by
  induction ticks generalizing s with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero] at hlen
    omega
  | cons _ rest ih =>
    by_cases hf : d ∣ s.1
    · have he : d * (s.1 / d) = s.1 := Nat.mul_div_cancel' hf
      have hquot : 0 < s.1 / d := by
        apply Nat.pos_of_ne_zero
        intro hz
        rw [hz, Nat.mul_zero] at he
        omega
      have hhalf : 2 * (s.1 / d) ≤ s.1 := by
        calc
          2 * (s.1 / d) ≤ d * (s.1 / d) := Nat.mul_le_mul_right _ hd
          _ = s.1 := he
      have hout : s.1 / d < 2 ^ rest.length := by
        rw [List.length_cons, Nat.pow_succ] at hlen
        omega
      have hstep : stripStep d s = (s.1 / d, s.2 + 1) := by
        simp [stripStep, hd, hs, Nat.mod_eq_zero_of_dvd hf]
      change 0 < (stripFactor d rest (stripStep d s)).1 ∧
        ¬ d ∣ (stripFactor d rest (stripStep d s)).1
      rw [hstep]
      exact ih _ hquot hout
    · rw [stripFactor_fixed hf]
      exact ⟨hs, hf⟩

def factorProduct (factors : List (Nat × Nat)) : Nat :=
  factors.foldr (fun entry acc => entry.1 ^ entry.2 * acc) 1

/-- Return the unfactored residual and one valuation for each supplied base. -/
def smoothDivision (ticks : List Bool) : List Nat → Nat → Nat × List (Nat × Nat)
  | [], n => (n, [])
  | d :: ds, n =>
    let stripped := stripFactor d ticks (n, 0)
    let rest := smoothDivision ticks ds stripped.1
    (rest.1, (d, stripped.2) :: rest.2)

theorem smoothDivision_product (ticks : List Bool) (bases : List Nat) (n : Nat) :
    let out := smoothDivision ticks bases n
    factorProduct out.2 * out.1 = n := by
  induction bases generalizing n with
  | nil => simp [smoothDivision, factorProduct]
  | cons d rest ih =>
    let s := stripFactor d ticks (n, 0)
    have h := stripFactor_invariant d ticks (n, 0)
    change d ^ s.2 * s.1 = d ^ 0 * n at h
    change (d ^ s.2 * factorProduct (smoothDivision ticks rest s.1).2) *
      (smoothDivision ticks rest s.1).1 = n
    rw [Nat.mul_assoc, ih s.1]
    simpa using h

theorem smoothDivision_residual_le (ticks : List Bool) (bases : List Nat) (n : Nat) :
    (smoothDivision ticks bases n).1 ≤ n := by
  induction bases generalizing n with
  | nil => exact Nat.le_refl _
  | cons d rest ih =>
    exact Nat.le_trans (ih _) (stripFactor_bounds d ticks (n, 0)).1

theorem smoothDivision_bases (ticks : List Bool) (bases : List Nat) (n : Nat) :
    (smoothDivision ticks bases n).2.map Prod.fst = bases := by
  induction bases generalizing n with
  | nil => rfl
  | cons d rest ih =>
    change d :: (smoothDivision ticks rest (stripFactor d ticks (n, 0)).1).2.map Prod.fst = d :: rest
    rw [ih]

theorem smoothDivision_exhausted (ticks : List Bool) (bases : List Nat) (n : Nat)
    (hn : 0 < n) (hlen : n < 2 ^ ticks.length) (hb : ∀ d ∈ bases, 2 ≤ d) :
    0 < (smoothDivision ticks bases n).1 ∧
      ∀ d ∈ bases, ¬ d ∣ (smoothDivision ticks bases n).1 := by
  induction bases generalizing n with
  | nil => exact ⟨hn, by simp⟩
  | cons d rest ih =>
    let s := stripFactor d ticks (n, 0)
    have hd := hb d (List.mem_cons.mpr (Or.inl rfl))
    have hs : 0 < s.1 ∧ ¬ d ∣ s.1 := stripFactor_exhausted hd ticks _ hn hlen
    have ht := Nat.lt_of_le_of_lt (stripFactor_bounds d ticks (n, 0)).1 hlen
    have hr := ih s.1 hs.1 ht (fun e he => hb e (List.mem_cons.mpr (Or.inr he)))
    refine ⟨hr.1, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with he | he
    · subst e
      intro hf
      have hprod := smoothDivision_product ticks rest s.1
      have hdiv : (smoothDivision ticks rest s.1).1 ∣ s.1 := by
        exact ⟨factorProduct (smoothDivision ticks rest s.1).2, by rw [Nat.mul_comm]; exact hprod.symm⟩
      exact hs.2 (Nat.dvd_trans hf hdiv)
    · exact hr.2 e he

def smoothFoldStep (ticks : List Bool) (s : Nat × List (Nat × Nat)) (d : Nat) :
    Nat × List (Nat × Nat) :=
  let stripped := stripFactor d ticks (s.1, 0)
  (stripped.1, (d, stripped.2) :: s.2)

theorem smoothFold_eq (ticks : List Bool) (bases : List Nat) (n : Nat)
    (acc : List (Nat × Nat)) :
    let out := smoothDivision ticks bases n
    bases.foldl (smoothFoldStep ticks) (n, acc) = (out.1, out.2.reverse ++ acc) := by
  induction bases generalizing n acc with
  | nil => rfl
  | cons d rest ih =>
    let s := stripFactor d ticks (n, 0)
    let out := smoothDivision ticks rest s.1
    change rest.foldl (smoothFoldStep ticks) (s.1, (d, s.2) :: acc) =
      (out.1, ((d, s.2) :: out.2).reverse ++ acc)
    rw [ih s.1 ((d, s.2) :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, out]

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
