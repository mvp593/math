/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import TightCorner.Reduction

open scoped BigOperators

namespace OAI.MatroidProphet

/-- Weight left in a fixed set after keeping the coordinates selected by a Boolean seed. -/
def seedKeptWeight {n : ℕ} (I : Finset (Fin n)) (w : Weights n) (r : Seed n) : ℝ :=
  ∑ e ∈ I, if r e then w e else 0

/-- Complementing one seed coordinate pairs the seeds in which that coordinate is kept
with those in which it is removed. -/
theorem fair_seed_coordinate_count {n : ℕ} (e : Fin n) :
    (Finset.univ.filter fun r : Seed n => r e = true).card =
      (Finset.univ.filter fun r : Seed n => r e = false).card := by
  classical
  apply Finset.card_bij (fun r _ => Function.update r e false)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    simp [Function.update_self]
  · intro r hr s hs heq
    have hr' : r e = true := (Finset.mem_filter.mp hr).2
    have hs' : s e = true := (Finset.mem_filter.mp hs).2
    funext i
    by_cases hi : i = e
    · subst i
      exact hr'.trans hs'.symm
    · have h := congrFun heq i
      simpa [Function.update_of_ne hi] using h
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨Function.update s e true, ?_, ?_⟩
    · simp [Function.update_self]
    · funext i
      by_cases hi : i = e
      · subst i
        simp [Function.update_self, hs]
      · simp [Function.update_of_ne hi]

/-- Averaging over all `n` independent fair seed bits keeps exactly half the mass of
any fixed finite set. This is the elementary mask calculation used in fixed-vector
candidate-mass arguments. -/
theorem fair_seed_kept_weight (n : ℕ) (I : Finset (Fin n)) (w : Weights n) :
    (∑ r : Seed n, seedKeptWeight I w r) * 2 =
      (Fintype.card (Seed n) : ℝ) * (∑ e ∈ I, w e) := by
  classical
  unfold seedKeptWeight
  rw [Finset.sum_comm]
  have hcount (e : Fin n) :
      (∑ r : Seed n, if r e then (1 : ℝ) else 0) =
        (Fintype.card (Seed n) : ℝ) / 2 := by
    rw [show (∑ r : Seed n, if r e then (1 : ℝ) else 0) =
      (Finset.univ.filter fun r : Seed n => r e = true).card by
        simp]
    have hpartition :
        (Finset.univ.filter fun r : Seed n => r e = true) ∪
          (Finset.univ.filter fun r : Seed n => r e = false) = Finset.univ := by
      ext r
      simp
    have hdisjoint : Disjoint
        (Finset.univ.filter fun r : Seed n => r e = true)
        (Finset.univ.filter fun r : Seed n => r e = false) := by
      simp [Finset.disjoint_filter]
    have hcards :
        (Finset.univ.filter fun r : Seed n => r e = true).card +
          (Finset.univ.filter fun r : Seed n => r e = false).card =
          (Finset.univ : Finset (Seed n)).card := by
      rw [← Finset.card_union_of_disjoint hdisjoint, hpartition]
    have hfair := fair_seed_coordinate_count e
    have htwo : 2 * (Finset.univ.filter fun r : Seed n => r e = true).card =
        (Finset.univ : Finset (Seed n)).card := by
      omega
    have htwoR : (2 : ℝ) *
        ((Finset.univ.filter fun r : Seed n => r e = true).card : ℝ) =
        (Fintype.card (Seed n) : ℝ) := by
      have hcast := congrArg (fun k : ℕ => (k : ℝ)) htwo
      simpa using hcast
    nlinarith
  have hsum : ∀ e ∈ I, ∑ r : Seed n, (if r e then w e else 0) =
      (Fintype.card (Seed n) : ℝ) / 2 * w e := by
    intro e he
    rw [show (∑ r : Seed n, if r e then w e else 0) =
      w e * (∑ r : Seed n, if r e then (1 : ℝ) else 0) by
        calc
          _ = ∑ r : Seed n, w e * (if r e then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro r hr
            split_ifs <;> simp
          _ = _ := by rw [Finset.mul_sum] ]
    rw [hcount]
    ring
  calc
    (∑ e ∈ I, ∑ r : Seed n, if r e then w e else 0) * 2 =
        (∑ e ∈ I, (Fintype.card (Seed n) : ℝ) / 2 * w e) * 2 := by
        congr 1
        apply Finset.sum_congr rfl
        intro e he
        exact hsum e he
    _ = (Fintype.card (Seed n) : ℝ) * (∑ e ∈ I, w e) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      ring

end OAI.MatroidProphet
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
