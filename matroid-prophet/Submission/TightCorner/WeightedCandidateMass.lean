/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.OAI.Probability.MatroidProphet.Candidates
import Submission.TightCorner.Parameters

open Finset
open OAI.MatroidProphet

namespace TightCorner

/-- For a candidate test unaffected by membership of its own label, biased product
sampling transfers mass from the candidate side to the sampled-greedy side with the
exact odds ratio. -/
private lemma biased_coordinate_balance {n : ℕ} (V : Finset (Fin n)) (e : Fin n)
    (he : e ∈ V) (p : Fin n → Finset (Fin n) → Prop) [DecidablePred (p e)]
    (hp : ∀ H, p e (insert e H) ↔ p e H) (c q : ℝ) :
    q * bitsExpectation (fun _ : Fin n => q) V
        (fun H => if e ∈ H then 0 else if p e H then c else 0) =
      (1 - q) * bitsExpectation (fun _ : Fin n => q) V
        (fun H => if e ∈ H then (if p e H then c else 0) else 0) := by
  classical
  let qfun : Fin n → ℝ := fun _ => q
  have hCand0 : bitsExpectation qfun (V.erase e)
      (fun H => if e ∈ H then 0 else if p e H then c else 0) =
      bitsExpectation qfun (V.erase e) (fun H => if p e H then c else 0) := by
    apply bitsExpectation_congr
    intro H hH
    have hnot : e ∉ H := fun hh => (Finset.mem_erase.mp (hH hh)).1 rfl
    simp [hnot]
  have hCand1 : bitsExpectation qfun (V.erase e)
      (fun H => if e ∈ insert e H then 0 else if p e (insert e H) then c else 0) = 0 := by
    simp only [Finset.mem_insert_self, ite_true]
    exact bitsExpectation_const qfun (V.erase e) 0
  have hGreedy0 : bitsExpectation qfun (V.erase e)
      (fun H => if e ∈ H then (if p e H then c else 0) else 0) = 0 := by
    calc
      _ = bitsExpectation qfun (V.erase e) (fun _ => 0) := by
        apply bitsExpectation_congr
        intro H hH
        have hnot : e ∉ H := fun hh => (Finset.mem_erase.mp (hH hh)).1 rfl
        simp [hnot]
      _ = 0 := bitsExpectation_const qfun (V.erase e) 0
  have hGreedy1 : bitsExpectation qfun (V.erase e)
      (fun H => if e ∈ insert e H then (if p e (insert e H) then c else 0) else 0) =
      bitsExpectation qfun (V.erase e) (fun H => if p e H then c else 0) := by
    apply bitsExpectation_congr
    intro H _
    simp [hp H]
  have hc : bitsExpectation qfun V
      (fun H => if e ∈ H then 0 else if p e H then c else 0) =
      (1 - q) * bitsExpectation qfun (V.erase e) (fun H => if p e H then c else 0) := by
    conv_lhs => rw [← Finset.insert_erase he]
    rw [bitsExpectation_insert qfun (V.erase e) e (by simp), hCand0, hCand1]
    simp only [qfun]
    ring
  have hg : bitsExpectation qfun V
      (fun H => if e ∈ H then (if p e H then c else 0) else 0) =
      q * bitsExpectation qfun (V.erase e) (fun H => if p e H then c else 0) := by
    conv_lhs => rw [← Finset.insert_erase he]
    rw [bitsExpectation_insert qfun (V.erase e) e (by simp), hGreedy0, hGreedy1]
    simp only [qfun]
    ring
  rw [hc, hg]
  ring

/-- Candidate mass and greedy mass have the exact biased-mask odds relation. -/
theorem biased_candidate_mass_eq_greedy {n : ℕ} (M : Matroid (Fin n))
    (time : Fin n → ℕ) (V : Finset (Fin n)) (w : Weights n) (q : ℝ) :
    q * bitsExpectation (fun _ : Fin n => q) V
        (fun H => ∑ e ∈ Candidates.candidates M time V H, w e) =
      (1 - q) * bitsExpectation (fun _ : Fin n => q) V
        (fun H => ∑ e ∈ Candidates.greedy M time H, w e) := by
  classical
  let test : Fin n → Finset (Fin n) → Prop :=
    fun e H => e ∉ M.closure (Candidates.prior time H e)
  letI : ∀ e : Fin n, DecidablePred (test e) := fun e H => Classical.propDecidable _
  have hc (H : Finset (Fin n)) (hHV : H ⊆ V) :
      (∑ e ∈ Candidates.candidates M time V H, w e) =
        ∑ e ∈ V, if e ∈ H then 0 else if test e H then w e else 0 := by
    have hset : Candidates.candidates M time V H =
        V.filter (fun e => e ∉ H ∧ test e H) := by
      ext e
      simp [Candidates.candidates, test, and_assoc]
    rw [hset, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e ∈ H <;> simp [he, test]
  have hg (H : Finset (Fin n)) (hHV : H ⊆ V) :
      (∑ e ∈ Candidates.greedy M time H, w e) =
        ∑ e ∈ V, if e ∈ H then (if test e H then w e else 0) else 0 := by
    have hset : Candidates.greedy M time H =
        V.filter (fun e => e ∈ H ∧ test e H) := by
      ext e
      simp only [Finset.mem_filter, Candidates.greedy]
      constructor
      · rintro ⟨heH, ht⟩
        exact ⟨hHV heH, heH, ht⟩
      · rintro ⟨_, heH, ht⟩
        exact ⟨heH, ht⟩
    rw [hset, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e ∈ H <;> simp [he, test]
  let qfun : Fin n → ℝ := fun _ => q
  have hCand : bitsExpectation qfun V
      (fun H => ∑ e ∈ Candidates.candidates M time V H, w e) =
      ∑ e ∈ V, bitsExpectation qfun V
        (fun H => if e ∈ H then 0 else if test e H then w e else 0) := by
    calc
      _ = bitsExpectation qfun V
          (fun H => ∑ e ∈ V, if e ∈ H then 0 else if test e H then w e else 0) := by
        apply bitsExpectation_congr
        intro H hH
        exact hc H hH
      _ = _ := by
        exact Candidates.expectation_sum qfun V V
          (fun e H => if e ∈ H then 0 else if test e H then w e else 0)
  have hGreedy : bitsExpectation qfun V
      (fun H => ∑ e ∈ Candidates.greedy M time H, w e) =
      ∑ e ∈ V, bitsExpectation qfun V
        (fun H => if e ∈ H then (if test e H then w e else 0) else 0) := by
    calc
      _ = bitsExpectation qfun V
          (fun H => ∑ e ∈ V, if e ∈ H then (if test e H then w e else 0) else 0) := by
        apply bitsExpectation_congr
        intro H hH
        exact hg H hH
      _ = _ := by
        exact Candidates.expectation_sum qfun V V
          (fun e H => if e ∈ H then (if test e H then w e else 0) else 0)
  rw [hCand, hGreedy, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hinv (H : Finset (Fin n)) : test e (insert e H) ↔ test e H := by
    simp [test, Candidates.prior_insert_self]
  exact biased_coordinate_balance V e he test hinv (w e) q

/-- With an `h` inclusion mask, candidate mass is at most `(1 - h) / h` times the offline
optimum. The bound is independent of the priority order; no sign assumption on the weights
is needed for this one-sided inequality. -/
theorem candidate_mass_h_le_optimum {n : ℕ} (M : Matroid (Fin n))
    (time : Fin n → ℕ) (ht : Function.Injective time) (V : Finset (Fin n))
    (hground : ∀ e ∈ V, e ∈ M.E) (w : Weights n) :
    bitsExpectation (fun _ : Fin n => (h : ℝ)) V
        (fun H => ∑ e ∈ Candidates.candidates M time V H, w e) ≤
      ((1 - (h : ℝ)) / (h : ℝ)) * optimum M w := by
  have hpos : (0 : ℝ) < (h : ℝ) := by norm_num [h]
  have hrel := biased_candidate_mass_eq_greedy M time V w (h : ℝ)
  have hgreedy : bitsExpectation (fun _ : Fin n => (h : ℝ)) V
      (fun H => ∑ e ∈ Candidates.greedy M time H, w e) ≤ optimum M w := by
    calc
      _ ≤ bitsExpectation (fun _ : Fin n => (h : ℝ)) V (fun _ => optimum M w) := by
        apply bitsExpectation_mono (q := fun _ : Fin n => (h : ℝ))
          (hq0 := by intro e; norm_num [h]) (hq1 := by intro e; norm_num [h]) V
        intro H hH
        exact sum_le_optimum M w _
          (Candidates.greedy_indep M time ht H (fun e he => hground e (hH he)))
      _ = optimum M w := bitsExpectation_const _ _ _
  have hscale := mul_le_mul_of_nonneg_left hgreedy
    (show (0 : ℝ) ≤ 1 - (h : ℝ) by norm_num [h])
  -- hscale : (1-h) * greedyExpect ≤ (1-h) * optimum; hrel : h * cand = (1-h) * greedyExpect
  have hkey : (1 - (h : ℝ)) * bitsExpectation (fun _ : Fin n => (h : ℝ)) V
        (fun H => ∑ e ∈ Candidates.greedy M time H, w e) ≤
      (1 - (h : ℝ)) * optimum M w := hscale
  rw [← hrel] at hkey
  have hcan : (h : ℝ) * bitsExpectation (fun _ : Fin n => (h : ℝ)) V
        (fun H => ∑ e ∈ Candidates.candidates M time V H, w e) ≤
      (1 - (h : ℝ)) * optimum M w := hkey
  rw [show ((1 - (h : ℝ)) / (h : ℝ)) * optimum M w =
      ((h : ℝ)⁻¹) * ((1 - (h : ℝ)) * optimum M w) by rw [div_eq_mul_inv]; ring]
  have h2 : (h : ℝ) * bitsExpectation (fun _ : Fin n => (h : ℝ)) V
        (fun H => ∑ e ∈ Candidates.candidates M time V H, w e) ≤
      (h : ℝ) * (((h : ℝ)⁻¹) * ((1 - (h : ℝ)) * optimum M w)) := by
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]; exact hcan
  exact le_of_mul_le_mul_left h2 hpos

/-- A fixed set retains exactly its non-membership probability in expected weight
under a product mask. This is the first equality in the manuscript's candidate-mass
accounting, generalized from fair masks to arbitrary constant density. -/
theorem biased_expected_sdiff_mass {n : ℕ} (V I : Finset (Fin n))
    (hIV : I ⊆ V) (w : Weights n) (q : ℝ) :
    bitsExpectation (fun _ : Fin n => q) V
        (fun H => ∑ e ∈ I \ H, w e) =
      (1 - q) * ∑ e ∈ I, w e := by
  classical
  let qfun : Fin n → ℝ := fun _ => q
  have hsum (H : Finset (Fin n)) :
      (∑ e ∈ I \ H, w e) = ∑ e ∈ I, if e ∉ H then w e else 0 := by
    rw [Finset.sdiff_eq_filter, Finset.sum_filter]
  simp_rw [hsum]
  rw [Candidates.expectation_sum]
  calc
    (∑ e ∈ I, bitsExpectation qfun V
        (fun H => if e ∉ H then w e else 0)) =
        ∑ e ∈ I, (1 - qfun e) * w e := by
      apply Finset.sum_congr rfl
      intro e he
      exact Candidates.expectation_not_mem qfun V e (hIV he) (w e)
    _ = (1 - q) * ∑ e ∈ I, w e := by
      simp only [qfun]
      rw [← Finset.mul_sum]

/-- Specialization to the manuscript's `h` inclusion mask: the hidden optimum's
surviving part has expected weight `1 - h` of its weight. -/
theorem hidden_optimum_mass_h {n : ℕ} (V I : Finset (Fin n))
    (hIV : I ⊆ V) (w : Weights n) :
    bitsExpectation (fun _ : Fin n => (h : ℝ)) V
        (fun H => ∑ e ∈ I \ H, w e) =
      (1 - (h : ℝ)) * ∑ e ∈ I, w e := by
  rw [biased_expected_sdiff_mass V I hIV w (h : ℝ)]

/-- Under `bitsExpectation`, the membership indicator of a sampled coordinate has its
specified Bernoulli mean. -/
lemma bitsExpectation_mem {α : Type*} [DecidableEq α] (q : α → ℝ)
    (V : Finset α) (e : α) (he : e ∈ V) :
    bitsExpectation q V (fun S => if e ∈ S then 1 else 0) = q e := by
  classical
  have hno : bitsExpectation q (V.erase e) (fun S => if e ∈ S then 1 else 0) = 0 := by
    calc
      _ = bitsExpectation q (V.erase e) (fun _ => 0) := by
        apply bitsExpectation_congr
        intro S hS
        have hn : e ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
        simp [hn]
      _ = 0 := bitsExpectation_const q (V.erase e) 0
  have hyes : bitsExpectation q (V.erase e)
      (fun S => if e ∈ insert e S then 1 else 0) = 1 := by
    simp only [Finset.mem_insert_self, if_pos]
    exact bitsExpectation_const q (V.erase e) 1
  calc
    _ = bitsExpectation q (insert e (V.erase e)) (fun S => if e ∈ S then 1 else 0) := by
      rw [Finset.insert_erase he]
    _ = (1 - q e) * 0 + q e * 1 := by
      rw [bitsExpectation_insert q (V.erase e) e (by simp), hno, hyes]
    _ = q e := by ring

/-- Two distinct independent sampled coordinates are simultaneously present with
probability equal to the product of their rates. -/
lemma bitsExpectation_mem_pair {α : Type*} [DecidableEq α] (q : α → ℝ)
    (V : Finset α) (a b : α) (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) :
    bitsExpectation q V (fun S => if a ∈ S ∧ b ∈ S then 1 else 0) = q a * q b := by
  classical
  have hno : bitsExpectation q (V.erase a)
      (fun S => if a ∈ S ∧ b ∈ S then 1 else 0) = 0 := by
    calc
      _ = bitsExpectation q (V.erase a) (fun _ => 0) := by
        apply bitsExpectation_congr
        intro S hS
        have hna : a ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
        simp [hna]
      _ = 0 := bitsExpectation_const q (V.erase a) 0
  have hyes : bitsExpectation q (V.erase a)
      (fun S => if a ∈ insert a S ∧ b ∈ insert a S then 1 else 0) = q b := by
    have hb' : b ∈ V.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    calc
      _ = bitsExpectation q (V.erase a) (fun S => if b ∈ S then 1 else 0) := by
        congr 1
        funext S
        simp [hab.symm]
      _ = q b := bitsExpectation_mem q (V.erase a) b hb'
  calc
    _ = bitsExpectation q (insert a (V.erase a))
        (fun S => if a ∈ S ∧ b ∈ S then 1 else 0) := by
      rw [Finset.insert_erase ha]
    _ = (1 - q a) * 0 + q a * q b := by
      rw [bitsExpectation_insert q (V.erase a) a (by simp), hno, hyes]
    _ = q a * q b := by ring

/-- The indicator that a two-fair-bit block is not the all-true word has probability
3/4; this is the per-coordinate `h=3/4` mask used by the target seed. -/
lemma fair_pair_not_both_probability {α : Type*} [DecidableEq α]
    (V : Finset α) (a b : α) (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) :
    bitsExpectation (fun _ : α => (1 / 2 : ℝ)) V
        (fun S => if a ∈ S ∧ b ∈ S then 0 else 1) = 3 / 4 := by
  have hp := bitsExpectation_mem_pair (fun _ : α => (1 / 2 : ℝ)) V a b ha hb hab
  have hsum : bitsExpectation (fun _ : α => (1 / 2 : ℝ)) V
      (fun S => (if a ∈ S ∧ b ∈ S then 1 else 0) +
        (if a ∈ S ∧ b ∈ S then 0 else 1)) = 1 := by
    rw [bitsExpectation_congr]
    · exact bitsExpectation_const _ _ 1
    · intro S _
      by_cases h : a ∈ S ∧ b ∈ S <;> simp [h]
  rw [bitsExpectation_add] at hsum
  rw [hp] at hsum
  norm_num at hsum ⊢
  linarith

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
