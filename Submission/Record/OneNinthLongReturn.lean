/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Record.OneNinthHeavyReturn
import Submission.OAI.Combinatorics.ProgressionColoring.LongPeriodColoring
import Submission.OAI.Combinatorics.ProgressionColoring.HeavyReturnFinPath
import Submission.OAI.Combinatorics.ProgressionColoring.HeavyReturnWidth

namespace OAI.QuantitativeVanDerWaerden

open AnchoredPatterns
open scoped Classical

/-! A linear denominator cutoff and its application to the one-ninth return
geometry. The generic block argument keeps the stationary-width and
coverage assumptions separate from grid regularity. -/

/-- At least half the positions in a full long-period block are regular.
The coordinate count is proved by the rational-grid theorem, including grid
multiplicity, using any positive common lower bound `B` for the reduced
denominators. -/
theorem long_block_regular_card_of_denominator {D h B : ℕ} (hh : 0 < h) (hB : 0 < B)
    (rotating : Finset (Fin D)) (Y : Fin h → Fin D → ℝ)
    (y v : Fin D → ℝ) (a : Fin D → ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hpath : ∀ i ∈ rotating, ∀ z, ∃ e : ℤ,
      Y z i - y i - (z.val : ℝ) / h * ((a i : ℝ) + v i) = e)
    (hdrift : ∀ i ∈ rotating, |v i| < η)
    (hperiod : ∀ i ∈ rotating, B ≤ h / Nat.gcd h (a i))
    (hsmall : (D : ℝ) * (4 * η + 1 / (B : ℝ)) ≤ 1 / 2) :
    (h : ℝ) / 2 ≤
      ((Finset.univ.filter fun z => ∀ i ∈ rotating, η ≤ rho (Y z i)).card : ℝ) := by
  classical
  let bad : Fin D → Finset (Fin h) := fun i =>
    Finset.univ.filter fun z => rho (Y z i) < η
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hcount : ∀ i ∈ rotating, ((bad i).card : ℝ) ≤
      (h : ℝ) * (4 * η + 1 / (B : ℝ)) := by
    intro i hi
    let grid : Finset (Fin h) := Finset.univ.filter fun z =>
      rho (y i + (z.val : ℝ) * (a i : ℝ) / h) < 2 * η
    have hsubset : bad i ⊆ grid := by
      intro z hz
      have hbad : rho (Y z i) < η := (Finset.mem_filter.mp hz).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ z, ?_⟩
      exact nonregular_implies_grid_near hh z (hpath i hi z) (hdrift i hi) hbad
    have hcard : ((bad i).card : ℝ) ≤ (grid.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubset
    have hgrid : (grid.card : ℝ) ≤
        (h : ℝ) * (4 * η + 1 / (h / Nat.gcd h (a i) : ℕ)) :=
      rational_grid_rho_count_le h (a i) hh (y i) η hη
    have hperiodR : (B : ℝ) ≤ (h / Nat.gcd h (a i) : ℕ) := by
      exact_mod_cast hperiod i hi
    have hrec : 1 / ((h / Nat.gcd h (a i) : ℕ) : ℝ) ≤ 1 / (B : ℝ) :=
      one_div_le_one_div_of_le hBpos hperiodR
    exact (hcard.trans hgrid).trans
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg h))
  rw [regular_positions_eq_complement]
  exact regular_count_of_coordinate_bounds rotating bad (by positivity) hcount hsmall

/-- The rational-grid error at the actual cut width is small already at
reduced denominators at least `4 * D`. -/
theorem long_block_regular_card_at_four_dimension {D h : ℕ} (hh : 0 < h) (hD : 0 < D)
    (rotating : Finset (Fin D)) (Y : Fin h → Fin D → ℝ)
    (y v : Fin D → ℝ) (a : Fin D → ℕ)
    (hpath : ∀ i ∈ rotating, ∀ z, ∃ e : ℤ,
      Y z i - y i - (z.val : ℝ) / h * ((a i : ℝ) + v i) = e)
    (hdrift : ∀ i ∈ rotating, |v i| < 1 / (1000 * (D : ℝ)))
    (hperiod : ∀ i ∈ rotating, 4 * D ≤ h / Nat.gcd h (a i)) :
    (h : ℝ) / 2 ≤
      ((Finset.univ.filter fun z => ∀ i ∈ rotating,
        1 / (1000 * (D : ℝ)) ≤ rho (Y z i)).card : ℝ) := by
  apply long_block_regular_card_of_denominator (B := 4 * D) hh (by omega)
    rotating Y y v a _ (by positivity) hpath hdrift hperiod
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  push_cast
  have heq : (D : ℝ) * (4 * (1 / (1000 * (D : ℝ))) + 1 / (4 * (D : ℝ))) =
      4 / 1000 + 1 / 4 := by field_simp
  rw [heq]
  norm_num

/-- Every actual block satisfying the return-path bounds and containing a
heavy anchor is eligible for the recorded-pattern family. Neither half-block
regularity, distinct labels, nor stationary widths are assumed. -/
theorem heavy_long_block_eligible_at_four_dimension {D h : ℕ}
    (n : ℕ) (hn : 0 < n) (A : AdaptiveMesh) (R : Realization D)
    (lambda : ℕ) (t : Fin D → Fin h) (hh : 0 < h) (hD : 0 < D)
    (hprimitive : PrimitiveVector h (fun i => ((t i).val : ℤ)))
    (hfirst : ∀ i, |R.u i| ≤ 1 / (n : ℝ))
    (hscale : 2 * (h : ℝ) * (1 / (n : ℝ)) < 1)
    (hrotating : ∀ i, ¬ stationary lambda t i → |R.v i| ≤ A.H)
    (hnear : ∀ i, ¬ stationary lambda t i → |R.v i| < 1 / (1000 * (D : ℝ)))
    (hperiod : ∀ i, ¬ stationary lambda t i →
      4 * D ≤ h / Nat.gcd h (lambda * (t i).val))
    (anchor : Fin h) (M k : ℝ) (hsmall : 2 * M / k ≤ 1 / 16)
    (hheavy : ∀ i, stationary lambda t i → |R.v i| ≤
      (2 * M / k) * A.width (A.meshLabel (secondPath R lambda t anchor i))) :
    EligibleRealization n hn A (1 / (1000 * (D : ℝ))) lambda t R := by
  classical
  let rotating : Finset (Fin D) := Finset.univ.filter fun i => ¬ stationary lambda t i
  have hregular := long_block_regular_card_at_four_dimension hh hD rotating
    (fun z i => secondPath R lambda t z i) R.y R.v
    (fun i => lambda * (t i).val)
    (by
      intro i _ z
      refine ⟨0, ?_⟩
      simp only [secondPath, Nat.cast_mul, Int.cast_zero]
      ring)
    (by intro i hi; exact hnear i (Finset.mem_filter.mp hi).2)
    (by intro i hi; exact hperiod i (Finset.mem_filter.mp hi).2)
  have hregular' : (h : ℝ) / 2 ≤
      ((regularPositions (1 / (1000 * (D : ℝ))) R lambda t).card : ℝ) := by
    have hpositions : regularPositions (1 / (1000 * (D : ℝ))) R lambda t =
        Finset.univ.filter (fun z : Fin h => ∀ i ∈ rotating,
          1 / (1000 * (D : ℝ)) ≤ rho (secondPath R lambda t z i)) := by
      ext z
      simp [regularPositions, regular, rotating]
    rw [hpositions]
    exact hregular
  refine ⟨?_, ?_, hfirst, hrotating, ?_⟩
  · have hr : (h : ℝ) ≤ 2 *
        ((regularPositions (1 / (1000 * (D : ℝ))) R lambda t).card : ℝ) := by
      linarith
    exact_mod_cast hr
  · intro z w _ _ heq
    exact full_block_fullLabel_injective n hn A R lambda t hh hprimitive hfirst hscale heq
  · intro i hi z _
    have hstationary : (h : ℤ) ∣ ((lambda * (t i).val : ℕ) : ℤ) := by
      exact_mod_cast hi
    apply stationary_full_block_width A (fun z => secondPath R lambda t z i)
      hh hstationary (y := R.y i) (v := R.v i) ?_ anchor ?_ z
    · intro w
      refine ⟨0, ?_⟩
      simp only [secondPath, Nat.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_zero]
      ring
    · exact stationary_relative_width_threshold
        (A.width_pos (A.meshLabel (secondPath R lambda t anchor i))).le hsmall (hheavy i hi)

theorem long_block_regular_card_at_four_dimension_10000 {D h : ℕ} (hh : 0 < h) (hD : 0 < D)
    (rotating : Finset (Fin D)) (Y : Fin h → Fin D → ℝ)
    (y v : Fin D → ℝ) (a : Fin D → ℕ)
    (hpath : ∀ i ∈ rotating, ∀ z, ∃ e : ℤ,
      Y z i - y i - (z.val : ℝ) / h * ((a i : ℝ) + v i) = e)
    (hdrift : ∀ i ∈ rotating, |v i| < 1 / (10000 * (D : ℝ)))
    (hperiod : ∀ i ∈ rotating, 4 * D ≤ h / Nat.gcd h (a i)) :
    (h : ℝ) / 2 ≤
      ((Finset.univ.filter fun z => ∀ i ∈ rotating,
        1 / (10000 * (D : ℝ)) ≤ rho (Y z i)).card : ℝ) := by
  apply long_block_regular_card_of_denominator (B := 4 * D) hh (by omega)
    rotating Y y v a _ (by positivity) hpath hdrift hperiod
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  push_cast
  have heq : (D : ℝ) * (4 * (1 / (10000 * (D : ℝ))) + 1 / (4 * (D : ℝ))) =
      4 / 10000 + 1 / 4 := by field_simp
  rw [heq]
  norm_num

/-- Every actual block satisfying the return-path bounds and containing a
heavy anchor is eligible for the recorded-pattern family. Neither half-block
regularity, distinct labels, nor stationary widths are assumed. -/
theorem heavy_long_block_eligible_at_four_dimension_10000 {D h : ℕ}
    (n : ℕ) (hn : 0 < n) (A : AdaptiveMesh) (R : Realization D)
    (lambda : ℕ) (t : Fin D → Fin h) (hh : 0 < h) (hD : 0 < D)
    (hprimitive : PrimitiveVector h (fun i => ((t i).val : ℤ)))
    (hfirst : ∀ i, |R.u i| ≤ 1 / (n : ℝ))
    (hscale : 2 * (h : ℝ) * (1 / (n : ℝ)) < 1)
    (hrotating : ∀ i, ¬ stationary lambda t i → |R.v i| ≤ A.H)
    (hnear : ∀ i, ¬ stationary lambda t i → |R.v i| < 1 / (10000 * (D : ℝ)))
    (hperiod : ∀ i, ¬ stationary lambda t i →
      4 * D ≤ h / Nat.gcd h (lambda * (t i).val))
    (anchor : Fin h) (M k : ℝ) (hsmall : 2 * M / k ≤ 1 / 16)
    (hheavy : ∀ i, stationary lambda t i → |R.v i| ≤
      (2 * M / k) * A.width (A.meshLabel (secondPath R lambda t anchor i))) :
    EligibleRealization n hn A (1 / (10000 * (D : ℝ))) lambda t R := by
  classical
  let rotating : Finset (Fin D) := Finset.univ.filter fun i => ¬ stationary lambda t i
  have hregular := long_block_regular_card_at_four_dimension_10000 hh hD rotating
    (fun z i => secondPath R lambda t z i) R.y R.v
    (fun i => lambda * (t i).val)
    (by
      intro i _ z
      refine ⟨0, ?_⟩
      simp only [secondPath, Nat.cast_mul, Int.cast_zero]
      ring)
    (by intro i hi; exact hnear i (Finset.mem_filter.mp hi).2)
    (by intro i hi; exact hperiod i (Finset.mem_filter.mp hi).2)
  have hregular' : (h : ℝ) / 2 ≤
      ((regularPositions (1 / (10000 * (D : ℝ))) R lambda t).card : ℝ) := by
    have hpositions : regularPositions (1 / (10000 * (D : ℝ))) R lambda t =
        Finset.univ.filter (fun z : Fin h => ∀ i ∈ rotating,
          1 / (10000 * (D : ℝ)) ≤ rho (secondPath R lambda t z i)) := by
      ext z
      simp [regularPositions, regular, rotating]
    rw [hpositions]
    exact hregular
  refine ⟨?_, ?_, hfirst, hrotating, ?_⟩
  · have hr : (h : ℝ) ≤ 2 *
        ((regularPositions (1 / (10000 * (D : ℝ))) R lambda t).card : ℝ) := by
      linarith
    exact_mod_cast hr
  · intro z w _ _ heq
    exact full_block_fullLabel_injective n hn A R lambda t hh hprimitive hfirst hscale heq
  · intro i hi z _
    have hstationary : (h : ℤ) ∣ ((lambda * (t i).val : ℕ) : ℤ) := by
      exact_mod_cast hi
    apply stationary_full_block_width A (fun z => secondPath R lambda t z i)
      hh hstationary (y := R.y i) (v := R.v i) ?_ anchor ?_ z
    · intro w
      refine ⟨0, ?_⟩
      simp only [secondPath, Nat.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_zero]
      ring
    · exact stationary_relative_width_threshold
        (A.width_pos (A.meshLabel (secondPath R lambda t anchor i))).le hsmall (hheavy i hi)


/-- Finer-truncation variants at `1 / (100000 * D)`. -/
theorem long_block_regular_card_at_four_dimension_100000 {D h : ℕ} (hh : 0 < h) (hD : 0 < D)
    (rotating : Finset (Fin D)) (Y : Fin h → Fin D → ℝ)
    (y v : Fin D → ℝ) (a : Fin D → ℕ)
    (hpath : ∀ i ∈ rotating, ∀ z, ∃ e : ℤ,
      Y z i - y i - (z.val : ℝ) / h * ((a i : ℝ) + v i) = e)
    (hdrift : ∀ i ∈ rotating, |v i| < 1 / (100000 * (D : ℝ)))
    (hperiod : ∀ i ∈ rotating, 4 * D ≤ h / Nat.gcd h (a i)) :
    (h : ℝ) / 2 ≤
      ((Finset.univ.filter fun z => ∀ i ∈ rotating,
        1 / (100000 * (D : ℝ)) ≤ rho (Y z i)).card : ℝ) := by
  apply long_block_regular_card_of_denominator (B := 4 * D) hh (by omega)
    rotating Y y v a _ (by positivity) hpath hdrift hperiod
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  push_cast
  have heq : (D : ℝ) * (4 * (1 / (100000 * (D : ℝ))) + 1 / (4 * (D : ℝ))) =
      4 / 100000 + 1 / 4 := by field_simp
  rw [heq]
  norm_num

/-- Every actual block satisfying the return-path bounds and containing a
heavy anchor is eligible for the recorded-pattern family. Neither half-block
regularity, distinct labels, nor stationary widths are assumed. -/
theorem heavy_long_block_eligible_at_four_dimension_100000 {D h : ℕ}
    (n : ℕ) (hn : 0 < n) (A : AdaptiveMesh) (R : Realization D)
    (lambda : ℕ) (t : Fin D → Fin h) (hh : 0 < h) (hD : 0 < D)
    (hprimitive : PrimitiveVector h (fun i => ((t i).val : ℤ)))
    (hfirst : ∀ i, |R.u i| ≤ 1 / (n : ℝ))
    (hscale : 2 * (h : ℝ) * (1 / (n : ℝ)) < 1)
    (hrotating : ∀ i, ¬ stationary lambda t i → |R.v i| ≤ A.H)
    (hnear : ∀ i, ¬ stationary lambda t i → |R.v i| < 1 / (100000 * (D : ℝ)))
    (hperiod : ∀ i, ¬ stationary lambda t i →
      4 * D ≤ h / Nat.gcd h (lambda * (t i).val))
    (anchor : Fin h) (M k : ℝ) (hsmall : 2 * M / k ≤ 1 / 16)
    (hheavy : ∀ i, stationary lambda t i → |R.v i| ≤
      (2 * M / k) * A.width (A.meshLabel (secondPath R lambda t anchor i))) :
    EligibleRealization n hn A (1 / (100000 * (D : ℝ))) lambda t R := by
  classical
  let rotating : Finset (Fin D) := Finset.univ.filter fun i => ¬ stationary lambda t i
  have hregular := long_block_regular_card_at_four_dimension_100000 hh hD rotating
    (fun z i => secondPath R lambda t z i) R.y R.v
    (fun i => lambda * (t i).val)
    (by
      intro i _ z
      refine ⟨0, ?_⟩
      simp only [secondPath, Nat.cast_mul, Int.cast_zero]
      ring)
    (by intro i hi; exact hnear i (Finset.mem_filter.mp hi).2)
    (by intro i hi; exact hperiod i (Finset.mem_filter.mp hi).2)
  have hregular' : (h : ℝ) / 2 ≤
      ((regularPositions (1 / (100000 * (D : ℝ))) R lambda t).card : ℝ) := by
    have hpositions : regularPositions (1 / (100000 * (D : ℝ))) R lambda t =
        Finset.univ.filter (fun z : Fin h => ∀ i ∈ rotating,
          1 / (100000 * (D : ℝ)) ≤ rho (secondPath R lambda t z i)) := by
      ext z
      simp [regularPositions, regular, rotating]
    rw [hpositions]
    exact hregular
  refine ⟨?_, ?_, hfirst, hrotating, ?_⟩
  · have hr : (h : ℝ) ≤ 2 *
        ((regularPositions (1 / (100000 * (D : ℝ))) R lambda t).card : ℝ) := by
      linarith
    exact_mod_cast hr
  · intro z w _ _ heq
    exact full_block_fullLabel_injective n hn A R lambda t hh hprimitive hfirst hscale heq
  · intro i hi z _
    have hstationary : (h : ℤ) ∣ ((lambda * (t i).val : ℕ) : ℤ) := by
      exact_mod_cast hi
    apply stationary_full_block_width A (fun z => secondPath R lambda t z i)
      hh hstationary (y := R.y i) (v := R.v i) ?_ anchor ?_ z
    · intro w
      refine ⟨0, ?_⟩
      simp only [secondPath, Nat.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_zero]
      ring
    · exact stationary_relative_width_threshold
        (A.width_pos (A.meshLabel (secondPath R lambda t anchor i))).le hsmall (hheavy i hi)




theorem long_block_regular_card_at_four_dimension_1000000 {D h : ℕ} (hh : 0 < h) (hD : 0 < D)
    (rotating : Finset (Fin D)) (Y : Fin h → Fin D → ℝ)
    (y v : Fin D → ℝ) (a : Fin D → ℕ)
    (hpath : ∀ i ∈ rotating, ∀ z, ∃ e : ℤ,
      Y z i - y i - (z.val : ℝ) / h * ((a i : ℝ) + v i) = e)
    (hdrift : ∀ i ∈ rotating, |v i| < 1 / (1000000 * (D : ℝ)))
    (hperiod : ∀ i ∈ rotating, 4 * D ≤ h / Nat.gcd h (a i)) :
    (h : ℝ) / 2 ≤
      ((Finset.univ.filter fun z => ∀ i ∈ rotating,
        1 / (1000000 * (D : ℝ)) ≤ rho (Y z i)).card : ℝ) := by
  apply long_block_regular_card_of_denominator (B := 4 * D) hh (by omega)
    rotating Y y v a _ (by positivity) hpath hdrift hperiod
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  push_cast
  have heq : (D : ℝ) * (4 * (1 / (1000000 * (D : ℝ))) + 1 / (4 * (D : ℝ))) =
      4 / 1000000 + 1 / 4 := by field_simp
  rw [heq]
  norm_num

/-- Every actual block satisfying the return-path bounds and containing a
heavy anchor is eligible for the recorded-pattern family. Neither half-block
regularity, distinct labels, nor stationary widths are assumed. -/
theorem heavy_long_block_eligible_at_four_dimension_1000000 {D h : ℕ}
    (n : ℕ) (hn : 0 < n) (A : AdaptiveMesh) (R : Realization D)
    (lambda : ℕ) (t : Fin D → Fin h) (hh : 0 < h) (hD : 0 < D)
    (hprimitive : PrimitiveVector h (fun i => ((t i).val : ℤ)))
    (hfirst : ∀ i, |R.u i| ≤ 1 / (n : ℝ))
    (hscale : 2 * (h : ℝ) * (1 / (n : ℝ)) < 1)
    (hrotating : ∀ i, ¬ stationary lambda t i → |R.v i| ≤ A.H)
    (hnear : ∀ i, ¬ stationary lambda t i → |R.v i| < 1 / (1000000 * (D : ℝ)))
    (hperiod : ∀ i, ¬ stationary lambda t i →
      4 * D ≤ h / Nat.gcd h (lambda * (t i).val))
    (anchor : Fin h) (M k : ℝ) (hsmall : 2 * M / k ≤ 1 / 16)
    (hheavy : ∀ i, stationary lambda t i → |R.v i| ≤
      (2 * M / k) * A.width (A.meshLabel (secondPath R lambda t anchor i))) :
    EligibleRealization n hn A (1 / (1000000 * (D : ℝ))) lambda t R := by
  classical
  let rotating : Finset (Fin D) := Finset.univ.filter fun i => ¬ stationary lambda t i
  have hregular := long_block_regular_card_at_four_dimension_1000000 hh hD rotating
    (fun z i => secondPath R lambda t z i) R.y R.v
    (fun i => lambda * (t i).val)
    (by
      intro i _ z
      refine ⟨0, ?_⟩
      simp only [secondPath, Nat.cast_mul, Int.cast_zero]
      ring)
    (by intro i hi; exact hnear i (Finset.mem_filter.mp hi).2)
    (by intro i hi; exact hperiod i (Finset.mem_filter.mp hi).2)
  have hregular' : (h : ℝ) / 2 ≤
      ((regularPositions (1 / (1000000 * (D : ℝ))) R lambda t).card : ℝ) := by
    have hpositions : regularPositions (1 / (1000000 * (D : ℝ))) R lambda t =
        Finset.univ.filter (fun z : Fin h => ∀ i ∈ rotating,
          1 / (1000000 * (D : ℝ)) ≤ rho (secondPath R lambda t z i)) := by
      ext z
      simp [regularPositions, regular, rotating]
    rw [hpositions]
    exact hregular
  refine ⟨?_, ?_, hfirst, hrotating, ?_⟩
  · have hr : (h : ℝ) ≤ 2 *
        ((regularPositions (1 / (1000000 * (D : ℝ))) R lambda t).card : ℝ) := by
      linarith
    exact_mod_cast hr
  · intro z w _ _ heq
    exact full_block_fullLabel_injective n hn A R lambda t hh hprimitive hfirst hscale heq
  · intro i hi z _
    have hstationary : (h : ℤ) ∣ ((lambda * (t i).val : ℕ) : ℤ) := by
      exact_mod_cast hi
    apply stationary_full_block_width A (fun z => secondPath R lambda t z i)
      hh hstationary (y := R.y i) (v := R.v i) ?_ anchor ?_ z
    · intro w
      refine ⟨0, ?_⟩
      simp only [secondPath, Nat.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_zero]
      ring
    · exact stationary_relative_width_threshold
        (A.width_pos (A.meshLabel (secondPath R lambda t anchor i))).le hsmall (hheavy i hi)





theorem long_block_regular_card_at_four_dimension_10000000 {D h : ℕ} (hh : 0 < h) (hD : 0 < D)
    (rotating : Finset (Fin D)) (Y : Fin h → Fin D → ℝ)
    (y v : Fin D → ℝ) (a : Fin D → ℕ)
    (hpath : ∀ i ∈ rotating, ∀ z, ∃ e : ℤ,
      Y z i - y i - (z.val : ℝ) / h * ((a i : ℝ) + v i) = e)
    (hdrift : ∀ i ∈ rotating, |v i| < 1 / (10000000 * (D : ℝ)))
    (hperiod : ∀ i ∈ rotating, 4 * D ≤ h / Nat.gcd h (a i)) :
    (h : ℝ) / 2 ≤
      ((Finset.univ.filter fun z => ∀ i ∈ rotating,
        1 / (10000000 * (D : ℝ)) ≤ rho (Y z i)).card : ℝ) := by
  apply long_block_regular_card_of_denominator (B := 4 * D) hh (by omega)
    rotating Y y v a _ (by positivity) hpath hdrift hperiod
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  push_cast
  have heq : (D : ℝ) * (4 * (1 / (10000000 * (D : ℝ))) + 1 / (4 * (D : ℝ))) =
      4 / 10000000 + 1 / 4 := by field_simp
  rw [heq]
  norm_num

/-- Every actual block satisfying the return-path bounds and containing a
heavy anchor is eligible for the recorded-pattern family. Neither half-block
regularity, distinct labels, nor stationary widths are assumed. -/
theorem long_block_regular_card_at_four_dimension_100000000 {D h : ℕ} (hh : 0 < h) (hD : 0 < D)
    (rotating : Finset (Fin D)) (Y : Fin h → Fin D → ℝ)
    (y v : Fin D → ℝ) (a : Fin D → ℕ)
    (hpath : ∀ i ∈ rotating, ∀ z, ∃ e : ℤ,
      Y z i - y i - (z.val : ℝ) / h * ((a i : ℝ) + v i) = e)
    (hdrift : ∀ i ∈ rotating, |v i| < 1 / (100000000 * (D : ℝ)))
    (hperiod : ∀ i ∈ rotating, 4 * D ≤ h / Nat.gcd h (a i)) :
    (h : ℝ) / 2 ≤
      ((Finset.univ.filter fun z => ∀ i ∈ rotating,
        1 / (100000000 * (D : ℝ)) ≤ rho (Y z i)).card : ℝ) := by
  apply long_block_regular_card_of_denominator (B := 4 * D) hh (by omega)
    rotating Y y v a _ (by positivity) hpath hdrift hperiod
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  push_cast
  have heq : (D : ℝ) * (4 * (1 / (100000000 * (D : ℝ))) + 1 / (4 * (D : ℝ))) =
      4 / 100000000 + 1 / 4 := by field_simp
  rw [heq]
  norm_num

/-- Every actual block satisfying the return-path bounds and containing a
heavy anchor is eligible for the recorded-pattern family. Neither half-block
regularity, distinct labels, nor stationary widths are assumed. -/


theorem long_block_regular_card_at_four_dimension_1000000000 {D h : ℕ} (hh : 0 < h) (hD : 0 < D)
    (rotating : Finset (Fin D)) (Y : Fin h → Fin D → ℝ)
    (y v : Fin D → ℝ) (a : Fin D → ℕ)
    (hpath : ∀ i ∈ rotating, ∀ z, ∃ e : ℤ,
      Y z i - y i - (z.val : ℝ) / h * ((a i : ℝ) + v i) = e)
    (hdrift : ∀ i ∈ rotating, |v i| < 1 / (1000000000 * (D : ℝ)))
    (hperiod : ∀ i ∈ rotating, 4 * D ≤ h / Nat.gcd h (a i)) :
    (h : ℝ) / 2 ≤
      ((Finset.univ.filter fun z => ∀ i ∈ rotating,
        1 / (1000000000 * (D : ℝ)) ≤ rho (Y z i)).card : ℝ) := by
  apply long_block_regular_card_of_denominator (B := 4 * D) hh (by omega)
    rotating Y y v a _ (by positivity) hpath hdrift hperiod
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  push_cast
  have heq : (D : ℝ) * (4 * (1 / (1000000000 * (D : ℝ))) + 1 / (4 * (D : ℝ))) =
      4 / 1000000000 + 1 / 4 := by field_simp
  rw [heq]
  norm_num

/-- Every actual block satisfying the return-path bounds and containing a
heavy anchor is eligible for the recorded-pattern family. Neither half-block
regularity, distinct labels, nor stationary widths are assumed. -/

theorem heavy_long_block_eligible_at_four_dimension_10000000 {D h : ℕ}
    (n : ℕ) (hn : 0 < n) (A : AdaptiveMesh) (R : Realization D)
    (lambda : ℕ) (t : Fin D → Fin h) (hh : 0 < h) (hD : 0 < D)
    (hprimitive : PrimitiveVector h (fun i => ((t i).val : ℤ)))
    (hfirst : ∀ i, |R.u i| ≤ 1 / (n : ℝ))
    (hscale : 2 * (h : ℝ) * (1 / (n : ℝ)) < 1)
    (hrotating : ∀ i, ¬ stationary lambda t i → |R.v i| ≤ A.H)
    (hnear : ∀ i, ¬ stationary lambda t i → |R.v i| < 1 / (10000000 * (D : ℝ)))
    (hperiod : ∀ i, ¬ stationary lambda t i →
      4 * D ≤ h / Nat.gcd h (lambda * (t i).val))
    (anchor : Fin h) (M k : ℝ) (hsmall : 2 * M / k ≤ 1 / 16)
    (hheavy : ∀ i, stationary lambda t i → |R.v i| ≤
      (2 * M / k) * A.width (A.meshLabel (secondPath R lambda t anchor i))) :
    EligibleRealization n hn A (1 / (10000000 * (D : ℝ))) lambda t R := by
  classical
  let rotating : Finset (Fin D) := Finset.univ.filter fun i => ¬ stationary lambda t i
  have hregular := long_block_regular_card_at_four_dimension_10000000 hh hD rotating
    (fun z i => secondPath R lambda t z i) R.y R.v
    (fun i => lambda * (t i).val)
    (by
      intro i _ z
      refine ⟨0, ?_⟩
      simp only [secondPath, Nat.cast_mul, Int.cast_zero]
      ring)
    (by intro i hi; exact hnear i (Finset.mem_filter.mp hi).2)
    (by intro i hi; exact hperiod i (Finset.mem_filter.mp hi).2)
  have hregular' : (h : ℝ) / 2 ≤
      ((regularPositions (1 / (10000000 * (D : ℝ))) R lambda t).card : ℝ) := by
    have hpositions : regularPositions (1 / (10000000 * (D : ℝ))) R lambda t =
        Finset.univ.filter (fun z : Fin h => ∀ i ∈ rotating,
          1 / (10000000 * (D : ℝ)) ≤ rho (secondPath R lambda t z i)) := by
      ext z
      simp [regularPositions, regular, rotating]
    rw [hpositions]
    exact hregular
  refine ⟨?_, ?_, hfirst, hrotating, ?_⟩
  · have hr : (h : ℝ) ≤ 2 *
        ((regularPositions (1 / (10000000 * (D : ℝ))) R lambda t).card : ℝ) := by
      linarith
    exact_mod_cast hr
  · intro z w _ _ heq
    exact full_block_fullLabel_injective n hn A R lambda t hh hprimitive hfirst hscale heq
  · intro i hi z _
    have hstationary : (h : ℤ) ∣ ((lambda * (t i).val : ℕ) : ℤ) := by
      exact_mod_cast hi
    apply stationary_full_block_width A (fun z => secondPath R lambda t z i)
      hh hstationary (y := R.y i) (v := R.v i) ?_ anchor ?_ z
    · intro w
      refine ⟨0, ?_⟩
      simp only [secondPath, Nat.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_zero]
      ring
    · exact stationary_relative_width_threshold
        (A.width_pos (A.meshLabel (secondPath R lambda t anchor i))).le hsmall (hheavy i hi)





/-- Balance of the actual cyclic pullback coloring at the linear cutoff.
Half-block regularity and eligibility are proved by the preceding grid and
mesh lemmas. Full blocks are counted through literal indices. -/
theorem heavy_long_block_eligible_at_four_dimension_100000000 {D h : ℕ}
    (n : ℕ) (hn : 0 < n) (A : AdaptiveMesh) (R : Realization D)
    (lambda : ℕ) (t : Fin D → Fin h) (hh : 0 < h) (hD : 0 < D)
    (hprimitive : PrimitiveVector h (fun i => ((t i).val : ℤ)))
    (hfirst : ∀ i, |R.u i| ≤ 1 / (n : ℝ))
    (hscale : 2 * (h : ℝ) * (1 / (n : ℝ)) < 1)
    (hrotating : ∀ i, ¬ stationary lambda t i → |R.v i| ≤ A.H)
    (hnear : ∀ i, ¬ stationary lambda t i → |R.v i| < 1 / (100000000 * (D : ℝ)))
    (hperiod : ∀ i, ¬ stationary lambda t i →
      4 * D ≤ h / Nat.gcd h (lambda * (t i).val))
    (anchor : Fin h) (M k : ℝ) (hsmall : 2 * M / k ≤ 1 / 16)
    (hheavy : ∀ i, stationary lambda t i → |R.v i| ≤
      (2 * M / k) * A.width (A.meshLabel (secondPath R lambda t anchor i))) :
    EligibleRealization n hn A (1 / (100000000 * (D : ℝ))) lambda t R := by
  classical
  let rotating : Finset (Fin D) := Finset.univ.filter fun i => ¬ stationary lambda t i
  have hregular := long_block_regular_card_at_four_dimension_100000000 hh hD rotating
    (fun z i => secondPath R lambda t z i) R.y R.v
    (fun i => lambda * (t i).val)
    (by
      intro i _ z
      refine ⟨0, ?_⟩
      simp only [secondPath, Nat.cast_mul, Int.cast_zero]
      ring)
    (by intro i hi; exact hnear i (Finset.mem_filter.mp hi).2)
    (by intro i hi; exact hperiod i (Finset.mem_filter.mp hi).2)
  have hregular' : (h : ℝ) / 2 ≤
      ((regularPositions (1 / (100000000 * (D : ℝ))) R lambda t).card : ℝ) := by
    have hpositions : regularPositions (1 / (100000000 * (D : ℝ))) R lambda t =
        Finset.univ.filter (fun z : Fin h => ∀ i ∈ rotating,
          1 / (100000000 * (D : ℝ)) ≤ rho (secondPath R lambda t z i)) := by
      ext z
      simp [regularPositions, regular, rotating]
    rw [hpositions]
    exact hregular
  refine ⟨?_, ?_, hfirst, hrotating, ?_⟩
  · have hr : (h : ℝ) ≤ 2 *
        ((regularPositions (1 / (100000000 * (D : ℝ))) R lambda t).card : ℝ) := by
      linarith
    exact_mod_cast hr
  · intro z w _ _ heq
    exact full_block_fullLabel_injective n hn A R lambda t hh hprimitive hfirst hscale heq
  · intro i hi z _
    have hstationary : (h : ℤ) ∣ ((lambda * (t i).val : ℕ) : ℤ) := by
      exact_mod_cast hi
    apply stationary_full_block_width A (fun z => secondPath R lambda t z i)
      hh hstationary (y := R.y i) (v := R.v i) ?_ anchor ?_ z
    · intro w
      refine ⟨0, ?_⟩
      simp only [secondPath, Nat.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_zero]
      ring
    · exact stationary_relative_width_threshold
        (A.width_pos (A.meshLabel (secondPath R lambda t anchor i))).le hsmall (hheavy i hi)





/-- Balance of the actual cyclic pullback coloring at the linear cutoff.
Half-block regularity and eligibility are proved by the preceding grid and
mesh lemmas. Full blocks are counted through literal indices. -/


theorem heavy_long_block_eligible_at_four_dimension_1000000000 {D h : ℕ}
    (n : ℕ) (hn : 0 < n) (A : AdaptiveMesh) (R : Realization D)
    (lambda : ℕ) (t : Fin D → Fin h) (hh : 0 < h) (hD : 0 < D)
    (hprimitive : PrimitiveVector h (fun i => ((t i).val : ℤ)))
    (hfirst : ∀ i, |R.u i| ≤ 1 / (n : ℝ))
    (hscale : 2 * (h : ℝ) * (1 / (n : ℝ)) < 1)
    (hrotating : ∀ i, ¬ stationary lambda t i → |R.v i| ≤ A.H)
    (hnear : ∀ i, ¬ stationary lambda t i → |R.v i| < 1 / (1000000000 * (D : ℝ)))
    (hperiod : ∀ i, ¬ stationary lambda t i →
      4 * D ≤ h / Nat.gcd h (lambda * (t i).val))
    (anchor : Fin h) (M k : ℝ) (hsmall : 2 * M / k ≤ 1 / 16)
    (hheavy : ∀ i, stationary lambda t i → |R.v i| ≤
      (2 * M / k) * A.width (A.meshLabel (secondPath R lambda t anchor i))) :
    EligibleRealization n hn A (1 / (1000000000 * (D : ℝ))) lambda t R := by
  classical
  let rotating : Finset (Fin D) := Finset.univ.filter fun i => ¬ stationary lambda t i
  have hregular := long_block_regular_card_at_four_dimension_1000000000 hh hD rotating
    (fun z i => secondPath R lambda t z i) R.y R.v
    (fun i => lambda * (t i).val)
    (by
      intro i _ z
      refine ⟨0, ?_⟩
      simp only [secondPath, Nat.cast_mul, Int.cast_zero]
      ring)
    (by intro i hi; exact hnear i (Finset.mem_filter.mp hi).2)
    (by intro i hi; exact hperiod i (Finset.mem_filter.mp hi).2)
  have hregular' : (h : ℝ) / 2 ≤
      ((regularPositions (1 / (1000000000 * (D : ℝ))) R lambda t).card : ℝ) := by
    have hpositions : regularPositions (1 / (1000000000 * (D : ℝ))) R lambda t =
        Finset.univ.filter (fun z : Fin h => ∀ i ∈ rotating,
          1 / (1000000000 * (D : ℝ)) ≤ rho (secondPath R lambda t z i)) := by
      ext z
      simp [regularPositions, regular, rotating]
    rw [hpositions]
    exact hregular
  refine ⟨?_, ?_, hfirst, hrotating, ?_⟩
  · have hr : (h : ℝ) ≤ 2 *
        ((regularPositions (1 / (1000000000 * (D : ℝ))) R lambda t).card : ℝ) := by
      linarith
    exact_mod_cast hr
  · intro z w _ _ heq
    exact full_block_fullLabel_injective n hn A R lambda t hh hprimitive hfirst hscale heq
  · intro i hi z _
    have hstationary : (h : ℤ) ∣ ((lambda * (t i).val : ℕ) : ℤ) := by
      exact_mod_cast hi
    apply stationary_full_block_width A (fun z => secondPath R lambda t z i)
      hh hstationary (y := R.y i) (v := R.v i) ?_ anchor ?_ z
    · intro w
      refine ⟨0, ?_⟩
      simp only [secondPath, Nat.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_zero]
      ring
    · exact stationary_relative_width_threshold
        (A.width_pos (A.meshLabel (secondPath R lambda t anchor i))).le hsmall (hheavy i hi)





/-- Balance of the actual cyclic pullback coloring at the linear cutoff.
Half-block regularity and eligibility are proved by the preceding grid and
mesh lemmas. Full blocks are counted through literal indices. -/

theorem literal_long_period_balanced_at_four_dimension
    (mesh : AdaptiveMesh) (q D lambda n k h : ℕ) (hn : 0 < n)
    (a d : CyclicGroup q D) (M : ℝ) (u v : Fin D → ℝ)
    (t : Fin D → Fin h) (hh : 0 < h) (hD : 0 < D)
    (cstar : FullLabel D (Fin n) mesh.Label → Bool)
    (hprimitive : PrimitiveVector h (fun i => ((t i).val : ℤ)))
    (hX : ∀ j, j < k → ∀ i : Fin D, ∃ e : ℤ,
      xRep q D (a + j • d) i - xRep q D a i -
        (j : ℝ) / h * ((t i).val + u i) = e)
    (hY : ∀ j, j < k → ∀ i : Fin D, ∃ e : ℤ,
      yRep q D lambda (a + j • d) i - yRep q D lambda a i -
        (j : ℝ) / h * ((lambda : ℝ) * (t i).val + v i) = e)
    (hfirst : ∀ i, |u i| ≤ 1 / (n : ℝ))
    (hscale : 2 * (h : ℝ) * (1 / (n : ℝ)) < 1)
    (hrotating : ∀ i, ¬ stationary lambda t i → |v i| ≤ mesh.H)
    (hnear : ∀ i, ¬ stationary lambda t i → |v i| < 1 / (1000 * (D : ℝ)))
    (hperiod : ∀ i, ¬ stationary lambda t i →
      4 * D ≤ h / Nat.gcd h (lambda * (t i).val))
    (hcoef : 2 * M / (k : ℝ) ≤ 1 / 16)
    (hheavy : ∀ j : Fin k, literalProgressionHeavy mesh q D lambda n k hn a d M j →
      ∀ i, |v i| ≤ (2 * M / (k : ℝ)) *
        mesh.width (mesh.meshLabel (yRep q D lambda (a + j.val • d) i)))
    (hlight : (BlockCoverage.lightCount
      (literalProgressionHeavy mesh q D lambda n k hn a d M) : ℝ) ≤ (k : ℝ) / 10)
    (hblocksmall : (h : ℝ) ≤ (k : ℝ) / 10)
    (hbalance : ∀ R : Realization D,
      EligibleRealization n hn mesh (1 / (1000 * (D : ℝ))) lambda t R → ∀ c : Bool,
      (regularPositions (1 / (1000 * (D : ℝ))) R lambda t).card ≤
        4 * ((regularPositions (1 / (1000 * (D : ℝ))) R lambda t).filter
          fun z => cstar (fullLabel n hn mesh R lambda t z) = c).card) :
    ∀ c : Bool, (k : ℝ) / 10 ≤
      ((Finset.univ.filter fun j : Fin k =>
        cstar (literalFullLabel mesh q D lambda n hn (a + j.val • d)) = c).card : ℝ) := by
  classical
  let heavy := literalProgressionHeavy mesh q D lambda n k hn a d M
  let color : Fin k → Bool := fun j =>
    cstar (literalFullLabel mesh q D lambda n hn (a + j.val • d))
  have hblocks : ∀ b ∈ BlockCoverage.usedBlocks k h heavy, ∀ c : Bool,
      (h : ℝ) / 8 ≤ (BlockCoverage.blockColorCount k h color c b : ℝ) := by
    intro b hb c
    obtain ⟨anchor, hanchor⟩ := (BlockCoverage.mem_usedBlocks k h heavy b).mp hb
    let R := CyclicBlockLabels.cyclicBlockRealization q D lambda k h a d u v b
    have hlabels : ∀ z : Fin h,
        literalFullLabel mesh q D lambda n hn
          (a + (BlockCoverage.blockIndex k h b z).val • d) =
        fullLabel n hn mesh R lambda t z :=
      fun z => CyclicBlockLabels.literalFullLabel_block_eq mesh q D lambda n k h hn hh
        a d u v t hX hY b z
    have hanchorWidth : ∀ i, stationary lambda t i → |R.v i| ≤
        (2 * M / (k : ℝ)) *
          mesh.width (mesh.meshLabel (secondPath R lambda t anchor i)) := by
      intro i _
      have hi : mesh.meshLabel
          (yRep q D lambda (a + (BlockCoverage.blockIndex k h b anchor).val • d) i) =
          mesh.meshLabel (secondPath R lambda t anchor i) :=
        congrArg (fun L => L.2 i) (hlabels anchor)
      rw [← hi]
      exact hheavy (BlockCoverage.blockIndex k h b anchor) hanchor i
    have heligible : EligibleRealization n hn mesh (1 / (1000 * (D : ℝ))) lambda t R :=
      heavy_long_block_eligible_at_four_dimension n hn mesh R lambda t hh hD hprimitive hfirst hscale
        hrotating hnear hperiod anchor M (k : ℝ) hcoef hanchorWidth
    have hlocal := block_color_count_of_regular_balance
      (regularPositions (1 / (1000 * (D : ℝ))) R lambda t)
      (fun z => cstar (fullLabel n hn mesh R lambda t z)) c
      heligible.regular_many (hbalance R heligible c)
    have hsets :
        (Finset.univ.filter fun z : Fin h => color (BlockCoverage.blockIndex k h b z) = c) =
        Finset.univ.filter (fun z : Fin h => cstar (fullLabel n hn mesh R lambda t z) = c) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (cstar (literalFullLabel mesh q D lambda n hn
        (a + (BlockCoverage.blockIndex k h b z).val • d)) = c) ↔ _
      rw [hlabels z]
    rw [CyclicBlockLabels.blockColorCount_eq_local, hsets]
    exact hlocal
  exact BlockCoverage.colorCount_tenth k h hh heavy color hlight hblocksmall hblocks

theorem literal_long_period_balanced_at_four_dimension_10000
    (mesh : AdaptiveMesh) (q D lambda n k h : ℕ) (hn : 0 < n)
    (a d : CyclicGroup q D) (M : ℝ) (u v : Fin D → ℝ)
    (t : Fin D → Fin h) (hh : 0 < h) (hD : 0 < D)
    (cstar : FullLabel D (Fin n) mesh.Label → Bool)
    (hprimitive : PrimitiveVector h (fun i => ((t i).val : ℤ)))
    (hX : ∀ j, j < k → ∀ i : Fin D, ∃ e : ℤ,
      xRep q D (a + j • d) i - xRep q D a i -
        (j : ℝ) / h * ((t i).val + u i) = e)
    (hY : ∀ j, j < k → ∀ i : Fin D, ∃ e : ℤ,
      yRep q D lambda (a + j • d) i - yRep q D lambda a i -
        (j : ℝ) / h * ((lambda : ℝ) * (t i).val + v i) = e)
    (hfirst : ∀ i, |u i| ≤ 1 / (n : ℝ))
    (hscale : 2 * (h : ℝ) * (1 / (n : ℝ)) < 1)
    (hrotating : ∀ i, ¬ stationary lambda t i → |v i| ≤ mesh.H)
    (hnear : ∀ i, ¬ stationary lambda t i → |v i| < 1 / (10000 * (D : ℝ)))
    (hperiod : ∀ i, ¬ stationary lambda t i →
      4 * D ≤ h / Nat.gcd h (lambda * (t i).val))
    (hcoef : 2 * M / (k : ℝ) ≤ 1 / 16)
    (hheavy : ∀ j : Fin k, literalProgressionHeavy mesh q D lambda n k hn a d M j →
      ∀ i, |v i| ≤ (2 * M / (k : ℝ)) *
        mesh.width (mesh.meshLabel (yRep q D lambda (a + j.val • d) i)))
    (hlight : (BlockCoverage.lightCount
      (literalProgressionHeavy mesh q D lambda n k hn a d M) : ℝ) ≤ (k : ℝ) / 10)
    (hblocksmall : (h : ℝ) ≤ (k : ℝ) / 10)
    (hbalance : ∀ R : Realization D,
      EligibleRealization n hn mesh (1 / (10000 * (D : ℝ))) lambda t R → ∀ c : Bool,
      (regularPositions (1 / (10000 * (D : ℝ))) R lambda t).card ≤
        4 * ((regularPositions (1 / (10000 * (D : ℝ))) R lambda t).filter
          fun z => cstar (fullLabel n hn mesh R lambda t z) = c).card) :
    ∀ c : Bool, (k : ℝ) / 10 ≤
      ((Finset.univ.filter fun j : Fin k =>
        cstar (literalFullLabel mesh q D lambda n hn (a + j.val • d)) = c).card : ℝ) := by
  classical
  let heavy := literalProgressionHeavy mesh q D lambda n k hn a d M
  let color : Fin k → Bool := fun j =>
    cstar (literalFullLabel mesh q D lambda n hn (a + j.val • d))
  have hblocks : ∀ b ∈ BlockCoverage.usedBlocks k h heavy, ∀ c : Bool,
      (h : ℝ) / 8 ≤ (BlockCoverage.blockColorCount k h color c b : ℝ) := by
    intro b hb c
    obtain ⟨anchor, hanchor⟩ := (BlockCoverage.mem_usedBlocks k h heavy b).mp hb
    let R := CyclicBlockLabels.cyclicBlockRealization q D lambda k h a d u v b
    have hlabels : ∀ z : Fin h,
        literalFullLabel mesh q D lambda n hn
          (a + (BlockCoverage.blockIndex k h b z).val • d) =
        fullLabel n hn mesh R lambda t z :=
      fun z => CyclicBlockLabels.literalFullLabel_block_eq mesh q D lambda n k h hn hh
        a d u v t hX hY b z
    have hanchorWidth : ∀ i, stationary lambda t i → |R.v i| ≤
        (2 * M / (k : ℝ)) *
          mesh.width (mesh.meshLabel (secondPath R lambda t anchor i)) := by
      intro i _
      have hi : mesh.meshLabel
          (yRep q D lambda (a + (BlockCoverage.blockIndex k h b anchor).val • d) i) =
          mesh.meshLabel (secondPath R lambda t anchor i) :=
        congrArg (fun L => L.2 i) (hlabels anchor)
      rw [← hi]
      exact hheavy (BlockCoverage.blockIndex k h b anchor) hanchor i
    have heligible : EligibleRealization n hn mesh (1 / (10000 * (D : ℝ))) lambda t R :=
      heavy_long_block_eligible_at_four_dimension_10000 n hn mesh R lambda t hh hD hprimitive hfirst hscale
        hrotating hnear hperiod anchor M (k : ℝ) hcoef hanchorWidth
    have hlocal := block_color_count_of_regular_balance
      (regularPositions (1 / (10000 * (D : ℝ))) R lambda t)
      (fun z => cstar (fullLabel n hn mesh R lambda t z)) c
      heligible.regular_many (hbalance R heligible c)
    have hsets :
        (Finset.univ.filter fun z : Fin h => color (BlockCoverage.blockIndex k h b z) = c) =
        Finset.univ.filter (fun z : Fin h => cstar (fullLabel n hn mesh R lambda t z) = c) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (cstar (literalFullLabel mesh q D lambda n hn
        (a + (BlockCoverage.blockIndex k h b z).val • d)) = c) ↔ _
      rw [hlabels z]
    rw [CyclicBlockLabels.blockColorCount_eq_local, hsets]
    exact hlocal
  exact BlockCoverage.colorCount_tenth k h hh heavy color hlight hblocksmall hblocks


theorem literal_long_period_balanced_at_four_dimension_100000
    (mesh : AdaptiveMesh) (q D lambda n k h : ℕ) (hn : 0 < n)
    (a d : CyclicGroup q D) (M : ℝ) (u v : Fin D → ℝ)
    (t : Fin D → Fin h) (hh : 0 < h) (hD : 0 < D)
    (cstar : FullLabel D (Fin n) mesh.Label → Bool)
    (hprimitive : PrimitiveVector h (fun i => ((t i).val : ℤ)))
    (hX : ∀ j, j < k → ∀ i : Fin D, ∃ e : ℤ,
      xRep q D (a + j • d) i - xRep q D a i -
        (j : ℝ) / h * ((t i).val + u i) = e)
    (hY : ∀ j, j < k → ∀ i : Fin D, ∃ e : ℤ,
      yRep q D lambda (a + j • d) i - yRep q D lambda a i -
        (j : ℝ) / h * ((lambda : ℝ) * (t i).val + v i) = e)
    (hfirst : ∀ i, |u i| ≤ 1 / (n : ℝ))
    (hscale : 2 * (h : ℝ) * (1 / (n : ℝ)) < 1)
    (hrotating : ∀ i, ¬ stationary lambda t i → |v i| ≤ mesh.H)
    (hnear : ∀ i, ¬ stationary lambda t i → |v i| < 1 / (100000 * (D : ℝ)))
    (hperiod : ∀ i, ¬ stationary lambda t i →
      4 * D ≤ h / Nat.gcd h (lambda * (t i).val))
    (hcoef : 2 * M / (k : ℝ) ≤ 1 / 16)
    (hheavy : ∀ j : Fin k, literalProgressionHeavy mesh q D lambda n k hn a d M j →
      ∀ i, |v i| ≤ (2 * M / (k : ℝ)) *
        mesh.width (mesh.meshLabel (yRep q D lambda (a + j.val • d) i)))
    (hlight : (BlockCoverage.lightCount
      (literalProgressionHeavy mesh q D lambda n k hn a d M) : ℝ) ≤ (k : ℝ) / 10)
    (hblocksmall : (h : ℝ) ≤ (k : ℝ) / 10)
    (hbalance : ∀ R : Realization D,
      EligibleRealization n hn mesh (1 / (100000 * (D : ℝ))) lambda t R → ∀ c : Bool,
      (regularPositions (1 / (100000 * (D : ℝ))) R lambda t).card ≤
        4 * ((regularPositions (1 / (100000 * (D : ℝ))) R lambda t).filter
          fun z => cstar (fullLabel n hn mesh R lambda t z) = c).card) :
    ∀ c : Bool, (k : ℝ) / 10 ≤
      ((Finset.univ.filter fun j : Fin k =>
        cstar (literalFullLabel mesh q D lambda n hn (a + j.val • d)) = c).card : ℝ) := by
  classical
  let heavy := literalProgressionHeavy mesh q D lambda n k hn a d M
  let color : Fin k → Bool := fun j =>
    cstar (literalFullLabel mesh q D lambda n hn (a + j.val • d))
  have hblocks : ∀ b ∈ BlockCoverage.usedBlocks k h heavy, ∀ c : Bool,
      (h : ℝ) / 8 ≤ (BlockCoverage.blockColorCount k h color c b : ℝ) := by
    intro b hb c
    obtain ⟨anchor, hanchor⟩ := (BlockCoverage.mem_usedBlocks k h heavy b).mp hb
    let R := CyclicBlockLabels.cyclicBlockRealization q D lambda k h a d u v b
    have hlabels : ∀ z : Fin h,
        literalFullLabel mesh q D lambda n hn
          (a + (BlockCoverage.blockIndex k h b z).val • d) =
        fullLabel n hn mesh R lambda t z :=
      fun z => CyclicBlockLabels.literalFullLabel_block_eq mesh q D lambda n k h hn hh
        a d u v t hX hY b z
    have hanchorWidth : ∀ i, stationary lambda t i → |R.v i| ≤
        (2 * M / (k : ℝ)) *
          mesh.width (mesh.meshLabel (secondPath R lambda t anchor i)) := by
      intro i _
      have hi : mesh.meshLabel
          (yRep q D lambda (a + (BlockCoverage.blockIndex k h b anchor).val • d) i) =
          mesh.meshLabel (secondPath R lambda t anchor i) :=
        congrArg (fun L => L.2 i) (hlabels anchor)
      rw [← hi]
      exact hheavy (BlockCoverage.blockIndex k h b anchor) hanchor i
    have heligible : EligibleRealization n hn mesh (1 / (100000 * (D : ℝ))) lambda t R :=
      heavy_long_block_eligible_at_four_dimension_100000 n hn mesh R lambda t hh hD hprimitive hfirst hscale
        hrotating hnear hperiod anchor M (k : ℝ) hcoef hanchorWidth
    have hlocal := block_color_count_of_regular_balance
      (regularPositions (1 / (100000 * (D : ℝ))) R lambda t)
      (fun z => cstar (fullLabel n hn mesh R lambda t z)) c
      heligible.regular_many (hbalance R heligible c)
    have hsets :
        (Finset.univ.filter fun z : Fin h => color (BlockCoverage.blockIndex k h b z) = c) =
        Finset.univ.filter (fun z : Fin h => cstar (fullLabel n hn mesh R lambda t z) = c) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (cstar (literalFullLabel mesh q D lambda n hn
        (a + (BlockCoverage.blockIndex k h b z).val • d)) = c) ↔ _
      rw [hlabels z]
    rw [CyclicBlockLabels.blockColorCount_eq_local, hsets]
    exact hlocal
  exact BlockCoverage.colorCount_tenth k h hh heavy color hlight hblocksmall hblocks




theorem literal_long_period_balanced_at_four_dimension_1000000
    (mesh : AdaptiveMesh) (q D lambda n k h : ℕ) (hn : 0 < n)
    (a d : CyclicGroup q D) (M : ℝ) (u v : Fin D → ℝ)
    (t : Fin D → Fin h) (hh : 0 < h) (hD : 0 < D)
    (cstar : FullLabel D (Fin n) mesh.Label → Bool)
    (hprimitive : PrimitiveVector h (fun i => ((t i).val : ℤ)))
    (hX : ∀ j, j < k → ∀ i : Fin D, ∃ e : ℤ,
      xRep q D (a + j • d) i - xRep q D a i -
        (j : ℝ) / h * ((t i).val + u i) = e)
    (hY : ∀ j, j < k → ∀ i : Fin D, ∃ e : ℤ,
      yRep q D lambda (a + j • d) i - yRep q D lambda a i -
        (j : ℝ) / h * ((lambda : ℝ) * (t i).val + v i) = e)
    (hfirst : ∀ i, |u i| ≤ 1 / (n : ℝ))
    (hscale : 2 * (h : ℝ) * (1 / (n : ℝ)) < 1)
    (hrotating : ∀ i, ¬ stationary lambda t i → |v i| ≤ mesh.H)
    (hnear : ∀ i, ¬ stationary lambda t i → |v i| < 1 / (1000000 * (D : ℝ)))
    (hperiod : ∀ i, ¬ stationary lambda t i →
      4 * D ≤ h / Nat.gcd h (lambda * (t i).val))
    (hcoef : 2 * M / (k : ℝ) ≤ 1 / 16)
    (hheavy : ∀ j : Fin k, literalProgressionHeavy mesh q D lambda n k hn a d M j →
      ∀ i, |v i| ≤ (2 * M / (k : ℝ)) *
        mesh.width (mesh.meshLabel (yRep q D lambda (a + j.val • d) i)))
    (hlight : (BlockCoverage.lightCount
      (literalProgressionHeavy mesh q D lambda n k hn a d M) : ℝ) ≤ (k : ℝ) / 10)
    (hblocksmall : (h : ℝ) ≤ (k : ℝ) / 10)
    (hbalance : ∀ R : Realization D,
      EligibleRealization n hn mesh (1 / (1000000 * (D : ℝ))) lambda t R → ∀ c : Bool,
      (regularPositions (1 / (1000000 * (D : ℝ))) R lambda t).card ≤
        4 * ((regularPositions (1 / (1000000 * (D : ℝ))) R lambda t).filter
          fun z => cstar (fullLabel n hn mesh R lambda t z) = c).card) :
    ∀ c : Bool, (k : ℝ) / 10 ≤
      ((Finset.univ.filter fun j : Fin k =>
        cstar (literalFullLabel mesh q D lambda n hn (a + j.val • d)) = c).card : ℝ) := by
  classical
  let heavy := literalProgressionHeavy mesh q D lambda n k hn a d M
  let color : Fin k → Bool := fun j =>
    cstar (literalFullLabel mesh q D lambda n hn (a + j.val • d))
  have hblocks : ∀ b ∈ BlockCoverage.usedBlocks k h heavy, ∀ c : Bool,
      (h : ℝ) / 8 ≤ (BlockCoverage.blockColorCount k h color c b : ℝ) := by
    intro b hb c
    obtain ⟨anchor, hanchor⟩ := (BlockCoverage.mem_usedBlocks k h heavy b).mp hb
    let R := CyclicBlockLabels.cyclicBlockRealization q D lambda k h a d u v b
    have hlabels : ∀ z : Fin h,
        literalFullLabel mesh q D lambda n hn
          (a + (BlockCoverage.blockIndex k h b z).val • d) =
        fullLabel n hn mesh R lambda t z :=
      fun z => CyclicBlockLabels.literalFullLabel_block_eq mesh q D lambda n k h hn hh
        a d u v t hX hY b z
    have hanchorWidth : ∀ i, stationary lambda t i → |R.v i| ≤
        (2 * M / (k : ℝ)) *
          mesh.width (mesh.meshLabel (secondPath R lambda t anchor i)) := by
      intro i _
      have hi : mesh.meshLabel
          (yRep q D lambda (a + (BlockCoverage.blockIndex k h b anchor).val • d) i) =
          mesh.meshLabel (secondPath R lambda t anchor i) :=
        congrArg (fun L => L.2 i) (hlabels anchor)
      rw [← hi]
      exact hheavy (BlockCoverage.blockIndex k h b anchor) hanchor i
    have heligible : EligibleRealization n hn mesh (1 / (1000000 * (D : ℝ))) lambda t R :=
      heavy_long_block_eligible_at_four_dimension_1000000 n hn mesh R lambda t hh hD hprimitive hfirst hscale
        hrotating hnear hperiod anchor M (k : ℝ) hcoef hanchorWidth
    have hlocal := block_color_count_of_regular_balance
      (regularPositions (1 / (1000000 * (D : ℝ))) R lambda t)
      (fun z => cstar (fullLabel n hn mesh R lambda t z)) c
      heligible.regular_many (hbalance R heligible c)
    have hsets :
        (Finset.univ.filter fun z : Fin h => color (BlockCoverage.blockIndex k h b z) = c) =
        Finset.univ.filter (fun z : Fin h => cstar (fullLabel n hn mesh R lambda t z) = c) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (cstar (literalFullLabel mesh q D lambda n hn
        (a + (BlockCoverage.blockIndex k h b z).val • d)) = c) ↔ _
      rw [hlabels z]
    rw [CyclicBlockLabels.blockColorCount_eq_local, hsets]
    exact hlocal
  exact BlockCoverage.colorCount_tenth k h hh heavy color hlight hblocksmall hblocks





theorem literal_long_period_balanced_at_four_dimension_10000000
    (mesh : AdaptiveMesh) (q D lambda n k h : ℕ) (hn : 0 < n)
    (a d : CyclicGroup q D) (M : ℝ) (u v : Fin D → ℝ)
    (t : Fin D → Fin h) (hh : 0 < h) (hD : 0 < D)
    (cstar : FullLabel D (Fin n) mesh.Label → Bool)
    (hprimitive : PrimitiveVector h (fun i => ((t i).val : ℤ)))
    (hX : ∀ j, j < k → ∀ i : Fin D, ∃ e : ℤ,
      xRep q D (a + j • d) i - xRep q D a i -
        (j : ℝ) / h * ((t i).val + u i) = e)
    (hY : ∀ j, j < k → ∀ i : Fin D, ∃ e : ℤ,
      yRep q D lambda (a + j • d) i - yRep q D lambda a i -
        (j : ℝ) / h * ((lambda : ℝ) * (t i).val + v i) = e)
    (hfirst : ∀ i, |u i| ≤ 1 / (n : ℝ))
    (hscale : 2 * (h : ℝ) * (1 / (n : ℝ)) < 1)
    (hrotating : ∀ i, ¬ stationary lambda t i → |v i| ≤ mesh.H)
    (hnear : ∀ i, ¬ stationary lambda t i → |v i| < 1 / (10000000 * (D : ℝ)))
    (hperiod : ∀ i, ¬ stationary lambda t i →
      4 * D ≤ h / Nat.gcd h (lambda * (t i).val))
    (hcoef : 2 * M / (k : ℝ) ≤ 1 / 16)
    (hheavy : ∀ j : Fin k, literalProgressionHeavy mesh q D lambda n k hn a d M j →
      ∀ i, |v i| ≤ (2 * M / (k : ℝ)) *
        mesh.width (mesh.meshLabel (yRep q D lambda (a + j.val • d) i)))
    (hlight : (BlockCoverage.lightCount
      (literalProgressionHeavy mesh q D lambda n k hn a d M) : ℝ) ≤ (k : ℝ) / 10)
    (hblocksmall : (h : ℝ) ≤ (k : ℝ) / 10)
    (hbalance : ∀ R : Realization D,
      EligibleRealization n hn mesh (1 / (10000000 * (D : ℝ))) lambda t R → ∀ c : Bool,
      (regularPositions (1 / (10000000 * (D : ℝ))) R lambda t).card ≤
        4 * ((regularPositions (1 / (10000000 * (D : ℝ))) R lambda t).filter
          fun z => cstar (fullLabel n hn mesh R lambda t z) = c).card) :
    ∀ c : Bool, (k : ℝ) / 10 ≤
      ((Finset.univ.filter fun j : Fin k =>
        cstar (literalFullLabel mesh q D lambda n hn (a + j.val • d)) = c).card : ℝ) := by
  classical
  let heavy := literalProgressionHeavy mesh q D lambda n k hn a d M
  let color : Fin k → Bool := fun j =>
    cstar (literalFullLabel mesh q D lambda n hn (a + j.val • d))
  have hblocks : ∀ b ∈ BlockCoverage.usedBlocks k h heavy, ∀ c : Bool,
      (h : ℝ) / 8 ≤ (BlockCoverage.blockColorCount k h color c b : ℝ) := by
    intro b hb c
    obtain ⟨anchor, hanchor⟩ := (BlockCoverage.mem_usedBlocks k h heavy b).mp hb
    let R := CyclicBlockLabels.cyclicBlockRealization q D lambda k h a d u v b
    have hlabels : ∀ z : Fin h,
        literalFullLabel mesh q D lambda n hn
          (a + (BlockCoverage.blockIndex k h b z).val • d) =
        fullLabel n hn mesh R lambda t z :=
      fun z => CyclicBlockLabels.literalFullLabel_block_eq mesh q D lambda n k h hn hh
        a d u v t hX hY b z
    have hanchorWidth : ∀ i, stationary lambda t i → |R.v i| ≤
        (2 * M / (k : ℝ)) *
          mesh.width (mesh.meshLabel (secondPath R lambda t anchor i)) := by
      intro i _
      have hi : mesh.meshLabel
          (yRep q D lambda (a + (BlockCoverage.blockIndex k h b anchor).val • d) i) =
          mesh.meshLabel (secondPath R lambda t anchor i) :=
        congrArg (fun L => L.2 i) (hlabels anchor)
      rw [← hi]
      exact hheavy (BlockCoverage.blockIndex k h b anchor) hanchor i
    have heligible : EligibleRealization n hn mesh (1 / (10000000 * (D : ℝ))) lambda t R :=
      heavy_long_block_eligible_at_four_dimension_10000000 n hn mesh R lambda t hh hD hprimitive hfirst hscale
        hrotating hnear hperiod anchor M (k : ℝ) hcoef hanchorWidth
    have hlocal := block_color_count_of_regular_balance
      (regularPositions (1 / (10000000 * (D : ℝ))) R lambda t)
      (fun z => cstar (fullLabel n hn mesh R lambda t z)) c
      heligible.regular_many (hbalance R heligible c)
    have hsets :
        (Finset.univ.filter fun z : Fin h => color (BlockCoverage.blockIndex k h b z) = c) =
        Finset.univ.filter (fun z : Fin h => cstar (fullLabel n hn mesh R lambda t z) = c) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (cstar (literalFullLabel mesh q D lambda n hn
        (a + (BlockCoverage.blockIndex k h b z).val • d)) = c) ↔ _
      rw [hlabels z]
    rw [CyclicBlockLabels.blockColorCount_eq_local, hsets]
    exact hlocal
  exact BlockCoverage.colorCount_tenth k h hh heavy color hlight hblocksmall hblocks





/-- The source dilation kills every primary part through the run-code cutoff.
Consequently *each* moving finite-numerator coordinate (not merely one such
coordinate) has reduced denominator larger than `4 * D`. -/
theorem literal_long_period_balanced_at_four_dimension_100000000
    (mesh : AdaptiveMesh) (q D lambda n k h : ℕ) (hn : 0 < n)
    (a d : CyclicGroup q D) (M : ℝ) (u v : Fin D → ℝ)
    (t : Fin D → Fin h) (hh : 0 < h) (hD : 0 < D)
    (cstar : FullLabel D (Fin n) mesh.Label → Bool)
    (hprimitive : PrimitiveVector h (fun i => ((t i).val : ℤ)))
    (hX : ∀ j, j < k → ∀ i : Fin D, ∃ e : ℤ,
      xRep q D (a + j • d) i - xRep q D a i -
        (j : ℝ) / h * ((t i).val + u i) = e)
    (hY : ∀ j, j < k → ∀ i : Fin D, ∃ e : ℤ,
      yRep q D lambda (a + j • d) i - yRep q D lambda a i -
        (j : ℝ) / h * ((lambda : ℝ) * (t i).val + v i) = e)
    (hfirst : ∀ i, |u i| ≤ 1 / (n : ℝ))
    (hscale : 2 * (h : ℝ) * (1 / (n : ℝ)) < 1)
    (hrotating : ∀ i, ¬ stationary lambda t i → |v i| ≤ mesh.H)
    (hnear : ∀ i, ¬ stationary lambda t i → |v i| < 1 / (100000000 * (D : ℝ)))
    (hperiod : ∀ i, ¬ stationary lambda t i →
      4 * D ≤ h / Nat.gcd h (lambda * (t i).val))
    (hcoef : 2 * M / (k : ℝ) ≤ 1 / 16)
    (hheavy : ∀ j : Fin k, literalProgressionHeavy mesh q D lambda n k hn a d M j →
      ∀ i, |v i| ≤ (2 * M / (k : ℝ)) *
        mesh.width (mesh.meshLabel (yRep q D lambda (a + j.val • d) i)))
    (hlight : (BlockCoverage.lightCount
      (literalProgressionHeavy mesh q D lambda n k hn a d M) : ℝ) ≤ (k : ℝ) / 10)
    (hblocksmall : (h : ℝ) ≤ (k : ℝ) / 10)
    (hbalance : ∀ R : Realization D,
      EligibleRealization n hn mesh (1 / (100000000 * (D : ℝ))) lambda t R → ∀ c : Bool,
      (regularPositions (1 / (100000000 * (D : ℝ))) R lambda t).card ≤
        4 * ((regularPositions (1 / (100000000 * (D : ℝ))) R lambda t).filter
          fun z => cstar (fullLabel n hn mesh R lambda t z) = c).card) :
    ∀ c : Bool, (k : ℝ) / 10 ≤
      ((Finset.univ.filter fun j : Fin k =>
        cstar (literalFullLabel mesh q D lambda n hn (a + j.val • d)) = c).card : ℝ) := by
  classical
  let heavy := literalProgressionHeavy mesh q D lambda n k hn a d M
  let color : Fin k → Bool := fun j =>
    cstar (literalFullLabel mesh q D lambda n hn (a + j.val • d))
  have hblocks : ∀ b ∈ BlockCoverage.usedBlocks k h heavy, ∀ c : Bool,
      (h : ℝ) / 8 ≤ (BlockCoverage.blockColorCount k h color c b : ℝ) := by
    intro b hb c
    obtain ⟨anchor, hanchor⟩ := (BlockCoverage.mem_usedBlocks k h heavy b).mp hb
    let R := CyclicBlockLabels.cyclicBlockRealization q D lambda k h a d u v b
    have hlabels : ∀ z : Fin h,
        literalFullLabel mesh q D lambda n hn
          (a + (BlockCoverage.blockIndex k h b z).val • d) =
        fullLabel n hn mesh R lambda t z :=
      fun z => CyclicBlockLabels.literalFullLabel_block_eq mesh q D lambda n k h hn hh
        a d u v t hX hY b z
    have hanchorWidth : ∀ i, stationary lambda t i → |R.v i| ≤
        (2 * M / (k : ℝ)) *
          mesh.width (mesh.meshLabel (secondPath R lambda t anchor i)) := by
      intro i _
      have hi : mesh.meshLabel
          (yRep q D lambda (a + (BlockCoverage.blockIndex k h b anchor).val • d) i) =
          mesh.meshLabel (secondPath R lambda t anchor i) :=
        congrArg (fun L => L.2 i) (hlabels anchor)
      rw [← hi]
      exact hheavy (BlockCoverage.blockIndex k h b anchor) hanchor i
    have heligible : EligibleRealization n hn mesh (1 / (100000000 * (D : ℝ))) lambda t R :=
      heavy_long_block_eligible_at_four_dimension_100000000 n hn mesh R lambda t hh hD hprimitive hfirst hscale
        hrotating hnear hperiod anchor M (k : ℝ) hcoef hanchorWidth
    have hlocal := block_color_count_of_regular_balance
      (regularPositions (1 / (100000000 * (D : ℝ))) R lambda t)
      (fun z => cstar (fullLabel n hn mesh R lambda t z)) c
      heligible.regular_many (hbalance R heligible c)
    have hsets :
        (Finset.univ.filter fun z : Fin h => color (BlockCoverage.blockIndex k h b z) = c) =
        Finset.univ.filter (fun z : Fin h => cstar (fullLabel n hn mesh R lambda t z) = c) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (cstar (literalFullLabel mesh q D lambda n hn
        (a + (BlockCoverage.blockIndex k h b z).val • d)) = c) ↔ _
      rw [hlabels z]
    rw [CyclicBlockLabels.blockColorCount_eq_local, hsets]
    exact hlocal
  exact BlockCoverage.colorCount_tenth k h hh heavy color hlight hblocksmall hblocks





/-- The source dilation kills every primary part through the run-code cutoff.
Consequently *each* moving finite-numerator coordinate (not merely one such
coordinate) has reduced denominator larger than `4 * D`. -/


theorem literal_long_period_balanced_at_four_dimension_1000000000
    (mesh : AdaptiveMesh) (q D lambda n k h : ℕ) (hn : 0 < n)
    (a d : CyclicGroup q D) (M : ℝ) (u v : Fin D → ℝ)
    (t : Fin D → Fin h) (hh : 0 < h) (hD : 0 < D)
    (cstar : FullLabel D (Fin n) mesh.Label → Bool)
    (hprimitive : PrimitiveVector h (fun i => ((t i).val : ℤ)))
    (hX : ∀ j, j < k → ∀ i : Fin D, ∃ e : ℤ,
      xRep q D (a + j • d) i - xRep q D a i -
        (j : ℝ) / h * ((t i).val + u i) = e)
    (hY : ∀ j, j < k → ∀ i : Fin D, ∃ e : ℤ,
      yRep q D lambda (a + j • d) i - yRep q D lambda a i -
        (j : ℝ) / h * ((lambda : ℝ) * (t i).val + v i) = e)
    (hfirst : ∀ i, |u i| ≤ 1 / (n : ℝ))
    (hscale : 2 * (h : ℝ) * (1 / (n : ℝ)) < 1)
    (hrotating : ∀ i, ¬ stationary lambda t i → |v i| ≤ mesh.H)
    (hnear : ∀ i, ¬ stationary lambda t i → |v i| < 1 / (1000000000 * (D : ℝ)))
    (hperiod : ∀ i, ¬ stationary lambda t i →
      4 * D ≤ h / Nat.gcd h (lambda * (t i).val))
    (hcoef : 2 * M / (k : ℝ) ≤ 1 / 16)
    (hheavy : ∀ j : Fin k, literalProgressionHeavy mesh q D lambda n k hn a d M j →
      ∀ i, |v i| ≤ (2 * M / (k : ℝ)) *
        mesh.width (mesh.meshLabel (yRep q D lambda (a + j.val • d) i)))
    (hlight : (BlockCoverage.lightCount
      (literalProgressionHeavy mesh q D lambda n k hn a d M) : ℝ) ≤ (k : ℝ) / 10)
    (hblocksmall : (h : ℝ) ≤ (k : ℝ) / 10)
    (hbalance : ∀ R : Realization D,
      EligibleRealization n hn mesh (1 / (1000000000 * (D : ℝ))) lambda t R → ∀ c : Bool,
      (regularPositions (1 / (1000000000 * (D : ℝ))) R lambda t).card ≤
        4 * ((regularPositions (1 / (1000000000 * (D : ℝ))) R lambda t).filter
          fun z => cstar (fullLabel n hn mesh R lambda t z) = c).card) :
    ∀ c : Bool, (k : ℝ) / 10 ≤
      ((Finset.univ.filter fun j : Fin k =>
        cstar (literalFullLabel mesh q D lambda n hn (a + j.val • d)) = c).card : ℝ) := by
  classical
  let heavy := literalProgressionHeavy mesh q D lambda n k hn a d M
  let color : Fin k → Bool := fun j =>
    cstar (literalFullLabel mesh q D lambda n hn (a + j.val • d))
  have hblocks : ∀ b ∈ BlockCoverage.usedBlocks k h heavy, ∀ c : Bool,
      (h : ℝ) / 8 ≤ (BlockCoverage.blockColorCount k h color c b : ℝ) := by
    intro b hb c
    obtain ⟨anchor, hanchor⟩ := (BlockCoverage.mem_usedBlocks k h heavy b).mp hb
    let R := CyclicBlockLabels.cyclicBlockRealization q D lambda k h a d u v b
    have hlabels : ∀ z : Fin h,
        literalFullLabel mesh q D lambda n hn
          (a + (BlockCoverage.blockIndex k h b z).val • d) =
        fullLabel n hn mesh R lambda t z :=
      fun z => CyclicBlockLabels.literalFullLabel_block_eq mesh q D lambda n k h hn hh
        a d u v t hX hY b z
    have hanchorWidth : ∀ i, stationary lambda t i → |R.v i| ≤
        (2 * M / (k : ℝ)) *
          mesh.width (mesh.meshLabel (secondPath R lambda t anchor i)) := by
      intro i _
      have hi : mesh.meshLabel
          (yRep q D lambda (a + (BlockCoverage.blockIndex k h b anchor).val • d) i) =
          mesh.meshLabel (secondPath R lambda t anchor i) :=
        congrArg (fun L => L.2 i) (hlabels anchor)
      rw [← hi]
      exact hheavy (BlockCoverage.blockIndex k h b anchor) hanchor i
    have heligible : EligibleRealization n hn mesh (1 / (1000000000 * (D : ℝ))) lambda t R :=
      heavy_long_block_eligible_at_four_dimension_1000000000 n hn mesh R lambda t hh hD hprimitive hfirst hscale
        hrotating hnear hperiod anchor M (k : ℝ) hcoef hanchorWidth
    have hlocal := block_color_count_of_regular_balance
      (regularPositions (1 / (1000000000 * (D : ℝ))) R lambda t)
      (fun z => cstar (fullLabel n hn mesh R lambda t z)) c
      heligible.regular_many (hbalance R heligible c)
    have hsets :
        (Finset.univ.filter fun z : Fin h => color (BlockCoverage.blockIndex k h b z) = c) =
        Finset.univ.filter (fun z : Fin h => cstar (fullLabel n hn mesh R lambda t z) = c) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (cstar (literalFullLabel mesh q D lambda n hn
        (a + (BlockCoverage.blockIndex k h b z).val • d)) = c) ↔ _
      rw [hlabels z]
    rw [CyclicBlockLabels.blockColorCount_eq_local, hsets]
    exact hlocal
  exact BlockCoverage.colorCount_tenth k h hh heavy color hlight hblocksmall hblocks





/-- The source dilation kills every primary part through the run-code cutoff.
Consequently *each* moving finite-numerator coordinate (not merely one such
coordinate) has reduced denominator larger than `4 * D`. -/

theorem oneNinth_moving_denominator_gt_four_dimension {k h : ℕ}
    (s : OneNinthPrimeScale k) (hh : 0 < h) (hmax : h ≤ 2 * k)
    (hcut : 4 * s.D ≤ shortRunCodeScale k) (t : Fin s.D → Fin h)
    (i : Fin s.D) (hi : ¬ stationary (oneNinthSourceDilation k) t i) :
    4 * s.D < h / Nat.gcd h (oneNinthSourceDilation k * (t i).val) := by
  rcases reducedDenominator_eq_one_or_gt_of_primary_parts
      (h₀ := shortRunCodeScale k) (L := oneNinthSourceDilation k)
      (t := (t i).val) hh
      (fun p hp hp0 => primary_part_dvd_dilation
        (h₀ := shortRunCodeScale k) (M := k) hp hp0 hh hmax) with hOne | hBig
  · exfalso
    apply hi
    unfold stationary
    let m := oneNinthSourceDilation k * (t i).val
    have hg : (h / Nat.gcd h m) * Nat.gcd h m = h :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left h m)
    change h / Nat.gcd h m = 1 at hOne
    rw [hOne, one_mul] at hg
    change h ∣ m
    conv_lhs => rw [← hg]
    exact Nat.gcd_dvd_right h m
  · exact hcut.trans_lt hBig

private theorem oneNinth_uniformWidth_le_meshH {k : ℕ} (s : OneNinthPrimeScale k) :
    1 / (oneNinthSourceUniformCount s : ℝ) ≤ s.mesh.H := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from by have := s.k_lower; omega)
  have hlam : (1 : ℝ) ≤ oneNinthSourceDilation k := by
    exact_mod_cast Nat.succ_le_of_lt (dilation_pos (shortRunCodeScale k) k)
  simp only [oneNinthSourceUniformCount, Nat.cast_mul, Nat.cast_pow,
    OneNinthPrimeScale.mesh, Parameters.meshScale]
  exact one_div_le_one_div_of_le (pow_pos hk 2) (le_mul_of_one_le_right (by positivity) hlam)

private theorem oneNinth_literal_color_positions_eq {k : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (hU : 0 < oneNinthSourceUniformCount s) (a d : CyclicGroup s.q s.D) (c : Bool) :
    (Finset.univ.filter fun z : Fin k => o.color
      (literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) hU (a + z.val • d)) = c) =
      Finset.univ.filter (fun z : Fin k => o.color
        (oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
          (oneNinthSourceUniformCount s) hU a d z) = c) := by
  ext z
  constructor
  · intro hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [oneNinthFullLabelWord, nsmul_eq_mul] using
      ((@Finset.mem_filter _ _ _ _ _).mp hz).2
  · intro hz
    apply (@Finset.mem_filter _ _ _ _ _).mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [oneNinthFullLabelWord, nsmul_eq_mul] using (Finset.mem_filter.mp hz).2

/-- Conditional direct long-block bridge for the one-ninth mesh, dilation,
period tests and literal coloring. The witness is taken at a genuinely small
heavy threshold `M`; the bound on light positions is an explicit input at
that same threshold. -/
theorem OneNinthOuterChoice.longReturn_rich_at_small_threshold {k M j h : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    {hU : 0 < oneNinthSourceUniformCount s} {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h)
    (hM : 0 < M) (hMsmall : 32 * M ≤ k)
    (hk : 1000000001 ≤ k) (hDk : s.D ≤ k) (hcut : 4 * s.D ≤ shortRunCodeScale k)
    (hnd : ¬ h ∣ oneNinthSourceDilation k)
    (hlight : (BlockCoverage.lightCount
      (literalProgressionHeavy s.mesh s.q s.D (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) k hU a d (M : ℝ)) : ℝ) ≤ (k : ℝ) / 10) :
    ∀ c : Bool, k ≤ 100 * (Finset.univ.filter fun z : Fin k =>
      o.color (oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) hU a d z) = c).card := by
  classical
  have hq : 0 < s.q := by have := s.two_le; omega
  have hh : 0 < h := R.gap_pos
  have hMR : (32 : ℝ) * M ≤ k := by exact_mod_cast hMsmall
  have hgap := R.gap_le
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hgapR : (h : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hgap
  have hkR : (1000000001 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hDR : (s.D : ℝ) ≤ k := by exact_mod_cast hDk
  have hD : 0 < s.D := by
    rw [s.hD]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hkpos _)
  have hHP := s.mesh.H_pos
  have hH : s.mesh.H = 1 / (k : ℝ) ^ 2 := by
    simp [OneNinthPrimeScale.mesh, Parameters.meshScale]
  have hkH : (k : ℝ) * s.mesh.H = 1 / (k : ℝ) := by
    rw [hH]
    field_simp
  have hkHsmall : (k : ℝ) * s.mesh.H < 1 / 2 := by
    rw [hkH, div_lt_iff₀ hkpos]
    linarith
  let u (i : Fin s.D) := xRep s.q s.D (a + (j + h) • d) i - xRep s.q s.D (a + j • d) i
  let v (i : Fin s.D) := yRep s.q s.D (oneNinthSourceDilation k) (a + (j + h) • d) i -
    yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i
  obtain ⟨t, hprimitive, hX, hY⟩ := R.exists_fin_return_path hq
  have hwidth := oneNinth_uniformWidth_le_meshH s
  have hfirst (i : Fin s.D) : |u i| ≤ 1 / (oneNinthSourceUniformCount s : ℝ) :=
    literalFullLabel_same_first_distance s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) hU (R.end_label.trans R.start_label.symm) i
  have hscale : 2 * (h : ℝ) * (1 / (oneNinthSourceUniformCount s : ℝ)) < 1 := by
    calc
      _ ≤ 2 * (h : ℝ) * s.mesh.H := by gcongr
      _ ≤ 2 * (k : ℝ) * s.mesh.H := by gcongr; linarith
      _ < 1 := by linarith
  have hrotating (i : Fin s.D) : |v i| ≤ s.mesh.H := by
    refine (R.y_rate i).trans ((div_le_iff₀ hkpos).mpr ?_)
    simpa only [mul_comm s.mesh.H (k : ℝ)] using
      mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) * M ≤ k) hHP.le
  have hnear (i : Fin s.D) : |v i| < 1 / (1000000000 * (s.D : ℝ)) := by
    refine (hrotating i).trans_lt ?_
    rw [hH]
    apply one_div_lt_one_div_of_lt (by positivity)
    have hprod := mul_nonneg hkpos.le (show (k : ℝ) - 1000000001 ≥ 0 by linarith)
    nlinarith
  have hcoef : 2 * (M : ℝ) / (k : ℝ) ≤ 1 / 16 := by
    apply (div_le_iff₀ hkpos).mpr
    linarith
  have hseparate : 4 * (M : ℝ) * s.mesh.H < 1 := by
    exact (mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) * M ≤ k) hHP.le).trans_lt
      (by linarith)
  have hsmall : 2 * s.mesh.H + 4 * (M : ℝ) * s.mesh.H / (h : ℝ) < 1 := by
    have hdiv : 4 * (M : ℝ) * s.mesh.H / (h : ℝ) ≤ (k : ℝ) * s.mesh.H := by
      apply (div_le_iff₀ (by linarith : (0 : ℝ) < h)).mpr
      exact (mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) * M ≤ k) hHP.le).trans
        (le_mul_of_one_le_right (by positivity) hhR)
    have htwo : 2 * s.mesh.H ≤ (k : ℝ) * s.mesh.H :=
      mul_le_mul_of_nonneg_right (by linarith) hHP.le
    linarith
  have hheavy := R.every_heavy_relative_width hq hM (by omega) hwidth hseparate hsmall
  have hmax : h ≤ 2 * k := by omega
  have hperiodmem : h ∈ Finset.Ioc (shortRunCodeScale k) (2 * k) := by
    refine Finset.mem_Ioc.mpr ⟨?_, hmax⟩
    by_contra hle
    exact hnd (short_period_dvd_dilation hh (Nat.le_of_not_gt hle) hmax)
  have hlong := literal_long_period_balanced_at_four_dimension_1000000000 s.mesh s.q s.D
    (oneNinthSourceDilation k) (oneNinthSourceUniformCount s) k h hU a d M u v t
    hh hD o.color hprimitive (fun z _ i => hX z i) (fun z _ i => hY z i) hfirst hscale
    (fun i _ => hrotating i) (fun i _ => hnear i)
    (fun i hi => (oneNinth_moving_denominator_gt_four_dimension s hh hmax hcut t i hi).le)
    hcoef hheavy hlight (by linarith) (o.balanced.eligible_patterns h hperiodmem t)
  intro c
  have hc := hlong c
  rw [oneNinth_literal_color_positions_eq s o hU a d c] at hc
  have hc' : (k : ℝ) ≤ 100 * ((Finset.univ.filter fun z : Fin k =>
      o.color (oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) hU a d z) = c).card : ℝ) := by linarith
  exact_mod_cast hc'

/-- With `M^2 ≤ k`, a residue class of modulus strictly greater than `M`
contains at most `k / M` indices of the progression. -/
private theorem longReturn_residue_card_le {k M h : ℕ}
    (hM : 0 < M) (hMsq : M ^ 2 ≤ k) (hgt : M < h) (r : ℕ) :
    (Finset.univ.filter fun i : Fin k => i.val % h = r).card ≤ k / M := by
  let J : Finset (Fin k) := Finset.univ.filter fun i => i.val % h = r
  have hQ : M ≤ k / M := (Nat.le_div_iff_mul_le hM).mpr (by simpa [pow_two] using hMsq)
  have hrem := Nat.mod_lt k hM
  have hdecomp := Nat.mod_add_div k M
  have hprod : (M + 1) * (k / M) ≤ h * (k / M) := Nat.mul_le_mul_right _ hgt
  have hdiv : k / h < k / M := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
    rw [Nat.mul_comm (k / M) h]
    rw [Nat.add_mul, Nat.one_mul] at hprod
    omega)
  let encode : Fin k → Fin (k / M) := fun i =>
    ⟨i.val / h, (Nat.div_le_div_right i.isLt.le).trans_lt hdiv⟩
  have hinj : (J : Set (Fin k)).InjOn encode := by
    intro i hi l hl heq
    have hiR : i.val % h = r := (Finset.mem_filter.mp hi).2
    have hlR : l.val % h = r := (Finset.mem_filter.mp hl).2
    have hquot : i.val / h = l.val / h := congrArg Fin.val heq
    apply Fin.ext
    calc
      i.val = i.val % h + h * (i.val / h) := (Nat.mod_add_div i.val h).symm
      _ = l.val % h + h * (l.val / h) := by rw [hiR, hlR, hquot]
      _ = l.val := Nat.mod_add_div l.val h
  simpa [J] using Finset.card_le_card_of_injOn encode
    (fun _ _ => Finset.mem_univ _) hinj

/-- At the actual `k / 2` return threshold, a non-dividing return makes
*every* position light at the smaller run-code cutoff. This uses residue
class separation of all literal labels, not a block-width hypothesis at
`k / 2`. -/
theorem IsHeavyLabelReturn.all_runCodePositions_light_of_nondividing {k j h : ℕ}
    (s : OneNinthPrimeScale k)
    {hU : 0 < oneNinthSourceUniformCount s} {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk5 : 5 ≤ k) (hMs : 0 < shortRunCodeScale k) (hMsq : shortRunCodeScale k ^ 2 ≤ k)
    (hnd : ¬ h ∣ oneNinthSourceDilation k) :
    lightPositions (fun z : Fin k =>
      literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) hU (a + z.val • d)) (shortRunCodeScale k) =
      Finset.univ := by
  classical
  let word : Fin k → FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label :=
    fun z => literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) hU (a + z.val • d)
  have hgt := R.nondividing_gap_gt_cutoff hnd
  have hkR : (5 : ℝ) ≤ k := by exact_mod_cast hk5
  have hkpos : (0 : ℝ) < k := by linarith
  have hM : 2 * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (show 2 * (k / 2) ≤ k by omega)
  have hwidth := oneNinth_uniformWidth_le_meshH s
  have hseparate : 4 * ((k / 2 : ℕ) : ℝ) * s.mesh.H < 1 := by
    calc
      _ ≤ 2 * (k : ℝ) * s.mesh.H :=
        mul_le_mul_of_nonneg_right (by linarith) s.mesh.H_pos.le
      _ = 2 / (k : ℝ) := by
        simp only [OneNinthPrimeScale.mesh, Parameters.meshScale]
        field_simp
      _ < 1 := (div_lt_one hkpos).mpr (by linarith)
  have hq : 0 < s.q := by have := s.two_le; omega
  have hmult (r : Fin k) : wordMultiplicity word (word r) ≤ k / shortRunCodeScale k := by
    have hsub : (Finset.univ.filter fun z : Fin k => word z = word r) ⊆
        Finset.univ.filter (fun z : Fin k => z.val % h = r.val % h) := by
      intro z hz
      have heq : word z = word r := (Finset.mem_filter.mp hz).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.modEq_iff_dvd.mpr
        (R.same_label_divides hq hwidth hseparate z.val z.isLt r.val r.isLt heq)⟩
    exact (Finset.card_le_card hsub).trans (longReturn_residue_card_le hMs hMsq hgt _)
  change lightPositions word _ = _
  apply Finset.eq_univ_of_forall
  intro r
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  exact (Nat.mul_le_mul_left _ (hmult r)).trans (Nat.mul_div_le _ _)

/-- The actual non-dividing branch is rich in the jointly chosen outer
coloring. The explicit input is precisely the existing third-family
avoidance property; the direct small-threshold long-block assumptions are
not imposed on the `k / 2` witness. -/
theorem OneNinthOuterChoice.nondividing_return_rich_of_short_avoid {k j h : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    {hU : 0 < oneNinthSourceUniformCount s} {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk5 : 5 ≤ k) (hMs : 0 < shortRunCodeScale k) (hMsq : shortRunCodeScale k ^ 2 ≤ k)
    (hnd : ¬ h ∣ oneNinthSourceDilation k)
    (havoid : ∀ w : Fin k → FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label,
      IsEligibleActualShortWord s.mesh (n := oneNinthSourceUniformCount s)
        (M := k / 2) (Ms := shortRunCodeScale k) (D := s.D) (k := k)
        (h₀ := 2 * k) (hn := hU) (1 / 2 : ℝ) w →
      o.color ∉ shortBad w (shortRunCodeScale k) (1 / 3355443200 : ℝ)) :
    ∀ c : Bool, k ≤ 100 * (Finset.univ.filter fun z : Fin k =>
      o.color (literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) hU (a + z.val • d)) = c).card := by
  apply o.heavyReturn_rich_of_light s havoid R
  rw [R.all_runCodePositions_light_of_nondividing s hk5 hMs hMsq hnd]
  simp only [Finset.card_univ, Fintype.card_fin]
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Direct elimination of the non-dividing branch of `rich_or_return`.
This pointwise bridge keeps the third-family avoidance input explicit;
`eventually_exists_oneNinthOuterChoice_and_short` supplies that input for the
actual one-ninth construction. -/
theorem OneNinthOuterChoice.rich_or_affine_by_return_gap {k : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    {hU : 0 < oneNinthSourceUniformCount s} (a d : CyclicGroup s.q s.D)
    (hk5 : 5 ≤ k) (hMs : 0 < shortRunCodeScale k) (hMsq : shortRunCodeScale k ^ 2 ≤ k)
    (havoid : ∀ w : Fin k → FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label,
      IsEligibleActualShortWord s.mesh (n := oneNinthSourceUniformCount s)
        (M := k / 2) (Ms := shortRunCodeScale k) (D := s.D) (k := k)
        (h₀ := 2 * k) (hn := hU) (1 / 2 : ℝ) w →
      o.color ∉ shortBad w (shortRunCodeScale k) (1 / 3355443200 : ℝ)) :
    (∀ c : Bool, k ≤ 100 * (Finset.univ.filter fun z : Fin k =>
      o.color (oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) hU a d z) = c).card) ∨
    ∃ A B : Fin s.D → ℝ, ∀ z : Fin k,
      yRep s.q s.D (oneNinthSourceDilation k)
        (a + (z.val : CyclicGroup s.q s.D) * d) = fun i => A i + (z.val : ℝ) * B i := by
  rcases o.rich_or_return s a d with hrich | ⟨beta, j, h, R⟩
  · exact Or.inl hrich
  by_cases hdiv : h ∣ oneNinthSourceDilation k
  · exact Or.inr (OneNinthOuterChoice.heavyReturn_affine s R (by omega) hk5 hdiv)
  · left
    intro c
    have hc := o.nondividing_return_rich_of_short_avoid s R hk5 hMs hMsq hdiv havoid c
    rwa [oneNinth_literal_color_positions_eq s o hU a d c] at hc

/-- The existing joint outer/short coloring choice closes every actual
non-dividing return for sufficiently large one-ninth progression lengths. -/
theorem eventually_oneNinth_nondividing_returns_rich :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ s : OneNinthPrimeScale k,
      ∃ o : OneNinthOuterChoice s,
        ∀ (hU : 0 < oneNinthSourceUniformCount s) (a d : CyclicGroup s.q s.D)
          (beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label)
          (j h : ℕ),
          IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
            (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h →
          (¬ h ∣ oneNinthSourceDilation k) →
          ∀ c : Bool, k ≤ 100 * (Finset.univ.filter fun z : Fin k =>
            o.color (literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
              (oneNinthSourceUniformCount s) hU (a + z.val • d)) = c).card := by
  filter_upwards [eventually_exists_oneNinthOuterChoice_and_short,
    eventually_shortRunCodeScale_return_bounds, Filter.eventually_ge_atTop (5 : ℕ)]
    with k hchoice hbounds hk5
  intro s
  obtain ⟨o, havoid⟩ := hchoice s
  refine ⟨o, ?_⟩
  intro hU a d beta j h R hnd
  exact o.nondividing_return_rich_of_short_avoid s R hk5 hbounds.1 hbounds.2.2 hnd havoid

end OAI.QuantitativeVanDerWaerden
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
