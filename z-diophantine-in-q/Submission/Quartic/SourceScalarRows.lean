/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceScalarRowData
import Quartic.SourceDetectorPowerData
import Quartic.SourceReferenceCoordinates
import Quartic.SourceRatioRows
import Quartic.SourcePadic
import Quartic.SourceScalarContact

namespace Quartic

open ScalarRawRows

/-- The balanced row table stores the scalar normalizer divided by its
coefficient parameter. The product coordinate itself is unscaled. -/
theorem sourceScalarNormalizer_of_oldRows {c : ℚ} {x : Fin 258 → ℚ}
    (h : OldRows c x) :
    x 166 = sourceRNormalizer (x 0) ∧
      c * x 183 = 149 * c^2 * sourceRNormalizer (x 0) /
        (1 + 149^2 * sourceRNormalizer (x 0)) := by
  have hsq : x 0 ^ 2 = x 110 := by
    linear_combination Detector.RawRows.row47 h
  have h₁ : x 164 = (51 * x 110 + 2501)^2 / 4 := by
    linear_combination -row101 h / 4
  have h₂ := row102 h
  have h₃ := row103 h
  rw [h₁] at h₂ h₃
  have hp : x 166 = sourceRNormalizer (x 0) := by
    unfold sourceRNormalizer sourceBeta
    rw [hsq]
    linear_combination h₃ + ((155645880 * x 110 + 7640381580) / 1525940) * h₂
  refine ⟨hp, ?_⟩
  have hd : 0 < 1 + 149^2 * sourceRNormalizer (x 0) := by
    have := sourceRNormalizer_pos (x 0)
    positivity
  apply (eq_div_iff hd.ne').2
  have h₄ := row154 h
  rw [hp] at h₄
  linear_combination c * h₄

/-- At the selected coefficient parameter the physical scalar is exactly
`sourceScalarR 9682`, including its forced power of 149. -/
theorem sourceScalarR_of_oldRows {x : Fin 258 → ℚ} (h : OldRows parameter x) :
    (parameter : ℚ) * x 183 = sourceScalarR 9682 (x 0) := by
  rw [(sourceScalarNormalizer_of_oldRows h).2, sourceScalarR]
  have hpow : 149 * (parameter : ℚ)^2 = sourceAN 9682 := by
    simp only [parameter, Int.cast_pow, Int.cast_ofNat, sourceAN, ← pow_mul]
    rw [mul_comm, ← pow_succ]
  rw [hpow]

/-- The norm of the common reference reciprocal, computed from the same
coefficient pair as the first reference chart. -/
def sourceScalarRefNorm (x : Fin 258 → ℚ) : ℚ := x 80 ^ 2 - 2 * x 81 ^ 2

private theorem sourceScalarRefNorm_ne_zero {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    sourceScalarRefNorm x ≠ 0 := by
  have hf : sourceRefF x ≠ 0 := (sourceReferenceRows_coordinates c x h).1.1
  intro hz
  have he : sourceRefF x * sourcePair (x 80) (-x 81) = 0 := by
    unfold sourceRefF
    rw [SourcePair.mul, SourcePair.eq_zero]
    constructor
    · unfold sourceScalarRefNorm at hz
      linear_combination hz
    · ring
  have hg := (SourcePair.eq_zero _ _).1 ((mul_eq_zero.mp he).resolve_left hf)
  exact hf ((SourcePair.eq_zero _ _).2 ⟨hg.1, neg_eq_zero.mp hg.2⟩)

/-- Decoding the scalar powers and the two scalar norm equations at the
actual physical scale. The nonzero norm follows from the reference chart. -/
theorem sourceScalarNormRows_of_oldRows {c : ℚ} {x : Fin 258 → ℚ}
    (h : OldRows c x) (hR : c * x 183 ≠ 0) :
    let R := c * x 183
    let F := sourceScalarRefNorm x
    F ≠ 0 ∧
      x 175 = (x 167 ^ 2 + R * x 168 ^ 2) / R^4 ∧
      x 177 = (x 175 ^ 2 + R * F^2) / R^4 ∧
      x 170 = R * (R + 9792) * x 177 ^ 2 := by
  let R := c * x 183
  have h₂ : c * x 181 = R^2 := by
    dsimp [R]
    linear_combination c * row117 h
  have h₄ : c * x 182 = R^4 := by
    calc
      _ = (c * x 181)^2 := by linear_combination c * row118 h
      _ = _ := by rw [h₂]; ring
  have h₁sq : x 174 = x 168 ^ 2 := by linear_combination -row119 h
  have hFsq : x 176 = sourceScalarRefNorm x ^ 2 := by
    have h₆₆ : x 129 = x 80 ^ 2 + 2 * x 81 ^ 2 := by linear_combination -row66 h
    have h₆₇ : x 130 = x 80 * x 81 := by linear_combination -row67 h
    unfold sourceScalarRefNorm
    have he := row113 h
    rw [h₆₆, h₆₇] at he
    linear_combination -he
  have hWsq : x 169 = x 177 ^ 2 := by linear_combination row106 h
  change sourceScalarRefNorm x ≠ 0 ∧ _
  refine ⟨sourceScalarRefNorm_ne_zero h, ?_, ?_, ?_⟩
  · apply (eq_div_iff (pow_ne_zero 4 hR)).2
    rw [← h₄, ← h₁sq]
    linear_combination -row120 h
  · apply (eq_div_iff (pow_ne_zero 4 hR)).2
    rw [← h₄, ← hFsq]
    linear_combination -row114 h
  · rw [← hWsq, ← show R^2 + 9792 * R = R * (R + 9792) by ring, ← h₂]
    dsimp [R]
    linear_combination row107 h

/-- The scalar pole is already in the ordinary zero-preparation scale. -/
theorem sourceScalarPreparation_of_oldRows {c : ℚ} {x : Fin 258 → ℚ}
    (h : OldRows c x) : ∃ e p q s, sourceZeroPreparationEquations (x 170) e p q s := by
  let b := x 170
  let E := x 42
  let v := x 172
  let t := x 43
  refine ⟨E/17, b * x 44, b^2 * t * x 45, b*t, ?_, ?_⟩
  · have hp : x 44^2 = x 171 := by linear_combination row108 h
    rw [mul_pow, hp]
    dsimp [E, b]
    linear_combination -(x 170 / 17) * row109 h
  · have hq : x 45^2 = x 173 := by linear_combination row111 h
    have hv : (17*b)*(E/17*(17*b-b^2)) = b^2 * (17*t*v) := by
      dsimp [b, E, t, v]
      linear_combination x 170^2 * row110 h
    rw [show 3 * (17*b) * (E/17*(17*b-b^2)) =
      3 * ((17*b)*(E/17*(17*b-b^2))) by ring, hv, mul_pow, mul_pow, hq]
    dsimp [b, t, v]
    linear_combination -(x 170^4 * x 43^2) * row112 h

/-- Every fixed-table witness satisfies the local scalar extraction bounds
at each positive odd scalar contact, with no realization premise. -/
theorem sourceScalarNorm_bounds_of_oldRows {x : Fin 258 → ℚ}
    (h : OldRows parameter x) (p : ℕ) [Fact p.Prime]
    (hp : 76176 < p ∨ p = 149) (ν : ℤ) (hν : 0 < ν) (hodd : Odd ν)
    (hval : padicValRat p (sourceScalarR 9682 (x 0)) = ν) :
    (x 175 = 0 ∨ 4 * padicValRat p (x 175) > 7 * ν) ∧
    4 * padicValRat p (sourceScalarRefNorm x) > 5 * ν ∧
    (x 167 = 0 ∨ 8 * padicValRat p (x 167) > 23 * ν) ∧
    (x 168 = 0 ∨ 8 * padicValRat p (x 168) > 19 * ν) := by
  let R := (parameter : ℚ) * x 183
  have heq : R = sourceScalarR 9682 (x 0) := sourceScalarR_of_oldRows h
  have hR : 0 < R := by
    rw [heq]
    exact lt_trans (by norm_num) (sourceScalarR_gt_ten 9682 (x 0) (by decide))
  obtain ⟨hF, hA, hW, hb⟩ := sourceScalarNormRows_of_oldRows h hR.ne'
  have hWpos : 0 < x 177 := by
    rw [hW]
    exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hR (sq_pos_of_ne_zero hF)))
      (pow_pos hR _)
  exact sourceScalarNorms_bounds_from_pole_obstruction p ν R (x 167) (x 168)
    (x 175) (sourceScalarRefNorm x) (x 177) (x 170) hp hν (heq ▸ hval : _)
    hodd hR.ne' hF hWpos.ne' hA hW hb (sourceScalarPreparation_of_oldRows h)

/-- A retained source contact is the unique nonunit factor of the five-factor
normalizer. The extra root 1/2 is separated at the same cutoff. -/
theorem sourceRNormalizer_positive_odd_of_radical (X : ℚ) {p : ℕ}
    (hp : p ∈ (sourceContactOddRadical (sourceBeta X)).primeFactors) :
    0 < padicValRat p (sourceRNormalizer X) ∧ Odd (padicValRat p (sourceRNormalizer X)) := by
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hcut := sourceContactOddRadical_prime_gt_cutoff _ hp
  let β := sourceBeta X
  let roots : Fin 5 → ℚ := ![0, 1, 2401, -(343 : ℚ) / 32, 1/2]
  have hsep (i j : Fin 5) (hne : i ≠ j) : padicValRat p (roots i - roots j) = 0 := by
    have unit (n : ℕ) (h₀ : 0 < n) (hn : n < 76176) :
        padicValRat p (n : ℚ) = 0 :=
      padicValRat_nat_zero_of_not_dvd p n (fun hd => (not_lt_of_ge (Nat.le_of_dvd h₀ hd)) (hn.trans hcut))
    have hex : padicValRat p (77175 : ℚ) = 0 := by
      rw [show (77175 : ℚ) = 3 * 25725 by norm_num,
        padicValRat.mul (by norm_num) (by norm_num)]
      change padicValRat p ((3 : ℕ) : ℚ) + padicValRat p ((25725 : ℕ) : ℚ) = 0
      rw [unit 3 (by decide) (by decide), unit 25725 (by decide) (by decide), add_zero]
    have frac (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (hd' : d < 76176)
        (hn' : n < 76176 ∨ n = 77175) : padicValRat p ((n : ℚ) / d) = 0 := by
      rw [padicValRat.div (by positivity) (by positivity), unit d hd hd']
      rcases hn' with hn' | rfl
      · rw [unit n hn hn', sub_zero]
      · change padicValRat p (77175 : ℚ) - 0 = 0
        rw [hex, sub_zero]
    fin_cases i <;> fin_cases j <;> first
      | exact (hne rfl).elim
      | solve
        | norm_num [roots, padicValRat.neg]
          all_goals first
            | exact unit _ (by decide) (by decide)
            | exact frac _ _ (by decide) (by decide) (by decide) (by decide)
  have unit (n : ℕ) (h₀ : 0 < n) (hn : n < 76176) :
      padicValRat p (n : ℚ) = 0 :=
    padicValRat_nat_zero_of_not_dvd p n (fun hd => (not_lt_of_ge (Nat.le_of_dvd h₀ hd)) (hn.trans hcut))
  have hnz (i : Fin 5) : β - roots i ≠ 0 := by
    have hβ := sourceBeta_gt_2401 X
    fin_cases i <;> simp [roots] <;> (intro he; dsimp [β] at he; linarith)
  have h32 : padicValRat p (32 : ℚ) = 0 := unit 32 (by decide) (by decide)
  have h2 : padicValRat p (2 : ℚ) = 0 := unit 2 (by decide) (by decide)
  obtain ⟨k, hk, hpos, hodd⟩ := sourceBeta_oddRadical_finite_contact_valuation_odd X hp
  obtain ⟨i, hi⟩ : ∃ i : Fin 5, padicValRat p (β - roots i) =
      padicValRat p (sourceContactRationalValue β k) := by
    fin_cases k
    · exact (hk rfl).elim
    · exact ⟨0, by simp [roots, sourceContactRationalValue]⟩
    · exact ⟨1, by simp [roots, sourceContactRationalValue]⟩
    · exact ⟨2, by simp [roots, sourceContactRationalValue]⟩
    · refine ⟨3, ?_⟩
      change padicValRat p (β - roots 3) = padicValRat p (32 * β + 343)
      rw [show 32 * β + 343 = 32 * (β - roots 3) by norm_num [roots]; ring,
        padicValRat.mul (by norm_num) (hnz 3), h32, zero_add]
  have hpos' : 0 < padicValRat p (β - roots i) := hi.symm ▸ hpos
  have hodd' : Odd (padicValRat p (β - roots i)) := hi.symm ▸ hodd
  have others (j : Fin 5) (hj : j ≠ i) : padicValRat p (β - roots j) = 0 := by
    have hval := hsep i j hj.symm
    have hdiff : roots i - roots j ≠ 0 := by
      fin_cases i <;> fin_cases j <;> first | exact (hj rfl).elim | norm_num [roots]
    rw [show β - roots j = (roots i - roots j) + (β - roots i) by ring,
      padic_add_eq_left_of_valuation_lt p hdiff (hnz i) (by rw [hval]; exact hpos'), hval]
  have hval : padicValRat p (sourceRNormalizer X) = padicValRat p (β - roots i) := by
    rw [show sourceRNormalizer X = 32 * 2 * ((β - roots 0) * (β - roots 1) *
      (β - roots 2) * (β - roots 3) * (β - roots 4)) by
      simp [sourceRNormalizer, roots, β]; ring]
    have h32nz : (32 : ℚ) ≠ 0 := by norm_num
    have h2nz : (2 : ℚ) ≠ 0 := by norm_num
    have hn01 := mul_ne_zero (hnz 0) (hnz 1)
    have hn012 := mul_ne_zero hn01 (hnz 2)
    have hn0123 := mul_ne_zero hn012 (hnz 3)
    rw [padicValRat.mul (mul_ne_zero h32nz h2nz) (mul_ne_zero hn0123 (hnz 4)),
      padicValRat.mul h32nz h2nz, padicValRat.mul hn0123 (hnz 4),
      padicValRat.mul hn012 (hnz 3), padicValRat.mul hn01 (hnz 2),
      padicValRat.mul (hnz 0) (hnz 1), h32, h2]
    have hsum : ∑ j : Fin 5, padicValRat p (β - roots j) = padicValRat p (β - roots i) := by
      exact Finset.sum_eq_single i (fun j _ hj => others j hj) (by simp)
    rw [Fin.sum_univ_succ, Fin.sum_univ_four] at hsum
    change padicValRat p (β - roots 0) + (padicValRat p (β - roots 1) +
      padicValRat p (β - roots 2) + padicValRat p (β - roots 3) +
      padicValRat p (β - roots 4)) = _ at hsum
    linarith only [hsum]
  rw [hval]
  exact ⟨hpos', hodd'⟩

/-- At every prime in the retained radical, the physical normalizer has
exactly the valuation of the five-factor contact product. -/
theorem sourceScalarR_valuation_of_radical (N : ℕ) (X : ℚ) {p : ℕ}
    (hp : p ∈ (sourceContactOddRadical (sourceBeta X)).primeFactors) :
    padicValRat p (sourceScalarR N X) = padicValRat p (sourceRNormalizer X) := by
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hcut := sourceContactOddRadical_prime_gt_cutoff _ hp
  have h149 : padicValRat p (149 : ℚ) = 0 :=
    padicValRat_nat_zero_of_not_dvd p 149
      (fun hd => (not_le_of_gt (show 149 < p by omega)) (Nat.le_of_dvd (by decide) hd))
  have hr := sourceRNormalizer_pos X
  have ha : 0 < sourceAN N := by unfold sourceAN; positivity
  have hmul : padicValRat p (149^2 * sourceRNormalizer X) =
      padicValRat p (sourceRNormalizer X) := by
    rw [padicValRat.mul (by norm_num) hr.ne', padicValRat.pow, h149, mul_zero, zero_add]
  have hden : padicValRat p (1 + 149^2 * sourceRNormalizer X) = 0 := by
    rw [padic_add_eq_left_of_valuation_lt p one_ne_zero (by positivity), padicValRat.one]
    rw [padicValRat.one, hmul]
    exact (sourceRNormalizer_positive_odd_of_radical X hp).1
  unfold sourceScalarR
  rw [padicValRat.div (mul_ne_zero ha.ne' hr.ne') (by positivity),
      padicValRat.mul ha.ne' hr.ne', hden, sourceAN, padicValRat.pow, h149]
  ring

/-- The scalar estimates apply at every consumed prime, including the
forced prime 149, directly from the fixed rows. -/
theorem sourceScalarNorm_bounds_at_consumed_prime {x : Fin 258 → ℚ}
    (h : OldRows parameter x) (p : ℕ) [Fact p.Prime]
    (hp : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors ∨ p = 149) :
    let ν := padicValRat p (sourceScalarR 9682 (x 0))
    (x 175 = 0 ∨ 4 * padicValRat p (x 175) > 7 * ν) ∧
    4 * padicValRat p (sourceScalarRefNorm x) > 5 * ν ∧
    (x 167 = 0 ∨ 8 * padicValRat p (x 167) > 23 * ν) ∧
    (x 168 = 0 ∨ 8 * padicValRat p (x 168) > 19 * ν) := by
  dsimp only
  have hlocal : (76176 < p ∨ p = 149) ∧
      0 < padicValRat p (sourceScalarR 9682 (x 0)) ∧
      Odd (padicValRat p (sourceScalarR 9682 (x 0))) := by
    rcases hp with hp | rfl
    · refine ⟨Or.inl (sourceContactOddRadical_prime_gt_cutoff _ hp), ?_⟩
      rw [sourceScalarR_valuation_of_radical 9682 (x 0) hp]
      exact sourceRNormalizer_positive_odd_of_radical (x 0) hp
    · exact ⟨Or.inr rfl, sourceScalarR_valuation_positive_odd 9682 (by decide) (x 0)⟩
  exact sourceScalarNorm_bounds_of_oldRows h p hlocal.1 _ hlocal.2.1 hlocal.2.2 rfl

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
