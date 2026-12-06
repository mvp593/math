/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceGapDivisibility
import Quartic.SourceScalarContact

namespace Quartic

private theorem sourceGapDifference_den_unit {n : ℤ} {q : ℚ} {p : ℕ}
    (hden : ¬ p ∣ q.den) : ¬ p ∣ ((n : ℚ) - q).den := by
  intro h
  apply hden
  have hsub := Rat.sub_den_dvd (n : ℚ) q
  have hdiv : ((n : ℚ) - q).den ∣ q.den := by simpa using hsub
  exact dvd_trans h hdiv

/-- A prime dividing the reduced numerator of a rational forces positive
valuation when its reduced denominator is a p-adic unit. -/
private theorem sourceRat_num_dvd_pos_or_zero {q : ℚ} {p : ℕ} [Fact p.Prime]
    (hnum : (p : ℤ) ∣ q.num) (hden : ¬ p ∣ q.den) :
    q = 0 ∨ 0 < padicValRat p q := by
  by_cases hq : q = 0
  · exact Or.inl hq
  right
  have hnum0 : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hnumabs : p ∣ q.num.natAbs := Int.natCast_dvd.1 hnum
  have hnumAbs0 : q.num.natAbs ≠ 0 := by simpa using hnum0
  have hmult : 1 ≤ multiplicity p q.num.natAbs :=
    one_le_multiplicity_of_dvd hnumAbs0 hnumabs
  have hdenmult : multiplicity p q.den = 0 :=
    multiplicity_eq_zero_of_not_dvd hden
  rw [padicValRat_def, padicValInt]
  omega

/-- If the correction term has strictly larger valuation than the
contact itself, the contact valuation (and hence its parity) is unchanged. -/
theorem sourceRat_sum_eq_left_of_valuation_lt {u d c : ℚ} {p : ℕ} [Fact p.Prime]
    (hu : u ≠ 0) (hd : d ≠ 0) (hc : c ≠ 0)
    (hcv : padicValRat p c = 0)
    (hlt : padicValRat p u < padicValRat p d) :
    padicValRat p (u + c * d) = padicValRat p u := by
  have hcdval : padicValRat p (c * d) = padicValRat p d := by
    rw [padicValRat.mul hc hd, hcv]
    simp
  have hcd0 : c * d ≠ 0 := mul_ne_zero hc hd
  have hsum : u + c * d ≠ 0 := by
    intro he
    have heq : u = -(c * d) := by linarith
    have hv := congrArg (padicValRat p) heq
    rw [padicValRat.neg, hcdval] at hv
    omega
  have hlt' : padicValRat p u < padicValRat p (c * d) := by
    rw [padicValRat.mul hc hd, hcv]
    simpa using hlt
  exact padicValRat.add_eq_of_lt hsum hu hcd0 hlt'

/-- If the correction has strictly smaller valuation than the contact, the
sum has exactly the correction's valuation. -/
theorem sourceRat_sum_eq_right_of_valuation_lt {u d c : ℚ} {p : ℕ} [Fact p.Prime]
    (hu : u ≠ 0) (hd : d ≠ 0) (hc : c ≠ 0)
    (hcv : padicValRat p c = 0)
    (hlt : padicValRat p d < padicValRat p u) :
    padicValRat p (u + c * d) = padicValRat p d := by
  have hcdval : padicValRat p (c * d) = padicValRat p d := by
    rw [padicValRat.mul hc hd, hcv]
    simp
  have hcd0 : c * d ≠ 0 := mul_ne_zero hc hd
  have hsum : c * d + u ≠ 0 := by
    intro he
    have heq : c * d = -u := by linarith
    have hv := congrArg (padicValRat p) heq
    rw [padicValRat.neg, hcdval] at hv
    omega
  have hlt' : padicValRat p (c * d) < padicValRat p u := by
    rw [padicValRat.mul hc hd, hcv]
    simpa using hlt
  have hval := padicValRat.add_eq_of_lt hsum hcd0 hu hlt'
  simpa [add_comm, hcdval] using hval

/-- A finite source contact of order one is unchanged if the gap shift is
zero or has valuation at least two. The latter threshold is strict relative
to the contact order, unlike mere positivity. -/
theorem sourceContact_order_one_preserved_of_gap_order_two {X Y : ℚ} {p : ℕ}
    [Fact p.Prime] (hp : 76176 < p ∨ p = 149) (j : Fin 5) (hj : j ≠ 0)
    (hX : padicValRat p (sourceContactRationalValue X j) = 1)
    (hgap : Y = X ∨ 2 ≤ padicValRat p (Y-X)) :
    padicValRat p (sourceContactRationalValue Y j) = 1 := by
  have hp32 : ¬ p ∣ 32 := by
    intro hd
    have hpprime : p.Prime := Fact.out
    have h32pow : (32 : ℕ) = 2^5 := by norm_num
    rw [h32pow] at hd
    have hd2 : p ∣ 2 := hpprime.dvd_of_dvd_pow hd
    have htwo := (Nat.dvd_prime Nat.prime_two).mp hd2
    rcases htwo with h | h
    · exact hpprime.ne_one h
    · rcases hp with hlarge | heq <;> omega
  have h32 : padicValRat p (32 : ℚ) = 0 :=
    padicValRat_nat_zero_of_not_dvd p 32 hp32
  have hX0 : sourceContactRationalValue X j ≠ 0 := by
    intro hz
    simp [hz] at hX
  have hcv32 : padicValRat p (32 : ℚ) = 0 := h32
  have hmain (c : ℚ) (hc0 : c ≠ 0) (hc : padicValRat p c = 0)
      (heq : sourceContactRationalValue Y j =
        sourceContactRationalValue X j + c * (Y-X)) :
      padicValRat p (sourceContactRationalValue Y j) = 1 := by
    rcases hgap with hzero | hlarge
    · rw [hzero]
      exact hX
    · have hδ0 : Y-X ≠ 0 := by
        intro hz
        rw [hz] at hlarge
        simp at hlarge
      have hval := sourceRat_sum_eq_left_of_valuation_lt hX0 hδ0 hc0 hc (by omega)
      rw [heq, hval, hX]
  fin_cases j
  · exact (hj rfl).elim
  · apply hmain 1 (by norm_num) (by norm_num)
    simp [sourceContactRationalValue]
  · apply hmain 1 (by norm_num) (by norm_num)
    simp [sourceContactRationalValue]
  · apply hmain 1 (by norm_num) (by norm_num)
    simp [sourceContactRationalValue]
  · apply hmain 32 (by norm_num) hcv32
    simp [sourceContactRationalValue]
    ring

private theorem sourceRat_sum_pos_or_zero {u d c : ℚ} {p : ℕ} [Fact p.Prime]
    (hu : 0 < padicValRat p u) (hd : 0 < padicValRat p d)
    (hc0 : c ≠ 0) (hc : padicValRat p c = 0) :
    u + c * d = 0 ∨ 0 < padicValRat p (u + c * d) := by
  by_cases hz : u + c * d = 0
  · exact Or.inl hz
  right
  have hu0 : u ≠ 0 := by
    intro he
    simp [he] at hu
  have hd0 : d ≠ 0 := by
    intro he
    simp [he] at hd
  have hcd : 0 < padicValRat p (c * d) := by
    rw [padicValRat.mul hc0 hd0, hc]
    simpa using hd
  have hmin := padicValRat.min_le_padicValRat_add (p := p) hz
  have hpositive : 0 < min (padicValRat p u) (padicValRat p (c * d)) :=
    lt_min hu hcd
  exact lt_of_lt_of_le hpositive hmin

/-- Joint source/detector information for one prime. A detector contact in
old rows forces positive valuation (or exact equality) of the gap-input difference,
while the same prime from the source scalar odd radical has positive odd
valuation at one of the four finite scalar contacts. Matching the contact
order to the detector contact is not yet proved here. -/
theorem sourceContactPrime_joint_scalar_contact {c : ℚ} {x : Fin 258 → ℚ}
    (h : OldRows c x) (i : Fin 3) (p : ℕ) [Fact p.Prime] (ν : ℤ)
    (hsize : 76176 < p ∨ p = 149) (hν : Odd ν) (hν₀ : 0 < ν)
    (hq : padicValRat p (Detector.q x i) = -ν)
    (hrad : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors) :
    ∃ j : Fin 5, j ≠ 0 ∧
      0 < padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j) ∧
      Odd (padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j)) ∧
      padicValRat p ((sourceBeta (x 0)).den : ℚ) = 0 ∧
      (p : ℤ) ∣ ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)).num ∧
      (((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0) = 0) ∨
        0 < padicValRat p ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0))) ∧
      ((x 0).den ≠ 1 →
        0 < padicValRat p ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0))) ∧
      ((x 0).den ≠ 1 →
        sourceContactRationalValue (sourceGapIndex h 0 : ℚ) j = 0 ∨
          0 < padicValRat p (sourceContactRationalValue (sourceGapIndex h 0 : ℚ) j)) ∧
      (padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j) <
          padicValRat p ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) →
        Odd (padicValRat p (sourceContactRationalValue (sourceGapIndex h 0 : ℚ) j))) := by
  obtain ⟨j, hj, hpos, hodd⟩ :=
    sourceBeta_oddRadical_finite_contact_valuation_odd (x 0) hrad
  obtain ⟨hcut, k, hkodd⟩ := sourceContactOddRadical_prime_has_odd_contact _ hrad
  have hden : padicValRat p ((sourceBeta (x 0)).den : ℚ) = 0 := by
    fin_cases k
    · have heven := sourceBeta_den_factorization_even (x 0) Fact.out hcut
      exact False.elim ((Nat.not_even_iff_odd.mpr hkodd) heven)
    · exact sourceContact_zero_den_unit_of_odd hkodd
    · exact sourceContact_one_den_unit_of_odd hkodd
    · exact sourceContact_2401_den_unit_of_odd hkodd
    · exact sourceContact_minus343_den_unit_of_odd hcut hkodd
  have hdiv := sourceContactPrime_dvd_of_oldRows h i p ν hsize hν hν₀ hq
  have hdenNot : ¬ p ∣ (sourceBeta (x 0)).den := by
    intro hd
    have hm : 1 ≤ multiplicity p (sourceBeta (x 0)).den :=
      one_le_multiplicity_of_dvd (Nat.ne_of_gt (sourceBeta (x 0)).den_pos) hd
    rw [padicValRat.of_nat] at hden
    omega
  have hgapDen : ¬ p ∣ ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)).den :=
    sourceGapDifference_den_unit hdenNot
  have hgap : (p : ℤ) ∣ ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)).num := by
    simpa [sourceBeta] using hdiv.1
  have hgapVal := sourceRat_num_dvd_pos_or_zero hgap hgapDen
  have hp32 : ¬ p ∣ 32 := by
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0 < 32) hd
    rcases hsize with hlarge | heq <;> omega
  have h32 : padicValRat p (32 : ℚ) = 0 :=
    padicValRat_nat_zero_of_not_dvd p 32 hp32
  have hgapPos : (x 0).den ≠ 1 →
      0 < padicValRat p ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) := by
    intro hXden
    rcases hgapVal with heq | hposGap
    · have hβ : (sourceGapIndex h 0 : ℚ) =
          51 * (x 0) ^ 2 + 2504 := by
        simpa [sourceBeta] using sub_eq_zero.mp heq
      have hdenOne := sourceInput_den_one_of_beta_int (x 0) (sourceGapIndex h 0) hβ
      exact (hXden hdenOne).elim
    · exact hposGap
  refine ⟨j, hj, hpos, hodd, hden, hgap, hgapVal, hgapPos, ?_, ?_⟩
  · intro hXden
    have hδ := hgapPos hXden
    fin_cases j
    · exact (hj rfl).elim
    · have heq : sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 1 =
          sourceContactRationalValue (sourceBeta (x 0)) 1 +
            1 * ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) := by
        simp [sourceContactRationalValue]
      change sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 1 = 0 ∨
        0 < padicValRat p (sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 1)
      rw [heq]
      exact sourceRat_sum_pos_or_zero hpos hδ (by norm_num) (by norm_num)
    · have heq : sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 2 =
          sourceContactRationalValue (sourceBeta (x 0)) 2 +
            1 * ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) := by
        simp [sourceContactRationalValue]
      change sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 2 = 0 ∨
        0 < padicValRat p (sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 2)
      rw [heq]
      exact sourceRat_sum_pos_or_zero hpos hδ (by norm_num) (by norm_num)
    · have heq : sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 3 =
          sourceContactRationalValue (sourceBeta (x 0)) 3 +
            1 * ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) := by
        simp [sourceContactRationalValue]
      change sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 3 = 0 ∨
        0 < padicValRat p (sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 3)
      rw [heq]
      exact sourceRat_sum_pos_or_zero hpos hδ (by norm_num) (by norm_num)
    · have heq : sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 4 =
          sourceContactRationalValue (sourceBeta (x 0)) 4 +
            32 * ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) := by
        simp [sourceContactRationalValue]
        ring
      change sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 4 = 0 ∨
        0 < padicValRat p (sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 4)
      rw [heq]
      exact sourceRat_sum_pos_or_zero hpos hδ (by norm_num) h32
  · intro hlt
    have hδ0 : ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) ≠ 0 := by
      intro he
      simp [he] at hlt
      omega
    fin_cases j
    · exact (hj rfl).elim
    · have heq : sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 1 =
          sourceContactRationalValue (sourceBeta (x 0)) 1 +
            1 * ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) := by
        simp [sourceContactRationalValue]
      have hu0 : sourceContactRationalValue (sourceBeta (x 0)) 1 ≠ 0 := by
        intro he
        simp [he] at hpos
      have hval := sourceRat_sum_eq_left_of_valuation_lt
        (u := sourceContactRationalValue (sourceBeta (x 0)) 1)
        (d := (sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) (c := (1 : ℚ))
        hu0 hδ0 (by norm_num) (by norm_num) hlt
      change Odd (padicValRat p (sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 1))
      rw [heq, hval]
      exact hodd
    · have heq : sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 2 =
          sourceContactRationalValue (sourceBeta (x 0)) 2 +
            1 * ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) := by
        simp [sourceContactRationalValue]
      have hu0 : sourceContactRationalValue (sourceBeta (x 0)) 2 ≠ 0 := by
        intro he
        simp [he] at hpos
      have hval := sourceRat_sum_eq_left_of_valuation_lt
        (u := sourceContactRationalValue (sourceBeta (x 0)) 2)
        (d := (sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) (c := (1 : ℚ))
        hu0 hδ0 (by norm_num) (by norm_num) hlt
      change Odd (padicValRat p (sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 2))
      rw [heq, hval]
      exact hodd
    · have heq : sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 3 =
          sourceContactRationalValue (sourceBeta (x 0)) 3 +
            1 * ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) := by
        simp [sourceContactRationalValue]
      have hu0 : sourceContactRationalValue (sourceBeta (x 0)) 3 ≠ 0 := by
        intro he
        simp [he] at hpos
      have hval := sourceRat_sum_eq_left_of_valuation_lt
        (u := sourceContactRationalValue (sourceBeta (x 0)) 3)
        (d := (sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) (c := (1 : ℚ))
        hu0 hδ0 (by norm_num) (by norm_num) hlt
      change Odd (padicValRat p (sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 3))
      rw [heq, hval]
      exact hodd
    · have heq : sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 4 =
          sourceContactRationalValue (sourceBeta (x 0)) 4 +
            32 * ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) := by
        simp [sourceContactRationalValue]
        ring
      have hu0 : sourceContactRationalValue (sourceBeta (x 0)) 4 ≠ 0 := by
        intro he
        simp [he] at hpos
      have hval := sourceRat_sum_eq_left_of_valuation_lt
        (u := sourceContactRationalValue (sourceBeta (x 0)) 4)
        (d := (sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) (c := (32 : ℚ))
        hu0 hδ0 (by norm_num) h32 hlt
      change Odd (padicValRat p (sourceContactRationalValue (sourceGapIndex h 0 : ℚ) 4))
      rw [heq, hval]
      exact hodd

/-- At a large source prime with detector exponent at least three, an
order-one scalar contact survives the gap correction. This connects the
order-two gap congruence to the actual finite scalar contact selected by the
source radical; higher odd contact orders remain untreated. -/
theorem sourceContactPrime_order_one_contact_survives_of_oldRows
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (hν3 : 3 ≤ ν)
    (hp : 76176 < p ∨ p = 149) (hν : Odd ν) (hν₀ : 0 < ν)
    (hq : padicValRat p (Detector.q x i) = -ν)
    (hrad : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors) :
    ∃ j : Fin 5, j ≠ 0 ∧
      0 < padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j) ∧
      Odd (padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j)) ∧
      (padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j) = 1 →
        padicValRat p (sourceContactRationalValue (sourceGapIndex h 0 : ℚ) j) = 1) := by
  obtain ⟨j, hj, hpos, hodd, -, -, -, -, -, -⟩ :=
    sourceContactPrime_joint_scalar_contact h i p ν hp hν hν₀ hq hrad
  have hgap := sourceContactPrime_gap_difference_zero_or_order_two_of_oldRows
    h i p ν hν3 hp hν hν₀ hq
  have hgap' : (sourceGapIndex h 0 : ℚ) = sourceBeta (x 0) ∨
      2 ≤ padicValRat p ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) := by
    rcases hgap with hz | hv
    · left
      exact sub_eq_zero.mp (by simpa [sourceBeta] using hz)
    · exact Or.inr (by simpa [sourceBeta] using hv)
  refine ⟨j, hj, hpos, hodd, ?_⟩
  intro horder
  exact sourceContact_order_one_preserved_of_gap_order_two hp j hj horder hgap'

/-- Any finite scalar contact order is preserved when the gap correction
has strictly larger valuation. This is the exact threshold needed to match
contact orders; the old-row construction does not yet prove that threshold
for its selected contact. -/
theorem sourceContact_value_order_preserved_of_gap_order_gt
    {X Y : ℚ} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (j : Fin 5) (hj : j ≠ 0)
    (hX0 : sourceContactRationalValue X j ≠ 0)
    (hδ : Y - X ≠ 0)
    (hlt : padicValRat p (sourceContactRationalValue X j) < padicValRat p (Y-X)) :
    padicValRat p (sourceContactRationalValue Y j) =
      padicValRat p (sourceContactRationalValue X j) := by
  fin_cases j
  · exact (hj rfl).elim
  · change sourceContactRationalValue X 1 ≠ 0 at hX0
    have heq : sourceContactRationalValue Y 1 =
        sourceContactRationalValue X 1 + 1 * (Y-X) := by simp [sourceContactRationalValue]
    have hval := sourceRat_sum_eq_left_of_valuation_lt
      (u := sourceContactRationalValue X 1) (d := Y-X) (c := (1 : ℚ))
      hX0 hδ (by norm_num) (by norm_num) hlt
    change padicValRat p (sourceContactRationalValue Y 1) = _
    rw [heq]
    simpa using hval
  · change sourceContactRationalValue X 2 ≠ 0 at hX0
    have heq : sourceContactRationalValue Y 2 =
        sourceContactRationalValue X 2 + 1 * (Y-X) := by simp [sourceContactRationalValue]
    have hval := sourceRat_sum_eq_left_of_valuation_lt
      (u := sourceContactRationalValue X 2) (d := Y-X) (c := (1 : ℚ))
      hX0 hδ (by norm_num) (by norm_num) hlt
    change padicValRat p (sourceContactRationalValue Y 2) = _
    rw [heq]
    simpa using hval
  · change sourceContactRationalValue X 3 ≠ 0 at hX0
    have heq : sourceContactRationalValue Y 3 =
        sourceContactRationalValue X 3 + 1 * (Y-X) := by simp [sourceContactRationalValue]
    have hval := sourceRat_sum_eq_left_of_valuation_lt
      (u := sourceContactRationalValue X 3) (d := Y-X) (c := (1 : ℚ))
      hX0 hδ (by norm_num) (by norm_num) hlt
    change padicValRat p (sourceContactRationalValue Y 3) = _
    rw [heq]
    simpa using hval
  · have heq : sourceContactRationalValue Y 4 =
        sourceContactRationalValue X 4 + 32 * (Y-X) := by
      simp [sourceContactRationalValue]
      ring
    have h32 : padicValRat p (32 : ℚ) = 0 := by
      have hp32 : ¬ p ∣ 32 := by
        intro hd
        have hpprime : p.Prime := Fact.out
        have hpow : (32 : ℕ) = 2^5 := by norm_num
        rw [hpow] at hd
        have hd2 : p ∣ 2 := hpprime.dvd_of_dvd_pow hd
        have htwo := (Nat.dvd_prime Nat.prime_two).mp hd2
        rcases htwo with heq | heq
        · exact hpprime.ne_one heq
        · exact hp2 heq
      exact padicValRat_nat_zero_of_not_dvd p 32 hp32
    change sourceContactRationalValue X 4 ≠ 0 at hX0
    have hval := sourceRat_sum_eq_left_of_valuation_lt
      (u := sourceContactRationalValue X 4) (d := Y-X) (c := (32 : ℚ))
      hX0 hδ (by norm_num) h32 hlt
    change padicValRat p (sourceContactRationalValue Y 4) = _
    rw [heq]
    simpa using hval

/-- If the gap correction has smaller valuation than a nonzero finite
contact, the corrected contact has exactly the correction's valuation. -/
theorem sourceContact_value_order_eq_gap_of_gap_order_lt
    {X Y : ℚ} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (j : Fin 5) (hj : j ≠ 0)
    (hX0 : sourceContactRationalValue X j ≠ 0)
    (hδ : Y - X ≠ 0)
    (hlt : padicValRat p (Y-X) < padicValRat p (sourceContactRationalValue X j)) :
    padicValRat p (sourceContactRationalValue Y j) = padicValRat p (Y-X) := by
  fin_cases j
  · exact (hj rfl).elim
  · change sourceContactRationalValue X 1 ≠ 0 at hX0
    have heq : sourceContactRationalValue Y 1 =
        sourceContactRationalValue X 1 + 1 * (Y-X) := by simp [sourceContactRationalValue]
    have hval := sourceRat_sum_eq_right_of_valuation_lt
      (u := sourceContactRationalValue X 1) (d := Y-X) (c := (1 : ℚ))
      hX0 hδ (by norm_num) (by norm_num) (by simpa using hlt)
    change padicValRat p (sourceContactRationalValue Y 1) = _
    rw [heq]
    simpa using hval
  · change sourceContactRationalValue X 2 ≠ 0 at hX0
    have heq : sourceContactRationalValue Y 2 =
        sourceContactRationalValue X 2 + 1 * (Y-X) := by simp [sourceContactRationalValue]
    have hval := sourceRat_sum_eq_right_of_valuation_lt
      (u := sourceContactRationalValue X 2) (d := Y-X) (c := (1 : ℚ))
      hX0 hδ (by norm_num) (by norm_num) (by simpa using hlt)
    change padicValRat p (sourceContactRationalValue Y 2) = _
    rw [heq]
    simpa using hval
  · change sourceContactRationalValue X 3 ≠ 0 at hX0
    have heq : sourceContactRationalValue Y 3 =
        sourceContactRationalValue X 3 + 1 * (Y-X) := by simp [sourceContactRationalValue]
    have hval := sourceRat_sum_eq_right_of_valuation_lt
      (u := sourceContactRationalValue X 3) (d := Y-X) (c := (1 : ℚ))
      hX0 hδ (by norm_num) (by norm_num) (by simpa using hlt)
    change padicValRat p (sourceContactRationalValue Y 3) = _
    rw [heq]
    simpa using hval
  · have hp32 : ¬ p ∣ 32 := by
      intro hd
      have hpprime : p.Prime := Fact.out
      have hpow : (32 : ℕ) = 2^5 := by norm_num
      rw [hpow] at hd
      have hd2 : p ∣ 2 := hpprime.dvd_of_dvd_pow hd
      have htwo := (Nat.dvd_prime Nat.prime_two).mp hd2
      rcases htwo with heq | heq
      · exact hpprime.ne_one heq
      · exact hp2 heq
    have h32 : padicValRat p (32 : ℚ) = 0 :=
      padicValRat_nat_zero_of_not_dvd p 32 hp32
    change sourceContactRationalValue X 4 ≠ 0 at hX0
    have heq : sourceContactRationalValue Y 4 =
        sourceContactRationalValue X 4 + 32 * (Y-X) := by
      simp [sourceContactRationalValue]
      ring
    have hval := sourceRat_sum_eq_right_of_valuation_lt
      (u := sourceContactRationalValue X 4) (d := Y-X) (c := (32 : ℚ))
      hX0 hδ (by norm_num) h32 (by simpa using hlt)
    change padicValRat p (sourceContactRationalValue Y 4) = _
    rw [heq]
    simpa using hval

/-- For the scalar contact actually selected by the source radical, strict
separation from the gap-discrepancy valuation gives exact contact-order
matching. Proving that separation unconditionally remains open. -/
theorem sourceContactPrime_selected_order_matches_of_oldRows
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime] (ν : ℤ)
    (hp : 76176 < p ∨ p = 149) (hν : Odd ν) (hν₀ : 0 < ν)
    (hq : padicValRat p (Detector.q x i) = -ν)
    (hrad : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors) :
    ∃ j : Fin 5, j ≠ 0 ∧
      0 < padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j) ∧
      Odd (padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j)) ∧
      (padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j) <
          padicValRat p ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) →
        padicValRat p (sourceContactRationalValue (sourceGapIndex h 0 : ℚ) j) =
          padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j)) := by
  obtain ⟨j, hj, hpos, hodd, -, -, hδ, -, -, -⟩ :=
    sourceContactPrime_joint_scalar_contact h i p ν hp hν hν₀ hq hrad
  have hp2 : p ≠ 2 := by rcases hp with hh | hh <;> omega
  refine ⟨j, hj, hpos, hodd, ?_⟩
  intro hlt
  have hδ0 : ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) ≠ 0 := by
    intro hz
    simp [hz] at hlt
    omega
  exact sourceContact_value_order_preserved_of_gap_order_gt hp2 j hj
    (by intro hz; simp [hz] at hpos) hδ0 hlt

/-- For the actual radical-selected contact, both strict-valuation cases
have exact outcomes: the source order survives when it is smaller, while a
strictly smaller nonzero discrepancy order controls the corrected contact. -/
theorem sourceContactPrime_selected_order_cases_of_oldRows
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime] (ν : ℤ)
    (hp : 76176 < p ∨ p = 149) (hν : Odd ν) (hν₀ : 0 < ν)
    (hq : padicValRat p (Detector.q x i) = -ν)
    (hrad : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors) :
    ∃ j : Fin 5, j ≠ 0 ∧
      0 < padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j) ∧
      Odd (padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j)) ∧
      (padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j) <
          padicValRat p ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) →
        padicValRat p (sourceContactRationalValue (sourceGapIndex h 0 : ℚ) j) =
          padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j)) ∧
      (((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0) ≠ 0) →
        (padicValRat p ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) <
          padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j)) →
        padicValRat p (sourceContactRationalValue (sourceGapIndex h 0 : ℚ) j) =
          padicValRat p ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0))) := by
  obtain ⟨j, hj, hpos, hodd, hmatch⟩ :=
    sourceContactPrime_selected_order_matches_of_oldRows h i p ν hp hν hν₀ hq hrad
  have hp2 : p ≠ 2 := by rcases hp with hh | hh <;> omega
  refine ⟨j, hj, hpos, hodd, hmatch, ?_⟩
  intro hδ0 hlt
  have hX0 : sourceContactRationalValue (sourceBeta (x 0)) j ≠ 0 := by
    intro hz
    simp [hz] at hpos
  exact sourceContact_value_order_eq_gap_of_gap_order_lt hp2 j hj hX0 hδ0 hlt

/-- At detector order eleven or greater, the order-four discrepancy
congruence matches any selected finite scalar contact of order at most three.
The remaining case is a contact of order at least five. -/
theorem sourceContactPrime_small_selected_order_matches_of_oldRows
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (hν11 : 11 ≤ ν)
    (hp : 76176 < p ∨ p = 149) (hν : Odd ν) (hν₀ : 0 < ν)
    (hq : padicValRat p (Detector.q x i) = -ν)
    (hrad : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors) :
    ∃ j : Fin 5, j ≠ 0 ∧
      0 < padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j) ∧
      Odd (padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j)) ∧
      (padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j) ≤ 3 →
        padicValRat p (sourceContactRationalValue (sourceGapIndex h 0 : ℚ) j) =
          padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j)) := by
  obtain ⟨j, hj, hpos, hodd, hmatch⟩ :=
    sourceContactPrime_selected_order_matches_of_oldRows h i p ν hp hν hν₀ hq hrad
  have hgap := sourceContactPrime_gap_difference_zero_or_order_four_of_oldRows
    h i p ν hν11 hp hν hν₀ hq
  refine ⟨j, hj, hpos, hodd, ?_⟩
  intro hsmall
  rcases hgap with hz | hval
  · have heq : (sourceGapIndex h 0 : ℚ) = sourceBeta (x 0) := by
      apply sub_eq_zero.mp
      simpa [sourceBeta] using hz
    rw [heq]
  · apply hmatch
    have hval' : 4 ≤ padicValRat p
        ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) := by
      simpa [sourceBeta] using hval
    exact lt_of_le_of_lt hsmall (by omega)

/-- If a selected scalar contact has order at least five and the gap shift
has exact order four, the corrected contact has order four. This pinpoints why
a lower bound `v(gap) ≥ 4` alone does not settle the high-contact branch. -/
theorem sourceContact_large_order_at_four_gap
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    (p : ℕ) [Fact p.Prime] (hp : 76176 < p ∨ p = 149)
    (j : Fin 5) (hj : j ≠ 0)
    (hcontact : 5 ≤ padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j))
    (hgap : padicValRat p ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) = 4) :
    padicValRat p (sourceContactRationalValue (sourceGapIndex h 0 : ℚ) j) = 4 := by
  have hp2 : p ≠ 2 := by rcases hp with hh | hh <;> omega
  have hX0 : sourceContactRationalValue (sourceBeta (x 0)) j ≠ 0 := by
    intro hz
    rw [hz, padicValRat.zero] at hcontact
    omega
  have hδ0 : ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) ≠ 0 := by
    intro hz
    rw [hz, padicValRat.zero] at hgap
    norm_num at hgap
  have hlt : padicValRat p ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) <
      padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j) := by
    omega
  rw [sourceContact_value_order_eq_gap_of_gap_order_lt
    hp2 j hj hX0 hδ0 hlt, hgap]

/-- An exact order-four gap cannot correct a scalar contact of order at
least five to another odd contact order. This excludes that branch directly
when the corrected contact is required to have odd valuation. -/
theorem sourceContact_large_order_excludes_exact_four_gap
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    (p : ℕ) [Fact p.Prime] (hp : 76176 < p ∨ p = 149)
    (j : Fin 5) (hj : j ≠ 0)
    (hcontact : 5 ≤ padicValRat p (sourceContactRationalValue (sourceBeta (x 0)) j))
    (hgap : padicValRat p ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)) = 4)
    (hodd : Odd (padicValRat p
      (sourceContactRationalValue (sourceGapIndex h 0 : ℚ) j))) : False := by
  have hval := sourceContact_large_order_at_four_gap h p hp j hj hcontact hgap
  rw [hval] at hodd
  exact (by norm_num : ¬ Odd (4 : ℤ)) hodd

/-- Positive valuation of a correction is not by itself enough to preserve
an odd contact order: at `p = 3`, the odd-order term `3` plus the
positive-order correction `6` has even order `2`. This makes the strict
valuation threshold in `sourceRat_sum_eq_left_of_valuation_lt` substantive. -/
theorem sourceRat_positive_shift_can_change_odd_order :
    0 < padicValRat 3 (3 : ℚ) ∧ Odd (padicValRat 3 (3 : ℚ)) ∧
      0 < padicValRat 3 (6 : ℚ) ∧ Even (padicValRat 3 (3 + 6 : ℚ)) := by
  have h3 : padicValRat 3 (3 : ℚ) = 1 := by
    simpa using padicValRat.self (by norm_num : 1 < 3)
  have h2 : padicValRat 3 (2 : ℚ) = 0 :=
    sourceNatCast_valuation_zero_of_not_dvd 3 2 (by norm_num)
  have h6 : padicValRat 3 (6 : ℚ) = 1 := by
    rw [show (6 : ℚ) = 3 * 2 by norm_num,
      padicValRat.mul (by norm_num : (3 : ℚ) ≠ 0) (by norm_num : (2 : ℚ) ≠ 0), h3, h2]
    norm_num
  have h9 : padicValRat 3 (9 : ℚ) = 2 := by
    rw [show (9 : ℚ) = 3 ^ 2 by norm_num, padicValRat.pow, h3]
    norm_num
  rw [h3, h6, show (3 + 6 : ℚ) = 9 by norm_num, h9]
  norm_num

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
