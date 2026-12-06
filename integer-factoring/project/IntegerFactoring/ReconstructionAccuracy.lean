/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.RationalReconstruction
import IntegerFactoring.RelationElimination
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Fintype.Basic
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.Tactic

namespace IntegerFactoring

private theorem crossDifference_ratio (n : Int) (d : Nat) (q : ℚ) (hd : (d : ℝ) ≠ 0) :
    (n : ℝ) / d - (q : ℝ) =
      ((n * Int.ofNat q.den - q.num * Int.ofNat d : Int) : ℝ) / ((d : ℝ) * (q.den : ℝ)) := by
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  rw [Rat.cast_def]
  simp only [Int.ofNat_eq_natCast]
  push_cast
  field_simp
  <;> ring

/-- A sufficiently close real approximation passes the integer error test. -/
theorem reconstructionPasses_of_real_error {n : Int} {d Q T : Nat} {q : ℚ}
    (hd : 0 < d) (hQ : q.den ≤ Q) (hT : 0 < T)
    (hclose : |(n : ℝ) / d - (q : ℝ)| ≤ 1 / (T : ℝ)) :
    reconstructionPasses n d Q T (q.num, q.den) := by
  refine ⟨hd, q.den_pos, hQ, ?_⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hden' : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  let z := n * Int.ofNat q.den - q.num * Int.ofNat d
  have hz : (z.natAbs : ℝ) = |(z : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have he : (n : ℝ) / d - (q : ℝ) = (z : ℝ) / ((d : ℝ) * (q.den : ℝ)) :=
    crossDifference_ratio n d q hd'.ne'
  rw [he, abs_div, abs_of_pos (mul_pos hd' hden')] at hclose
  have h := (div_le_div_iff₀ (mul_pos hd' hden') hT').mp hclose
  rw [← hz, one_mul] at h
  exact_mod_cast h

theorem signedScaleNumerator_real_ratio (d a : Int) :
    (signedScaleNumerator d a : ℝ) / d.natAbs = (a : ℝ) / (d : ℝ) := by
  have hd : (d.natAbs : ℝ) = |(d : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  by_cases h : d < 0
  · have hr : (d : ℝ) < 0 := by exact_mod_cast h
    rw [signedScaleNumerator, if_pos h, Int.cast_neg, hd, abs_of_neg hr, neg_div_neg_eq]
  · have hr : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Int.le_of_not_gt h)
    rw [signedScaleNumerator, if_neg h, hd, abs_of_nonneg hr]

theorem reconstructionPasses_of_scaled_error {a d : Int} {Q T : Nat} {q : ℚ}
    (hd : d ≠ 0) (hQ : q.den ≤ Q) (hT : 0 < T)
    (hclose : |(a : ℝ) / (d : ℝ) - (q : ℝ)| ≤ 1 / (T : ℝ)) :
    reconstructionPasses (signedScaleNumerator d a) d.natAbs Q T (q.num, q.den) := by
  exact reconstructionPasses_of_real_error (Int.natAbs_pos.mpr hd) hQ hT
    (by rwa [signedScaleNumerator_real_ratio])

theorem dyadicReconstructionTolerance_strict (bits : Nat) :
    2 * (2 ^ bits) * (2 ^ bits) < 2 ^ (2 * bits + 2) := by
  calc
    _ = 2 ^ (bits + bits + 1) := by rw [Nat.pow_succ, Nat.pow_add]; ac_rfl
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

/-- The acceptance test at precision exceeding twice the squared denominator
bound falls within Legendre's convergent window. -/
theorem reconstructionPasses_legendre {n : ℤ} {d Q T : ℕ} {q : ℚ}
    (h : reconstructionPasses n d Q T (q.num, q.den)) (hT : 2 * Q * Q < T) :
    ∃ i, (GenContFract.of ((n : ℝ) / d)).convs i = q := by
  obtain ⟨hd, hden, hQ, hclose⟩ := h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hden' : (0 : ℝ) < q.den := by exact_mod_cast hden
  have hTr : (2 : ℝ) * (Q : ℝ) * (Q : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hT' : (0 : ℝ) < T := lt_of_le_of_lt (by positivity) hTr
  let z := n * Int.ofNat q.den - q.num * Int.ofNat d
  have hz : (z.natAbs : ℝ) = |(z : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hcert : |(z : ℝ)| * (T : ℝ) ≤ (d : ℝ) * (q.den : ℝ) := by
    rw [← hz]
    exact_mod_cast hclose
  have he : (n : ℝ) / d - (q : ℝ) = (z : ℝ) / ((d : ℝ) * (q.den : ℝ)) :=
    crossDifference_ratio n d q hd'.ne'
  have hdist : |(n : ℝ) / d - (q : ℝ)| ≤ 1 / (T : ℝ) := by
    rw [he, abs_div, abs_of_pos (mul_pos hd' hden')]
    exact (div_le_div_iff₀ (mul_pos hd' hden') hT').mpr (by simpa using hcert)
  have hcut : 2 * (q.den : ℝ) ^ 2 < (T : ℝ) := by
    have hQ' : (q.den : ℝ) ≤ Q := by exact_mod_cast hQ
    have ht : 2 * (q.den : ℝ) ^ 2 ≤ 2 * (Q : ℝ) * (Q : ℝ) := by
      rw [pow_two, mul_assoc]
      gcongr
    exact ht.trans_lt hTr
  exact Real.exists_convs_eq_rat (hdist.trans_lt (one_div_lt_one_div_of_lt (by positivity) hcut))

private theorem floor_nat_ratio (a b : Nat) : ⌊(a : ℝ) / b⌋ = ((a / b : Nat) : ℤ) := by
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.floor_natCast_div_natCast, ← Int.natCast_ediv] using
    Rat.floor_cast (α := ℝ) ((a : ℚ) / (b : ℚ))

/-- The Euclidean pair definition computes Mathlib's real convergent at
each index of a nonnegative rational input. -/
theorem naturalConvergentPair_value (a b k : Nat) (hb : 0 < b) :
    ((a : ℝ) / b).convergent k =
      ((naturalConvergentPair a b k).1 : ℚ) / (naturalConvergentPair a b k).2 := by
  induction k generalizing a b with
  | zero =>
    simp only [Real.convergent_zero, floor_nat_ratio, naturalConvergentPair, Int.cast_natCast, Nat.cast_one, div_one]
  | succ k ih =>
    rw [Real.convergent_succ, floor_nat_ratio, Int.fract_div_natCast_eq_div_natCast_mod]
    by_cases hr : a % b = 0
    · rw [naturalConvergentPair, if_pos hr]
      simp only [hr, Nat.cast_zero, zero_div, inv_zero, Real.convergent_of_zero, add_zero,
        ← Int.natCast_ediv, Int.cast_natCast, Nat.cast_one, div_one]
    · rw [inv_div, ih b (a % b) (Nat.pos_of_ne_zero hr), naturalConvergentPair, if_neg hr]
      let p := naturalConvergentPair b (a % b) k
      have hp : 0 < p.1 := (naturalConvergentPair_pos b (a % b) k (Nat.pos_of_ne_zero hr)).2
        (Nat.mod_lt _ hb).le
      simp only [prependQuotient, inv_div, Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
      change (↑(a / b) : ℚ) + (p.2 : ℚ) / p.1 = ((a / b : ℕ) * (p.1 : ℚ) + p.2) / p.1
      rw [add_div, mul_div_cancel_right₀ _ (by exact_mod_cast hp.ne')]

/-- Legendre's window guarantees membership in the bounded executable
trace, once the supplied rounds suffice to finish Euclidean division. -/
theorem reconstructionPasses_mem_signedConvergents {n : ℤ} {d Q T : ℕ} {q : ℚ} {rounds : List Bool}
    (h : reconstructionPasses n d Q T (q.num, q.den)) (hT : 2 * Q * Q < T)
    (hrounds : d < 2 ^ rounds.length) : (q.num, q.den) ∈ signedConvergents n d rounds := by
  let v := if n < 0 then -q else q
  have hv : reconstructionPasses (Int.ofNat n.natAbs) d Q T (v.num, v.den) := by
    rcases h with ⟨hd, hden, hQ, hclose⟩
    by_cases hn : n < 0
    · have hn' : Int.ofNat n.natAbs = -n := Int.ofNat_natAbs_of_nonpos hn.le
      refine ⟨hd, by simpa [v, hn, Rat.den_neg_eq_den] using hden,
        by simpa [v, hn, Rat.den_neg_eq_den] using hQ, ?_⟩
      simp only [v, hn, if_true, Rat.den_neg_eq_den, Rat.num_neg_eq_neg_num, hn', Int.neg_mul]
      rw [show -(n * Int.ofNat q.den) - -(q.num * Int.ofNat d) =
        -(n * Int.ofNat q.den - q.num * Int.ofNat d) by omega, Int.natAbs_neg]
      exact hclose
    · have hn' : Int.ofNat n.natAbs = n := Int.ofNat_natAbs_of_nonneg (Int.le_of_not_gt hn)
      rw [show v = q from if_neg hn, hn']
      exact ⟨hd, hden, hQ, hclose⟩
  obtain ⟨k, hk⟩ := reconstructionPasses_legendre hv hT
  have he : ((n.natAbs : ℝ) / d).convergent k = v := by
    apply Rat.cast_injective (α := ℝ)
    rw [← Real.convs_eq_convergent]
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using hk
  let p := naturalConvergentPair n.natAbs d k
  have hfinished : (convergentTrace (twoConvergentSlots rounds) (convergentInitial n.natAbs d)).1.1.2 = 0 := by
    rw [convergentTrace_terminates, euclidWord_spec _ _ hrounds]
  have hm := naturalConvergentPair_mem_trace n.natAbs d k (twoConvergentSlots rounds) (Nat.ne_of_gt h.1) hfinished
  have hred := convergentTrace_entry_coprime _ _ (convergentInitial_unimodular n.natAbs d) hm
  have hp : 0 < p.2 := (naturalConvergentPair_pos n.natAbs d k h.1).1
  have hq : (p.1 : ℚ) / p.2 = (v.num : ℚ) / v.den := by
    calc
      _ = ((n.natAbs : ℝ) / d).convergent k := (naturalConvergentPair_value n.natAbs d k h.1).symm
      _ = v := he
      _ = _ := (Rat.num_div_den v).symm
  have hc : Int.ofNat p.1 * Int.ofNat v.den = v.num * Int.ofNat p.2 := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast hp.ne') (by exact_mod_cast v.den_nz)).mp hq
  have hpair : (Int.ofNat p.1, p.2) = (v.num, v.den) :=
    reducedFraction_eq_of_cross hp (by simpa using hred) v.reduced hc
  have hnum : Int.ofNat p.1 = v.num := congrArg Prod.fst hpair
  have hden : p.2 = v.den := congrArg Prod.snd hpair
  apply List.mem_map.mpr
  refine ⟨p, hm, ?_⟩
  change ((if n < 0 then -Int.ofNat p.1 else Int.ofNat p.1), p.2) = (q.num, q.den)
  rw [hnum, hden]
  by_cases hn : n < 0 <;> simp [v, hn, Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den]

theorem reconstructCoordinate_of_legendre {n : ℤ} {d Q T : ℕ} {q : ℚ} {rounds : List Bool}
    (h : reconstructionPasses n d Q T (q.num, q.den)) (hT : 2 * Q * Q < T)
    (hrounds : d < 2 ^ rounds.length) : reconstructCoordinate n d Q T rounds = some (q.num, q.den) :=
  reconstructCoordinate_exact hT (reconstructionPasses_mem_signedConvergents h hT hrounds) h

/-- A sufficiently accurate rounded vector reconstructs the prescribed
rational coefficients without separate witnesses about the executable trace. -/
theorem reconstructVector_of_legendre {scale : ℤ} {nums : List ℤ} {Q T : ℕ} {rounds : List Bool}
    {exactValues : List ℚ} (hT : 2 * Q * Q < T) (hrounds : scale.natAbs < 2 ^ rounds.length)
    (hlen : nums.length = exactValues.length)
    (hclose : ∀ ⦃a : ℤ⦄ ⦃q : ℚ⦄, (a, q) ∈ nums.zip exactValues →
      reconstructionPasses (signedScaleNumerator scale a) scale.natAbs Q T (q.num, q.den)) :
    reconstructVector scale nums Q T rounds = some (exactValues.map fun q => (q.num, q.den)) := by
  apply reconstructVector_exact hT (by simpa using hlen)
  intro a r hr
  rw [List.zip_map_right] at hr
  obtain ⟨⟨b, q⟩, hm, he⟩ := List.mem_map.mp hr
  change (b, (q.num, q.den)) = (a, r) at he
  cases he
  have hp := hclose hm
  exact ⟨reconstructionPasses_mem_signedConvergents hp hT hrounds, hp⟩

/-- Evaluate the same zero-padded list row over rational coefficients. -/
def rationalRelationDot : List Int → List ℚ → ℚ
  | a :: as, q :: qs => (a : ℚ) * q + rationalRelationDot as qs
  | _, _ => 0

private theorem clearFraction_rat (q : ℚ) {m : ℕ} (hd : q.den ∣ m) :
    (clearFraction m (q.num, q.den) : ℚ) = q * (m : ℚ) := by
  have hd' : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  apply mul_right_cancel₀ hd'
  rw [mul_right_comm q (m : ℚ) (q.den : ℚ), Rat.mul_den_eq_num]
  exact_mod_cast (clearFraction_mul_den (r := (q.num, q.den)) hd)

private theorem relationDot_clearFraction (coeffs : List Int) (values : List ℚ) (m : Nat)
    (h : ∀ q ∈ values, q.den ∣ m) :
    (relationDot coeffs (values.map fun q => clearFraction m (q.num, q.den)) : ℚ) =
      rationalRelationDot coeffs values * (m : ℚ) := by
  induction coeffs generalizing values with
  | nil => simp [relationDot, rationalRelationDot]
  | cons a as ih =>
    cases values with
    | nil => simp [relationDot, rationalRelationDot]
    | cons q qs =>
      simp only [List.map_cons, relationDot, rationalRelationDot, Int.cast_add, Int.cast_mul]
      rw [clearFraction_rat q (h q (List.mem_cons.mpr (Or.inl rfl))),
        ih qs (fun r hr => h r (List.mem_cons_of_mem _ hr)), add_mul, mul_assoc]

/-- Clear the denominators of a rational solution using exactly the LCM
returned by reconstruction, preserving the executable list equations. -/
theorem clearRationalRelation {rows : List RelationEquation} (values : List ℚ)
    (h : ∀ row ∈ rows, rationalRelationDot row.1 values = row.2) :
    let xs := values.map fun q => (q.num, q.den)
    let m := commonDenominator xs
    let coeffs := clearedFractionCoefficients xs
    0 < m ∧ coeffs.length = values.length ∧ satisfiesEquations rows coeffs (Int.ofNat m) := by
  let xs := values.map fun q => (q.num, q.den)
  let m := commonDenominator xs
  have hd (q : ℚ) (hq : q ∈ values) : q.den ∣ m :=
    commonDenominator_dvd (List.mem_map.mpr ⟨q, hq, rfl⟩ : (q.num, q.den) ∈ xs)
  refine ⟨commonDenominator_pos xs ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
    exact q.pos
  · rw [clearedFractionCoefficients_length, List.length_map]
  · intro row hr
    apply Int.sub_eq_zero.mpr
    apply Rat.intCast_injective
    simp only [clearedFractionCoefficients, List.map_map]
    change (relationDot row.1 (values.map fun q => clearFraction m (q.num, q.den)) : ℚ) =
      ((row.2 * Int.ofNat m : ℤ) : ℚ)
    rw [relationDot_clearFraction _ _ _ hd, h row hr, Int.cast_mul, Int.ofNat_eq_coe, Int.cast_natCast]

/-- Relate the executable LCM directly to the finite-index LCM used in
the algebraic order certificate and its exponent bound. -/
theorem commonDenominator_eq_index_lcm (xs : List ReconstructedFraction) :
    commonDenominator xs = Finset.univ.lcm (fun i : Fin xs.length => xs[i].2) := by
  apply Nat.dvd_antisymm
  · apply commonDenominator_dvd_of
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact Finset.dvd_lcm (Finset.mem_univ (⟨i, hi⟩ : Fin xs.length))
  · apply Finset.lcm_dvd
    intro i _
    exact commonDenominator_dvd (List.getElem_mem i.isLt)

theorem commonDenominator_ofFn_eq_lcm {n : Nat} (x : Fin n → ℚ) :
    commonDenominator ((List.ofFn x).map fun q => (q.num, q.den)) =
      Finset.univ.lcm (fun i : Fin n => (x i).den) := by
  rw [List.map_ofFn]
  apply Nat.dvd_antisymm
  · apply commonDenominator_dvd_of
    intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact Finset.dvd_lcm (Finset.mem_univ i)
  · exact Finset.lcm_dvd fun i _ => commonDenominator_dvd (List.mem_ofFn.mpr ⟨i, rfl⟩)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
