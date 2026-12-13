/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.LinearAlgebra.FiniteFourier.PrimePredictor

/-! Evaluate a shifted binary predictor from its sign tuple using integer
binomial coefficients. The same integer calculation works before reduction
to odd characteristic. -/

namespace OAI.LinearAlgebra.FiniteFourier

open private eval_count_series_product countSeries from OAI.LinearAlgebra.FiniteFourier.PrimePredictor

/-- Compute the generalized binomial coefficient by natural binomials. The
negative case uses `(-a choose i) = (-1)^i (a+i-1 choose i)`. -/
def signedBinomial : ℤ → ℕ → ℤ
  | .ofNat a, i => Nat.fast_choose a i
  | .negSucc a, i => (-1 : ℤ) ^ i * (Nat.fast_choose (a + i) i : ℤ)

theorem signedBinomial_eq_choose (a : ℤ) (i : ℕ) :
    signedBinomial a i = Ring.choose a i := by
  cases a with
  | ofNat a =>
    rw [signedBinomial, ← Nat.choose_eq_fast_choose]
    exact (Ring.choose_natCast a i).symm
  | negSucc a =>
    have hneg : Int.negSucc a = -((a + 1 : ℕ) : ℤ) := by omega
    conv_rhs => rw [hneg, Ring.choose_neg]
    rw [show (((a + 1 : ℕ) : ℤ) + i - 1) = ((a + i : ℕ) : ℤ) by omega]
    rw [signedBinomial, ← Nat.choose_eq_fast_choose, Ring.choose_natCast]
    simp [Int.negOnePow, Units.smul_def]

/-- The scalar used by the repair at one shift. Only the shifted count and
the phase exponent are needed to evaluate it. -/
def binaryPredictorValue (phase : ZMod 2) (count : ℕ) (start : ℤ) (degree : ℕ) : ℤ :=
  (-1 : ℤ) ^ phase.val *
    ((List.range (degree + 1)).map (fun i => (-2 : ℤ) ^ i * signedBinomial (count - start) i)).sum

open MvPolynomial in
/-- The executable integer formula agrees with the pinned spectral predictor
at every sign tuple, including outside the interpolation window. -/
theorem eval_binaryPredictor_eq_intCast {K : Type*} [CommRing K]
    (hζ : IsPrimitiveRoot (-1 : K) 2) [PrimeSpectrumOrthogonal hζ] (h2 : IsUnit (2 : K))
    {m : ℕ} (k β : Fin m → ZMod 2) (start : ℤ) (degree : ℕ) :
    eval (queryPowerValues hζ k) (countPredictor hζ β start degree) =
      (binaryPredictorValue ((start : ZMod 2) - ∑ j, β j) (shiftedCount k β) start degree : K) := by
  let P := PowerSeries.binomialSeries (MvPolynomial (Fin m × ZMod 2) K) (-start) *
    ∏ j, countSeries hζ j (β j)
  have coeff (i : ℕ) :
      eval (queryPowerValues hζ k) (PowerSeries.coeff i P) =
        (signedBinomial ((shiftedCount k β : ℤ) - start) i : K) := by
    rw [← PowerSeries.coeff_map]
    dsimp only [P]
    rw [eval_count_series_product hζ h2, PowerSeries.binomialSeries_coeff,
      signedBinomial_eq_choose, zsmul_eq_mul, mul_one]
  change eval _ (C _ * ∑ i ∈ Finset.range (degree + 1), C _ * PowerSeries.coeff i P) = _
  simp only [map_mul, map_sum, eval_C, coeff, digitPhase_apply, binaryPredictorValue,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [show (-1 : K) - 1 = -2 by ring]
  congr 1
  rw [← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_ofNat]

open Polynomial in
/-- A common-denominator form of the scalar polynomial for the rational
predictor. Its coefficients are integers and the denominator is `degree!`. -/
noncomputable def binaryPredictorNumerator (start : ℤ) (degree : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (degree + 1),
    C ((-2 : ℤ) ^ i * (degree.factorial / i.factorial : ℕ)) *
      (descPochhammer ℤ i).comp (X - C start)

open Polynomial in
theorem eval_binaryPredictorNumerator (phase : ZMod 2) (count : ℕ) (start : ℤ) (degree : ℕ) :
    (-1 : ℤ) ^ phase.val * (binaryPredictorNumerator start degree).eval (count : ℤ) =
      (degree.factorial : ℤ) * binaryPredictorValue phase count start degree := by
  unfold binaryPredictorNumerator binaryPredictorValue
  simp only [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, eval_finsetSum,
    eval_mul, eval_C, eval_comp, eval_sub, eval_X, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hid := Nat.factorial_dvd_factorial (show i ≤ degree by simpa using hi)
  have hf : ((degree.factorial / i.factorial : ℕ) : ℤ) * (i.factorial : ℤ) =
      (degree.factorial : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hid
  have hp : (descPochhammer ℤ i).eval ((count : ℤ) - start) =
      (i.factorial : ℤ) * signedBinomial ((count : ℤ) - start) i := by
    rw [eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul,
      signedBinomial_eq_choose]
  rw [hp]
  calc
    _ = ((degree.factorial / i.factorial : ℕ) : ℤ) * i.factorial *
      ((-1 : ℤ) ^ phase.val * (-2) ^ i * signedBinomial ((count : ℤ) - start) i) := by ring
    _ = _ := by rw [hf]; ring

open Polynomial in
theorem binaryPredictorNumerator_degree (start : ℤ) (degree : ℕ) :
    (binaryPredictorNumerator start degree).natDegree ≤ degree := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have h := show i ≤ degree by simpa using hi
  apply h.trans' (natDegree_mul_le.trans ?_)
  have hp := natDegree_comp_le (p := descPochhammer ℤ i) (q := X - C start)
  simpa only [natDegree_C, zero_add, descPochhammer_natDegree, natDegree_X_sub_C, mul_one] using hp

end OAI.LinearAlgebra.FiniteFourier

#print axioms OAI.LinearAlgebra.FiniteFourier.signedBinomial_eq_choose
#print axioms OAI.LinearAlgebra.FiniteFourier.eval_binaryPredictor_eq_intCast
#print axioms OAI.LinearAlgebra.FiniteFourier.eval_binaryPredictorNumerator
#print axioms OAI.LinearAlgebra.FiniteFourier.binaryPredictorNumerator_degree
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
