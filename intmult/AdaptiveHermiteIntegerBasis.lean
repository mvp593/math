/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveHermiteSolve

/-! One signed integer denominator for each restricted Vandermonde row.
The numerator is obtained by multiplying monic linear factors. -/

namespace AdaptiveTape

open Polynomial Matrix

variable {j s : ℕ}

noncomputable def hermiteBasisNumerator (node : Fin j → ℤ) (i : Fin j) : ℤ[X] :=
  ∏ h ∈ Finset.univ.erase i, (X - C (node h))

def hermiteBasisDenominator (node : Fin j → ℤ) (i : Fin j) : ℤ :=
  ∏ h ∈ Finset.univ.erase i, (node i - node h)

theorem hermiteBasisDenominator_ne_zero (node : Fin j → ℤ)
    (hn : Function.Injective node) (i : Fin j) :
    hermiteBasisDenominator node i ≠ 0 := by
  unfold hermiteBasisDenominator
  exact Finset.prod_ne_zero_iff.mpr fun h hh =>
    sub_ne_zero_of_ne fun he => (Finset.mem_erase.mp hh).1 (hn he).symm

theorem hermiteBasisCoefficient (node : Fin j → ℤ) (i t : Fin j) :
    (lagrangeCoefficients (fun h => (node h : ℚ)) i)[t.val] =
      ((hermiteBasisNumerator node i).coeff t.val : ℚ) / (hermiteBasisDenominator node i : ℚ) := by
  rw [lagrangeCoefficients_correct, Lagrange.basis]
  simp only [Lagrange.basisDivisor, Finset.prod_mul_distrib, ← map_prod,
    Finset.prod_inv_distrib, coeff_C_mul]
  have den : (∏ h ∈ Finset.univ.erase i, ((node i : ℚ) - (node h : ℚ))) =
      (hermiteBasisDenominator node i : ℚ) := by simp [hermiteBasisDenominator]
  have num : (∏ h ∈ Finset.univ.erase i, (X - C (node h : ℚ))) =
      (hermiteBasisNumerator node i).map (Int.castRingHom ℚ) := by
    simp [hermiteBasisNumerator, Polynomial.map_prod]
  rw [den, num, coeff_map, div_eq_mul_inv, mul_comm]
  rfl

theorem hermiteDecodeCoefficient (node : Fin j → ℤ) (hjs : j ≤ s) (i t : Fin j) :
    lagrangeCheckDecode (fun h => (node h : ℚ)) hjs i (t.castLE hjs) =
      ((hermiteBasisNumerator node i).coeff t.val : ℚ) / (hermiteBasisDenominator node i : ℚ) := by
  change (∑ a : Fin j, (lagrangeCoefficients (fun h => (node h : ℚ)) i)[a.val] *
      (if a.castLE hjs = t.castLE hjs then 1 else 0)) = _
  rw [Finset.sum_eq_single t]
  · simp [hermiteBasisCoefficient]
  · intro a _ hat
    have hne : a.castLE hjs ≠ t.castLE hjs := fun h => hat (Fin.ext (congrArg (fun x : Fin s => x.val) h))
    simp [hne]
  · simp

theorem hermiteDecodeCoefficient_zero (node : Fin j → ℤ) (hjs : j ≤ s)
    (i : Fin j) (t : Fin s) (ht : j ≤ t.val) :
    lagrangeCheckDecode (fun h => (node h : ℚ)) hjs i t = 0 := by
  change (∑ a : Fin j, (lagrangeCoefficients (fun h => (node h : ℚ)) i)[a.val] *
      (if a.castLE hjs = t then 1 else 0)) = 0
  apply Finset.sum_eq_zero
  intro a _
  have hne : a.castLE hjs ≠ t := fun h => by
    have hv : a.val = t.val := congrArg (fun x : Fin s => x.val) h
    omega
  simp [hne]

#print axioms hermiteBasisDenominator_ne_zero
#print axioms hermiteBasisCoefficient
#print axioms hermiteDecodeCoefficient
#print axioms hermiteDecodeCoefficient_zero

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
