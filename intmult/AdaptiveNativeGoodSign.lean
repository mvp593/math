/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshHermite

/-! Native (arbitrary `m`) versions of
`AdaptiveTape.walshCompactPredictor_eq_eval` and
`AdaptiveTape.walshCompactPredictor_good`, with
`v = 6 * Nat.clog 2 m` and `radius = Nat.sqrt (m * v) + 1`. -/

namespace AdaptiveTape.NativeGood

open OAI.LinearAlgebra.FiniteFourier

/-- The compact integer predictor value at the native window:
start `((m / 2 : ℕ) : ℤ) - 2 * radius` and degree `4 * radius`, where
`radius = Nat.sqrt (m * (6 * Nat.clog 2 m)) + 1`. -/
def compactValue {F : Type*} [Field F] {m : ℕ}
    (project : F →+ ZMod 2) (node : Fin m → F) (sign : Fin m → ZMod 2)
    (c : Fin (6 * Nat.clog 2 m) → F) : ℤ :=
  let β := predictorShift project node c
  let radius : ℕ := Nat.sqrt (m * (6 * Nat.clog 2 m)) + 1
  let start : ℤ := ((m / 2 : ℕ) : ℤ) - 2 * (radius : ℤ)
  binaryPredictorValue ((start : ZMod 2) - ∑ j, β j)
    (shiftedCount sign β) start (4 * radius)

/-- Evaluation identity for arbitrary `m` and every field `K` carrying a
primitive square root of unity `-1`. -/
theorem compactValue_eq_eval {F : Type*} [Field F] {m : ℕ}
    {K : Type*} [Field K] (hζ : IsPrimitiveRoot (-1 : K) 2)
    (project : F →+ ZMod 2) (node : Fin m → F) (sign : Fin m → ZMod 2)
    (c : Fin (6 * Nat.clog 2 m) → F) :
    let β := predictorShift project node c
    let radius : ℕ := Nat.sqrt (m * (6 * Nat.clog 2 m)) + 1
    let start : ℤ := ((m / 2 : ℕ) : ℤ) - 2 * (radius : ℤ)
    (compactValue project node sign c : K) =
      MvPolynomial.eval (queryPowerValues hζ sign)
        (countPredictor hζ β start (4 * radius)) := by
  exact (eval_binaryPredictor_eq_intCast hζ (isUnit_iff_ne_zero.mpr hζ.neZero'.out)
    sign (predictorShift project node c)
    (((m / 2 : ℕ) : ℤ) - 2 * ((Nat.sqrt (m * (6 * Nat.clog 2 m)) + 1 : ℕ) : ℤ))
    (4 * (Nat.sqrt (m * (6 * Nat.clog 2 m)) + 1))).symm

/-- On non-exceptional shifts (relative to the native window of radius
`Nat.sqrt (m * (6 * Nat.clog 2 m)) + 1`), the compact predictor value is
exactly the product of the query phases, for every field `K` as above. -/
theorem compactValue_good {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {K : Type*} [Field K] (hζ : IsPrimitiveRoot (-1 : K) 2)
    (project : F →+ ZMod 2) (node : Fin m → F) (sign : Fin m → ZMod 2)
    (c : Fin (6 * Nat.clog 2 m) → F)
    (good : c ∉ compactExceptionalShifts project node sign
      (Nat.sqrt (m * (6 * Nat.clog 2 m)) + 1)) :
    (compactValue project node sign c : K) = countQueryProduct hζ sign := by
  classical
  let β := predictorShift project node c
  let count := shiftedCount sign β
  let radius : ℕ := Nat.sqrt (m * (6 * Nat.clog 2 m)) + 1
  let start : ℤ := ((m / 2 : ℕ) : ℤ) - 2 * (radius : ℤ)
  have h : (2 * (count : ℤ) - m).natAbs ≤ 4 * radius := by
    simpa [compactExceptionalShifts, count, β, radius, not_lt] using good
  have h' : |2 * (count : ℤ) - m| ≤ 4 * (radius : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h
  obtain ⟨lo, hi⟩ := abs_le.mp h'
  rw [compactValue_eq_eval hζ]
  apply eval_countPredictor hζ
  · show start ≤ (count : ℤ)
    simp only [start, radius]
    omega
  · show (count : ℤ) ≤ start + 4 * radius
    simp only [start, radius]
    omega

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.compactValue_eq_eval
#print axioms AdaptiveTape.NativeGood.compactValue_good
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
