/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license.
-/
import AdaptiveHermiteSolve

/-! # Native solve pass: `binaryHermiteCorrection` as a coefficient stream

`binaryHermiteCorrection` first forms the residual checks
`checks.1 - z • checks.2`, then applies the fixed decode matrix built from
the Lagrange inverse and the diagonal predictor scaling.  This file makes the
two-pass structure of that computation explicit in a native (matrix-free)
form:

* **Unit-check coefficients.** For each source check coordinate `t`, run
  `binaryHermiteCorrection` once on the unit vector `Pi.single t 1` in the
  first check and `0` in the second.  The first output coordinate `r` of that
  run is *defined* to be the coefficient `coeff r t`.  No abstract inverse is
  assumed: the coefficients are produced by the pinned solver itself.

* **One accumulating pass.** `solvePass` folds over the source coordinates
  `t = 0, …, s-1` in order, maintaining the accumulator vector `a`.  At step
  `t` it adds `coeff r t * (checks.1 t - z * checks.2 t)` to every output
  coordinate `r`.  This is a genuine fold: the accumulator is updated and
  threaded through the remaining steps.

* **Correctness.** The accumulated output is proved equal to
  `binaryHermiteCorrection ρ p z e hjs checks` (first component the sum
  `∑ t, coeff r t * (checks.1 t - z * checks.2 t)`, second component `z`
  times it), and the end-to-end repair identity is obtained from
  `binaryHermiteCorrection_correct`.  Everything is for an arbitrary field
  `K`, including the degenerate sizes `j = 0` and `s = 0`, with no hypotheses
  beyond those of `binaryHermiteCorrection_correct`.
-/

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier Matrix

variable {K : Type*} [Field K] {w s j : ℕ}

/-- The solve's first output is one fixed matrix applied to the residual
checks, and its second output is `z` times the first.  This is the matrix
form of `binaryHermiteCorrection`, proved directly from its definition. -/
theorem binaryHermiteCorrection_matrix_form (ρ p : Fin w → K) (z : K)
    (e : Fin j ↪ Fin w) (hjs : j ≤ s)
    (checks : (Fin s → K) × (Fin s → K)) :
    let L := lagrangeCheckDecode (ρ ∘ e) hjs
    let D := Matrix.diagonal (fun i => -(p (e i) + 2 * z) / 2)
    let M := Lᵀ * D * L
    binaryHermiteCorrection ρ p z e hjs checks =
      (M *ᵥ (checks.1 - z • checks.2), z • (M *ᵥ (checks.1 - z • checks.2))) := by
  intro L D M
  have h (x : Fin j → K) : D *ᵥ x = (fun i => -(p (e i) + 2 * z) / 2) * x := by
    ext i
    simp [D, Matrix.mulVec_diagonal]
  unfold binaryHermiteCorrection
  dsimp only [M]
  simp only [← Matrix.mulVec_mulVec, h, L]

/-- **Unit-check coefficients.** Run the pinned solver on the unit check
vector at source coordinate `t` (with a zero second check); the `r`-th first
output is the coefficient coupling source `t` into output `r`.  These are
obtained by actually running `binaryHermiteCorrection`, not assumed. -/
def unitCheckCoeff (ρ p : Fin w → K) (z : K) (e : Fin j ↪ Fin w) (hjs : j ≤ s)
    (r t : Fin s) : K :=
  (binaryHermiteCorrection ρ p z e hjs (Pi.single t 1, 0)).1 r

/-- Each unit-check coefficient is the `(r, t)` entry of the correction
matrix: running the solver on a unit vector picks out the `t`-th column. -/
theorem unitCheckCoeff_eq_matrix (ρ p : Fin w → K) (z : K) (e : Fin j ↪ Fin w)
    (hjs : j ≤ s) (r t : Fin s) :
    unitCheckCoeff ρ p z e hjs r t =
      ((lagrangeCheckDecode (ρ ∘ e) hjs)ᵀ *
        Matrix.diagonal (fun i => -(p (e i) + 2 * z) / 2) *
        lagrangeCheckDecode (ρ ∘ e) hjs) r t := by
  have h := binaryHermiteCorrection_matrix_form ρ p z e hjs (Pi.single t 1, 0)
  simp only [] at h
  have hr := congrFun (congrArg Prod.fst h) r
  rw [unitCheckCoeff, hr]
  simp [Matrix.mulVec_single_one]

/-- The auxiliary accumulating fold.  It walks a list of source coordinates;
at coordinate `t` it adds the scalar `checks.1 t - z * checks.2 t` times the
coefficient column `(coeff · t)` into the accumulator vector. -/
def solvePassAux (z : K) (coeff : Fin s → Fin s → K)
    (checks : (Fin s → K) × (Fin s → K)) :
    List (Fin s) → (Fin s → K) → (Fin s → K)
  | [], acc => acc
  | t :: ts, acc =>
      solvePassAux z coeff checks ts
        (acc + (checks.1 t - z * checks.2 t) • (fun r => coeff r t))

/-- The native solve pass: accumulate over every source check coordinate, in
order, starting from the zero accumulator.  The output is the pair
`(accumulated, z • accumulated)`. -/
def solvePass (ρ p : Fin w → K) (z : K) (e : Fin j ↪ Fin w) (hjs : j ≤ s)
    (checks : (Fin s → K) × (Fin s → K)) : (Fin s → K) × (Fin s → K) :=
  let a := solvePassAux z (unitCheckCoeff ρ p z e hjs) checks (List.finRange s) 0
  (a, z • a)

/-- The accumulating fold adds, for each visited source coordinate, the
coefficient-times-input term to the initial accumulator. -/
theorem solvePassAux_eq (z : K) (coeff : Fin s → Fin s → K)
    (checks : (Fin s → K) × (Fin s → K)) (L : List (Fin s)) (acc : Fin s → K) :
    solvePassAux z coeff checks L acc =
      acc + (L.map (fun t => (checks.1 t - z * checks.2 t) • (fun r => coeff r t))).sum := by
  induction L generalizing acc with
  | nil => simp [solvePassAux]
  | cons t ts ih =>
      rw [solvePassAux, ih]
      simp [List.map_cons, List.sum_cons, add_assoc]

/-- The accumulated first output at coordinate `r` is the sum over all source
checks of coefficient times residual input. -/
theorem solvePassAux_apply (z : K) (coeff : Fin s → Fin s → K)
    (checks : (Fin s → K) × (Fin s → K)) (L : List (Fin s)) (r : Fin s) :
    solvePassAux z coeff checks L 0 r =
      ((L.map (fun t => coeff r t * (checks.1 t - z * checks.2 t))).sum) := by
  have hsum : ∀ (L : List (Fin s)) (r : Fin s),
      ((L.map (fun t => (checks.1 t - z * checks.2 t) • (fun r => coeff r t))).sum) r =
        (L.map (fun t => coeff r t * (checks.1 t - z * checks.2 t))).sum := by
    intro L r
    induction L with
    | nil => simp
    | cons t ts ih =>
        simp [List.map_cons, List.sum_cons, ih, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, mul_comm]
  rw [solvePassAux_eq]
  simp [hsum L r]

/-- Over the full range of source coordinates, the accumulated output is the
`Finset.univ` sum of coefficient-times-residual-input terms. -/
theorem solvePass_fst_apply (ρ p : Fin w → K) (z : K) (e : Fin j ↪ Fin w)
    (hjs : j ≤ s) (checks : (Fin s → K) × (Fin s → K)) (r : Fin s) :
    (solvePass ρ p z e hjs checks).1 r =
      ∑ t, unitCheckCoeff ρ p z e hjs r t * (checks.1 t - z * checks.2 t) := by
  rw [solvePass]
  simp only []
  rw [solvePassAux_apply, ← Fin.sum_univ_def]

/-- **The native solve pass equals the pinned solver.**  Its first output is
the coefficient stream
`a[r] = ∑ t, coeff r t * (checks.1 t - z * checks.2 t)` with coefficients
obtained by running `binaryHermiteCorrection` on unit checks, and its second
output is `z • a`. -/
theorem solvePass_eq_binaryHermiteCorrection (ρ p : Fin w → K) (z : K)
    (e : Fin j ↪ Fin w) (hjs : j ≤ s) (checks : (Fin s → K) × (Fin s → K)) :
    solvePass ρ p z e hjs checks =
      binaryHermiteCorrection ρ p z e hjs checks := by
  have hmat := binaryHermiteCorrection_matrix_form ρ p z e hjs checks
  simp only [] at hmat
  have hfirst : (solvePass ρ p z e hjs checks).1 =
      (binaryHermiteCorrection ρ p z e hjs checks).1 := by
    funext r
    rw [solvePass_fst_apply, hmat]
    simp only [Prod.fst]
    rw [Matrix.mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, mul_sub, unitCheckCoeff_eq_matrix]
    simp [dotProduct, Finset.sum_sub_distrib, mul_sub, mul_assoc]
  have hsecond : (binaryHermiteCorrection ρ p z e hjs checks).2 =
      z • (binaryHermiteCorrection ρ p z e hjs checks).1 := by
    rw [hmat]
  apply Prod.ext_iff.mpr
  refine ⟨hfirst, ?_⟩
  have hsp : (solvePass ρ p z e hjs checks).2 =
      z • (solvePass ρ p z e hjs checks).1 := rfl
  rw [hsp, hsecond, hfirst]

/-- End-to-end repair identity for the native solve pass, inherited from
`binaryHermiteCorrection_correct` through the equality of the two solvers.
No hypotheses beyond those of the pinned solver; any field, any `j`/`s`. -/
theorem solvePass_correct (ρ p : Fin w → K) (hρ : Function.Injective ρ)
    (z : K) (hz : z ^ 2 = 1) (h2 : (2 : K) ≠ 0)
    (e : Fin j ↪ Fin w) (hjs : j ≤ s) (hsupp : ∀ i ∉ Set.range e, p i = z)
    (x : Fin w → K) (i : Fin w) :
    let H := repairCheck ρ s
    let t := solvePass ρ p z e hjs (H *ᵥ (p * x), H *ᵥ x)
    (p i - (2 : K)⁻¹ * (p i ^ 3 - p i)) * x i -
      p i * (Hᵀ *ᵥ t.1) i + (Hᵀ *ᵥ t.2) i = z * x i := by
  simpa only [solvePass_eq_binaryHermiteCorrection] using
    binaryHermiteCorrection_correct ρ p hρ z hz h2 e hjs hsupp x i

#print axioms unitCheckCoeff_eq_matrix
#print axioms solvePassAux_eq
#print axioms solvePass_fst_apply
#print axioms solvePass_eq_binaryHermiteCorrection
#print axioms solvePass_correct

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
