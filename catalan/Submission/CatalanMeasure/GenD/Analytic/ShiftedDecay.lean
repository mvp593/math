/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Analytic.ShiftedBounds
public import Submission.CatalanMeasure.GenD.Analytic.ShiftedWeightKernel

@[expose] public section

namespace CatalanMeasure.GenD.Analytic

open Polynomial OAI.InternalCatalan Set Finset Filter CatalanMeasure.Parametric Matrix

/-- The normalized atom evaluations are exactly the Lagrange coefficients of the residual
row. Summing them against the common-factor basis reconstructs each full row polynomial; this
is the cancellation-preserving interpolation identity for the selected keyhole rows. -/
theorem nodeAtomVectors_normalized_interpolate_rowP
    (P : Parameters) (hP : Admissible P) {N : ℕ} (hN : 0 < N)
    (τ : Fin ((P.n0 - P.g0) * N) → ℝ) (hτ : Function.Injective τ)
    (hne : ∀ a, (rowCommonFactor P N).eval (τ a) ≠ 0) (r : Fin (P.n N)) :
    realPoly (rowP P N r.val) =
      ∑ a, C ((realPoly (rowP P N r.val)).eval (τ a) /
        (rowCommonFactor P N).eval (τ a)) *
        (rowCommonFactor P N * quadBasis τ a) := by
  have hfac := rowP_common_factor hP hN r.isLt
  have hreal : realPoly (rowP P N r.val) =
      rowCommonFactor P N * realPoly (rowResidualP P N r.val) := by
    have hmap := congrArg (fun Q : ℤ[X] => realPoly Q) hfac
    simpa [realPoly, rowCommonFactor, Polynomial.map_mul] using hmap
  have hratio (a : Fin ((P.n0 - P.g0) * N)) :
      (realPoly (rowP P N r.val)).eval (τ a) /
        (rowCommonFactor P N).eval (τ a) =
        (realPoly (rowResidualP P N r.val)).eval (τ a) := by
    have heval := congrArg (fun Q : ℝ[X] => Q.eval (τ a)) hreal
    rw [Polynomial.eval_mul] at heval
    rw [heval]
    field_simp [hne a]
  have hinterp := rowP_restricted_interpolate hP hN r.isLt (node_count_le P N) hτ
  calc
    realPoly (rowP P N r.val) =
        ∑ a, C ((realPoly (rowResidualP P N r.val)).eval (τ a)) *
          (rowCommonFactor P N * quadBasis τ a) := hinterp
    _ = ∑ a, C ((realPoly (rowP P N r.val)).eval (τ a) /
          (rowCommonFactor P N).eval (τ a)) *
          (rowCommonFactor P N * quadBasis τ a) := by
      apply sum_congr rfl
      intro a ha
      rw [← hratio a]

/-- Coefficient form of the normalized row interpolation, after multiplying by any
column-dependent polynomial kernel. This is the algebraic `hV` bridge for the grouped
coefficient determinant. -/
theorem nodeAtomVectors_normalized_interpolate_coeff
    (P : Parameters) (hP : Admissible P) {N : ℕ} (hN : 0 < N)
    (τ : Fin ((P.n0 - P.g0) * N) → ℝ) (hτ : Function.Injective τ)
    (hne : ∀ a, (rowCommonFactor P N).eval (τ a) ≠ 0) (r : Fin (P.n N))
    (R : ℝ[X]) (e : ℕ) :
    ∑ a, ((realPoly (rowP P N r.val)).eval (τ a) /
        (rowCommonFactor P N).eval (τ a)) *
        ((rowCommonFactor P N * quadBasis τ a * R).coeff e) =
      (realPoly (rowP P N r.val) * R).coeff e := by
  have hpoly := nodeAtomVectors_normalized_interpolate_rowP P hP hN τ hτ hne r
  have hsum : (∑ a, C ((realPoly (rowP P N r.val)).eval (τ a) /
      (rowCommonFactor P N).eval (τ a)) *
      (rowCommonFactor P N * quadBasis τ a * R)) =
      realPoly (rowP P N r.val) * R := by
    calc
      _ = (∑ a, C ((realPoly (rowP P N r.val)).eval (τ a) /
            (rowCommonFactor P N).eval (τ a)) *
            (rowCommonFactor P N * quadBasis τ a)) * R := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a ha
          ring
      _ = _ := congrArg (fun Q : ℝ[X] => Q * R) hpoly.symm
  calc
    _ = (∑ a, C ((realPoly (rowP P N r.val)).eval (τ a) /
          (rowCommonFactor P N).eval (τ a)) *
          (rowCommonFactor P N * quadBasis τ a * R)).coeff e := by
        rw [finsetSum_coeff]
        simp only [coeff_C_mul]
    _ = _ := congrArg (fun Q : ℝ[X] => Q.coeff e) hsum

/-- Ready-to-use columnwise `hV` identity: each coefficient column may carry its own
polynomial kernel, while the atom-row interpolation remains tied to its physical row. -/
theorem nodeAtomVectors_normalized_interpolate_hV
    (P : Parameters) (hP : Admissible P) {N : ℕ} (hN : 0 < N)
    (τ : Fin ((P.n0 - P.g0) * N) → ℝ) (hτ : Function.Injective τ)
    (hne : ∀ a, (rowCommonFactor P N).eval (τ a) ≠ 0)
    (R : Fin (P.n N) → ℝ[X]) :
    ∀ (j k : Fin (P.n N)),
      ∑ a, ((realPoly (rowP P N j.val)).eval (τ a) /
        (rowCommonFactor P N).eval (τ a)) *
        ((rowCommonFactor P N * quadBasis τ a * R k).coeff k.val) =
      (realPoly (rowP P N j.val) * R k).coeff k.val := by
  intro j k
  exact nodeAtomVectors_normalized_interpolate_coeff P hP hN τ hτ hne j (R k) k.val

/-- The `hV` identity for the actual shifted keyhole atom columns. -/
theorem nodeAtomVectors_shifted_keyhole_hV
    (P : Parameters) (hP : Admissible P) {N : ℕ} (hN : 0 < N)
    (τ : Fin ((P.n0 - P.g0) * N) → ℝ) (hτ : Function.Injective τ)
    (hne : ∀ a, (rowCommonFactor P N).eval (τ a) ≠ 0) :
    ∀ (j k : Fin (P.n N)),
      ∑ a, ((realPoly (rowP P N j.val)).eval (τ a) /
        (rowCommonFactor P N).eval (τ a)) *
        (((rowCommonFactor P N * quadBasis τ a * (X - 1) ^ (P.q N)) *
          (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val)).coeff k.val) =
      (realPoly (rowP P N j.val) *
        ((X - 1) ^ (P.q N) * (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val))).coeff k.val := by
  intro j k
  simpa only [mul_assoc] using
    nodeAtomVectors_normalized_interpolate_hV P hP hN τ hτ hne
      (fun l => (X - 1) ^ (P.q N) * (X - C (1/4 : ℝ)) ^ (P.n N - 1 - l.val)) j k

/-- The concrete shifted weights are the right-basis transform of the restricted
quadrature weights. Consequently every fixed-support selected-row determinant is
unchanged by the shift, not just the full perturbation determinant. -/
theorem det_rowSelectedAtomMatrix_shiftedWeight_eq_unshifted
    (P : Parameters) (τ : (N : ℕ) → Fin ((P.n0-P.g0)*N) → ℝ) (N : ℕ)
    (S : Finset (Fin (P.n N))) :
    (rowSelectedAtomMatrix (realBaseMatrix P N * shiftedColumnBasis (P.n N) (1/4))
      (nodeAtomVectors P τ N) (fun a k => shiftedWeight P N k (τ N) a) S).det =
    (rowSelectedAtomMatrix (realBaseMatrix P N) (nodeAtomVectors P τ N)
      (nodeAtomWeights P τ N) S).det := by
  have hw : ∀ a (k : Fin (P.n N)),
      shiftedWeight P N k (τ N) a =
        ∑ l, nodeAtomWeights P τ N a l * shiftedColumnBasis (P.n N) (1/4) l k := by
    intro a k
    simp only [shiftedWeight, dif_pos k.isLt, nodeAtomWeights]
    apply sum_congr rfl
    intro l hl
    exact mul_comm _ _
  have hW : (fun a (k : Fin (P.n N)) => shiftedWeight P N k.val (τ N) a) =
      fun a k => ∑ l, nodeAtomWeights P τ N a l * shiftedColumnBasis (P.n N) (1/4) l k := by
    funext a k
    exact hw a k
  rw [hW]
  apply det_rowSelectedAtomMatrix_shiftedColumnBasis


/-- Express an original-basis grouped support determinant as the corresponding shifted keyhole
functional determinant. This is the exact algebraic bridge from the endpoint bound to the
existing grouped contour/grid interfaces. -/
theorem det_original_grouped_support_eq_keyhole
    (P : Parameters) (τ : (N : ℕ) → Fin ((P.n0-P.g0)*N) → ℝ) (N L : ℕ)
    (S : Finset (Fin (P.n N)))
    (hdeg : ∀ a e, P.H N ≤ e →
      (rowCommonFactor P N * quadBasis (τ N) a).coeff e = 0)
    (hcut : ∀ a (k : Fin (P.n N)),
      ((rowCommonFactor P N * quadBasis (τ N) a * (X - 1) ^ (P.q N)) *
        (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val)).natDegree < L)
    (hne : ∀ a, (rowCommonFactor P N).eval (τ N a) ≠ 0) :
    (rowSelectedAtomMatrix (realBaseMatrix P N)
      (fun r a => nodeAtomVectors P τ N r a) (nodeAtomWeights P τ N) S).det =
    (rowSelectedAtomMatrix
      (realBaseMatrix P N * shiftedColumnBasis (P.n N) (1/4))
      (fun r a => nodeAtomVectors P τ N r a / (rowCommonFactor P N).eval (τ N a))
      (fun a k => CatalanMeasure.GenD.Signed.Keyhole.keyholeFunctional
        (P.b N + P.q N + (P.n N - 1))
        ((rowCommonFactor P N * quadBasis (τ N) a * (X - 1) ^ (P.q N)) *
          (X - C (1/4 : ℝ)) ^ (P.n N - 1 - k.val))) S).det := by
  calc
    _ = (rowSelectedAtomMatrix
        (realBaseMatrix P N * shiftedColumnBasis (P.n N) (1/4))
        (nodeAtomVectors P τ N)
        (fun a k => shiftedWeight P N k (τ N) a) S).det :=
      (det_rowSelectedAtomMatrix_shiftedWeight_eq_unshifted P τ N S).symm
    _ = _ := det_rowSelectedAtomMatrix_eq_shiftedWeight_keyhole_functional
      P N L ((P.n0-P.g0)*N) (τ N)
      (realBaseMatrix P N * shiftedColumnBasis (P.n N) (1/4))
      (nodeAtomVectors P τ N) S hdeg hcut hne

/-- Grouped alternative to `ShiftedPoint`: every selected-row determinant in the original
quadrature basis, including the empty support, has the endpoint-scale estimate needed after
support grouping. The basis shift is applied only to the full determinant, where its determinant
is one; supportwise determinants are not assumed invariant under that shift. -/
def ShiftedGroupedDetBound (P : Parameters) (Cc : ℝ)
    (τ : (N : ℕ) → Fin ((P.n0-P.g0)*N) → ℝ) (target ρ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ S ∈ (Finset.univ : Finset (Fin (P.n N))).powerset,
      |(rowSelectedAtomMatrix
        (realBaseMatrix P N)
        (fun r a => nodeAtomVectors P τ N r a)
        (nodeAtomWeights P τ N) S).det| ≤
        atomBaseBoundAt P target N ε * (atomColumnCost Cc ρ N) ^ S.card

theorem shifted_delta_small_of_grouped_det_bound (P : Parameters) (hP : Admissible P)
    (Cc : ℝ) (hCc : 0 ≤ Cc) (τ : (N : ℕ) → Fin ((P.n0-P.g0)*N) → ℝ)
    (hinj : ∀ N, Function.Injective (τ N)) (hmem : ∀ N i, τ N i ∈ Ioo (-1:ℝ) 1)
    (hzero : ∀ N i, τ N i ≠ 0) (target ρ : ℝ)
    (hgroup : ShiftedGroupedDetBound P Cc τ target ρ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
      |x-catalan| ≤ Real.exp (-(ρ*N)) →
        |aeval x (deltaPoly P N)| ≤
          Real.exp (-(((P.n0:ℝ)^2*(target-Real.log 2/2)-ε)*(N:ℝ)^2)) := by
  intro ε hε
  have hn0 : (0:ℝ) < P.n0 := by exact_mod_cast hP.1
  let e := ε / (3*(P.n0:ℝ)^2)
  have he : 0 < e := by dsimp [e]; positivity
  filter_upwards [hgroup e he, sheet_prefactor_eventually P hP.1 he,
    grouped_factor_of_cost_eventually P hP.1 Cc hCc ρ he,
    eventually_gt_atTop (0 : ℕ)] with N hdet hp hf hN x hx
  let A := realBaseMatrix P N
  let β := fun a (k : Fin (P.n N)) => nodeAtomWeights P τ N a k
  let M := atomBaseBoundAt P target N e
  let c := atomColumnCost Cc ρ N
  let δ := x-catalan
  have hM : 0 ≤ M := by dsimp [M, atomBaseBoundAt, sheetPrefactor]; positivity
  have xeq : aeval x (deltaPoly P N) =
      (Matrix.of fun r k => A r k + δ * ∑ a, nodeAtomVectors P τ N r a * β a k).det := by
    rw [shifted_node_delta P hP τ hinj hzero (fun N i => (hmem N i).2.ne) hN x (1/4)]
    exact (shifted_perturbation (realBaseMatrix P N)
      (Matrix.of (nodeAtomVectors P τ N)) (Matrix.of (nodeAtomWeights P τ N)) δ
      (1/4)).symm
  have hD : ∀ S ∈ (Finset.univ : Finset (Fin (P.n N))).powerset.erase ∅,
      |(rowSelectedAtomMatrix A (fun r a => nodeAtomVectors P τ N r a)
        (nodeAtomWeights P τ N) S).det| ≤ M * c ^ S.card := by
    intro S hS
    have hSpow : S ∈ (Finset.univ : Finset (Fin (P.n N))).powerset :=
      (Finset.mem_erase.mp hS).2
    have hbound := hdet S hSpow
    simpa [A, β, M, c] using hbound
  have hmain := CatalanMeasure.abs_det_add_atoms_sub_le_support_card_bound_pow_rows
    A (nodeAtomVectors P τ N) β δ M c hD
  have hempty : (∅ : Finset (Fin (P.n N))) ∈
      (Finset.univ : Finset (Fin (P.n N))).powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hbase' := hdet ∅ hempty
  have hbase : |A.det| ≤ M := by
    have hmat : rowSelectedAtomMatrix A (fun r a => nodeAtomVectors P τ N r a)
        (nodeAtomWeights P τ N) ∅ = A := by
      ext r k
      simp [rowSelectedAtomMatrix]
    rw [hmat] at hbase'
    simpa [M] using hbase'
  rw [← xeq] at hmain
  have htriangle := abs_add_le (aeval x (deltaPoly P N) - A.det) A.det
  rw [sub_add_cancel] at htriangle
  have hcombined := htriangle.trans (add_le_add hmain hbase)
  have hfactor : (1 + |δ| * c) ^ P.n N ≤ Real.exp (e * ((P.n0:ℝ)*N)^2) := by
    have hh := hf δ hx
    simpa [c, e] using hh
  have hfinal : |aeval x (deltaPoly P N)| ≤ M * Real.exp (e * ((P.n0:ℝ)*N)^2) := by
    calc
      _ ≤ M * ((1 + |δ| * c) ^ P.n N - 1) + M := hcombined
      _ = M * (1 + |δ| * c) ^ P.n N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfactor hM
  refine hfinal.trans ?_
  dsimp only [M, atomBaseBoundAt]
  calc
    _ ≤ (Real.exp (e*((P.n0:ℝ)*N)^2) *
        Real.exp (((P.n0:ℝ)*N)^2*(-target+Real.log 2/2+e))) *
        Real.exp (e*((P.n0:ℝ)*N)^2) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [e]
      field_simp
      ring

/-- A grouped determinant bound can replace the atomwise estimate in the shifted
smallness argument while preserving all cancellation within a support. -/
theorem shifted_delta_small (P : Parameters) (hP : Admissible P) (Cc : ℝ) (hCc : 0 ≤ Cc)
    (τ : (N : ℕ) → Fin ((P.n0-P.g0)*N) → ℝ) (G : ℝ → Prop)
    (hinj : ∀ N, Function.Injective (τ N)) (hmem : ∀ N i, τ N i ∈ Ioo (-1:ℝ) 1)
    (hzero : ∀ N i, τ N i ≠ 0) (hG : ∀ N i, G (realCoordinate (τ N i)))
    (target ρ : ℝ) (hpt : ShiftedPoint P Cc τ G target ρ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
      |x-catalan| ≤ Real.exp (-(ρ*N)) →
        |aeval x (deltaPoly P N)| ≤ Real.exp (-(((P.n0:ℝ)^2*(target-Real.log 2/2)-ε)*(N:ℝ)^2)) := by
  intro ε hε
  have hn0 : (0:ℝ) < P.n0 := by exact_mod_cast hP.1
  let e := ε / (3*(P.n0:ℝ)^2)
  have he : 0 < e := by dsimp [e]; positivity
  filter_upwards [shifted_atom_det P Cc hCc τ G hinj hmem hzero hG target ρ hpt he,
    sheet_prefactor_eventually P hP.1 he, joint_factor_of_cost_eventually P hP.1 Cc hCc ρ he,
    eventually_gt_atTop (0 : ℕ)] with N hd hp hf hN x hx
  let A := realBaseMatrix P N * shiftedColumnBasis (P.n N) (1/4)
  let β := fun a (k : Fin (P.n N)) => shiftedWeight P N k (τ N) a
  let M := atomBaseBoundAt P target N e
  let c := atomColumnCost Cc ρ N
  let δ := x-catalan
  have hM : 0 ≤ M := by dsimp [M, atomBaseBoundAt, sheetPrefactor]; positivity
  have hc : 0 ≤ c := by dsimp [c, atomColumnCost]; positivity
  have W : Matrix.of β = Matrix.of (nodeAtomWeights P τ N) * shiftedColumnBasis (P.n N) (1/4) := by
    ext a k
    simp only [Matrix.of_apply, β, Matrix.mul_apply, nodeAtomWeights, shiftedWeight, dif_pos k.isLt]
    apply sum_congr rfl
    intro j _
    exact mul_comm _ _
  have xeq : aeval x (deltaPoly P N) =
      (Matrix.of fun r k => A r k + δ * ∑ a, nodeAtomVectors P τ N r a * β a k).det := by
    rw [shifted_node_delta P hP τ hinj hzero (fun N i => (hmem N i).2.ne) hN x (1/4), ← W]
    rfl
  have h0 : |A.det| ≤ M := by
    have h := hd (fun _ => none)
    simp only [Option.elim, prod_const_one, one_mul, mul_one, atomMatrix] at h
    have hA : Matrix.of (fun r k => A r k) = A := by ext r k; rfl
    rw [← hA]
    exact h
  have H := abs_det_add_atoms_sub_le_joint A (nodeAtomVectors P τ N) β δ hM hc hd
  rw [← xeq] at H
  have hh := abs_add_le (aeval x (deltaPoly P N)-A.det) A.det
  rw [sub_add_cancel] at hh
  have hfull := hh.trans (add_le_add H h0)
  let size := ((P.n0 : ℝ)*(N : ℝ))^2
  have hmain : |aeval x (deltaPoly P N)| ≤ M * Real.exp (e*size) := by
    refine hfull.trans ?_
    rw [mul_sub, mul_one, sub_add_cancel]
    exact mul_le_mul_of_nonneg_left (hf δ hx) hM
  refine hmain.trans ?_
  dsimp only [M, atomBaseBoundAt, size]
  calc
    _ ≤ (Real.exp (e*((P.n0:ℝ)*N)^2) * Real.exp (((P.n0:ℝ)*N)^2*(-target+Real.log 2/2+e))) *
          Real.exp (e*((P.n0:ℝ)*N)^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [e]
      field_simp
      ring

end CatalanMeasure.GenD.Analytic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
