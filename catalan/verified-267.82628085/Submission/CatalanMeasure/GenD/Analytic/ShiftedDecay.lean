module

public import Submission.CatalanMeasure.GenD.Analytic.ShiftedBounds

@[expose] public section

namespace CatalanMeasure.GenD.Analytic

open Polynomial OAI.InternalCatalan Set Finset Filter CatalanMeasure.Parametric Matrix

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
