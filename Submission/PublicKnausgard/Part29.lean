/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part28
import Lean
section Src_Distinct67_WPE_Pointwise

open MeasureTheory Filter
open scoped BigOperators Matrix

noncomputable section

namespace Distinct67

theorem re_star_mul (x y : ℂ) : (star x * y).re = x.re * y.re + x.im * y.im := by
  simp [Complex.star_def, Complex.mul_re]

theorem re_mul_star (x y : ℂ) : (x * star y).re = x.re * y.re + x.im * y.im := by
  simp [Complex.star_def, Complex.mul_re]

theorem re_star_mul_comm (x y : ℂ) : (star x * y).re = (x * star y).re := by
  rw [re_star_mul, re_mul_star]

theorem star_ofReal_mul (r : ℝ) (z : ℂ) : star ((r : ℂ) * z) = (r : ℂ) * star z := by
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]

theorem psd_re_form_nonneg {N : Type*} [Fintype N] {Z : Matrix N N ℝ} (hZ : Z.PosSemidef) (d : N → ℂ) :
    0 ≤ ∑ a, ∑ b, Z a b * (star (d a) * d b).re := by
  have h1 := hZ.dotProduct_mulVec_nonneg (fun a => (d a).re)
  have h2 := hZ.dotProduct_mulVec_nonneg (fun a => (d a).im)
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum] at h1 h2
  have : ∑ a, ∑ b, Z a b * (star (d a) * d b).re =
      ∑ a, ∑ b, (d a).re * (Z a b * (d b).re) + ∑ a, ∑ b, (d a).im * (Z a b * (d b).im) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [re_star_mul]; ring
  rw [this]
  exact add_nonneg h1 h2

theorem psd_completed_square {N K : Type*} [Fintype N] [Fintype K] {Z : Matrix N N ℝ} (hZ : Z.PosSemidef)
    (v : N → ℂ) (a : K → ℂ) (B : Matrix K N ℝ) :
    2 * (∑ x, ∑ y, Z x y * ∑ i, B i x * (a i * star (v y)).re) -
        ∑ x, ∑ y, Z x y * ∑ i, ∑ l, B i x * B l y * (a i * star (a l)).re ≤
      ∑ x, ∑ y, Z x y * (star (v x) * v y).re := by
  set w : N → ℂ := fun x => ∑ i, (B i x : ℂ) * a i with hw
  have hsym : ∀ x y, Z x y = Z y x := fun x y => by
    have := hZ.isHermitian.apply y x
    simpa [star_trivial] using this
  have h0 := psd_re_form_nonneg hZ (fun x => v x - w x)
  have e1 : ∀ x y, (star (v x - w x) * (v y - w y)).re =
      (star (v x) * v y).re - (star (v x) * w y).re - (star (w x) * v y).re + (star (w x) * w y).re := by
    intro x y
    simp only [star_sub, sub_mul, mul_sub, Complex.sub_re]
    ring
  have e2 : ∀ x y, (star (w x) * v y).re = ∑ i, B i x * (a i * star (v y)).re := by
    intro x y
    simp only [hw, star_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_ofReal_mul, mul_assoc, Complex.re_ofReal_mul, re_star_mul_comm]
  have e3 : ∀ x y, (star (v x) * w y).re = (star (w y) * v x).re := by
    intro x y
    rw [re_star_mul, re_star_mul]; ring
  have e4 : ∀ x y, (star (w x) * w y).re = ∑ i, ∑ l, B i x * B l y * (a i * star (a l)).re := by
    intro x y
    simp only [hw, star_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [star_ofReal_mul]
    have : (B i x : ℂ) * star (a i) * ((B l y : ℂ) * a l) =
        ((B i x * B l y : ℝ) : ℂ) * (star (a i) * a l) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, re_star_mul_comm]
  simp only [e1] at h0
  have hswap : ∑ x, ∑ y, Z x y * (star (v x) * w y).re = ∑ x, ∑ y, Z x y * (star (w x) * v y).re := by
    simp only [e3]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hsym]
  have hexp : ∑ x, ∑ y, Z x y * ((star (v x) * v y).re - (star (v x) * w y).re - (star (w x) * v y).re +
      (star (w x) * w y).re) =
      ∑ x, ∑ y, Z x y * (star (v x) * v y).re - ∑ x, ∑ y, Z x y * (star (v x) * w y).re -
        ∑ x, ∑ y, Z x y * (star (w x) * v y).re + ∑ x, ∑ y, Z x y * (star (w x) * w y).re := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hexp, hswap] at h0
  simp only [e2, e4] at h0
  linarith

theorem psd_inner_le_frob_trace {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (Y : ι → ι → ℝ) :
    ∑ p, ∑ q, H p q * Y p q ≤ Real.sqrt (∑ p, ∑ q, Y p q ^ 2) * H.trace := by
  classical
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hH
  have hHpq : ∀ p q, H p q = ∑ k, v k p * v k q := by
    intro p q
    rw [hv, Matrix.sum_apply]
    simp [Matrix.vecMulVec_apply, star_trivial]
  have htr : H.trace = ∑ k, ∑ p, v k p ^ 2 := by
    rw [Matrix.trace, Finset.sum_comm]
    simp only [Matrix.diag, hHpq, sq]
  have hk : ∀ k, ∑ p, ∑ q, v k p * v k q * Y p q ≤ Real.sqrt (∑ p, ∑ q, Y p q ^ 2) * ∑ p, v k p ^ 2 := by
    intro k
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
      (fun pq => v k pq.1 * v k pq.2) (fun pq => Y pq.1 pq.2)
    simp only [Finset.univ_product_univ.symm, Finset.sum_product] at hcs
    have hsq : ∑ p, ∑ q, (v k p * v k q) ^ 2 = (∑ p, v k p ^ 2) ^ 2 := by
      rw [sq (∑ p : ι, v k p ^ 2 : ℝ), Finset.sum_mul_sum]
      simp only [mul_pow]
    rw [hsq] at hcs
    have hA : 0 ≤ ∑ p, v k p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    have hB : 0 ≤ ∑ p, ∑ q, Y p q ^ 2 := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _
    have := Real.abs_le_sqrt hcs
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA] at this
    calc ∑ p, ∑ q, v k p * v k q * Y p q ≤ |∑ p, ∑ q, v k p * v k q * Y p q| := le_abs_self _
      _ ≤ (∑ p, v k p ^ 2) * Real.sqrt (∑ p, ∑ q, Y p q ^ 2) := this
      _ = _ := mul_comm _ _
  calc ∑ p, ∑ q, H p q * Y p q = ∑ p, ∑ q, ∑ k, v k p * v k q * Y p q := by
        simp only [hHpq, Finset.sum_mul]
    _ = ∑ p, ∑ k, ∑ q, v k p * v k q * Y p q := Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ k, ∑ p, ∑ q, v k p * v k q * Y p q := Finset.sum_comm
    _ ≤ ∑ k, Real.sqrt (∑ p, ∑ q, Y p q ^ 2) * ∑ p, v k p ^ 2 := Finset.sum_le_sum fun k _ => hk k
    _ = _ := by rw [htr, Finset.mul_sum]

theorem frob_kron_le {ν : ℕ} {ι : Type*} [Fintype ι] (G : Fin ν → Fin ν → ℂ) (x : ι → ℂ) :
    ∑ p : Fin ν × ι, ∑ q : Fin ν × ι, ((G p.1 q.1 * x p.2 * star (x q.2)).re) ^ 2 ≤
      (∑ j, ∑ k, ‖G j k‖ ^ 2) * (∑ i, ‖x i‖ ^ 2) ^ 2 := by
  have h1 : ∀ p q : Fin ν × ι, ((G p.1 q.1 * x p.2 * star (x q.2)).re) ^ 2 ≤
      ‖G p.1 q.1‖ ^ 2 * ‖x p.2‖ ^ 2 * ‖x q.2‖ ^ 2 := by
    intro p q
    have := Complex.abs_re_le_norm (G p.1 q.1 * x p.2 * star (x q.2))
    have h2 : ((G p.1 q.1 * x p.2 * star (x q.2)).re) ^ 2 ≤ ‖G p.1 q.1 * x p.2 * star (x q.2)‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [norm_mul, norm_mul, norm_star, mul_pow, mul_pow] at h2
    exact h2
  calc _ ≤ ∑ p : Fin ν × ι, ∑ q : Fin ν × ι, ‖G p.1 q.1‖ ^ 2 * ‖x p.2‖ ^ 2 * ‖x q.2‖ ^ 2 :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => h1 p q
    _ = ∑ j, ∑ i, ∑ k, ∑ i', ‖G j k‖ ^ 2 * ‖x i‖ ^ 2 * ‖x i'‖ ^ 2 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ j, ∑ k, ∑ i, ∑ i', ‖G j k‖ ^ 2 * (‖x i‖ ^ 2 * ‖x i'‖ ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        simp only [mul_assoc]
    _ = _ := by
        rw [sq (∑ i : ι, ‖x i‖ ^ 2 : ℝ), Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]

theorem trace_form_eq {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K] (Z : Matrix N N ℝ)
    (Δ : Matrix K N ℝ) (M : Matrix K K ℝ) (hM : IsUnit M.det) (hMs : Mᵀ = M) :
    2 * (∑ x, ∑ y, Z x y * ∑ i, (M⁻¹ * Δ) i x * Δ i y) -
        ∑ x, ∑ y, Z x y * ∑ i, ∑ l, (M⁻¹ * Δ) i x * (M⁻¹ * Δ) l y * M i l =
      Matrix.trace (Z * (Δᵀ * M⁻¹ * Δ)) := by
  set X := Δᵀ * M⁻¹ * Δ with hX
  have hT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMs]
  have hBt : Δᵀ * M⁻¹ = (M⁻¹ * Δ)ᵀ := by rw [Matrix.transpose_mul, hT]
  have h1 : ∀ x y, ∑ i, (M⁻¹ * Δ) i x * Δ i y = X x y := by
    intro x y
    rw [hX, Matrix.mul_apply, hBt]
    rfl
  have h2 : ∀ x y, ∑ i, ∑ l, (M⁻¹ * Δ) i x * (M⁻¹ * Δ) l y * M i l = X x y := by
    intro x y
    have hX' : X = (M⁻¹ * Δ)ᵀ * M * (M⁻¹ * Δ) := by
      rw [hX, ← hBt, Matrix.mul_assoc (Δᵀ * M⁻¹), ← Matrix.mul_assoc M, Matrix.mul_nonsing_inv M hM,
        Matrix.one_mul]
    rw [hX', Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hXs : ∀ x y, X y x = X x y := by
    intro x y
    have : Xᵀ = X := by rw [hX, Matrix.transpose_mul, Matrix.transpose_mul, hT, Matrix.transpose_transpose,
      Matrix.mul_assoc]
    exact congrFun (congrFun this x) y
  have h3 : Matrix.trace (Z * X) = ∑ x, ∑ y, Z x y * X x y := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hXs]
  simp only [h1, h2, h3]
  ring

end Distinct67
end
end Src_Distinct67_WPE_Pointwise

section Src_Distinct67_Limit

open MeasureTheory Filter Complex Topology
open scoped BigOperators Real ComplexOrder Matrix

noncomputable section

namespace Distinct67

structure SPoly (nL : ℕ) where
  n : ℕ
  c : Fin n → ℝ
  A : Fin n → (Fin nL →₀ ℕ)
  B : Fin n → (Fin nL →₀ ℕ)

namespace SPoly

variable {nL : ℕ} (L : Fin nL → Letter)

def wordEval (ψ T : ℝ) (s : ℂ) (m : Fin nL →₀ ℕ) : ℂ := (monoWord L m).eval ψ T s

def eval (U : SPoly nL) (ψ T : ℝ) (s : ℂ) : ℂ :=
  ∑ i, (U.c i : ℂ) * wordEval L ψ T s (U.A i) * star (wordEval L ψ T s (U.B i))

def Short (U : SPoly nL) : Prop := ∀ i j, monoLen L (U.A i) + monoLen L (U.B j) ≤ 1

def meanSq (U : SPoly nL) (ψ : ℝ) : ℝ :=
  ∑ i, ∑ j, U.c i * U.c j *
    pairing ((monoWord L (U.A i + U.B j)).kern.dilate ψ) ((monoWord L (U.A j + U.B i)).kern.dilate ψ)

end SPoly

def locMeanSq {nL : ℕ} (L : Fin nL → Letter) (x : Loc nL) (ψ : ℝ) : ℝ :=
  pairing ((lpKern L x.p).dilate ψ) ((lpKern L x.p).dilate ψ)

def locFormQ {ν : ℕ} (W : Fin ν → Window) (ψ T : ℝ) (μ : ℕ) {ι : Type*} [Fintype ι]
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (x : ι → ℂ) (s : ℂ) : ℝ :=
  ∑ p, ∑ q, H p q *
    ((-Qwin W ψ T p.1 q.1 s - star (Qwin W ψ T q.1 p.1 s) - (μ : ℂ) * (cvec W p.1 * star (cvec W q.1))) *
      x p.2 * star (x q.2)).re

structure DualData where
  nL : ℕ
  L : Fin nL → Letter
  ν : ℕ
  W : Fin ν → Window
  K : ℕ
  taper : Fin K → Polynomial ℝ
  N : ℕ

  v : Fin N → MvPolynomial (Fin nL) ℝ
  Z0 : Matrix (Fin N) (Fin N) ℝ

  nu : Fin 3 → ℕ
  u : (c : Fin 3) → Fin (nu c) → ℝ → ℝ → ℂ → ℂ
  Zu : (c : Fin 3) → Matrix (Fin (nu c)) (Fin (nu c)) ℝ

  nx : Fin 3 → ℕ
  x : (c : Fin 3) → Fin (nx c) → Loc nL
  H : (c : Fin 3) → Matrix (Fin ν × Fin (nx c)) (Fin ν × Fin (nx c)) ℝ

  nF : ℕ
  sF : Fin nF → ℝ
  MF : Fin nF → (Fin nL →₀ ℕ) × (Fin nL →₀ ℕ)

  nR : Fin 3 → ℕ
  e : (c : Fin 3) → Fin (nR c) → ℝ
  U : (c : Fin 3) → Fin (nR c) → SPoly nL
  V : (c : Fin 3) → Fin (nR c) → SPoly nL

namespace DualData

variable (D : DualData)

structure WellFormed : Prop where
  letters : ∀ i, (D.L i).Regular
  taper0 : ∀ i, (D.taper i).eval 0 = 0
  taperInd : LinearIndependent ℝ D.taper
  vlen : ∀ a, lpLenLE D.L (D.v a) 1
  Flen : ∀ i, monoLen D.L (D.MF i).1 ≤ 1 ∧ monoLen D.L (D.MF i).2 ≤ 1
  Ushort : ∀ c k, (D.U c k).Short D.L
  Vshort : ∀ c k, (D.V c k).Short D.L
  xlen : ∀ c i, lpLenLE D.L (D.x c i).p 1
  Z0psd : D.Z0.PosSemidef
  Zupsd : ∀ c, (D.Zu c).PosSemidef
  Hpsd : ∀ c, (D.H c).PosSemidef

def S0 (ψ T : ℝ) (s : ℂ) : ℝ :=
  ∑ a, ∑ b, D.Z0 a b * (star (lpEval D.L ψ T s (D.v a)) * lpEval D.L ψ T s (D.v b)).re

def Sc (c : Fin 3) (ψ T : ℝ) (s : ℂ) : ℝ :=
  (∑ i, ∑ l, D.Zu c i l * (star (D.u c i ψ T s) * D.u c l ψ T s).re) +
    locFormQ D.W ψ T (classMu c) (D.H c) (fun i => (D.x c i).eval D.L ψ T s) s

def Fval (ψ T : ℝ) (s : ℂ) : ℝ :=
  ∑ i, D.sF i * (SPoly.wordEval D.L ψ T s (D.MF i).1 * star (SPoly.wordEval D.L ψ T s (D.MF i).2)).re

def Rval (c : Fin 3) (ψ T : ℝ) (s : ℂ) : ℝ :=
  ∑ k, D.e c k * ((D.U c k).eval D.L ψ T s * star ((D.V c k).eval D.L ψ T s)).re

def Identities : Prop :=
  ∀ ψ : ℝ, 0 < ψ → ψ < 1 → ∀ T : ℝ, 1 < T → ∀ z : Zeta23.zetaZeroConfig.carrier,
    D.S0 ψ T z + D.Sc 0 ψ T z = 1 + D.Fval ψ T z + D.Rval 0 ψ T z ∧
    D.Sc 1 ψ T z = 1 / 2 + D.Fval ψ T z + D.Rval 1 ψ T z ∧
    D.Sc 2 ψ T z = D.Fval ψ T z + D.Rval 2 ψ T z

def DeltaMat (θ ψ : ℝ) : Matrix (Fin D.K) (Fin D.N) ℝ :=
  Matrix.of fun i a => Delta (D.taper i) θ ψ (lpKern D.L (D.v a))

def DMat (θ : ℝ) : Matrix (Fin D.K) (Fin D.K) ℝ := Matrix.of fun i l => Dgram (D.taper i) (D.taper l) θ

def sigma (ψ : ℝ) : ℝ :=
  ∑ i, D.sF i * pairing ((monoWord D.L (D.MF i).1).kern.dilate ψ) ((monoWord D.L (D.MF i).2).kern.dilate ψ)

def epsR (ψ : ℝ) : ℝ :=
  ∑ c, ∑ k, |D.e c k| * Real.sqrt ((D.U c k).meanSq D.L ψ * (D.V c k).meanSq D.L ψ)

def gramNorm : ℝ := Real.sqrt (∑ j, ∑ k, ‖∫ z, (D.W j).g z * star ((D.W k).g z)‖ ^ 2)

def bfun (θ ψ : ℝ) : ℝ :=
  Matrix.trace (D.Z0 * ((D.DeltaMat θ ψ)ᵀ * (D.DMat θ)⁻¹ * D.DeltaMat θ ψ)) - D.sigma ψ - D.epsR ψ -
    (ψ⁻¹ - 1) * D.gramNorm * ∑ c, (D.H c).trace * ∑ i, locMeanSq D.L (D.x c i) ψ

def bound : ℝ := D.bfun (1 / 2) 1

end DualData

theorem classInd_zero_or_one (c : Fin 3) (m : ℕ) : classInd c m = 0 ∨ classInd c m = 1 := by
  fin_cases c <;> simp only [classInd] <;> split_ifs <;> simp

theorem classInd_nonneg (c : Fin 3) (m : ℕ) : 0 ≤ classInd c m := by
  rcases classInd_zero_or_one c m with h | h <;> rw [h] <;> norm_num

theorem classInd_le_one (c : Fin 3) (m : ℕ) : classInd c m ≤ 1 := by
  rcases classInd_zero_or_one c m with h | h <;> rw [h] <;> norm_num

namespace SPoly

variable {nL : ℕ} (L : Fin nL → Letter)

theorem wordEval_add (ψ T : ℝ) (s : ℂ) (m m' : Fin nL →₀ ℕ) :
    wordEval L ψ T s (m + m') = wordEval L ψ T s m * wordEval L ψ T s m' := by
  simp only [wordEval, monoWord_add, Word.eval_add]

theorem norm_eval_sq (U : SPoly nL) (ψ T : ℝ) (s : ℂ) :
    ‖U.eval L ψ T s‖ ^ 2 = ∑ i, ∑ j, U.c i * U.c j *
      (wordEval L ψ T s (U.A i + U.B j) * star (wordEval L ψ T s (U.A j + U.B i))).re := by
  rw [← re_mul_star_self, eval, star_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wordEval_add, wordEval_add]
  have : (U.c i : ℂ) * wordEval L ψ T s (U.A i) * star (wordEval L ψ T s (U.B i)) *
      star ((U.c j : ℂ) * wordEval L ψ T s (U.A j) * star (wordEval L ψ T s (U.B j))) =
      ((U.c i * U.c j : ℝ) : ℂ) * (wordEval L ψ T s (U.A i) * wordEval L ψ T s (U.B j) *
        star (wordEval L ψ T s (U.A j) * wordEval L ψ T s (U.B i))) := by
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    push_cast
    ring
  rw [this, Complex.re_ofReal_mul]

theorem mean_sq (I : Inputs) (w : TMA.HeightWeight) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (hL : ∀ i, (L i).Regular) (U : SPoly nL) (hU : U.Short L) :
    MomentLimit w (fun T z => ‖U.eval L ψ T z‖ ^ 2) (U.meanSq L ψ) := by
  refine MomentLimit.congr (fun T z => (norm_eval_sq L U ψ T z).symm) ?_
  refine MomentLimit.sum _ fun i _ => MomentLimit.sum _ fun j _ => MomentLimit.const_mul _ ?_
  refine I.word_mean w hψ hψ1 _ _ (monoWord_regular L hL _) (monoWord_regular L hL _) ?_ ?_
  · rw [monoWord_len, monoLen_add]; exact hU i j
  · rw [monoWord_len, monoLen_add]; exact hU j i

end SPoly

theorem Loc.norm_eval_sq {nL : ℕ} (L : Fin nL → Letter) (x : Loc nL) (ψ T : ℝ) (s : ℂ) :
    ‖x.eval L ψ T s‖ ^ 2 = (lpEval L ψ T s x.p * star (lpEval L ψ T s x.p)).re := by
  rw [re_mul_star_self]
  unfold Loc.eval
  split <;> simp [norm_star]

theorem star_integral_mul_star (a b : ℝ → ℂ) :
    star (∫ z, a z * star (b z)) = ∫ z, b z * star (a z) := by
  rw [Complex.star_def, ← integral_conj]
  congr 1
  funext z
  simp [Complex.star_def, mul_comm]

theorem locForm_eq_locFormQ {ν : ℕ} (W : Fin ν → Window) (ψ T : ℝ) (μ : ℕ) {ι : Type*} [Fintype ι]
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (x : ι → ℂ) (s : ℂ) :
    locForm W ψ T μ H x s = locFormQ W ψ T μ H x s +
      (ψ⁻¹ - 1) * ∑ p, ∑ q, H p q *
        ((∫ z, (W p.1).g z * star ((W q.1).g z)) * x p.2 * star (x q.2)).re := by
  unfold locForm locFormQ
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hentry : (Mo W ψ T s - (μ : ℂ) • ccStar W) p.1 q.1 =
      (-Qwin W ψ T p.1 q.1 s - star (Qwin W ψ T q.1 p.1 s) - (μ : ℂ) * (cvec W p.1 * star (cvec W q.1))) +
        (((ψ⁻¹ - 1 : ℝ)) : ℂ) * ∫ z, (W p.1).g z * star ((W q.1).g z) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Mo, Matrix.of_apply, Gmat, phiW, ccStar,
      Matrix.vecMulVec_apply, Qwin, star_sub, star_mul', zero_div, sub_zero, Pi.star_apply, smul_eq_mul,
      star_integral_mul_star]
    have h12 : star (1 / 2 : ℂ) = 1 / 2 := by
      rw [Complex.star_def, map_div₀, map_one, map_ofNat]
    rw [h12]
    push_cast
    ring
  rw [hentry]
  have : ((-Qwin W ψ T p.1 q.1 s - star (Qwin W ψ T q.1 p.1 s) - (μ : ℂ) * (cvec W p.1 * star (cvec W q.1))) +
      (((ψ⁻¹ - 1 : ℝ)) : ℂ) * ∫ z, (W p.1).g z * star ((W q.1).g z)) * x p.2 * star (x q.2) =
      (-Qwin W ψ T p.1 q.1 s - star (Qwin W ψ T q.1 p.1 s) - (μ : ℂ) * (cvec W p.1 * star (cvec W q.1))) *
        x p.2 * star (x q.2) +
      (((ψ⁻¹ - 1 : ℝ)) : ℂ) * ((∫ z, (W p.1).g z * star ((W q.1).g z)) * x p.2 * star (x q.2)) := by ring
  rw [this, Complex.add_re, Complex.re_ofReal_mul]
  ring

namespace DualData

variable (D : DualData)

def gram (j k : Fin D.ν) : ℂ := ∫ z, (D.W j).g z * star ((D.W k).g z)

theorem gramNorm_nonneg : 0 ≤ D.gramNorm := Real.sqrt_nonneg _

theorem gram_term_le {ι : Type*} [Fintype ι] {H : Matrix (Fin D.ν × ι) (Fin D.ν × ι) ℝ} (hH : H.PosSemidef)
    (x : ι → ℂ) :
    ∑ p, ∑ q, H p q * (D.gram p.1 q.1 * x p.2 * star (x q.2)).re ≤
      D.gramNorm * (H.trace * ∑ i, ‖x i‖ ^ 2) := by
  have h1 := psd_inner_le_frob_trace hH (fun p q => (D.gram p.1 q.1 * x p.2 * star (x q.2)).re)
  have h2 := frob_kron_le D.gram x
  have htr := hH.trace_nonneg
  have hx : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h3 : Real.sqrt (∑ p : Fin D.ν × ι, ∑ q : Fin D.ν × ι, ((D.gram p.1 q.1 * x p.2 * star (x q.2)).re) ^ 2) ≤
      D.gramNorm * ∑ i, ‖x i‖ ^ 2 := by
    calc _ ≤ Real.sqrt ((∑ j, ∑ k, ‖D.gram j k‖ ^ 2) * (∑ i, ‖x i‖ ^ 2) ^ 2) := Real.sqrt_le_sqrt h2
      _ = _ := by rw [Real.sqrt_mul (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _),
          Real.sqrt_sq hx]; rfl
  calc _ ≤ _ := h1
    _ ≤ D.gramNorm * (∑ i, ‖x i‖ ^ 2) * H.trace := mul_le_mul_of_nonneg_right h3 htr
    _ = _ := by ring

def det (θ T : ℝ) (s : ℂ) (i : Fin D.K) : ℂ := detector (D.taper i) θ T s

def vval (ψ T : ℝ) (s : ℂ) (a : Fin D.N) : ℂ := lpEval D.L ψ T s (D.v a)

def Bmat (θ ψ : ℝ) : Matrix (Fin D.K) (Fin D.N) ℝ := (D.DMat θ)⁻¹ * D.DeltaMat θ ψ

def G1 (θ ψ T : ℝ) (s : ℂ) : ℝ :=
  2 * (∑ x, ∑ y, D.Z0 x y * ∑ i, D.Bmat θ ψ i x * (D.det θ T s i * star (D.vval ψ T s y)).re) -
    ∑ x, ∑ y, D.Z0 x y * ∑ i, ∑ l, D.Bmat θ ψ i x * D.Bmat θ ψ l y * (D.det θ T s i * star (D.det θ T s l)).re

def G2 (c : Fin 3) (ψ T : ℝ) (s : ℂ) : ℝ :=
  classInd c (Zeta23.zeroMult s) * locForm D.W ψ T (classMu c) (D.H c) (fun i => (D.x c i).eval D.L ψ T s) s

def xsq (c : Fin 3) (ψ T : ℝ) (s : ℂ) : ℝ := ∑ i, ‖(D.x c i).eval D.L ψ T s‖ ^ 2

def UV (c : Fin 3) (k : Fin (D.nR c)) (ψ T : ℝ) (s : ℂ) : ℝ :=
  ‖(D.U c k).eval D.L ψ T s‖ * ‖(D.V c k).eval D.L ψ T s‖

def lower (θ ψ T : ℝ) (s : ℂ) : ℝ :=
  D.G1 θ ψ T s + ∑ c, D.G2 c ψ T s - (ψ⁻¹ - 1) * D.gramNorm * ∑ c, (D.H c).trace * D.xsq c ψ T s -
    D.Fval ψ T s - ∑ c, ∑ k, |D.e c k| * D.UV c k ψ T s

theorem DMat_transpose (θ : ℝ) : (D.DMat θ)ᵀ = D.DMat θ := by
  ext i l
  simp only [Matrix.transpose_apply, DMat, Matrix.of_apply, Dgram]
  congr 1
  · ring
  · congr 1
    rw [mul_comm (Polynomial.eval 1 (D.taper l))]
    congr 2
    exact intervalIntegral.integral_congr fun x _ => by ring

theorem DMat_isUnit_det (hD : D.WellFormed) {θ : ℝ} (hθ : 0 < θ) : IsUnit (D.DMat θ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (Dgram_posDef D.taper hD.taper0 hD.taperInd hθ).isUnit

theorem lower_le (hD : D.WellFormed) (hid : D.Identities) {θ ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) {T : ℝ}
    (hT : 1 < T) (z : Zc) : D.lower θ ψ T z ≤ 1 / (Zeta23.zeroMult z : ℝ) := by
  set m := Zeta23.zeroMult z with hmdef
  have hm : 1 ≤ m := one_le_zeroMult z
  set κG := (ψ⁻¹ - 1) * D.gramNorm
  have hκG : 0 ≤ κG := mul_nonneg (by rw [sub_nonneg, one_le_inv₀ hψ]; exact hψ1.le) D.gramNorm_nonneg
  have hxsq : ∀ c, 0 ≤ D.xsq c ψ T z := fun c => Finset.sum_nonneg fun i _ => sq_nonneg _
  have htr : ∀ c, 0 ≤ (D.H c).trace := fun c => (hD.Hpsd c).trace_nonneg

  set ee : Fin 3 → ℝ := fun c => κG * ((D.H c).trace * D.xsq c ψ T z) -
    locForm D.W ψ T (classMu c) (D.H c) (fun i => (D.x c i).eval D.L ψ T z) z
  have hS : ∀ c, classInd c m = 1 → -ee c ≤ D.Sc c ψ T z := by
    intro c _
    have hu := psd_re_form_nonneg (hD.Zupsd c) (fun i => D.u c i ψ T z)
    have hE := D.gram_term_le (hD.Hpsd c) (fun i => (D.x c i).eval D.L ψ T z)
    have hl := locForm_eq_locFormQ D.W ψ T (classMu c) (D.H c) (fun i => (D.x c i).eval D.L ψ T z) z
    have hmul := mul_le_mul_of_nonneg_left hE (show 0 ≤ ψ⁻¹ - 1 by
      rw [sub_nonneg, one_le_inv₀ hψ]; exact hψ1.le)
    simp only [ee, Sc, κG, xsq]
    unfold gram at hmul
    nlinarith
  have hpt := cert_pointwise hm (D.S0 ψ T z) (D.Fval ψ T z) (fun c => D.Sc c ψ T z)
    (fun c => D.Rval c ψ T z) ee hS (hid ψ hψ hψ1 T hT z)

  have hc : D.G1 θ ψ T z ≤ classInd 0 m * D.S0 ψ T z := by
    by_cases h1 : m = 1
    · have : classInd 0 m = 1 := by simp [classInd, h1]
      rw [this, one_mul]
      exact psd_completed_square hD.Z0psd (D.vval ψ T z) (D.det θ T z) (D.Bmat θ ψ)
    · have : classInd 0 m = 0 := by simp [classInd, h1]
      rw [this, zero_mul]
      have hd : ∀ i, D.det θ T z i = 0 := by
        intro i
        simp only [det, detector, BHB.Red.deriv_zeta_eq_zero_of_mult_ne_one z h1, zero_mul, zero_div]
      simp [G1, hd]

  have he : ∀ c, classInd c m * D.Rval c ψ T z ≤ ∑ k, |D.e c k| * D.UV c k ψ T z := by
    intro c
    have h0 := classInd_nonneg c m
    have h1 := classInd_le_one c m
    have hR : |D.Rval c ψ T z| ≤ ∑ k, |D.e c k| * D.UV c k ψ T z := by
      unfold Rval UV
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_star]
    calc classInd c m * D.Rval c ψ T z ≤ classInd c m * |D.Rval c ψ T z| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) h0
      _ ≤ 1 * |D.Rval c ψ T z| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hR

  have hee : ∀ c, classInd c m * ee c ≤ κG * ((D.H c).trace * D.xsq c ψ T z) - D.G2 c ψ T z := by
    intro c
    have h1 := classInd_le_one c m
    have hpos : 0 ≤ κG * ((D.H c).trace * D.xsq c ψ T z) := mul_nonneg hκG (mul_nonneg (htr c) (hxsq c))
    simp only [ee, G2, mul_sub]
    rw [← hmdef]
    nlinarith [classInd_nonneg c m]
  simp only [Fin.sum_univ_three] at hpt he hee ⊢
  unfold lower
  simp only [Fin.sum_univ_three, Finset.mul_sum, mul_add]
  have he0 := he 0; have he1 := he 1; have he2 := he 2
  have hee0 := hee 0; have hee1 := hee 1; have hee2 := hee 2
  linarith

theorem G1_mean (I : Inputs) (hD : D.WellFormed) {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ)
    (hψ1 : ψ < 1) (w : BHB.Weight) :
    MomentLimit w.toHeightWeight (D.G1 θ ψ)
      (2 * (∑ x, ∑ y, D.Z0 x y * ∑ i, D.Bmat θ ψ i x * D.DeltaMat θ ψ i y) -
        ∑ x, ∑ y, D.Z0 x y * ∑ i, ∑ l, D.Bmat θ ψ i x * D.Bmat θ ψ l y * D.DMat θ i l) := by
  refine MomentLimit.sub (MomentLimit.const_mul 2 ?_) ?_
  · refine MomentLimit.sum _ fun x _ => MomentLimit.sum _ fun y _ => MomentLimit.const_mul _ ?_
    refine MomentLimit.sum _ fun i _ => MomentLimit.const_mul _ ?_
    exact poly_mixed D.L I w (D.taper i) (hD.taper0 i) hθ hθ' hψ hψ1 hD.letters (D.v y) (hD.vlen y)
  · refine MomentLimit.sum _ fun x _ => MomentLimit.sum _ fun y _ => MomentLimit.const_mul _ ?_
    refine MomentLimit.sum _ fun i _ => MomentLimit.sum _ fun l _ => MomentLimit.const_mul _ ?_
    exact I.detector_gram w (D.taper i) (D.taper l) (hD.taper0 i) (hD.taper0 l) hθ hθ'

theorem xsq_mean (I : Inputs) (hD : D.WellFormed) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) (w : TMA.HeightWeight)
    (c : Fin 3) : MomentLimit w (D.xsq c ψ) (∑ i, locMeanSq D.L (D.x c i) ψ) := by
  refine MomentLimit.congr (fun T z => ?_) (MomentLimit.sum _ fun i _ =>
    poly_mean D.L I w hψ hψ1 hD.letters (D.x c i).p (D.x c i).p (hD.xlen c i) (hD.xlen c i))
  simp only [xsq, Loc.norm_eval_sq]

theorem F_mean (I : Inputs) (hD : D.WellFormed) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) (w : TMA.HeightWeight) :
    MomentLimit w (D.Fval ψ) (D.sigma ψ) := by
  refine MomentLimit.sum _ fun i _ => MomentLimit.const_mul _ ?_
  refine I.word_mean w hψ hψ1 _ _ (monoWord_regular D.L hD.letters _) (monoWord_regular D.L hD.letters _) ?_ ?_
  · rw [monoWord_len]; exact (hD.Flen i).1
  · rw [monoWord_len]; exact (hD.Flen i).2

theorem UV_avg_le {w : TMA.HeightWeight} {f g : ℝ → ℂ → ℝ} {T : ℝ} (hT : 1 < T)
    (hf : Smb w (fun T z => f T z ^ 2) T) (hg : Smb w (fun T z => g T z ^ 2) T) :
    Smb w (fun T z => |f T z * g T z|) T ∧
      avg w (fun T z => |f T z * g T z|) T ≤
        Real.sqrt (avg w (fun T z => f T z ^ 2) T * avg w (fun T z => g T z ^ 2) T) := by
  have hD := dsc_pos hT
  obtain ⟨hs, hle⟩ := tsum_weighted_cs (fun z : Zc => cw_nonneg w T z) hf hg
  refine ⟨hs, ?_⟩
  unfold avg
  rw [div_mul_div_comm, Real.sqrt_div' _ (by positivity), Real.sqrt_mul_self hD.le]
  exact div_le_div_of_nonneg_right hle hD.le

theorem main_estimate (I : Inputs) (hD : D.WellFormed) (hid : D.Identities) {θ ψ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1) (w : BHB.Weight) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop,
      w.kap1 * D.bfun θ ψ - η ≤ avg w.toHeightWeight (fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) T := by
  set W := w.toHeightWeight with hW
  have hL := hD.letters
  have hG1 := D.G1_mean I hD hθ hθ' hψ hψ1 w
  have hG2 : ∀ c, MomentNonneg W (D.G2 c ψ) := fun c =>
    I.loc W D.W hψ hψ1 D.L hL (Fin (D.nx c)) (D.x c) (hD.xlen c) (D.H c) (hD.Hpsd c) (classMu c)
      (classInd c) (fun m => ⟨classInd_nonneg c m, classInd_le_one c m⟩) (fun m hm => classInd_eq_zero_of_lt hm)
  have hx := D.xsq_mean I hD hψ hψ1 W
  have hF := D.F_mean I hD hψ hψ1 W
  have hU : ∀ c k, MomentLimit W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) ((D.U c k).meanSq D.L ψ) :=
    fun c k => SPoly.mean_sq D.L I W hψ hψ1 hL _ (hD.Ushort c k)
  have hV : ∀ c k, MomentLimit W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) ((D.V c k).meanSq D.L ψ) :=
    fun c k => SPoly.mean_sq D.L I W hψ hψ1 hL _ (hD.Vshort c k)
  have hmass := I.mass W

  set κG := (ψ⁻¹ - 1) * D.gramNorm
  set Lf : ℝ → ℝ := fun T => avg W (D.G1 θ ψ) T - κG * ∑ c, (D.H c).trace * avg W (D.xsq c ψ) T -
    avg W (D.Fval ψ) T - ∑ c, ∑ k, |D.e c k| *
      Real.sqrt (avg W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) T *
        avg W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) T)
  have hLf : Tendsto Lf atTop (𝓝 (W.kap1 * D.bfun θ ψ)) := by
    have t1 := hG1.tendsto
    have t2 : Tendsto (fun T => κG * ∑ c, (D.H c).trace * avg W (D.xsq c ψ) T) atTop
        (𝓝 (κG * ∑ c, (D.H c).trace * (W.kap1 * ∑ i, locMeanSq D.L (D.x c i) ψ))) :=
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun c _ => tendsto_const_nhds.mul (hx c).tendsto)
    have t3 := hF.tendsto
    have t4 : Tendsto (fun T => ∑ c, ∑ k, |D.e c k| *
        Real.sqrt (avg W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) T *
          avg W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) T)) atTop
        (𝓝 (∑ c, ∑ k, |D.e c k| * Real.sqrt (W.kap1 * (D.U c k).meanSq D.L ψ *
          (W.kap1 * (D.V c k).meanSq D.L ψ)))) :=
      tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun k _ =>
        tendsto_const_nhds.mul (((hU c k).tendsto.mul (hV c k).tendsto).sqrt)
    have h := ((t1.sub t2).sub t3).sub t4
    have hk := kap1_pos W
    have hsq : ∀ c k, Real.sqrt (W.kap1 * (D.U c k).meanSq D.L ψ * (W.kap1 * (D.V c k).meanSq D.L ψ)) =
        W.kap1 * Real.sqrt ((D.U c k).meanSq D.L ψ * (D.V c k).meanSq D.L ψ) := by
      intro c k
      rw [show W.kap1 * (D.U c k).meanSq D.L ψ * (W.kap1 * (D.V c k).meanSq D.L ψ) =
        W.kap1 ^ 2 * ((D.U c k).meanSq D.L ψ * (D.V c k).meanSq D.L ψ) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le]
    have htrace := trace_form_eq D.Z0 (D.DeltaMat θ ψ) (D.DMat θ) (D.DMat_isUnit_det hD hθ)
      (D.DMat_transpose θ)
    have hval : W.kap1 * D.bfun θ ψ =
        W.kap1 * (2 * (∑ x, ∑ y, D.Z0 x y * ∑ i, D.Bmat θ ψ i x * D.DeltaMat θ ψ i y) -
          ∑ x, ∑ y, D.Z0 x y * ∑ i, ∑ l, D.Bmat θ ψ i x * D.Bmat θ ψ l y * D.DMat θ i l) -
        κG * ∑ c, (D.H c).trace * (W.kap1 * ∑ i, locMeanSq D.L (D.x c i) ψ) -
        W.kap1 * D.sigma ψ -
        ∑ c, ∑ k, |D.e c k| * Real.sqrt (W.kap1 * (D.U c k).meanSq D.L ψ *
          (W.kap1 * (D.V c k).meanSq D.L ψ)) := by
      have r1 : ∑ c, (D.H c).trace * (W.kap1 * ∑ i, locMeanSq D.L (D.x c i) ψ) =
          W.kap1 * ∑ c, (D.H c).trace * ∑ i, locMeanSq D.L (D.x c i) ψ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      have r2 : ∑ c, ∑ k, |D.e c k| * (W.kap1 *
          Real.sqrt ((D.U c k).meanSq D.L ψ * (D.V c k).meanSq D.L ψ)) =
          W.kap1 * ∑ c, ∑ k, |D.e c k| * Real.sqrt ((D.U c k).meanSq D.L ψ * (D.V c k).meanSq D.L ψ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp only [hsq]
      rw [r1, r2]
      unfold bfun epsR
      rw [Bmat, htrace]
      simp only [κG]
      ring
    rw [hval]
    exact h

  have hsmb1 : ∀ᶠ T : ℝ in atTop, Smb W (fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) T := by
    filter_upwards [hmass.eventually_summable] with T hT
    refine Summable.of_nonneg_of_le (fun z => mul_nonneg (cw_nonneg W T z) (by positivity))
      (fun z => ?_) (by simpa using hT)
    have h1 : (1 : ℝ) ≤ Zeta23.zeroMult z := by exact_mod_cast one_le_zeroMult z
    calc TMA.cw W.h T z * (1 / (Zeta23.zeroMult z : ℝ)) ≤ TMA.cw W.h T z * 1 :=
          mul_le_mul_of_nonneg_left (by rw [div_le_one (by linarith)]; exact h1) (cw_nonneg W T z)
      _ = TMA.cw W.h T z := mul_one _
  have hG2ev : ∀ c, ∀ᶠ T : ℝ in atTop, Smb W (D.G2 c ψ) T ∧ -(η / 6) ≤ avg W (D.G2 c ψ) T := fun c =>
    ((hG2 c).eventually_summable).and ((hG2 c).eventually_ge (by positivity))
  have hUVev : ∀ c k, ∀ᶠ T : ℝ in atTop,
      Smb W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) T ∧
        Smb W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) T := fun c k =>
    ((hU c k).eventually_summable).and ((hV c k).eventually_summable)
  have hUVall : ∀ᶠ T : ℝ in atTop, ∀ c k,
      Smb W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) T ∧
        Smb W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) T := by
    exact eventually_all.mpr fun c => eventually_all.mpr (hUVev c)
  have hxall : ∀ᶠ T : ℝ in atTop, ∀ c, Smb W (D.xsq c ψ) T :=
    eventually_all.mpr fun c => (hx c).eventually_summable
  filter_upwards [hLf.eventually (lt_mem_nhds (show W.kap1 * D.bfun θ ψ - η / 2 < W.kap1 * D.bfun θ ψ by
      linarith)), hG2ev 0, hG2ev 1, hG2ev 2, hUVall, hxall, hG1.eventually_summable, hF.eventually_summable,
      hsmb1, eventually_gt_atTop (1 : ℝ)]
    with T hLT h0 h1 h2 hUVT hxT hG1T' hFT' hsT hT
  have hG1T : Smb W (D.G1 θ ψ) T := hG1T'
  have hFT : Smb W (D.Fval ψ) T := hFT'

  have hUVs : ∀ c k, Smb W (D.UV c k ψ) T ∧ avg W (D.UV c k ψ) T ≤
      Real.sqrt (avg W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) T *
        avg W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) T) := by
    intro c k
    have := UV_avg_le (f := fun T z => ‖(D.U c k).eval D.L ψ T z‖) (g := fun T z => ‖(D.V c k).eval D.L ψ T z‖)
      hT (hUVT c k).1 (hUVT c k).2
    have e : (fun T z => |‖(D.U c k).eval D.L ψ T z‖ * ‖(D.V c k).eval D.L ψ T z‖|) = D.UV c k ψ := by
      funext T z; unfold UV; exact abs_of_nonneg (by positivity)
    rw [e] at this
    exact this
  have hG2s : Smb W (fun T z => ∑ c, D.G2 c ψ T z) T :=
    Smb.sum _ fun c _ => by fin_cases c; exacts [h0.1, h1.1, h2.1]
  have hxs : Smb W (fun T z => κG * ∑ c, (D.H c).trace * D.xsq c ψ T z) T :=
    Smb.const_mul _ (Smb.sum _ fun c _ => Smb.const_mul _ (hxT c))
  have hUVsum : Smb W (fun T z => ∑ c, ∑ k, |D.e c k| * D.UV c k ψ T z) T :=
    Smb.sum _ fun c _ => Smb.sum _ fun k _ => Smb.const_mul _ (hUVs c k).1
  have hlow : Smb W (D.lower θ ψ) T :=
    Smb.sub (Smb.sub (Smb.sub (Smb.add hG1T hG2s) hxs) hFT) hUVsum

  have hmono := avg_mono hT hlow hsT (fun z => D.lower_le hD hid hψ hψ1 hT z)
  have hsplit : avg W (D.lower θ ψ) T = avg W (D.G1 θ ψ) T + ∑ c, avg W (D.G2 c ψ) T -
      κG * ∑ c, (D.H c).trace * avg W (D.xsq c ψ) T - avg W (D.Fval ψ) T -
      ∑ c, ∑ k, |D.e c k| * avg W (D.UV c k ψ) T := by
    have e1 : avg W (D.lower θ ψ) T = avg W (fun T z => D.G1 θ ψ T z + ∑ c, D.G2 c ψ T z -
        κG * ∑ c, (D.H c).trace * D.xsq c ψ T z - D.Fval ψ T z - ∑ c, ∑ k, |D.e c k| * D.UV c k ψ T z) T := rfl
    rw [e1, avg_sub (Smb.sub (Smb.sub (Smb.add hG1T hG2s) hxs) hFT) hUVsum,
      avg_sub (Smb.sub (Smb.add hG1T hG2s) hxs) hFT,
      avg_sub (Smb.add hG1T hG2s) hxs, avg_add hG1T hG2s, avg_const_mul,
      avg_sum _ (fun c _ => by fin_cases c; exacts [h0.1, h1.1, h2.1]),
      avg_sum _ (fun c _ => Smb.const_mul _ (hxT c)),
      avg_sum _ (fun c _ => Smb.sum _ fun k _ => Smb.const_mul _ (hUVs c k).1)]
    have r3 : ∀ c, avg W (fun T z => ∑ k, |D.e c k| * D.UV c k ψ T z) T =
        ∑ k, |D.e c k| * avg W (D.UV c k ψ) T := fun c => by
      rw [avg_sum _ (fun k _ => Smb.const_mul _ (hUVs c k).1)]
      simp only [avg_const_mul]
    simp only [avg_const_mul, r3]
  have hUVle : ∑ c, ∑ k, |D.e c k| * avg W (D.UV c k ψ) T ≤ ∑ c, ∑ k, |D.e c k| *
      Real.sqrt (avg W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) T *
        avg W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) T) :=
    Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hUVs c k).2 (abs_nonneg _)
  have hLT' : W.kap1 * D.bfun θ ψ - η / 2 < Lf T := hLT
  simp only [Lf] at hLT'
  rw [hsplit] at hmono
  simp only [Fin.sum_univ_three] at hmono hLT' hUVle ⊢
  have := h0.2; have := h1.2; have := h2.2
  show w.kap1 * D.bfun θ ψ - η ≤ _
  have hk : w.kap1 = W.kap1 := rfl
  rw [hk]
  linarith

end DualData

theorem avg_one_sub_inv {w : TMA.HeightWeight} {T : ℝ} (h1 : Smb w (fun _ _ => 1) T)
    (h2 : Smb w (fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) T) :
    avg w (fun _ z => 1 - 1 / (Zeta23.zeroMult z : ℝ)) T =
      avg w (fun _ _ => 1) T - avg w (fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) T :=
  avg_sub (f := fun _ _ => 1) (g := fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) h1 h2

theorem bfun_continuous (D : DualData) (hD : D.WellFormed) :
    ContinuousWithinAt (fun q : ℝ × ℝ => D.bfun q.1 q.2) (Set.Ioc 0 (1 / 2) ×ˢ Set.Ioc 0 1) (1 / 2, 1) := by
  refine ContinuousAt.continuousWithinAt ?_
  have hθ : (0 : ℝ) < 1 / 2 := by norm_num
  have hψ : (0 : ℝ) < 1 := one_pos

  have hW : ∀ m : Fin D.nL →₀ ℕ, (monoWord D.L m).kern.Regular := fun m =>
    Word.kern_regular fun x hx => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
      exact hD.letters i

  have hpair : ∀ A C : Kern, A.Regular → C.Regular →
      ContinuousAt (fun q : ℝ × ℝ => pairing (A.dilate q.2) (C.dilate q.2)) (1 / 2, 1) := fun A C hA hC =>
    ContinuousAt.comp (g := fun ψ => pairing (A.dilate ψ) (C.dilate ψ)) (f := Prod.snd)
      (pairing_dilate_continuousAt hA hC hψ) continuous_snd.continuousAt

  have hDelta : ContinuousAt (fun q : ℝ × ℝ => D.DeltaMat q.1 q.2) (1 / 2, 1) :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun a =>
      Delta_continuousAt (hD.taper0 i) (lpKern_regular D.L hD.letters (D.v a)) hθ hψ
  have hDM : ContinuousAt (fun q : ℝ × ℝ => D.DMat q.1) (1 / 2, 1) :=
    ContinuousAt.comp (g := fun θ => D.DMat θ) (f := Prod.fst)
      (continuousAt_pi.2 fun i => continuousAt_pi.2 fun l => Dgram_continuousAt _ _ hθ.ne')
      continuous_fst.continuousAt
  have hunit : IsUnit (D.DMat (1 / 2)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Dgram_posDef D.taper hD.taper0 hD.taperInd hθ).isUnit
  have hinv : ContinuousAt (fun q : ℝ × ℝ => (D.DMat q.1)⁻¹) (1 / 2, 1) :=
    continuousAt_matrix_inv_of_isUnit hDM hunit
  have hΦ : Continuous fun p : Matrix (Fin D.K) (Fin D.N) ℝ × Matrix (Fin D.K) (Fin D.K) ℝ =>
      Matrix.trace (D.Z0 * (p.1ᵀ * p.2 * p.1)) :=
    (continuous_const.matrix_mul
      ((continuous_fst.matrix_transpose.matrix_mul continuous_snd).matrix_mul continuous_fst)).matrix_trace
  have htr : ContinuousAt (fun q : ℝ × ℝ =>
      Matrix.trace (D.Z0 * ((D.DeltaMat q.1 q.2)ᵀ * (D.DMat q.1)⁻¹ * D.DeltaMat q.1 q.2))) (1 / 2, 1) :=
    ContinuousAt.comp (f := fun q : ℝ × ℝ => (D.DeltaMat q.1 q.2, (D.DMat q.1)⁻¹)) hΦ.continuousAt
      (hDelta.prodMk hinv)

  have hsig : ContinuousAt (fun q : ℝ × ℝ => D.sigma q.2) (1 / 2, 1) :=
    tendsto_finsetSum _ fun i _ => continuousAt_const.mul (hpair _ _ (hW _) (hW _))
  have hmean : ∀ U : SPoly D.nL, ContinuousAt (fun q : ℝ × ℝ => U.meanSq D.L q.2) (1 / 2, 1) := fun U =>
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      continuousAt_const.mul (hpair _ _ (hW _) (hW _))
  have heps : ContinuousAt (fun q : ℝ × ℝ => D.epsR q.2) (1 / 2, 1) :=
    tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun k _ => continuousAt_const.mul
      (Real.continuous_sqrt.continuousAt.comp ((hmean _).mul (hmean _)))
  have hinvψ : ContinuousAt (fun q : ℝ × ℝ => q.2⁻¹) (1 / 2, 1) :=
    ContinuousAt.comp (g := fun ψ : ℝ => ψ⁻¹) (f := Prod.snd) (continuousAt_inv₀ one_ne_zero)
      continuous_snd.continuousAt
  have hloc : ContinuousAt (fun q : ℝ × ℝ =>
      (q.2⁻¹ - 1) * D.gramNorm * ∑ c, (D.H c).trace * ∑ i, locMeanSq D.L (D.x c i) q.2) (1 / 2, 1) :=
    ((hinvψ.sub continuousAt_const).mul continuousAt_const).mul
      (tendsto_finsetSum _ fun c _ => continuousAt_const.mul (tendsto_finsetSum _ fun i _ =>
        hpair _ _ (lpKern_regular D.L hD.letters _) (lpKern_regular D.L hD.letters _)))
  exact ((htr.sub hsig).sub heps).sub hloc

theorem cor63_fixed (I : Inputs) (D : DualData) (hD : D.WellFormed) (hid : D.Identities)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1) :
    DistinctBound (D.bfun θ ψ) := by
  intro η hη
  set b := D.bfun θ ψ
  set ε := η / (4 * (|1 - b| + 1)) with hεdef
  have hεpos : 0 < ε := by positivity
  obtain ⟨w, hw⟩ := I.weight ε hεpos
  refine ⟨w.toHeightWeight, ?_⟩
  have hk1 := kap1_ge_one w.toHeightWeight
  have hmass := I.mass w.toHeightWeight
  have hmain := D.main_estimate I hD hid hθ hθ' hψ hψ1 w (show 0 < η / 4 by positivity)
  have hmt := hmass.tendsto
  filter_upwards [hmain, hmt.eventually (gt_mem_nhds (show w.toHeightWeight.kap1 * 1 <
      w.toHeightWeight.kap1 * 1 + η / 4 by linarith)), hmass.eventually_summable, eventually_gt_atTop (1 : ℝ)]
    with T h1 h2 hs1 hT
  have hs2 : Smb w.toHeightWeight (fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) T := by
    refine Summable.of_nonneg_of_le (fun z => mul_nonneg (cw_nonneg _ T z) (by positivity))
      (fun z => ?_) (by simpa using hs1)
    have h1 : (1 : ℝ) ≤ Zeta23.zeroMult z := by exact_mod_cast one_le_zeroMult z
    calc TMA.cw w.h T z * (1 / (Zeta23.zeroMult z : ℝ)) ≤ TMA.cw w.h T z * 1 :=
          mul_le_mul_of_nonneg_left (by rw [div_le_one (by linarith)]; exact h1) (cw_nonneg _ T z)
      _ = TMA.cw w.h T z := mul_one _
  have hs1' : Smb w.toHeightWeight (fun _ _ => 1) T := hs1
  have hs : Smb w.toHeightWeight (fun _ z => 1 - 1 / (Zeta23.zeroMult z : ℝ)) T := Smb.sub hs1' hs2
  refine ⟨_, hs.hasSum, ?_⟩
  have hD := dsc_pos hT
  have e := avg_mul_dsc (w := w.toHeightWeight) (f := fun _ z => 1 - 1 / (Zeta23.zeroMult z : ℝ)) hT
  have e2 := avg_one_sub_inv (w := w.toHeightWeight) (T := T) hs1' hs2
  have hkb : w.kap1 * (1 - b) ≤ (1 - b) + η / 4 := by
    have ha : (w.kap1 - 1) * (1 - b) ≤ (w.kap1 - 1) * |1 - b| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
    have hb : (w.kap1 - 1) * |1 - b| ≤ ε * |1 - b| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hc : ε * |1 - b| ≤ η / 4 := by
      rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg (1 - b)]
    nlinarith
  have hfin : avg w.toHeightWeight (fun _ _ => 1) T - avg w.toHeightWeight
      (fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) T ≤ 1 - b + η := by
    have : w.kap1 = w.toHeightWeight.kap1 := rfl
    simp only [mul_one] at h2
    nlinarith
  calc _ = avg w.toHeightWeight (fun _ z => 1 - 1 / (Zeta23.zeroMult z : ℝ)) T * TMA.Dsc T := e.symm
    _ ≤ _ := by rw [e2]; exact mul_le_mul_of_nonneg_right hfin hD.le

theorem cor63 (I : Inputs) (D : DualData) (hD : D.WellFormed) (hid : D.Identities) :
    DistinctBound D.bound := by
  apply DistinctBound.of_lt
  intro κ' hκ'
  have hc := bfun_continuous D hD
  have hne : (𝓝[Set.Ioo 0 (1 / 2) ×ˢ Set.Ioo 0 1] ((1 : ℝ) / 2, (1 : ℝ))).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_prod_eq, closure_Ioo (by norm_num),
      closure_Ioo (by norm_num)]
    exact ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩
  have h1 : ∀ᶠ q in 𝓝[Set.Ioc 0 (1 / 2) ×ˢ Set.Ioc 0 1] ((1 : ℝ) / 2, (1 : ℝ)), κ' < D.bfun q.1 q.2 :=
    hc.eventually (lt_mem_nhds hκ')
  have hev : ∀ᶠ q in 𝓝[Set.Ioo 0 (1 / 2) ×ˢ Set.Ioo 0 1] ((1 : ℝ) / 2, (1 : ℝ)),
      κ' < D.bfun q.1 q.2 ∧ q ∈ Set.Ioo 0 (1 / 2) ×ˢ Set.Ioo 0 1 :=
    (h1.filter_mono (nhdsWithin_mono _ (Set.prod_mono Set.Ioo_subset_Ioc_self
      Set.Ioo_subset_Ioc_self))).and self_mem_nhdsWithin
  obtain ⟨q, hq, hq'⟩ := hev.exists
  exact (cor63_fixed I D hD hid hq'.1.1 hq'.1.2 hq'.2.1 hq'.2.2).mono hq.le

end Distinct67
end
end Src_Distinct67_Limit

section Src_Distinct67_WPE_Reduce

open MeasureTheory Filter
open scoped BigOperators Matrix

noncomputable section

namespace Distinct67

theorem pairing_one_one : pairing 1 1 = 1 := by
  unfold pairing
  rw [tsum_eq_single 0]
  · simp only [pairTerm, pairT1, pairT2, Kern.one_f, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, if_true, mul_one, one_ne_zero, if_false,
      zero_mul, add_zero, Nat.zero_add, integral_zero, sub_zero]
    have hIci : Set.Ici (0 : Fin 0 → ℝ) = Set.univ := Set.eq_univ_of_forall fun x => fun i => i.elim0
    rw [hIci, Measure.restrict_univ, integral_const, smul_eq_mul, mul_one]
    have : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => i.elim0) := by
      rw [MeasureTheory.volume_pi]
      exact Measure.pi_of_empty _ _
    simp [this]
  · intro r hr
    have h1 : ∀ u : Fin r → ℝ, pairT1 1 1 r u = 0 := fun u => by
      simp [pairT1, Kern.one_f, hr]
    have h2 : ∀ w : Fin (r + 1) → ℝ, pairT2 1 1 r w = 0 := fun w => by
      simp [pairT2, Kern.one_f, hr]
    simp only [pairTerm, h1, h2, integral_zero, sub_zero, mul_zero]

section Len

variable {nL : ℕ} (L : Fin nL → Letter)

theorem lpLenLE_zero (a : ℝ) : lpLenLE L 0 a := fun m hm => by simp at hm

theorem lpLenLE_one {a : ℝ} (ha : 0 ≤ a) : lpLenLE L 1 a := by
  intro m hm
  classical
  rw [MvPolynomial.support_one] at hm
  have : m = 0 := by simpa using hm
  rw [this, monoLen_zero]
  exact ha

theorem lpLenLE.add' {p q : MvPolynomial (Fin nL) ℝ} {a : ℝ} (hp : lpLenLE L p a) (hq : lpLenLE L q a) :
    lpLenLE L (p + q) a := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hp m h
  · exact hq m h

theorem lpLenLE.sum' {ι : Type*} (s : Finset ι) {p : ι → MvPolynomial (Fin nL) ℝ} {a : ℝ}
    (hp : ∀ i ∈ s, lpLenLE L (p i) a) : lpLenLE L (∑ i ∈ s, p i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lpLenLE_zero L a
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (hp b (Finset.mem_insert_self b s)).add' L (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))

theorem lpLenLE.smul {p : MvPolynomial (Fin nL) ℝ} {a : ℝ} (c : ℝ) (hp : lpLenLE L p a) :
    lpLenLE L (c • p) a := by
  intro m hm
  exact hp m (MvPolynomial.support_smul hm)

theorem lpLenLE.pow {p : MvPolynomial (Fin nL) ℝ} {a : ℝ} (ha : 0 ≤ a) (hp : lpLenLE L p a) (k : ℕ) :
    lpLenLE L (p ^ k) (k * a) := by
  induction k with
  | zero => simpa using lpLenLE_one L le_rfl
  | succ k ih =>
    rw [pow_succ]
    have := ih.mul L hp
    refine this.mono L (le_of_eq ?_)
    push_cast; ring

theorem lpLenLE.finsuppProd {ι : Type*} [DecidableEq ι] (G : ι →₀ ℕ) {p : ι → MvPolynomial (Fin nL) ℝ}
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hp : ∀ i, lpLenLE L (p i) (a i)) :
    lpLenLE L (G.prod fun i k => p i ^ k) (G.sum fun i k => k * a i) := by
  unfold Finsupp.prod Finsupp.sum
  induction G.support using Finset.induction_on with
  | empty => simpa using lpLenLE_one L le_rfl
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact ((hp b).pow L (ha b) (G b)).mul L ih

end Len

theorem sum_equivFin {α β : Type*} [AddCommMonoid β] (S : Finset α) (f : α → β) :
    ∑ i : Fin S.card, f (S.equivFin.symm i).1 = ∑ x ∈ S, f x := by
  rw [← Finset.sum_coe_sort S f]
  exact Fintype.sum_equiv S.equivFin.symm _ _ fun _ => rfl

namespace SPoly

variable {nL : ℕ} (L : Fin nL → Letter)

def ofProd (p q : MvPolynomial (Fin nL) ℝ) : SPoly nL where
  n := (p.support ×ˢ q.support).card
  c i := p.coeff ((p.support ×ˢ q.support).equivFin.symm i).1.1 *
    q.coeff ((p.support ×ˢ q.support).equivFin.symm i).1.2
  A i := ((p.support ×ˢ q.support).equivFin.symm i).1.1
  B i := ((p.support ×ˢ q.support).equivFin.symm i).1.2

theorem ofProd_eval (p q : MvPolynomial (Fin nL) ℝ) (ψ T : ℝ) (s : ℂ) :
    (ofProd p q).eval L ψ T s = lpEval L ψ T s p * star (lpEval L ψ T s q) := by
  unfold eval ofProd
  simp only
  rw [sum_equivFin (p.support ×ˢ q.support) (fun x => ((p.coeff x.1 *
    q.coeff x.2 : ℝ) : ℂ) * wordEval L ψ T s x.1 * star (wordEval L ψ T s x.2)),
    Finset.sum_product, lpEval_eq_sum, lpEval_eq_sum, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
  rw [star_ofReal_mul]
  unfold wordEval
  push_cast
  ring

theorem ofProd_short {p q : MvPolynomial (Fin nL) ℝ} {a b : ℝ} (hp : lpLenLE L p a) (hq : lpLenLE L q b)
    (hab : a + b ≤ 1) : (ofProd p q).Short L := by
  intro i j
  have hi := ((p.support ×ˢ q.support).equivFin.symm i).2
  have hj := ((p.support ×ˢ q.support).equivFin.symm j).2
  rw [Finset.mem_product] at hi hj
  exact (add_le_add (hp _ hi.1) (hq _ hj.2)).trans hab

theorem ofProd_meanSq_one (hL : ∀ i, (L i).Regular) (p q : MvPolynomial (Fin nL) ℝ) :
    (ofProd p q).meanSq L 1 = pairing (lpKern L (p * q)) (lpKern L (p * q)) := by
  set K : (Fin nL →₀ ℕ) → Kern := fun m => (monoWord L m).kern with hK
  have hreg : ∀ m, (K m).Regular := fun m => Word.kern_regular (monoWord_regular L hL m)
  have hkm : ∀ m m', (monoWord L (m + m')).kern = K m * K m' := fun m m' => by
    simp only [hK, monoWord_add, Word.kern_add]

  have hl : (ofProd p q).meanSq L 1 = ∑ m ∈ p.support, ∑ n ∈ q.support, ∑ m' ∈ p.support, ∑ n' ∈ q.support,
      p.coeff m * q.coeff n * (p.coeff m' * q.coeff n') *
        pairing (K m * K n') (K m' * K n) := by
    unfold meanSq ofProd
    simp only [Kern.dilate_one, hkm]
    rw [sum_equivFin (p.support ×ˢ q.support) (fun x => ∑ j : Fin (p.support ×ˢ q.support).card,
      p.coeff x.1 * q.coeff x.2 *
        (p.coeff ((p.support ×ˢ q.support).equivFin.symm j).1.1 *
          q.coeff ((p.support ×ˢ q.support).equivFin.symm j).1.2) *
        pairing (K x.1 * K ((p.support ×ˢ q.support).equivFin.symm j).1.2)
          (K ((p.support ×ˢ q.support).equivFin.symm j).1.1 * K x.2)), Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [sum_equivFin (p.support ×ˢ q.support) (fun y => p.coeff m * q.coeff n *
      (p.coeff y.1 * q.coeff y.2) * pairing (K m * K y.2) (K y.1 * K n)),
      Finset.sum_product]

  have hkern : lpKern L (p * q) = ∑ m ∈ p.support, ∑ n ∈ q.support,
      (p.coeff m * q.coeff n) • (K m * K n) := by
    rw [lpKern_mul, lpKern_eq_sum, lpKern_eq_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [smul_mul_smul_comm]
  have hreg2 : ∀ m n (c : ℝ), (c • (K m * K n)).Regular := fun m n c => ((hreg m).mul (hreg n)).smul c
  have hsumreg : ∀ (S : Finset (Fin nL →₀ ℕ)) (S' : Finset (Fin nL →₀ ℕ)) (f : (Fin nL →₀ ℕ) → (Fin nL →₀ ℕ) → ℝ),
      (∑ m ∈ S, ∑ n ∈ S', f m n • (K m * K n)).Regular := fun S S' f =>
    Kern.Regular.sum _ _ fun m _ => Kern.Regular.sum _ _ fun n _ => hreg2 m n _
  have hr : pairing (lpKern L (p * q)) (lpKern L (p * q)) = ∑ m ∈ p.support, ∑ n ∈ q.support,
      ∑ m' ∈ p.support, ∑ n' ∈ q.support,
      p.coeff m * q.coeff n * (p.coeff m' * q.coeff n') *
        pairing (K m * K n) (K m' * K n') := by
    rw [hkern, pairing_sum_left _ _ (fun m _ => Kern.Regular.sum _ _ fun n _ => hreg2 m n _) (hsumreg _ _ _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pairing_sum_left _ _ (fun n _ => hreg2 m n _) (hsumreg _ _ _)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [pairing_sum_right _ _ (hreg2 m n _) (fun m' _ => Kern.Regular.sum _ _ fun n' _ => hreg2 m' n' _)]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [pairing_sum_right _ _ (hreg2 m n _) (fun n' _ => hreg2 m' n' _)]
    refine Finset.sum_congr rfl fun n' _ => ?_
    rw [pairing_smul_left, pairing_smul_right]
    ring
  rw [hl, hr]
  refine Finset.sum_congr rfl fun m _ => ?_

  conv_lhs => arg 2; ext n; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext n'; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun b _ => by
    ring

end SPoly

theorem sum4_comm {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

section Blocks

variable {ν : ℕ} {nb : ℕ} {nl : Fin nb → ℕ}

def blockEmb (row : (b : Fin nb) → Fin (nl b) → Fin ν) (b : Fin nb) :
    Matrix (Fin (nl b)) (Fin ν × Fin (∑ b, nl b)) ℝ :=
  fun p P => if P = (row b p, finSigmaFinEquiv ⟨b, p⟩) then 1 else 0

def blockMat (row : (b : Fin nb) → Fin (nl b) → Fin ν) (Hb : (b : Fin nb) → Matrix (Fin (nl b)) (Fin (nl b)) ℝ) :
    Matrix (Fin ν × Fin (∑ b, nl b)) (Fin ν × Fin (∑ b, nl b)) ℝ :=
  ∑ b, (blockEmb row b)ᵀ * Hb b * blockEmb row b

theorem blockMat_posSemidef (row : (b : Fin nb) → Fin (nl b) → Fin ν)
    {Hb : (b : Fin nb) → Matrix (Fin (nl b)) (Fin (nl b)) ℝ} (hH : ∀ b, (Hb b).PosSemidef) :
    (blockMat row Hb).PosSemidef := by
  unfold blockMat
  refine Matrix.posSemidef_sum _ fun b _ => ?_
  have := (hH b).conjTranspose_mul_mul_same (blockEmb row b)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

theorem blockMat_sum (row : (b : Fin nb) → Fin (nl b) → Fin ν)
    (Hb : (b : Fin nb) → Matrix (Fin (nl b)) (Fin (nl b)) ℝ)
    (f : Fin ν × Fin (∑ b, nl b) → Fin ν × Fin (∑ b, nl b) → ℝ) :
    ∑ P, ∑ Q, blockMat row Hb P Q * f P Q =
      ∑ b, ∑ p, ∑ q, Hb b p q * f (row b p, finSigmaFinEquiv ⟨b, p⟩) (row b q, finSigmaFinEquiv ⟨b, q⟩) := by
  have hentry : ∀ b P Q, ((blockEmb row b)ᵀ * Hb b * blockEmb row b) P Q =
      ∑ p, ∑ q, blockEmb row b p P * Hb b p q * blockEmb row b q Q := by
    intro b P Q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  unfold blockMat
  simp only [Matrix.sum_apply, hentry, Finset.sum_mul]
  calc ∑ P, ∑ Q, ∑ b, ∑ p, ∑ q, blockEmb row b p P * Hb b p q * blockEmb row b q Q * f P Q =
      ∑ b, ∑ P, ∑ Q, ∑ p, ∑ q, blockEmb row b p P * Hb b p q * blockEmb row b q Q * f P Q := by
        conv_lhs => arg 2; ext P; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [sum4_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        simp only [blockEmb, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single (row b p, finSigmaFinEquiv ⟨b, p⟩)]
        · rw [Finset.sum_eq_single (row b q, finSigmaFinEquiv ⟨b, q⟩)]
          · simp
          · intro Q _ hQ; simp [hQ]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro P _ hP
          refine Finset.sum_eq_zero fun Q _ => ?_
          simp [hP]
        · intro h; exact absurd (Finset.mem_univ _) h

end Blocks

end Distinct67
end
end Src_Distinct67_WPE_Reduce

section Src_Distinct67_Programme

open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder Matrix

noncomputable section

namespace Distinct67

abbrev FPoly (nF : ℕ) := MvPolynomial (Fin nF ⊕ Fin nF) ℚ

abbrev Key (nF : ℕ) := Fin nF →₀ ℕ

namespace FPoly

variable {nF : ℕ}

def conj (p : FPoly nF) : FPoly nF := MvPolynomial.rename Sum.swap p

def re (p : FPoly nF) : FPoly nF := (1 / 2 : ℚ) • (p + conj p)

def holo (q : MvPolynomial (Fin nF) ℚ) : FPoly nF := MvPolynomial.rename Sum.inl q

def pairOf (m : (Fin nF ⊕ Fin nF) →₀ ℕ) : Sym2 (Key nF) :=
  s((Finsupp.sumFinsuppEquivProdFinsupp m).1, (Finsupp.sumFinsuppEquivProdFinsupp m).2)

def expand (ι : Sym2 (Key nF) → ℝ) (p : FPoly nF) : ℝ :=
  ∑ m ∈ p.support, ((p.coeff m : ℚ) : ℝ) * ι (pairOf m)

end FPoly

structure Programme where

  nL : ℕ
  L : Fin nL → Letter

  nF : ℕ
  factor : Fin nF → MvPolynomial (Fin nL) ℚ
  flen : Fin nF → ℚ

  ν : ℕ
  W : Fin ν → Window
  cval : Fin ν → ℚ
  Qexp : Fin ν → Fin ν → MvPolynomial (Fin nF) ℚ

  N : ℕ
  key : Fin N → Key nF

  K : ℕ
  taper : Fin K → Polynomial ℚ

  nu : Fin 3 → ℕ
  u : (c : Fin 3) → Fin (nu c) → FPoly nF

  nlb : Fin 3 → ℕ
  nl : (c : Fin 3) → Fin (nlb c) → ℕ
  locRow : (c : Fin 3) → (b : Fin (nlb c)) → Fin (nl c b) → Fin ν × FPoly nF

namespace Programme

variable (fp : Programme)

def factorPoly (i : Fin fp.nF) : MvPolynomial (Fin fp.nL) ℝ := MvPolynomial.map (algebraMap ℚ ℝ) (fp.factor i)

def factorVal (ψ T : ℝ) (s : ℂ) (i : Fin fp.nF) : ℂ := lpEval fp.L ψ T s (fp.factorPoly i)

def fEval (ψ T : ℝ) (s : ℂ) (p : FPoly fp.nF) : ℂ :=
  MvPolynomial.aeval (Sum.elim (fp.factorVal ψ T s) (fun i => star (fp.factorVal ψ T s i))) p

def keyKern (G : Key fp.nF) : Kern := G.prod fun i k => lpKern fp.L (fp.factorPoly i) ^ k

def keyPoly (G : Key fp.nF) : MvPolynomial (Fin fp.nL) ℝ := G.prod fun i k => fp.factorPoly i ^ k

theorem keyKern_eq (G : Key fp.nF) : fp.keyKern G = lpKern fp.L (fp.keyPoly G) := by
  unfold keyKern keyPoly lpKern
  rw [map_finsuppProd]
  simp only [map_pow]

def keyLen (G : Key fp.nF) : ℝ := ∑ i, (G i : ℝ) * (fp.flen i : ℝ)

def msq (G : Key fp.nF) : ℝ := pairing (fp.keyKern G) (fp.keyKern G)

def Oval (a b : Fin fp.N) : ℝ := pairing (fp.keyKern (fp.key a)) (fp.keyKern (fp.key b))

def taperR (i : Fin fp.K) : Polynomial ℝ := (fp.taper i).map (algebraMap ℚ ℝ)

def Lmat : Matrix (Fin fp.K) (Fin fp.N) ℝ :=
  Matrix.of fun i a => Delta (fp.taperR i) (1 / 2) 1 (fp.keyKern (fp.key a))

def Dmat : Matrix (Fin fp.K) (Fin fp.K) ℝ := Matrix.of fun i l => Dgram (fp.taperR i) (fp.taperR l) (1 / 2)

def Mtap : Matrix (Fin fp.N) (Fin fp.N) ℝ := fp.Lmatᵀ * fp.Dmat⁻¹ * fp.Lmat

def uEntry (c : Fin 3) (i l : Fin (fp.nu c)) : FPoly fp.nF := FPoly.re (fp.u c i * FPoly.conj (fp.u c l))

def locEntry (c : Fin 3) (b : Fin (fp.nlb c)) (p q : Fin (fp.nl c b)) : FPoly fp.nF :=
  FPoly.re ((-FPoly.holo (fp.Qexp (fp.locRow c b p).1 (fp.locRow c b q).1) -
      FPoly.conj (FPoly.holo (fp.Qexp (fp.locRow c b q).1 (fp.locRow c b p).1)) -
      MvPolynomial.C ((classMu c : ℚ) * fp.cval (fp.locRow c b p).1 * fp.cval (fp.locRow c b q).1)) *
    (fp.locRow c b p).2 * FPoly.conj (fp.locRow c b q).2)

def objective (ι : Fin 3 → Sym2 (Key fp.nF) → ℝ) : ℝ := ∑ c, classA c * ι c (s((0 : Key fp.nF), 0))

def blockSum (Z0 : Matrix (Fin fp.N) (Fin fp.N) ℝ) (Zu : (c : Fin 3) → Matrix (Fin (fp.nu c)) (Fin (fp.nu c)) ℝ)
    (H : (c : Fin 3) → (b : Fin (fp.nlb c)) → Matrix (Fin (fp.nl c b)) (Fin (fp.nl c b)) ℝ)
    (ι : Fin 3 → Sym2 (Key fp.nF) → ℝ) : ℝ :=
  (∑ a, ∑ b, Z0 a b * (ι 0 (s(fp.key a, fp.key b)) - fp.Mtap a b)) +
    (∑ c, ∑ i, ∑ l, Zu c i l * FPoly.expand (ι c) (fp.uEntry c i l)) +
    ∑ c, ∑ b, ∑ p, ∑ q, H c b p q * FPoly.expand (ι c) (fp.locEntry c b p q)

def SideOK (G : Key fp.nF) (n : ℝ) : Prop :=
  0 ≤ n ∧ fp.keyLen G ≤ 1 ∧
    (fp.msq G ≤ n ∨ ∃ F F' : Key fp.nF, G = F + F' ∧ fp.keyLen F ≤ 1 / 2 ∧ fp.keyLen F' ≤ 1 / 2 ∧
      fp.msq (F + F) * fp.msq (F' + F') ≤ n ^ 2)

def BoundOK (t : Sym2 (Key fp.nF)) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∃ (A C G₁ G₂ : Key fp.nF) (n₁ n₂ : ℝ),
    t = s(A, C) ∧ A + C = G₁ + G₂ ∧ fp.SideOK G₁ n₁ ∧ fp.SideOK G₂ n₂ ∧ n₁ * n₂ ≤ B ^ 2

structure WellFormed : Prop where
  letters : ∀ i, (fp.L i).Regular
  flen_nonneg : ∀ i, 0 ≤ fp.flen i
  factorLen : ∀ i, lpLenLE fp.L (fp.factorPoly i) (fp.flen i)
  keyLen : ∀ a, fp.keyLen (fp.key a) ≤ 1

  locLen : ∀ c b p, ∃ q : MvPolynomial (Fin fp.nF) ℚ, (∀ m ∈ q.support, fp.keyLen m ≤ 1) ∧
    ((fp.locRow c b p).2 = FPoly.holo q ∨ (fp.locRow c b p).2 = FPoly.conj (FPoly.holo q))
  cval : ∀ j, ((fp.cval j : ℚ) : ℂ) = cvec fp.W j

  Qexp : ∀ c b p q, ∀ ψ : ℝ, 0 < ψ → ψ < 1 → ∀ T : ℝ, 1 < T → ∀ s : ℂ,
    Qwin fp.W ψ T (fp.locRow c b p).1 (fp.locRow c b q).1 s =
      fp.fEval ψ T s (FPoly.holo (fp.Qexp (fp.locRow c b p).1 (fp.locRow c b q).1))
  taper0 : ∀ i, (fp.taperR i).eval 0 = 0
  taperInd : LinearIndependent ℝ fp.taperR

def Verified (κ : ℝ) : Prop :=
  ∃ (Z0 : Matrix (Fin fp.N) (Fin fp.N) ℝ) (Zu : (c : Fin 3) → Matrix (Fin (fp.nu c)) (Fin (fp.nu c)) ℝ)
    (H : (c : Fin 3) → (b : Fin (fp.nlb c)) → Matrix (Fin (fp.nl c b)) (Fin (fp.nl c b)) ℝ)
    (β : ℝ) (s : Fin fp.N → Fin fp.N → ℝ) (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ)
    (B : Fin 3 → Sym2 (Key fp.nF) → ℝ),
    Z0.PosSemidef ∧ (∀ c, (Zu c).PosSemidef) ∧ (∀ c b, (H c b).PosSemidef) ∧
    (∀ ι : Fin 3 → Sym2 (Key fp.nF) → ℝ,
      fp.objective ι - fp.blockSum Z0 Zu H ι =
        β + (∑ a, ∑ b, if a ≤ b then s a b * ((∑ c, ι c (s(fp.key a, fp.key b))) - fp.Oval a b) else 0) +
          ∑ c, (kap c).sum fun t k => k * ι c t) ∧
    (∀ c, ∀ t ∈ (kap c).support, fp.BoundOK t (B c t)) ∧
    κ ≤ β - ∑ c, (kap c).sum fun t k => |k| * B c t

end Programme

namespace Programme

variable (fp : Programme)

def keyVal (ψ T : ℝ) (s : ℂ) (G : Key fp.nF) : ℂ := ∏ i, fp.factorVal ψ T s i ^ G i

theorem lpEval_keyPoly (ψ T : ℝ) (s : ℂ) (G : Key fp.nF) :
    lpEval fp.L ψ T s (fp.keyPoly G) = fp.keyVal ψ T s G := by
  unfold keyPoly keyVal factorVal lpEval
  rw [map_finsuppProd]
  simp only [map_pow]
  exact Finsupp.prod_fintype _ _ fun i => pow_zero _

theorem keyVal_add (ψ T : ℝ) (s : ℂ) (G G' : Key fp.nF) :
    fp.keyVal ψ T s (G + G') = fp.keyVal ψ T s G * fp.keyVal ψ T s G' := by
  unfold keyVal
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finsupp.add_apply, pow_add]

theorem keyVal_zero (ψ T : ℝ) (s : ℂ) : fp.keyVal ψ T s 0 = 1 := by simp [keyVal]

theorem keyPoly_add (G G' : Key fp.nF) : fp.keyPoly (G + G') = fp.keyPoly G * fp.keyPoly G' := by
  unfold keyPoly
  exact Finsupp.prod_add_index' (fun i => pow_zero _) fun i a b => pow_add _ a b

def pairVal (ψ T : ℝ) (s : ℂ) : Sym2 (Key fp.nF) → ℝ :=
  Sym2.lift ⟨fun A C => (fp.keyVal ψ T s A * star (fp.keyVal ψ T s C)).re, fun A C => by
    dsimp only; rw [re_mul_star, re_mul_star]; ring⟩

theorem pairVal_mk (ψ T : ℝ) (s : ℂ) (A C : Key fp.nF) :
    fp.pairVal ψ T s s(A, C) = (fp.keyVal ψ T s A * star (fp.keyVal ψ T s C)).re := rfl

theorem pairVal_zero (ψ T : ℝ) (s : ℂ) : fp.pairVal ψ T s s((0 : Key fp.nF), 0) = 1 := by
  simp [pairVal_mk, keyVal_zero]

def fvars (ψ T : ℝ) (s : ℂ) : Fin fp.nF ⊕ Fin fp.nF → ℂ :=
  Sum.elim (fp.factorVal ψ T s) (fun i => star (fp.factorVal ψ T s i))

theorem fEval_eq (ψ T : ℝ) (s : ℂ) (p : FPoly fp.nF) :
    fp.fEval ψ T s p = MvPolynomial.aeval (fp.fvars ψ T s) p := rfl

theorem aeval_star_comp {σ : Type*} (F : σ → ℂ) (p : MvPolynomial σ ℚ) :
    MvPolynomial.aeval (fun x => star (F x)) p = star (MvPolynomial.aeval F p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    rw [eq_ratCast, Complex.star_def, map_ratCast]
  | add p q hp hq => simp only [map_add, hp, hq, star_add]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp, star_mul']

theorem fEval_conj (ψ T : ℝ) (s : ℂ) (p : FPoly fp.nF) :
    fp.fEval ψ T s (FPoly.conj p) = star (fp.fEval ψ T s p) := by
  rw [fEval_eq, fEval_eq, FPoly.conj, MvPolynomial.aeval_rename, ← aeval_star_comp]
  have : fp.fvars ψ T s ∘ Sum.swap = fun x => star (fp.fvars ψ T s x) := by
    funext x; cases x <;> simp [fvars]
  rw [this]

theorem fEval_holo (ψ T : ℝ) (s : ℂ) (q : MvPolynomial (Fin fp.nF) ℚ) :
    fp.fEval ψ T s (FPoly.holo q) = MvPolynomial.aeval (fp.factorVal ψ T s) q := by
  rw [fEval_eq, FPoly.holo, MvPolynomial.aeval_rename]
  rfl

theorem fEval_re (ψ T : ℝ) (s : ℂ) (p : FPoly fp.nF) :
    fp.fEval ψ T s (FPoly.re p) = ((fp.fEval ψ T s p).re : ℂ) := by
  rw [FPoly.re, fEval_eq, map_smul, map_add, ← fEval_eq, ← fEval_eq, fEval_conj]
  rw [Rat.smul_def, Complex.star_def, Complex.add_conj]
  push_cast
  ring

theorem expand_pairVal (ψ T : ℝ) (s : ℂ) (p : FPoly fp.nF) :
    FPoly.expand (fp.pairVal ψ T s) p = (fp.fEval ψ T s p).re := by
  conv_rhs => rw [fEval_eq, p.as_sum, map_sum, Complex.re_sum]
  unfold FPoly.expand
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun x => pow_zero _, Fintype.prod_sum_type]
  rw [FPoly.pairOf, pairVal_mk]
  have h1 : fp.keyVal ψ T s (Finsupp.sumFinsuppEquivProdFinsupp m).1 =
      ∏ i, fp.fvars ψ T s (Sum.inl i) ^ m (Sum.inl i) := by
    unfold keyVal; rfl
  have h2 : star (fp.keyVal ψ T s (Finsupp.sumFinsuppEquivProdFinsupp m).2) =
      ∏ i, fp.fvars ψ T s (Sum.inr i) ^ m (Sum.inr i) := by
    unfold keyVal
    rw [star_prod]
    simp only [star_pow]
    rfl
  rw [h1, h2, eq_ratCast, ← Complex.ofReal_ratCast, Complex.re_ofReal_mul]

theorem keyLen_add (G G' : Key fp.nF) : fp.keyLen (G + G') = fp.keyLen G + fp.keyLen G' := by
  simp [keyLen, add_mul, Finset.sum_add_distrib]

theorem keyPoly_len (hfp : fp.WellFormed) (G : Key fp.nF) : lpLenLE fp.L (fp.keyPoly G) (fp.keyLen G) := by
  classical
  have h := lpLenLE.finsuppProd fp.L G (a := fun i => (fp.flen i : ℝ))
    (fun i => by exact_mod_cast hfp.flen_nonneg i) hfp.factorLen
  have he : (G.sum fun i k => (k : ℝ) * (fp.flen i : ℝ)) = fp.keyLen G := by
    unfold keyLen
    rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
  rw [he] at h
  exact h

def qPoly (q : MvPolynomial (Fin fp.nF) ℚ) : MvPolynomial (Fin fp.nL) ℝ :=
  MvPolynomial.aeval fp.factorPoly q

theorem lpEval_qPoly (ψ T : ℝ) (s : ℂ) (q : MvPolynomial (Fin fp.nF) ℚ) :
    lpEval fp.L ψ T s (fp.qPoly q) = MvPolynomial.aeval (fp.factorVal ψ T s) q := by
  have := MvPolynomial.comp_aeval (R := ℚ) (f := fp.factorPoly)
    ((MvPolynomial.aeval (fun i => (fp.L i).eval ψ T s)).restrictScalars ℚ)
  exact DFunLike.congr_fun this q

theorem qPoly_len (hfp : fp.WellFormed) (q : MvPolynomial (Fin fp.nF) ℚ)
    (hq : ∀ m ∈ q.support, fp.keyLen m ≤ 1) : lpLenLE fp.L (fp.qPoly q) 1 := by
  unfold qPoly
  conv => arg 2; rw [q.as_sum]
  rw [map_sum]
  refine lpLenLE.sum' fp.L _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_apply, MvPolynomial.C_mul']
  refine lpLenLE.smul fp.L _ ?_
  have := fp.keyPoly_len hfp m
  exact this.mono fp.L (hq m hm)

end Programme

theorem fourth_moment (I : Inputs) {nL : ℕ} (L : Fin nL → Letter) (hL : ∀ i, (L i).Regular)
    (p q : MvPolynomial (Fin nL) ℝ) (hp : lpLenLE L p (1 / 2)) (hq : lpLenLE L q (1 / 2)) :
    pairing (lpKern L (p * q)) (lpKern L (p * q)) ≤
      Real.sqrt (pairing (lpKern L (p * p)) (lpKern L (p * p)) *
        pairing (lpKern L (q * q)) (lpKern L (q * q))) :=
  fourth_moment' L I hL p q hp hq

namespace Programme

variable (fp : Programme)

theorem msq_nonneg (I : Inputs) (hfp : fp.WellFormed) {G : Key fp.nF} (hG : fp.keyLen G ≤ 1) :
    0 ≤ fp.msq G := by
  unfold msq
  rw [keyKern_eq]
  exact pairing_self_nonneg fp.L I hfp.letters _ ((fp.keyPoly_len hfp G).mono fp.L hG)

theorem SideOK.msq_le (I : Inputs) (hfp : fp.WellFormed) {G : Key fp.nF} {n : ℝ} (h : fp.SideOK G n) :
    0 ≤ fp.msq G ∧ fp.msq G ≤ n := by
  obtain ⟨hn, hlen, h | ⟨F, F', rfl, hF, hF', hle⟩⟩ := h
  · exact ⟨fp.msq_nonneg I hfp hlen, h⟩
  · refine ⟨fp.msq_nonneg I hfp hlen, ?_⟩
    have h4 := fourth_moment I fp.L hfp.letters (fp.keyPoly F) (fp.keyPoly F')
      ((fp.keyPoly_len hfp F).mono fp.L hF) ((fp.keyPoly_len hfp F').mono fp.L hF')
    have e1 : fp.msq (F + F') = pairing (lpKern fp.L (fp.keyPoly F * fp.keyPoly F'))
        (lpKern fp.L (fp.keyPoly F * fp.keyPoly F')) := by
      unfold msq; rw [keyKern_eq, keyPoly_add]
    have e2 : ∀ G : Key fp.nF, fp.msq (G + G) = pairing (lpKern fp.L (fp.keyPoly G * fp.keyPoly G))
        (lpKern fp.L (fp.keyPoly G * fp.keyPoly G)) := by
      intro G; unfold msq; rw [keyKern_eq, keyPoly_add]
    rw [e1]
    refine h4.trans ?_
    rw [← e2, ← e2]
    calc Real.sqrt (fp.msq (F + F) * fp.msq (F' + F')) ≤ Real.sqrt (n ^ 2) := Real.sqrt_le_sqrt hle
      _ = n := Real.sqrt_sq hn

theorem exists_split {t : Sym2 (Key fp.nF)} {b : ℝ} (h : fp.BoundOK t b) :
    ∃ q : Key fp.nF × Key fp.nF × Key fp.nF × Key fp.nF, ∃ n₁ n₂ : ℝ,
      t = s(q.1 + q.2.2.1, q.2.1 + q.2.2.2) ∧ fp.SideOK (q.1 + q.2.1) n₁ ∧
        fp.SideOK (q.2.2.1 + q.2.2.2) n₂ ∧ n₁ * n₂ ≤ b ^ 2 := by
  obtain ⟨-, A, C, G₁, G₂, n₁, n₂, ht, hsum, h1, h2, hn⟩ := h
  have hi : ∀ i, A i + C i = G₁ i + G₂ i := fun i => by
    have := congrArg (fun f : Key fp.nF => f i) hsum
    simpa using this
  refine ⟨(A ⊓ G₁, G₁ - A ⊓ G₁, A - A ⊓ G₁, C - (G₁ - A ⊓ G₁)), n₁, n₂, ?_, ?_, ?_, hn⟩
  · rw [ht]
    congr 1
    · ext i; simp only [Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.inf_apply]; omega
    · ext i
      have := hi i
      simp only [Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.inf_apply]
      omega
  · have e : A ⊓ G₁ + (G₁ - A ⊓ G₁) = G₁ := by
      ext i; simp only [Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.inf_apply]; omega
    simpa only [e] using h1
  · have e : A - A ⊓ G₁ + (C - (G₁ - A ⊓ G₁)) = G₂ := by
      ext i
      have := hi i
      simp only [Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.inf_apply]
      omega
    simpa only [e] using h2

open Classical in

def splitOf (t : Sym2 (Key fp.nF)) (b : ℝ) : Key fp.nF × Key fp.nF × Key fp.nF × Key fp.nF :=
  if h : fp.BoundOK t b then Classical.choose (fp.exists_split h) else (0, 0, 0, 0)

theorem splitOf_spec {t : Sym2 (Key fp.nF)} {b : ℝ} (h : fp.BoundOK t b) :
    ∃ n₁ n₂ : ℝ, t = s((fp.splitOf t b).1 + (fp.splitOf t b).2.2.1, (fp.splitOf t b).2.1 + (fp.splitOf t b).2.2.2) ∧
      fp.SideOK ((fp.splitOf t b).1 + (fp.splitOf t b).2.1) n₁ ∧
        fp.SideOK ((fp.splitOf t b).2.2.1 + (fp.splitOf t b).2.2.2) n₂ ∧ n₁ * n₂ ≤ b ^ 2 := by
  have hs : fp.splitOf t b = Classical.choose (fp.exists_split h) := by
    unfold splitOf; rw [dif_pos h]
  rw [hs]
  exact Classical.choose_spec (fp.exists_split h)

open Classical in

def locOf (c : Fin 3) (b : Fin (fp.nlb c)) (p : Fin (fp.nl c b)) : Bool × MvPolynomial (Fin fp.nF) ℚ :=
  if h : ∃ q : MvPolynomial (Fin fp.nF) ℚ, (∀ m ∈ q.support, fp.keyLen m ≤ 1) ∧
      ((fp.locRow c b p).2 = FPoly.holo q ∨ (fp.locRow c b p).2 = FPoly.conj (FPoly.holo q)) then
    (decide ((fp.locRow c b p).2 ≠ FPoly.holo (Classical.choose h)), Classical.choose h)
  else (false, 0)

theorem locOf_spec (hfp : fp.WellFormed) (c : Fin 3) (b : Fin (fp.nlb c)) (p : Fin (fp.nl c b)) :
    (∀ m ∈ (fp.locOf c b p).2.support, fp.keyLen m ≤ 1) ∧
      (fp.locRow c b p).2 = if (fp.locOf c b p).1 then FPoly.conj (FPoly.holo (fp.locOf c b p).2)
        else FPoly.holo (fp.locOf c b p).2 := by
  classical
  have h := hfp.locLen c b p
  have hs : fp.locOf c b p = (decide ((fp.locRow c b p).2 ≠ FPoly.holo (Classical.choose h)),
      Classical.choose h) := by
    unfold locOf; rw [dif_pos h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  rw [hs]
  refine ⟨h1, ?_⟩
  dsimp only
  by_cases he : (fp.locRow c b p).2 = FPoly.holo (Classical.choose h)
  · have hd : decide ((fp.locRow c b p).2 ≠ FPoly.holo (Classical.choose h)) = false :=
      decide_eq_false (not_not.mpr he)
    rw [hd, if_neg Bool.false_ne_true]
    exact he
  · have hd : decide ((fp.locRow c b p).2 ≠ FPoly.holo (Classical.choose h)) = true := decide_eq_true he
    rw [hd, if_pos rfl]
    exact h2.resolve_left he

def SF : Finset ((_ : Fin fp.N × Fin fp.N) × ((Fin fp.nL →₀ ℕ) × (Fin fp.nL →₀ ℕ))) :=
  (Finset.univ.filter fun ab : Fin fp.N × Fin fp.N => ab.1 ≤ ab.2).sigma fun ab =>
    (fp.keyPoly (fp.key ab.1)).support ×ˢ (fp.keyPoly (fp.key ab.2)).support

def SFcoef (sc : Fin fp.N → Fin fp.N → ℝ)
    (x : (_ : Fin fp.N × Fin fp.N) × ((Fin fp.nL →₀ ℕ) × (Fin fp.nL →₀ ℕ))) : ℝ :=
  -(sc x.1.1 x.1.2) * (fp.keyPoly (fp.key x.1.1)).coeff x.2.1 *
    (fp.keyPoly (fp.key x.1.2)).coeff x.2.2

def sFfun (cF : ℝ) (sc : Fin fp.N → Fin fp.N → ℝ) : Fin (fp.SF.card + 1) → ℝ :=
  Fin.cons cF fun k => fp.SFcoef sc (fp.SF.equivFin.symm k).1

def MFfun : Fin (fp.SF.card + 1) → (Fin fp.nL →₀ ℕ) × (Fin fp.nL →₀ ℕ) :=
  Fin.cons ((0 : Fin fp.nL →₀ ℕ), (0 : Fin fp.nL →₀ ℕ)) fun k => (fp.SF.equivFin.symm k).1.2

def xLoc (c : Fin 3) (i : Fin (∑ b, fp.nl c b)) : Loc fp.nL :=
  ⟨(fp.locOf c (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2).1,
    fp.qPoly (fp.locOf c (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2).2⟩

def tOf (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ) (c : Fin 3) (k : Fin (kap c).support.card) :
    Sym2 (Key fp.nF) := ((kap c).support.equivFin.symm k).1

def Uof (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ) (B : Fin 3 → Sym2 (Key fp.nF) → ℝ) (c : Fin 3)
    (k : Fin (kap c).support.card) : SPoly fp.nL :=
  SPoly.ofProd (fp.keyPoly (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).1)
    (fp.keyPoly (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.1)

def Vof (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ) (B : Fin 3 → Sym2 (Key fp.nF) → ℝ) (c : Fin 3)
    (k : Fin (kap c).support.card) : SPoly fp.nL :=
  SPoly.ofProd (fp.keyPoly (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.2.2)
    (fp.keyPoly (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.2.1)

def toDual (Z0 : Matrix (Fin fp.N) (Fin fp.N) ℝ) (Zu : (c : Fin 3) → Matrix (Fin (fp.nu c)) (Fin (fp.nu c)) ℝ)
    (H : (c : Fin 3) → (b : Fin (fp.nlb c)) → Matrix (Fin (fp.nl c b)) (Fin (fp.nl c b)) ℝ)
    (cF : ℝ) (sc : Fin fp.N → Fin fp.N → ℝ) (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ)
    (B : Fin 3 → Sym2 (Key fp.nF) → ℝ) : DualData where
  nL := fp.nL
  L := fp.L
  ν := fp.ν
  W := fp.W
  K := fp.K
  taper := fp.taperR
  N := fp.N
  v a := fp.keyPoly (fp.key a)
  Z0 := Z0
  nu := fp.nu
  u c i := fun ψ T s => fp.fEval ψ T s (fp.u c i)
  Zu := Zu
  nx c := ∑ b, fp.nl c b
  x := fp.xLoc
  H c := blockMat (fun b p => (fp.locRow c b p).1) (H c)
  nF := fp.SF.card + 1
  sF := fp.sFfun cF sc
  MF := fp.MFfun
  nR c := (kap c).support.card
  e c k := -(kap c (fp.tOf kap c k))
  U := fp.Uof kap B
  V := fp.Vof kap B

end Programme

namespace Programme

variable (fp : Programme)

theorem FPoly_expand_zero (p : FPoly fp.nF) : FPoly.expand (fun _ => (0 : ℝ)) p = 0 := by
  simp [FPoly.expand]

theorem fEval_mul (ψ T : ℝ) (s : ℂ) (p q : FPoly fp.nF) :
    fp.fEval ψ T s (p * q) = fp.fEval ψ T s p * fp.fEval ψ T s q := by
  simp only [fEval_eq, map_mul]

theorem fEval_sub (ψ T : ℝ) (s : ℂ) (p q : FPoly fp.nF) :
    fp.fEval ψ T s (p - q) = fp.fEval ψ T s p - fp.fEval ψ T s q := by
  simp only [fEval_eq, map_sub]

theorem fEval_neg (ψ T : ℝ) (s : ℂ) (p : FPoly fp.nF) : fp.fEval ψ T s (-p) = -fp.fEval ψ T s p := by
  simp only [fEval_eq, map_neg]

theorem fEval_C (ψ T : ℝ) (s : ℂ) (r : ℚ) : fp.fEval ψ T s (MvPolynomial.C r) = (r : ℂ) := by
  rw [fEval_eq, MvPolynomial.aeval_C, eq_ratCast]

theorem xLoc_eval (hfp : fp.WellFormed) (c : Fin 3) (b : Fin (fp.nlb c)) (p : Fin (fp.nl c b))
    (ψ T : ℝ) (s : ℂ) :
    (fp.xLoc c (finSigmaFinEquiv ⟨b, p⟩)).eval fp.L ψ T s = fp.fEval ψ T s (fp.locRow c b p).2 := by
  unfold xLoc
  rw [Equiv.symm_apply_apply]
  have hs := (fp.locOf_spec hfp c b p).2
  rw [hs]
  unfold Loc.eval
  dsimp only
  rcases Bool.eq_false_or_eq_true (fp.locOf c b p).1 with h | h
  · rw [if_pos h, if_pos h, fEval_conj, fEval_holo, lpEval_qPoly]
  · rw [if_neg (by simp [h]), if_neg (by simp [h]), fEval_holo, lpEval_qPoly]

section Dual

variable (Z0 : Matrix (Fin fp.N) (Fin fp.N) ℝ) (Zu : (c : Fin 3) → Matrix (Fin (fp.nu c)) (Fin (fp.nu c)) ℝ)
  (H : (c : Fin 3) → (b : Fin (fp.nlb c)) → Matrix (Fin (fp.nl c b)) (Fin (fp.nl c b)) ℝ)
  (cF : ℝ) (sc : Fin fp.N → Fin fp.N → ℝ) (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ)
  (B : Fin 3 → Sym2 (Key fp.nF) → ℝ)

theorem toDual_wellFormed (hfp : fp.WellFormed) (hZ0 : Z0.PosSemidef) (hZu : ∀ c, (Zu c).PosSemidef)
    (hH : ∀ c b, (H c b).PosSemidef) (hB : ∀ c, ∀ t ∈ (kap c).support, fp.BoundOK t (B c t)) :
    (fp.toDual Z0 Zu H cF sc kap B).WellFormed where
  letters := hfp.letters
  taper0 := hfp.taper0
  taperInd := hfp.taperInd
  vlen a := (fp.keyPoly_len hfp _).mono fp.L (hfp.keyLen a)
  Flen i := by
    show monoLen fp.L (fp.MFfun i).1 ≤ 1 ∧ monoLen fp.L (fp.MFfun i).2 ≤ 1
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [MFfun, monoLen_zero]
    · simp only [MFfun, Fin.cons_succ]
      have hx := (fp.SF.equivFin.symm k).2
      simp only [SF, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product] at hx
      exact ⟨((fp.keyPoly_len hfp _) _ hx.2.1).trans (hfp.keyLen _),
        ((fp.keyPoly_len hfp _) _ hx.2.2).trans (hfp.keyLen _)⟩
  Ushort c k := by
    show (fp.Uof kap B c k).Short fp.L
    obtain ⟨n₁, n₂, -, h1, -, -⟩ := fp.splitOf_spec (hB c _ ((kap c).support.equivFin.symm k).2)
    refine SPoly.ofProd_short fp.L (fp.keyPoly_len hfp _) (fp.keyPoly_len hfp _) ?_
    rw [← keyLen_add]
    exact h1.2.1
  Vshort c k := by
    show (fp.Vof kap B c k).Short fp.L
    obtain ⟨n₁, n₂, -, -, h2, -⟩ := fp.splitOf_spec (hB c _ ((kap c).support.equivFin.symm k).2)
    refine SPoly.ofProd_short fp.L (fp.keyPoly_len hfp _) (fp.keyPoly_len hfp _) ?_
    rw [← keyLen_add, add_comm]
    exact h2.2.1
  xlen c i := fp.qPoly_len hfp _ (fp.locOf_spec hfp _ _ _).1
  Z0psd := hZ0
  Zupsd := hZu
  Hpsd c := blockMat_posSemidef _ (hH c)

theorem toDual_S0 (ψ T : ℝ) (s : ℂ) :
    (fp.toDual Z0 Zu H cF sc kap B).S0 ψ T s = ∑ a, ∑ b, Z0 a b * fp.pairVal ψ T s s(fp.key a, fp.key b) := by
  show ∑ a : Fin fp.N, ∑ b : Fin fp.N, Z0 a b *
    (star (lpEval fp.L ψ T s (fp.keyPoly (fp.key a))) * lpEval fp.L ψ T s (fp.keyPoly (fp.key b))).re = _
  simp only [lpEval_keyPoly, pairVal_mk, re_star_mul_comm]

theorem uEntry_expand (ψ T : ℝ) (s : ℂ) (c : Fin 3) (i l : Fin (fp.nu c)) :
    FPoly.expand (fp.pairVal ψ T s) (fp.uEntry c i l) =
      (star (fp.fEval ψ T s (fp.u c i)) * fp.fEval ψ T s (fp.u c l)).re := by
  rw [expand_pairVal, uEntry, fEval_re, Complex.ofReal_re, fEval_mul, fEval_conj, re_star_mul_comm]

theorem locEntry_expand (hfp : fp.WellFormed) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) {T : ℝ} (hT : 1 < T) (s : ℂ)
    (c : Fin 3) (b : Fin (fp.nlb c)) (p q : Fin (fp.nl c b)) :
    FPoly.expand (fp.pairVal ψ T s) (fp.locEntry c b p q) =
      ((-Qwin fp.W ψ T (fp.locRow c b p).1 (fp.locRow c b q).1 s -
          star (Qwin fp.W ψ T (fp.locRow c b q).1 (fp.locRow c b p).1 s) -
          (classMu c : ℂ) * (cvec fp.W (fp.locRow c b p).1 * star (cvec fp.W (fp.locRow c b q).1))) *
        fp.fEval ψ T s (fp.locRow c b p).2 * star (fp.fEval ψ T s (fp.locRow c b q).2)).re := by
  rw [expand_pairVal, locEntry, fEval_re, Complex.ofReal_re]
  rw [fEval_mul, fEval_mul, fEval_sub, fEval_sub, fEval_neg, fEval_conj, fEval_conj, fEval_C,
    ← hfp.Qexp c b p q ψ hψ hψ1 T hT s, ← hfp.Qexp c b q p ψ hψ hψ1 T hT s, ← hfp.cval, ← hfp.cval]
  have hst : star ((fp.cval (fp.locRow c b q).1 : ℚ) : ℂ) = ((fp.cval (fp.locRow c b q).1 : ℚ) : ℂ) := by
    rw [Complex.star_def, map_ratCast]
  rw [hst]
  push_cast
  ring_nf

theorem toDual_Sc (hfp : fp.WellFormed) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) {T : ℝ} (hT : 1 < T) (s : ℂ)
    (c : Fin 3) :
    (fp.toDual Z0 Zu H cF sc kap B).Sc c ψ T s =
      (∑ i, ∑ l, Zu c i l * FPoly.expand (fp.pairVal ψ T s) (fp.uEntry c i l)) +
        ∑ b, ∑ p, ∑ q, H c b p q * FPoly.expand (fp.pairVal ψ T s) (fp.locEntry c b p q) := by
  show (∑ i : Fin (fp.nu c), ∑ l : Fin (fp.nu c), Zu c i l *
      (star (fp.fEval ψ T s (fp.u c i)) * fp.fEval ψ T s (fp.u c l)).re) +
    (∑ P : Fin fp.ν × Fin (∑ b, fp.nl c b), ∑ Q : Fin fp.ν × Fin (∑ b, fp.nl c b),
      blockMat (fun b p => (fp.locRow c b p).1) (H c) P Q *
        ((-Qwin fp.W ψ T P.1 Q.1 s - star (Qwin fp.W ψ T Q.1 P.1 s) -
            (classMu c : ℂ) * (cvec fp.W P.1 * star (cvec fp.W Q.1))) *
          (fp.xLoc c P.2).eval fp.L ψ T s * star ((fp.xLoc c Q.2).eval fp.L ψ T s)).re) = _
  congr 1
  · simp only [uEntry_expand]
  · rw [blockMat_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [fp.locEntry_expand hfp hψ hψ1 hT, fp.xLoc_eval hfp, fp.xLoc_eval hfp]

theorem toDual_Fval (ψ T : ℝ) (s : ℂ) :
    (fp.toDual Z0 Zu H cF sc kap B).Fval ψ T s =
      cF - ∑ a, ∑ b, if a ≤ b then sc a b * fp.pairVal ψ T s s(fp.key a, fp.key b) else 0 := by
  show ∑ i : Fin (fp.SF.card + 1), fp.sFfun cF sc i *
    (SPoly.wordEval fp.L ψ T s (fp.MFfun i).1 * star (SPoly.wordEval fp.L ψ T s (fp.MFfun i).2)).re = _
  rw [Fin.sum_univ_succ]
  simp only [sFfun, MFfun, Fin.cons_zero, Fin.cons_succ, SPoly.wordEval, monoWord_zero, Word.eval_zero, star_one,
    mul_one, Complex.one_re]
  rw [sum_equivFin fp.SF (fun x => fp.SFcoef sc x *
    ((monoWord fp.L x.2.1).eval ψ T s * star ((monoWord fp.L x.2.2).eval ψ T s)).re)]
  rw [SF, Finset.sum_sigma, Finset.sum_filter, sub_eq_add_neg, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · rw [Finset.sum_product, pairVal_mk, ← lpEval_keyPoly, ← lpEval_keyPoly, re_lpEval_mul_star,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m' _ => ?_
    simp only [SFcoef]
    ring
  · simp

theorem toDual_sigma_one (hfp : fp.WellFormed) :
    (fp.toDual Z0 Zu H cF sc kap B).sigma 1 =
      cF - ∑ a, ∑ b, if a ≤ b then sc a b * fp.Oval a b else 0 := by
  show ∑ i : Fin (fp.SF.card + 1), fp.sFfun cF sc i *
    pairing ((monoWord fp.L (fp.MFfun i).1).kern.dilate 1) ((monoWord fp.L (fp.MFfun i).2).kern.dilate 1) = _
  rw [Fin.sum_univ_succ]
  simp only [sFfun, MFfun, Fin.cons_zero, Fin.cons_succ, monoWord_zero, Word.kern_zero, Kern.dilate_one,
    pairing_one_one, mul_one]
  rw [sum_equivFin fp.SF (fun x => fp.SFcoef sc x *
    pairing ((monoWord fp.L x.2.1).kern) ((monoWord fp.L x.2.2).kern))]
  rw [SF, Finset.sum_sigma, Finset.sum_filter, sub_eq_add_neg, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · rw [Finset.sum_product, Oval, keyKern_eq, keyKern_eq]
    have := pairing_lpKern_dilate fp.L hfp.letters one_pos (fp.keyPoly (fp.key a)) (fp.keyPoly (fp.key b))
    simp only [Kern.dilate_one] at this
    rw [this, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m' _ => ?_
    simp only [SFcoef]
    ring
  · simp

end Dual

end Programme

namespace Programme

variable (fp : Programme)

section Dual2

variable (Z0 : Matrix (Fin fp.N) (Fin fp.N) ℝ) (Zu : (c : Fin 3) → Matrix (Fin (fp.nu c)) (Fin (fp.nu c)) ℝ)
  (H : (c : Fin 3) → (b : Fin (fp.nlb c)) → Matrix (Fin (fp.nl c b)) (Fin (fp.nl c b)) ℝ)
  (cF : ℝ) (sc : Fin fp.N → Fin fp.N → ℝ) (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ)
  (B : Fin 3 → Sym2 (Key fp.nF) → ℝ)

theorem toDual_Rval (hB : ∀ c, ∀ t ∈ (kap c).support, fp.BoundOK t (B c t)) (ψ T : ℝ) (s : ℂ) (c : Fin 3) :
    (fp.toDual Z0 Zu H cF sc kap B).Rval c ψ T s = -((kap c).sum fun t k => k * fp.pairVal ψ T s t) := by
  show ∑ k : Fin (kap c).support.card, -(kap c (fp.tOf kap c k)) *
    ((fp.Uof kap B c k).eval fp.L ψ T s * star ((fp.Vof kap B c k).eval fp.L ψ T s)).re = _
  have hterm : ∀ k : Fin (kap c).support.card,
      ((fp.Uof kap B c k).eval fp.L ψ T s * star ((fp.Vof kap B c k).eval fp.L ψ T s)).re =
        fp.pairVal ψ T s (fp.tOf kap c k) := by
    intro k
    obtain ⟨n₁, n₂, ht, -, -, -⟩ := fp.splitOf_spec (t := fp.tOf kap c k) (b := B c (fp.tOf kap c k))
      (hB c _ ((kap c).support.equivFin.symm k).2)
    have e : ((fp.Uof kap B c k).eval fp.L ψ T s * star ((fp.Vof kap B c k).eval fp.L ψ T s)).re =
        fp.pairVal ψ T s s((fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).1 +
          (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.2.1,
          (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.1 +
          (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.2.2) := by
      unfold Uof Vof
      rw [SPoly.ofProd_eval, SPoly.ofProd_eval]
      simp only [lpEval_keyPoly]
      rw [pairVal_mk, keyVal_add, keyVal_add]
      congr 1
      simp only [star_mul', star_star]
      ring
    rw [e, ← ht]
  simp only [hterm]
  rw [Finsupp.sum, ← Finset.sum_neg_distrib, ← sum_equivFin (kap c).support (fun t => -(kap c t * fp.pairVal ψ T s t))]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold tOf
  ring

theorem toDual_epsR_le (I : Inputs) (hfp : fp.WellFormed)
    (hB : ∀ c, ∀ t ∈ (kap c).support, fp.BoundOK t (B c t)) :
    (fp.toDual Z0 Zu H cF sc kap B).epsR 1 ≤ ∑ c, (kap c).sum fun t k => |k| * B c t := by
  show ∑ c, ∑ k : Fin (kap c).support.card, |-(kap c (fp.tOf kap c k))| *
    Real.sqrt ((fp.Uof kap B c k).meanSq fp.L 1 * (fp.Vof kap B c k).meanSq fp.L 1) ≤ _
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finsupp.sum, ← sum_equivFin (kap c).support (fun t => |kap c t| * B c t)]
  refine Finset.sum_le_sum fun k _ => ?_
  have hb := hB c _ ((kap c).support.equivFin.symm k).2
  obtain ⟨n₁, n₂, -, h1, h2, hn⟩ := fp.splitOf_spec hb
  rw [abs_neg]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hU : (fp.Uof kap B c k).meanSq fp.L 1 = fp.msq ((fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).1 +
      (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.1) := by
    unfold Uof
    rw [SPoly.ofProd_meanSq_one fp.L hfp.letters, msq, keyKern_eq, keyPoly_add]
  have hV : (fp.Vof kap B c k).meanSq fp.L 1 = fp.msq ((fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.2.1 +
      (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.2.2) := by
    unfold Vof
    rw [SPoly.ofProd_meanSq_one fp.L hfp.letters, msq, keyKern_eq, keyPoly_add, mul_comm]
  unfold tOf at hU hV
  rw [hU, hV]
  obtain ⟨g1, g1'⟩ := h1.msq_le fp I hfp
  obtain ⟨g2, g2'⟩ := h2.msq_le fp I hfp
  have hB0 : 0 ≤ B c ((kap c).support.equivFin.symm k).1 := hb.1
  calc Real.sqrt (_ * _) ≤ Real.sqrt (n₁ * n₂) :=
        Real.sqrt_le_sqrt (mul_le_mul g1' g2' g2 (g1.trans g1'))
    _ ≤ Real.sqrt (B c ((kap c).support.equivFin.symm k).1 ^ 2) := Real.sqrt_le_sqrt hn
    _ = _ := Real.sqrt_sq hB0

theorem toDual_trace (hZ0 : Z0.PosSemidef) :
    Matrix.trace ((fp.toDual Z0 Zu H cF sc kap B).Z0 * (((fp.toDual Z0 Zu H cF sc kap B).DeltaMat (1 / 2) 1)ᵀ *
      ((fp.toDual Z0 Zu H cF sc kap B).DMat (1 / 2))⁻¹ * (fp.toDual Z0 Zu H cF sc kap B).DeltaMat (1 / 2) 1)) =
      ∑ a, ∑ b, Z0 a b * fp.Mtap a b := by
  have hL : (Matrix.of fun i a => Delta (fp.taperR i) (1 / 2) 1 (lpKern fp.L (fp.keyPoly (fp.key a)))) =
      fp.Lmat := by
    ext i a; simp [Lmat, keyKern_eq]
  show Matrix.trace (Z0 * ((Matrix.of fun i a => Delta (fp.taperR i) (1 / 2) 1
    (lpKern fp.L (fp.keyPoly (fp.key a))))ᵀ * fp.Dmat⁻¹ *
      Matrix.of fun i a => Delta (fp.taperR i) (1 / 2) 1 (lpKern fp.L (fp.keyPoly (fp.key a))))) = _
  rw [hL]
  have hsym : ∀ a b, Z0 b a = Z0 a b := fun a b => by
    have := hZ0.isHermitian.apply a b
    simpa [star_trivial] using this
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  change ∑ a, ∑ b, Z0 a b * fp.Mtap b a = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hsym]

end Dual2

theorem verified_class {Z0 : Matrix (Fin fp.N) (Fin fp.N) ℝ}
    {Zu : (c : Fin 3) → Matrix (Fin (fp.nu c)) (Fin (fp.nu c)) ℝ}
    {H : (c : Fin 3) → (b : Fin (fp.nlb c)) → Matrix (Fin (fp.nl c b)) (Fin (fp.nl c b)) ℝ}
    {β : ℝ} {sc : Fin fp.N → Fin fp.N → ℝ} {kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ}
    (hid : ∀ ι : Fin 3 → Sym2 (Key fp.nF) → ℝ,
      fp.objective ι - fp.blockSum Z0 Zu H ι =
        β + (∑ a, ∑ b, if a ≤ b then sc a b * ((∑ c, ι c (s(fp.key a, fp.key b))) - fp.Oval a b) else 0) +
          ∑ c, (kap c).sum fun t k => k * ι c t)
    (val : Sym2 (Key fp.nF) → ℝ) (c : Fin 3) :
    classA c * val s((0 : Key fp.nF), 0) -
        ((if c = 0 then ∑ a, ∑ b, Z0 a b * val s(fp.key a, fp.key b) else 0) - ∑ a, ∑ b, Z0 a b * fp.Mtap a b +
          (∑ i, ∑ l, Zu c i l * FPoly.expand val (fp.uEntry c i l)) +
          ∑ b, ∑ p, ∑ q, H c b p q * FPoly.expand val (fp.locEntry c b p q)) =
      β + (∑ a, ∑ b, if a ≤ b then sc a b * val s(fp.key a, fp.key b) else 0) -
        (∑ a, ∑ b, if a ≤ b then sc a b * fp.Oval a b else 0) + (kap c).sum fun t k => k * val t := by
  classical
  have h := hid fun c' t => if c' = c then val t else 0
  have hobj : fp.objective (fun c' t => if c' = c then val t else 0) = classA c * val s((0 : Key fp.nF), 0) := by
    unfold objective
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hblock : fp.blockSum Z0 Zu H (fun c' t => if c' = c then val t else 0) =
      (if c = 0 then ∑ a, ∑ b, Z0 a b * val s(fp.key a, fp.key b) else 0) - ∑ a, ∑ b, Z0 a b * fp.Mtap a b +
        (∑ i, ∑ l, Zu c i l * FPoly.expand val (fp.uEntry c i l)) +
        ∑ b, ∑ p, ∑ q, H c b p q * FPoly.expand val (fp.locEntry c b p q) := by
    unfold blockSum
    have h1 : ∑ a, ∑ b, Z0 a b * ((if (0 : Fin 3) = c then val s(fp.key a, fp.key b) else 0) - fp.Mtap a b) =
        (if c = 0 then ∑ a, ∑ b, Z0 a b * val s(fp.key a, fp.key b) else 0) -
          ∑ a, ∑ b, Z0 a b * fp.Mtap a b := by
      by_cases hc : c = 0
      · subst hc
        simp only [if_true, mul_sub, Finset.sum_sub_distrib]
      · have : ¬ (0 : Fin 3) = c := fun h => hc h.symm
        simp only [this, hc, if_false, zero_sub, mul_neg, Finset.sum_neg_distrib]
    have h2 : ∑ c', ∑ i, ∑ l, Zu c' i l * FPoly.expand (fun t => if c' = c then val t else 0) (fp.uEntry c' i l) =
        ∑ i, ∑ l, Zu c i l * FPoly.expand val (fp.uEntry c i l) := by
      rw [Fintype.sum_eq_single c]
      · simp only [if_true]
      · intro c' hc'
        simp only [hc', if_false, FPoly_expand_zero, mul_zero, Finset.sum_const_zero]
    have h3 : ∑ c', ∑ b, ∑ p, ∑ q, H c' b p q *
        FPoly.expand (fun t => if c' = c then val t else 0) (fp.locEntry c' b p q) =
        ∑ b, ∑ p, ∑ q, H c b p q * FPoly.expand val (fp.locEntry c b p q) := by
      rw [Fintype.sum_eq_single c]
      · simp only [if_true]
      · intro c' hc'
        simp only [hc', if_false, FPoly_expand_zero, mul_zero, Finset.sum_const_zero]
    rw [h1, h2, h3]
  have hsumc : ∀ a b, (∑ c' : Fin 3, (fun c' t => if c' = c then val t else 0) c' (s(fp.key a, fp.key b))) =
      val s(fp.key a, fp.key b) := by
    intro a b
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hkap : (∑ c', (kap c').sum fun t k => k * (fun c' t => if c' = c then val t else 0) c' t) =
      (kap c).sum fun t k => k * val t := by
    rw [Fintype.sum_eq_single c]
    · simp only [if_true]
    · intro c' hc'
      simp [hc', Finsupp.sum]
  rw [hobj, hblock, hkap] at h
  simp only [hsumc] at h
  rw [h]
  have hsplit : (∑ a, ∑ b, if a ≤ b then sc a b * (val s(fp.key a, fp.key b) - fp.Oval a b) else 0) =
      (∑ a, ∑ b, if a ≤ b then sc a b * val s(fp.key a, fp.key b) else 0) -
        ∑ a, ∑ b, if a ≤ b then sc a b * fp.Oval a b else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  ring

end Programme

theorem verification_lemma (I : Inputs) (fp : Programme) (hfp : fp.WellFormed) {κ : ℝ} (h : fp.Verified κ) :
    DistinctBound κ := by
  obtain ⟨Z0, Zu, H, β, sc, kap, B, hZ0, hZu, hH, hid, hB, hκ⟩ := h
  set cF : ℝ := (∑ a, ∑ b, Z0 a b * fp.Mtap a b) - β +
    ∑ a, ∑ b, (if a ≤ b then sc a b * fp.Oval a b else 0) with hcF
  set D := fp.toDual Z0 Zu H cF sc kap B with hDdef
  have hWF : D.WellFormed := fp.toDual_wellFormed Z0 Zu H cF sc kap B hfp hZ0 hZu hH hB
  have hId : D.Identities := by
    intro ψ hψ hψ1 T hT z
    have hc := fun c => fp.verified_class hid (fp.pairVal ψ T z) c
    have hS0 := fp.toDual_S0 Z0 Zu H cF sc kap B ψ T z
    have hSc := fun c => fp.toDual_Sc Z0 Zu H cF sc kap B hfp hψ hψ1 hT z c
    have hF := fp.toDual_Fval Z0 Zu H cF sc kap B ψ T z
    have hR := fun c => fp.toDual_Rval Z0 Zu H cF sc kap B hB ψ T z c
    have hv0 := fp.pairVal_zero ψ T z
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    simp only [hv0, mul_one, if_true] at h0
    simp only [hv0, mul_one] at h1 h2
    rw [if_neg (by simp [Fin.ext_iff] : ¬ ((1 : Fin 3) = 0))] at h1
    rw [if_neg (by simp [Fin.ext_iff] : ¬ ((2 : Fin 3) = 0))] at h2
    simp only [classA] at h0 h1 h2
    rw [hS0, hSc 0, hSc 1, hSc 2, hF, hR 0, hR 1, hR 2]
    refine ⟨by linarith, by linarith, by linarith⟩
  have hb : κ ≤ D.bound := by
    have htr := fp.toDual_trace Z0 Zu H cF sc kap B hZ0
    have hsig := fp.toDual_sigma_one Z0 Zu H cF sc kap B hfp
    have heps := fp.toDual_epsR_le Z0 Zu H cF sc kap B I hfp hB
    show κ ≤ D.bfun (1 / 2) 1
    unfold DualData.bfun
    rw [htr, hsig]
    simp only [inv_one, sub_self, zero_mul]
    linarith
  exact (cor63 I D hWF hId).mono hb

end Distinct67
end
end Src_Distinct67_Programme

section Src_Distinct67_WPF_Digits

open Finset

namespace Distinct67.WPF

def dg (B x k : ℕ) : ℕ := x / B ^ k % B

theorem sum_digits_lt {B : ℕ} (hB : 0 < B) (c : ℕ → ℕ) (j : ℕ) (hc : ∀ i < j, c i < B) :
    ∑ i ∈ range j, c i * B ^ i < B ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, pow_succ]
    have h1 := ih (fun i hi => hc i (by omega))
    have h2 : c j + 1 ≤ B := hc j (by omega)
    have h3 : (c j + 1) * B ^ j ≤ B * B ^ j := Nat.mul_le_mul_right _ h2
    nlinarith [h3]

theorem dg_sum {B : ℕ} (hB : 0 < B) (c : ℕ → ℕ) (L j : ℕ) (hj : j < L) (hc : ∀ i < L, c i < B) :
    dg B (∑ i ∈ range L, c i * B ^ i) j = c j := by
  unfold dg
  obtain ⟨m, rfl⟩ : ∃ m, L = j + (m + 1) := ⟨L - j - 1, by omega⟩
  rw [sum_range_add, sum_range_succ']
  have hlow := sum_digits_lt hB c j (fun i hi => hc i (by omega))
  have e : ∑ x ∈ range m, c (j + (x + 1)) * B ^ (j + (x + 1)) + c (j + 0) * B ^ (j + 0) =
      B ^ j * (c j + B * ∑ x ∈ range m, c (j + (x + 1)) * B ^ x) := by
    rw [mul_add, mul_sum, mul_sum, add_comm]
    simp only [add_zero]
    congr 1
    · ring
    · refine sum_congr rfl fun x _ => ?_
      rw [pow_add, pow_succ]; ring
  rw [e, Nat.add_mul_div_left _ _ (pow_pos hB j), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc j (by omega))]

theorem eq_sum_dg {B : ℕ} (hB : 0 < B) (n x : ℕ) (hx : x < B ^ n) :
    x = ∑ k ∈ range n, dg B x k * B ^ k := by
  induction n generalizing x with
  | zero => simp at hx; simp [hx]
  | succ n ih =>
    rw [sum_range_succ']
    have hq : x / B < B ^ n := by
      rw [Nat.div_lt_iff_lt_mul hB]; rwa [pow_succ] at hx
    have h := ih (x / B) hq
    have e : ∀ k, dg B x (k + 1) = dg B (x / B) k := by
      intro k; unfold dg; rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    simp only [e, pow_succ]
    have : ∑ k ∈ range n, dg B (x / B) k * (B ^ k * B) = B * ∑ k ∈ range n, dg B (x / B) k * B ^ k := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [this, ← h]
    simp only [dg, pow_zero, Nat.div_one, mul_one]
    have := Nat.div_add_mod x B
    linarith

theorem mul_rev_eq (B n : ℕ) (a b : ℕ → ℕ) :
    (∑ i ∈ range n, a i * B ^ i) * (∑ k ∈ range n, b k * B ^ (n - 1 - k)) =
      ∑ d ∈ range (2 * n), (∑ p ∈ (range n ×ˢ range n).filter (fun p => p.1 + (n - 1 - p.2) = d),
        a p.1 * b p.2) * B ^ d := by
  rw [sum_mul_sum, ← sum_product']
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + (n - 1 - p.2)) (t := range (2 * n))]
  · refine sum_congr rfl fun d _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_filter] at hp
    rw [← hp.2, pow_add]; ring
  · intro p hp
    rw [mem_product, mem_range, mem_range] at hp
    rw [mem_range]; omega

theorem kron_dot {B : ℕ} (hB : 0 < B) (n : ℕ) (hn : 0 < n) (a b : ℕ → ℕ)
    (hc : ∀ d < 2 * n, ∑ p ∈ (range n ×ˢ range n).filter (fun p => p.1 + (n - 1 - p.2) = d), a p.1 * b p.2 < B) :
    dg B ((∑ i ∈ range n, a i * B ^ i) * (∑ k ∈ range n, b k * B ^ (n - 1 - k))) (n - 1) =
      ∑ i ∈ range n, a i * b i := by
  rw [mul_rev_eq, dg_sum hB _ _ _ (by omega) hc, sum_filter, sum_product]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [sum_eq_single i]
  · rw [if_pos (by omega)]
  · intro k hk hki
    rw [mem_range] at hk
    rw [if_neg (by omega)]
  · intro h; exact absurd (mem_range.mpr hi) h

theorem conv_lt {B n M : ℕ} (a b : ℕ → ℕ) (ha : ∀ i < n, a i ≤ M) (hb : ∀ k < n, b k ≤ M) (h : n * (M * M) < B)
    (d : ℕ) : ∑ p ∈ (range n ×ˢ range n).filter (fun p => p.1 + (n - 1 - p.2) = d), a p.1 * b p.2 < B := by
  refine lt_of_le_of_lt ?_ h
  have hcard : ((range n ×ˢ range n).filter (fun p => p.1 + (n - 1 - p.2) = d)).card ≤ n := by
    calc _ ≤ (range n).card := by
          refine card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) (fun p hp q hq h => ?_)
          · rw [coe_filter] at hp
            exact (mem_product.mp hp.1).2
          · rw [coe_filter] at hp hq
            obtain ⟨hp1, hp2⟩ := hp
            obtain ⟨hq1, hq2⟩ := hq
            rw [mem_product, mem_range, mem_range] at hp1 hq1
            simp only at h
            ext <;> omega
      _ = n := card_range n
  calc _ ≤ ∑ _p ∈ (range n ×ˢ range n).filter (fun p => p.1 + (n - 1 - p.2) = d), M * M := by
        refine sum_le_sum fun p hp => ?_
        rw [mem_filter, mem_product, mem_range, mem_range] at hp
        exact Nat.mul_le_mul (ha _ hp.1.1) (hb _ hp.1.2)
    _ ≤ n * (M * M) := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hcard

end Distinct67.WPF
end Src_Distinct67_WPF_Digits

section Src_Distinct67_WPF_SoundList

namespace Distinct67.WPF

def iv (x : Item) : ℤ := (x.2 : ℤ) - (OV : ℤ)

def lf {R : Type*} [CommRing R] (f : ℕ → R) (l : List Item) : R := (l.map fun x => ((iv x : ℤ) : R) * f x.1).sum

def mass (l : List Item) : ℕ := (l.map fun x => (iv x).natAbs).sum

section Basic

variable {R : Type*} [CommRing R] (f : ℕ → R)

@[simp] theorem lf_nil : lf f [] = 0 := rfl

@[simp] theorem lf_cons (x : Item) (l : List Item) : lf f (x :: l) = ((iv x : ℤ) : R) * f x.1 + lf f l := by
  simp [lf]

@[simp] theorem lf_append (l l' : List Item) : lf f (l ++ l') = lf f l + lf f l' := by
  simp [lf]

@[simp] theorem mass_nil : mass [] = 0 := rfl

@[simp] theorem mass_cons (x : Item) (l : List Item) : mass (x :: l) = (iv x).natAbs + mass l := by
  simp [mass]

@[simp] theorem mass_append (l l' : List Item) : mass (l ++ l') = mass l + mass l' := by
  simp [mass]

theorem natAbs_le_mass {x : Item} {l : List Item} (h : x ∈ l) : (iv x).natAbs ≤ mass l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [mass_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

end Basic

theorem merge_nil (ys : List Item) : merge [] ys = ys := rfl

theorem merge_cons_nil (x : Item) (xs : List Item) : merge (x :: xs) [] = x :: xs := rfl

theorem merge_cons_cons (x : Item) (xs : List Item) (y : Item) (ys : List Item) :
    merge (x :: xs) (y :: ys) = cond (Nat.ble x.1 y.1)
      (cond (Nat.beq x.1 y.1) ((x.1, Nat.sub (Nat.add x.2 y.2) OV) :: merge xs ys) (x :: merge xs (y :: ys)))
      (y :: merge (x :: xs) ys) := rfl

theorem iv_comb (c a b : ℕ) (h : (iv (0, a)).natAbs + (iv (0, b)).natAbs ≤ OV) :
    iv (c, Nat.sub (Nat.add a b) OV) = iv (0, a) + iv (0, b) := by
  unfold iv at *
  dsimp only at *
  have e : Nat.sub (Nat.add a b) OV = a + b - OV := rfl
  rw [e]
  generalize OV = O at *
  omega

theorem merge_lf {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ (xs ys : List Item), mass xs + mass ys ≤ OV →
      lf f (merge xs ys) = lf f xs + lf f ys ∧ mass (merge xs ys) ≤ mass xs + mass ys
  | [], ys, _ => by simp [merge_nil]
  | x :: xs, ys, h => by
    induction ys with
    | nil => simp [merge_cons_nil]
    | cons y ys ihy =>
      rw [merge_cons_cons]
      have hx := natAbs_le_mass (List.mem_cons_self (a := x) (l := xs))
      have hy := natAbs_le_mass (List.mem_cons_self (a := y) (l := ys))
      simp only [mass_cons] at h hx hy
      by_cases hle : x.1 ≤ y.1
      · rw [show Nat.ble x.1 y.1 = true from Nat.ble_eq.mpr hle, cond_true]
        by_cases heq : x.1 = y.1
        · rw [show Nat.beq x.1 y.1 = true from Nat.beq_eq.mpr heq, cond_true]
          obtain ⟨h1, h2⟩ := merge_lf f xs ys (by omega)
          have hc : iv (x.1, Nat.sub (Nat.add x.2 y.2) OV) = iv x + iv y := iv_comb x.1 x.2 y.2 (by
            unfold iv at *; dsimp only at *; omega)
          refine ⟨?_, ?_⟩
          · rw [lf_cons, hc, h1]; simp only [lf_cons, heq]; push_cast; ring
          · rw [mass_cons, hc, mass_cons, mass_cons]
            have := Int.natAbs_add_le (iv x) (iv y)
            omega
        · rw [show Nat.beq x.1 y.1 = false from by
            rcases h' : Nat.beq x.1 y.1 with _ | _
            · rfl
            · exact absurd (Nat.beq_eq.mp h') heq, cond_false]
          obtain ⟨h1, h2⟩ := merge_lf f xs (y :: ys) (by rw [mass_cons]; omega)
          refine ⟨?_, ?_⟩
          · simp only [lf_cons, h1]; ring
          · simp only [mass_cons] at h2 ⊢; omega
      · rw [show Nat.ble x.1 y.1 = false from by
          rcases h' : Nat.ble x.1 y.1 with _ | _
          · rfl
          · exact absurd (Nat.ble_eq.mp h') hle, cond_false]
        obtain ⟨h1, h2⟩ := ihy (by rw [mass_cons]; omega)
        refine ⟨?_, ?_⟩
        · simp only [lf_cons] at h1 ⊢; rw [h1]; ring
        · simp only [mass_cons] at h2 ⊢; omega

theorem merge_codes (P : ℕ → Prop) :
    ∀ (xs ys : List Item), (∀ x ∈ xs, P x.1) → (∀ y ∈ ys, P y.1) → ∀ z ∈ merge xs ys, P z.1
  | [], ys, _, hy => by simpa [merge_nil] using hy
  | x :: xs, ys, hx, hy => by
    induction ys with
    | nil => simpa [merge_cons_nil] using hx
    | cons y ys ihy =>
      rw [merge_cons_cons]
      have hx0 : P x.1 := hx x (List.mem_cons_self)
      have hy0 : P y.1 := hy y (List.mem_cons_self)
      have hxs : ∀ z ∈ xs, P z.1 := fun z hz => hx z (List.mem_cons_of_mem _ hz)
      have hys : ∀ z ∈ ys, P z.1 := fun z hz => hy z (List.mem_cons_of_mem _ hz)
      have ih1 := merge_codes P xs ys hxs hys
      have ih2 := merge_codes P xs (y :: ys) hxs hy
      have ih3 := ihy hys
      cases Nat.ble x.1 y.1 <;> cases Nat.beq x.1 y.1 <;>
        simp only [cond_true, cond_false, List.forall_mem_cons] <;>
        first
        | exact ⟨hy0, ih3⟩
        | exact ⟨hx0, ih2⟩
        | exact ⟨hx0, ih1⟩

def lfs {R : Type*} [CommRing R] (f : ℕ → R) (ls : List (List Item)) : R := (ls.map (lf f)).sum

def masss (ls : List (List Item)) : ℕ := (ls.map mass).sum

@[simp] theorem lfs_nil {R : Type*} [CommRing R] (f : ℕ → R) : lfs f [] = 0 := rfl

@[simp] theorem lfs_cons {R : Type*} [CommRing R] (f : ℕ → R) (l : List Item) (ls : List (List Item)) :
    lfs f (l :: ls) = lf f l + lfs f ls := by simp [lfs]

@[simp] theorem masss_nil : masss [] = 0 := rfl

@[simp] theorem masss_cons (l : List Item) (ls : List (List Item)) : masss (l :: ls) = mass l + masss ls := by
  simp [masss]

noncomputable def mpAux (ls : List (List Item)) : Option (List Item) → List (List Item) :=
  List.rec (motive := fun _ => Option (List Item) → List (List Item))
    (fun o => Option.rec [] (fun a => [a]) o)
    (fun l _ ih o => Option.rec (ih (some l)) (fun a => merge a l :: ih none) o) ls

theorem mergePairs_eq (ls : List (List Item)) : mergePairs ls = mpAux ls none := rfl

def optL (o : Option (List Item)) : List (List Item) := o.elim [] fun a => [a]

theorem mpAux_lf {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ (ls : List (List Item)) (o : Option (List Item)), masss (optL o) + masss ls ≤ OV →
      lfs f (mpAux ls o) = lfs f (optL o) + lfs f ls ∧ masss (mpAux ls o) ≤ masss (optL o) + masss ls
  | [], none, _ => by simp [mpAux, optL]
  | [], some a, _ => by simp [mpAux, optL]
  | l :: ls, none, h => by
    have := mpAux_lf f ls (some l) (by simpa [optL] using h)
    simpa [mpAux, optL, add_assoc] using this
  | l :: ls, some a, h => by
    simp only [optL, Option.elim, masss_cons, masss_nil, add_zero] at h
    obtain ⟨h1, h2⟩ := merge_lf f a l (by omega)
    obtain ⟨h3, h4⟩ := mpAux_lf f ls none (by simp [optL]; omega)
    have e : mpAux (l :: ls) (some a) = merge a l :: mpAux ls none := rfl
    rw [e]
    simp only [optL, Option.elim, lfs_cons, lfs_nil, masss_cons, masss_nil, zero_add, add_zero] at h3 h4 ⊢
    refine ⟨?_, ?_⟩
    · rw [h1, h3]; ring
    · omega

theorem mergePairs_lf {R : Type*} [CommRing R] (f : ℕ → R) (ls : List (List Item)) (h : masss ls ≤ OV) :
    lfs f (mergePairs ls) = lfs f ls ∧ masss (mergePairs ls) ≤ masss ls := by
  have := mpAux_lf f ls none (by simpa [optL] using h)
  simpa [mergePairs_eq, optL] using this

theorem sortR_lf {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ (k : ℕ) (ls : List (List Item)), masss ls ≤ OV →
      lfs f (sortR k ls) = lfs f ls ∧ masss (sortR k ls) ≤ masss ls
  | 0, ls, _ => ⟨rfl, le_rfl⟩
  | k + 1, ls, h => by
    obtain ⟨h1, h2⟩ := mergePairs_lf f ls h
    obtain ⟨h3, h4⟩ := sortR_lf f k (mergePairs ls) (h2.trans h)
    exact ⟨(show sortR (k + 1) ls = sortR k (mergePairs ls) from rfl) ▸ h3.trans h1,
      (show sortR (k + 1) ls = sortR k (mergePairs ls) from rfl) ▸ h4.trans h2⟩

theorem singles_lf {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ l : List Item, lfs f (singles l) = lf f l ∧ masss (singles l) = mass l
  | [] => by simp [singles]
  | x :: l => by
    obtain ⟨h1, h2⟩ := singles_lf f l
    have e : singles (x :: l) = [x] :: singles l := rfl
    rw [e, lfs_cons, masss_cons, h1, h2]
    simp

theorem flat_lf {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ ls : List (List Item), lf f (flat ls) = lfs f ls ∧ mass (flat ls) = masss ls
  | [] => by simp [flat]
  | l :: ls => by
    obtain ⟨h1, h2⟩ := flat_lf f ls
    have e : flat (l :: ls) = l ++ flat ls := rfl
    rw [e, lf_append, mass_append, h1, h2]
    simp

theorem dropZero_lf {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ l : List Item, lf f (dropZero l) = lf f l ∧ mass (dropZero l) = mass l
  | [] => by simp [dropZero]
  | x :: l => by
    obtain ⟨h1, h2⟩ := dropZero_lf f l
    have e : dropZero (x :: l) = cond (Nat.beq x.2 OV) (dropZero l) (x :: dropZero l) := rfl
    rw [e]
    by_cases hx : x.2 = OV
    · rw [show Nat.beq x.2 OV = true from Nat.beq_eq.mpr hx, cond_true, h1, h2]
      have : iv x = 0 := by unfold iv; rw [hx]; ring
      simp [this]
    · rw [show Nat.beq x.2 OV = false from by
        rcases h' : Nat.beq x.2 OV with _ | _
        · rfl
        · exact absurd (Nat.beq_eq.mp h') hx, cond_false]
      simp [h1, h2]

theorem msort_lf {R : Type*} [CommRing R] (f : ℕ → R) (l : List Item) (h : mass l ≤ OV) :
    lf f (msort l) = lf f l ∧ mass (msort l) ≤ mass l := by
  obtain ⟨s1, s2⟩ := singles_lf f l
  obtain ⟨r1, r2⟩ := sortR_lf f 20 (singles l) (by rw [s2]; exact h)
  obtain ⟨f1, f2⟩ := flat_lf f (sortR 20 (singles l))
  obtain ⟨d1, d2⟩ := dropZero_lf f (flat (sortR 20 (singles l)))
  unfold msort
  refine ⟨?_, ?_⟩
  · rw [d1, f1, r1, s1]
  · rw [d2, f2]; omega

theorem mpAux_codes (P : ℕ → Prop) :
    ∀ (ls : List (List Item)) (o : Option (List Item)), (∀ l ∈ optL o, ∀ x ∈ l, P x.1) →
      (∀ l ∈ ls, ∀ x ∈ l, P x.1) → ∀ l ∈ mpAux ls o, ∀ x ∈ l, P x.1
  | [], none, _, _ => by simp [mpAux]
  | [], some a, ho, _ => by simpa [mpAux, optL] using ho
  | l :: ls, none, _, hl => by
    have := mpAux_codes P ls (some l) (by simpa [optL] using hl l List.mem_cons_self)
      (fun l' h' => hl l' (List.mem_cons_of_mem _ h'))
    simpa [mpAux] using this
  | l :: ls, some a, ho, hl => by
    have e : mpAux (l :: ls) (some a) = merge a l :: mpAux ls none := rfl
    rw [e]
    intro l' hl'
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact merge_codes P a l (by simpa [optL] using ho) (hl l List.mem_cons_self)
    · exact mpAux_codes P ls none (by simp [optL]) (fun l' h' => hl l' (List.mem_cons_of_mem _ h')) l' hl'

theorem sortR_codes (P : ℕ → Prop) :
    ∀ (k : ℕ) (ls : List (List Item)), (∀ l ∈ ls, ∀ x ∈ l, P x.1) → ∀ l ∈ sortR k ls, ∀ x ∈ l, P x.1
  | 0, _, h => h
  | k + 1, ls, h => sortR_codes P k (mergePairs ls) (mpAux_codes P ls none (by simp [optL]) h)

theorem singles_codes (P : ℕ → Prop) :
    ∀ l : List Item, (∀ x ∈ l, P x.1) → ∀ l' ∈ singles l, ∀ x ∈ l', P x.1
  | [], _ => by simp [singles]
  | x :: l, h => by
    have e : singles (x :: l) = [x] :: singles l := rfl
    rw [e]
    intro l' hl'
    rcases List.mem_cons.mp hl' with rfl | hl'
    · simpa using h x List.mem_cons_self
    · exact singles_codes P l (fun y hy => h y (List.mem_cons_of_mem _ hy)) l' hl'

theorem flat_codes (P : ℕ → Prop) :
    ∀ ls : List (List Item), (∀ l ∈ ls, ∀ x ∈ l, P x.1) → ∀ x ∈ flat ls, P x.1
  | [], _ => by simp [flat]
  | l :: ls, h => by
    have e : flat (l :: ls) = l ++ flat ls := rfl
    rw [e]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h l List.mem_cons_self x hx
    · exact flat_codes P ls (fun l' h' => h l' (List.mem_cons_of_mem _ h')) x hx

theorem dropZero_sub : ∀ l : List Item, ∀ x ∈ dropZero l, x ∈ l
  | [] => by simp [dropZero]
  | y :: l => by
    have e : dropZero (y :: l) = cond (Nat.beq y.2 OV) (dropZero l) (y :: dropZero l) := rfl
    rw [e]
    intro x hx
    cases h : Nat.beq y.2 OV
    · rw [h, cond_false] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (dropZero_sub l x hx)
    · rw [h, cond_true] at hx
      exact List.mem_cons_of_mem _ (dropZero_sub l x hx)

theorem msort_codes (P : ℕ → Prop) (l : List Item) (h : ∀ x ∈ l, P x.1) : ∀ x ∈ msort l, P x.1 := by
  intro x hx
  unfold msort at hx
  exact flat_codes P _ (sortR_codes P 20 _ (singles_codes P l h)) x (dropZero_sub _ x hx)

noncomputable def selB (c : Nat) (l : Bool) (b : Block) : Bool :=
  Nat.beq b.cls c && Kind.rec (motive := fun _ => Bool) (!l) l b.kind

noncomputable def selOuts (c : Nat) (l : Bool) : List Block → List (List Item) → List (List Item)
  | b :: bs, o :: os => if selB c l b then o :: selOuts c l bs os else selOuts c l bs os
  | _, _ => []

theorem classList_nil_left (c : Nat) (l : Bool) (outs : List (List Item)) : classList c l [] outs = [] := rfl

theorem classList_cons_nil (c : Nat) (l : Bool) (b : Block) (bs : List Block) :
    classList c l (b :: bs) [] = [] := rfl

theorem classList_cons_cons (c : Nat) (l : Bool) (b : Block) (bs : List Block) (o : List Item)
    (os : List (List Item)) :
    classList c l (b :: bs) (o :: os) = cond (selB c l b) (merge o (classList c l bs os)) (classList c l bs os) :=
  rfl

theorem classList_lf {R : Type*} [CommRing R] (f : ℕ → R) (c : Nat) (l : Bool) :
    ∀ (bs : List Block) (outs : List (List Item)), masss outs ≤ OV →
      lf f (classList c l bs outs) = lfs f (selOuts c l bs outs) ∧
        mass (classList c l bs outs) ≤ masss (selOuts c l bs outs)
  | [], outs, _ => by cases outs <;> simp [classList_nil_left, selOuts]
  | b :: bs, [], _ => by simp [classList_cons_nil, selOuts]
  | b :: bs, o :: os, h => by
    rw [masss_cons] at h
    obtain ⟨h1, h2⟩ := classList_lf f c l bs os (by omega)
    have hsel : masss (selOuts c l bs os) ≤ masss os := by
      clear h1 h2 h
      induction bs generalizing os with
      | nil => simp [selOuts]
      | cons b' bs ih =>
        cases os with
        | nil => simp [selOuts]
        | cons o' os =>
          simp only [selOuts]
          split_ifs
          · simp only [masss_cons]; have := ih os; omega
          · simp only [masss_cons]; have := ih os; omega
    rw [classList_cons_cons]
    simp only [selOuts]
    cases hb : selB c l b
    · simp only [cond_false, Bool.false_eq_true, if_false]
      exact ⟨h1, h2⟩
    · simp only [cond_true, if_true]
      obtain ⟨h3, h4⟩ := merge_lf f o (classList c l bs os) (by omega)
      refine ⟨?_, ?_⟩
      · rw [h3, h1, lfs_cons]
      · rw [masss_cons]; omega

theorem classList_codes (P : ℕ → Prop) (c : Nat) (l : Bool) :
    ∀ (bs : List Block) (outs : List (List Item)), (∀ o ∈ outs, ∀ x ∈ o, P x.1) →
      ∀ x ∈ classList c l bs outs, P x.1
  | [], outs, _ => by cases outs <;> simp [classList_nil_left]
  | b :: bs, [], _ => by simp [classList_cons_nil]
  | b :: bs, o :: os, h => by
    rw [classList_cons_cons]
    have ih := classList_codes P c l bs os (fun o' h' => h o' (List.mem_cons_of_mem _ h'))
    cases selB c l b
    · exact ih
    · exact merge_codes P o _ (h o List.mem_cons_self) ih

end Distinct67.WPF
end Src_Distinct67_WPF_SoundList

section Src_Distinct67_WPF_SoundCode

open Finset

namespace Distinct67.WPF

attribute [local irreducible] PM OV OZ

abbrev K24 := Fin 24 →₀ ℕ

noncomputable def kd (n : ℕ) : K24 := Finsupp.equivFunOnFinite.symm fun i => dg 257 n i

@[simp] theorem kd_apply (n : ℕ) (i : Fin 24) : kd n i = dg 257 n i := rfl

def enc (K : K24) : ℕ := ∑ i : Fin 24, K i * 257 ^ (i : ℕ)

noncomputable def dp (n : ℕ) : Sym2 K24 := s(kd (n % PM), kd (n / PM))

def Small (d n : ℕ) : Prop := n < 257 ^ 24 ∧ ∀ i : Fin 24, kd n i ≤ d

instance (d n : ℕ) : Decidable (Small d n) :=
  decidable_of_iff (n < 257 ^ 24 ∧ ∀ i : Fin 24, dg 257 n i ≤ d) Iff.rfl

theorem enc_eq_range (K : K24) :
    enc K = ∑ i ∈ range 24, (if h : i < 24 then K ⟨i, h⟩ else 0) * 257 ^ i := by
  unfold enc
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos i.2]

theorem kd_enc (K : K24) (hK : ∀ i, K i < 257) : kd (enc K) = K := by
  ext i
  rw [kd_apply, enc_eq_range, dg_sum (by norm_num) _ 24 i i.2]
  · rw [dif_pos i.2]
  · intro j hj; rw [dif_pos hj]; exact hK _

theorem enc_lt (K : K24) (hK : ∀ i, K i < 257) : enc K < 257 ^ 24 := by
  rw [enc_eq_range]
  refine sum_digits_lt (by norm_num) _ 24 fun j hj => ?_
  rw [dif_pos hj]; exact hK _

theorem enc_kd {n : ℕ} (hn : n < 257 ^ 24) : enc (kd n) = n := by
  rw [enc_eq_range]
  conv_rhs => rw [eq_sum_dg (by norm_num) 24 n hn]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dif_pos (mem_range.mp hi), kd_apply]

theorem enc_add (K K' : K24) : enc (K + K') = enc K + enc K' := by
  unfold enc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.add_apply, add_mul]

theorem kd_injOn {n n' : ℕ} (hn : n < 257 ^ 24) (hn' : n' < 257 ^ 24) (h : kd n = kd n') : n = n' := by
  rw [← enc_kd hn, ← enc_kd hn', h]

theorem kd_add {d d' a b : ℕ} (ha : Small d a) (hb : Small d' b) (hd : d + d' < 257) :
    kd (a + b) = kd a + kd b ∧ Small (d + d') (a + b) := by
  have hK : ∀ i, (kd a + kd b) i < 257 := fun i => by
    rw [Finsupp.add_apply]; have := ha.2 i; have := hb.2 i; omega
  have e : a + b = enc (kd a + kd b) := by rw [enc_add, enc_kd ha.1, enc_kd hb.1]
  have h1 : kd (a + b) = kd a + kd b := by rw [e, kd_enc _ hK]
  refine ⟨h1, ?_, fun i => ?_⟩
  · rw [e]; exact enc_lt _ hK
  · rw [h1, Finsupp.add_apply]; have := ha.2 i; have := hb.2 i; omega

theorem Small.mono {d d' n : ℕ} (h : Small d n) (hd : d ≤ d') : Small d' n :=
  ⟨h.1, fun i => (h.2 i).trans hd⟩

theorem small_zero (d : ℕ) : Small d 0 := ⟨by norm_num, fun i => by simp [dg]⟩

theorem pow24_lt_PM : 257 ^ 24 < PM := by unfold PM; norm_num

theorem pc_eq (a c : ℕ) : pc a c = if a ≤ c then c + a * PM else a + c * PM := by
  unfold pc
  by_cases h : a ≤ c
  · rw [if_pos h, show Nat.ble a c = true from Nat.ble_eq.mpr h, cond_true, Nat.add_eq, Nat.mul_eq]
  · rw [if_neg h, show Nat.ble a c = false from by
      rcases h' : Nat.ble a c with _ | _
      · rfl
      · exact absurd (Nat.ble_eq.mp h') h, cond_false, Nat.add_eq, Nat.mul_eq]

theorem pc_comm (a c : ℕ) : pc a c = pc c a := by
  rw [pc_eq, pc_eq]
  by_cases h : a ≤ c
  · by_cases h' : c ≤ a
    · have : a = c := le_antisymm h h'; subst this; rfl
    · rw [if_pos h, if_neg h']
  · rw [if_neg h, if_pos (not_le.mp h).le]

theorem pc_mod_div {a c : ℕ} (ha : a < PM) (hc : c < PM) :
    (pc a c % PM = max a c ∧ pc a c / PM = min a c) := by
  have hP : 0 < PM := lt_of_le_of_lt (Nat.zero_le _) ha
  rw [pc_eq]
  by_cases h : a ≤ c
  · rw [if_pos h, max_eq_right h, min_eq_left h]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    · rw [Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hc, zero_add]
  · rw [if_neg h, max_eq_left (by omega), min_eq_right (by omega)]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    · rw [Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt ha, zero_add]

theorem dp_pc {a c : ℕ} (ha : a < PM) (hc : c < PM) : dp (pc a c) = s(kd a, kd c) := by
  unfold dp
  obtain ⟨h1, h2⟩ := pc_mod_div ha hc
  rw [h1, h2]
  by_cases h : a ≤ c
  · rw [max_eq_right h, min_eq_left h, Sym2.eq_swap]
  · rw [max_eq_left (by omega), min_eq_right (by omega)]

def PSmall (d n : ℕ) : Prop := ∃ a c, Small d a ∧ Small d c ∧ n = pc a c

theorem Small.lt_PM {d n : ℕ} (h : Small d n) : n < PM := h.1.trans pow24_lt_PM

theorem dp_injOn {d d' n n' : ℕ} (hn : PSmall d n) (hn' : PSmall d' n') (h : dp n = dp n') : n = n' := by
  obtain ⟨a, c, ha, hc, rfl⟩ := hn
  obtain ⟨a', c', ha', hc', rfl⟩ := hn'
  rw [dp_pc ha.lt_PM hc.lt_PM, dp_pc ha'.lt_PM hc'.lt_PM] at h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [kd_injOn ha.1 ha'.1 h1, kd_injOn hc.1 hc'.1 h2]
  · rw [kd_injOn ha.1 hc'.1 h1, kd_injOn hc.1 ha'.1 h2, pc_comm]

def lenTab : List ℕ := [8, 8, 8, 8, 8, 8, 8, 8, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 16]

theorem lenTab_length : lenTab.length = 24 := rfl

def flen16 (i : Fin 24) : ℕ := lenTab.get ⟨i, by rw [lenTab_length]; exact i.2⟩

theorem len16_gen (ls : List ℕ) : ∀ x : ℕ,
    (List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun l _ ih x => Nat.add (Nat.mul (Nat.mod x 257) l) (ih (Nat.div x 257))) ls) x =
      ∑ i ∈ range ls.length, dg 257 x i * ls.getD i 0 := by
  induction ls with
  | nil => intro x; simp
  | cons l ls ih =>
    intro x
    show x % 257 * l + _ = _
    rw [show Nat.div x 257 = x / 257 from rfl, ih, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, dg, pow_zero, Nat.div_one]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm (257 ^ i)]

theorem len16_eq (n : ℕ) : len16 n = ∑ i : Fin 24, kd n i * flen16 i := by
  refine (len16_gen lenTab n).trans ?_
  rw [lenTab_length, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kd_apply, flen16, List.getD_eq_getElem _ _ (by rw [lenTab_length]; exact i.2)]
  rfl

end Distinct67.WPF
end Src_Distinct67_WPF_SoundCode

section Src_Distinct67_WPF_SoundRow

open Finset

namespace Distinct67.WPF

attribute [local irreducible] PM OV OZ

abbrev BF : ℕ := 2 ^ 78

def fint (A k : ℕ) : ℤ := (dg BF A k : ℤ) - 2 ^ 33

def zint (n A A' : ℕ) : ℤ := ∑ k ∈ range n, fint A k * fint A' k

theorem zint_comm (n A A' : ℕ) : zint n A A' = zint n A' A := by
  unfold zint; exact sum_congr rfl fun k _ => mul_comm _ _

theorem wF_eq : wF = 78 := rfl
theorem offF_eq : offF = 2 ^ 33 := by unfold offF; norm_num
theorem OZ_eq : OZ = 2 ^ 76 := by unfold OZ; norm_num

theorem shl_eq (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
theorem shr_eq (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
theorem nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl

theorem shiftLeft_one (w : ℕ) : Nat.shiftLeft 1 w = 2 ^ w := by
  rw [shl_eq, one_mul]

theorem rev_state (w x : ℕ) : ∀ j : ℕ,
    (Nat.rec (motive := fun _ => ℕ × ℕ) (x, 0) (fun _ p => revStep w p) j) =
      (x / (2 ^ w) ^ j, ∑ k ∈ range j, dg (2 ^ w) x k * (2 ^ w) ^ (j - 1 - k))
  | 0 => by simp
  | j + 1 => by
    show revStep w (Nat.rec (motive := fun _ => ℕ × ℕ) (x, 0) (fun _ p => revStep w p) j) = _
    rw [rev_state w x j]
    unfold revStep
    simp only [shr_eq, shl_eq, shiftLeft_one, nmod, Nat.add_eq]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [Nat.div_div_eq_div_mul, pow_succ]
    · dsimp only
      rw [sum_range_succ, sum_mul]
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        rw [mem_range] at hk
        rw [mul_assoc, ← pow_succ]
        congr 2
        omega
      · simp [dg]

theorem rev_eq (w n x : ℕ) : rev w n x = ∑ k ∈ range n, dg (2 ^ w) x k * (2 ^ w) ^ (n - 1 - k) := by
  unfold rev
  rw [rev_state]

theorem ones_eq (w : ℕ) : ∀ n, ones w n = ∑ k ∈ range n, (2 ^ w) ^ k
  | 0 => rfl
  | n + 1 => by
    show Nat.add 1 (Nat.shiftLeft (ones w n) w) = _
    rw [ones_eq w n, shl_eq, sum_range_succ', pow_zero, sum_mul, Nat.add_eq, add_comm]
    simp only [pow_succ]

theorem dg_land (A M k : ℕ) : dg BF (A &&& M) k = dg BF A k &&& dg BF M k := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [dg, BF, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_land]
  cases decide (j < 78) <;> simp

theorem lt_of_land_mask {x : ℕ} (hx : x < 2 ^ 78) (h : x &&& (2 ^ 78 - 2 ^ 34) = 0) : x < 2 ^ 34 := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_cases hj' : j < 78
  · have hm : (2 ^ 78 - 2 ^ 34 : ℕ).testBit j = true := by
      have : ∀ j : Fin 78, 34 ≤ (j : ℕ) → (2 ^ 78 - 2 ^ 34 : ℕ).testBit j = true := by decide
      exact this ⟨j, hj'⟩ hj
    have := congrArg (fun y => y.testBit j) h
    simp only [Nat.testBit_land, hm, Bool.and_true, Nat.zero_testBit] at this
    exact this
  · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem rowOK_digits {n A : ℕ} (h : rowOK n A = true) : A < BF ^ n ∧ ∀ k < n, dg BF A k < 2 ^ 34 := by
  unfold rowOK at h
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, shiftLeft_one, wF_eq, shiftLeft_one, shiftLeft_one] at h
  obtain ⟨h1, h2⟩ := h
  have hA : A < BF ^ n := by rw [BF, ← pow_mul]; exact h1
  refine ⟨hA, fun k hk => ?_⟩
  have hM : dg BF (ones 78 n * (2 ^ 78 - 2 ^ 34)) k = 2 ^ 78 - 2 ^ 34 := by
    have e : ones 78 n * (2 ^ 78 - 2 ^ 34) = ∑ i ∈ range n, (fun _ => 2 ^ 78 - 2 ^ 34) i * BF ^ i := by
      rw [ones_eq, sum_mul]; exact sum_congr rfl fun i _ => mul_comm _ _
    rw [e]; exact dg_sum (by norm_num) _ n k hk (fun _ _ => by norm_num)
  have h3 := dg_land A (ones 78 n * (2 ^ 78 - 2 ^ 34)) k
  have h2' : A &&& (ones 78 n * (2 ^ 78 - 2 ^ 34)) = 0 := h2
  rw [h2', hM] at h3
  simp only [dg, Nat.zero_div, Nat.zero_mod] at h3
  exact lt_of_land_mask (Nat.mod_lt _ (by norm_num)) h3.symm

theorem fint_abs_le {n A : ℕ} (h : rowOK n A = true) {k : ℕ} (hk : k < n) : |fint A k| ≤ 2 ^ 33 := by
  have := (rowOK_digits h).2 k hk
  unfold fint
  rw [abs_le]
  constructor <;> push_cast <;> omega

theorem zint_abs_le {n A A' : ℕ} (h : rowOK n A = true) (h' : rowOK n A' = true) :
    |zint n A A'| ≤ n * 2 ^ 66 := by
  unfold zint
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ range n, |fint A k * fint A' k| ≤ ∑ _k ∈ range n, (2 ^ 66 : ℤ) := by
        refine sum_le_sum fun k hk => ?_
        rw [mem_range] at hk
        rw [abs_mul, show (2 ^ 66 : ℤ) = 2 ^ 33 * 2 ^ 33 by norm_num]
        exact mul_le_mul (fint_abs_le h hk) (fint_abs_le h' hk) (abs_nonneg _) (by norm_num)
    _ = n * 2 ^ 66 := by simp

theorem bconst_SH (n : ℕ) : (bconst n).SH = 78 * (n - 1) := rfl
theorem bconst_MW (n : ℕ) : (bconst n).MW = BF := by show Nat.shiftLeft 1 wF = _; rw [shiftLeft_one]; rfl
theorem bconst_C1 (n : ℕ) : (bconst n).C1 = n * 2 ^ 66 + 2 ^ 76 := by
  show Nat.add (Nat.mul n (Nat.mul offF offF)) OZ = _
  rw [Nat.add_eq, Nat.mul_eq, Nat.mul_eq, offF_eq, OZ_eq]; ring
theorem bconst_ON (n : ℕ) : (bconst n).ON = ∑ k ∈ range n, BF ^ k := ones_eq 78 n
theorem bconst_n (n : ℕ) : (bconst n).n = n := rfl

theorem shift_mod_eq_dg (n x : ℕ) (hn : 1 ≤ n) : Nat.mod (Nat.shiftRight x (78 * (n - 1))) BF = dg BF x (n - 1) := by
  rw [show Nat.mod (Nat.shiftRight x (78 * (n - 1))) BF = x >>> (78 * (n - 1)) % BF from rfl,
    Nat.shiftRight_eq_div_pow, dg, BF, pow_mul]

theorem digit_sum {n A : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (h : rowOK n A = true) :
    dg BF (A * (bconst n).ON) (n - 1) = ∑ k ∈ range n, dg BF A k := by
  obtain ⟨hA, hd⟩ := rowOK_digits h
  rw [bconst_ON]
  have e : (∑ k ∈ range n, BF ^ k) = ∑ k ∈ range n, 1 * BF ^ (n - 1 - k) := by
    rw [← sum_range_reflect]
    exact sum_congr rfl fun k hk => by rw [one_mul]
  rw [e]
  conv_lhs => rw [eq_sum_dg (by norm_num) n A hA]
  rw [kron_dot (by norm_num) n (by omega) (fun k => dg BF A k) (fun _ => 1)]
  · simp
  · refine fun d _ => conv_lt (fun k => dg BF A k) (fun _ => 1) (M := 2 ^ 34) (fun i hi => (hd i hi).le)
      (fun _ _ => by norm_num) ?_ d
    calc n * (2 ^ 34 * 2 ^ 34) ≤ 1000 * (2 ^ 34 * 2 ^ 34) := Nat.mul_le_mul_right _ hn2
      _ < BF := by norm_num

theorem digit_dot {n A A' : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (h : rowOK n A = true) (h' : rowOK n A' = true) :
    dg BF (A * rev wF n A') (n - 1) = ∑ k ∈ range n, dg BF A k * dg BF A' k := by
  obtain ⟨hA, hd⟩ := rowOK_digits h
  obtain ⟨-, hd'⟩ := rowOK_digits h'
  rw [rev_eq, wF_eq]
  conv_lhs => rw [eq_sum_dg (by norm_num) n A hA]
  rw [kron_dot (by norm_num) n (by omega) (fun k => dg BF A k) (fun k => dg BF A' k)]
  refine fun d _ => conv_lt (fun k => dg BF A k) (fun k => dg BF A' k) (M := 2 ^ 34) (fun i hi => (hd i hi).le)
    (fun i hi => (hd' i hi).le) ?_ d
  calc n * (2 ^ 34 * 2 ^ 34) ≤ 1000 * (2 ^ 34 * 2 ^ 34) := Nat.mul_le_mul_right _ hn2
    _ < BF := by norm_num

theorem zoff_eq {n A A' : ℕ} (pw pw' : List ℕ) (hn : 1 ≤ n) (hn2 : n ≤ 1000) (h : rowOK n A = true)
    (h' : rowOK n A' = true) :
    ((zoff (bconst n) (prepRow (bconst n) A pw).A (prepRow (bconst n) A pw).dsO (prepRow (bconst n) A' pw').B
      (prepRow (bconst n) A' pw').dsO : ℕ) : ℤ) = zint n A A' + 2 ^ 76 := by
  show ((Nat.sub (Nat.add (Nat.mod (Nat.shiftRight (Nat.mul A (rev wF (bconst n).n A')) (bconst n).SH) (bconst n).MW)
    (bconst n).C1) (Nat.add (Nat.mul offF (Nat.mod (Nat.shiftRight (Nat.mul A (bconst n).ON) (bconst n).SH)
      (bconst n).MW)) (Nat.mul offF (Nat.mod (Nat.shiftRight (Nat.mul A' (bconst n).ON) (bconst n).SH)
      (bconst n).MW))) : ℕ) : ℤ) = _
  rw [bconst_n, bconst_SH, bconst_MW, bconst_C1, shift_mod_eq_dg _ _ hn, shift_mod_eq_dg _ _ hn,
    shift_mod_eq_dg _ _ hn, show Nat.mul A (rev wF n A') = A * rev wF n A' from rfl,
    show Nat.mul A (bconst n).ON = A * (bconst n).ON from rfl,
    show Nat.mul A' (bconst n).ON = A' * (bconst n).ON from rfl,
    digit_dot hn hn2 h h', digit_sum hn hn2 h, digit_sum hn hn2 h', offF_eq]
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]

  have key : ((∑ k ∈ range n, dg BF A k * dg BF A' k + (n * 2 ^ 66 + 2 ^ 76) : ℕ) : ℤ) -
      ((2 ^ 33 * ∑ k ∈ range n, dg BF A k + 2 ^ 33 * ∑ k ∈ range n, dg BF A' k : ℕ) : ℤ) = zint n A A' + 2 ^ 76 := by
    unfold zint fint
    clear h h' hn hn2
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [sum_range_succ] at ih ⊢
      push_cast at ih ⊢
      linear_combination ih
  have hz := zint_abs_le h h'
  have hpos : 0 ≤ zint n A A' + 2 ^ 76 := by
    have : (n : ℤ) * 2 ^ 66 ≤ 2 ^ 76 := by
      have : (n : ℤ) ≤ 1000 := by exact_mod_cast hn2
      nlinarith
    rw [abs_le] at hz; linarith [hz.1]
  have hle : 2 ^ 33 * ∑ k ∈ range n, dg BF A k + 2 ^ 33 * ∑ k ∈ range n, dg BF A' k ≤
      ∑ k ∈ range n, dg BF A k * dg BF A' k + (n * 2 ^ 66 + 2 ^ 76) := by
    have : (0 : ℤ) ≤ ((∑ k ∈ range n, dg BF A k * dg BF A' k + (n * 2 ^ 66 + 2 ^ 76) : ℕ) : ℤ) -
        ((2 ^ 33 * ∑ k ∈ range n, dg BF A k + 2 ^ 33 * ∑ k ∈ range n, dg BF A' k : ℕ) : ℤ) := by
      rw [key]; exact hpos
    exact_mod_cast sub_nonneg.mp this
  rw [Nat.cast_sub hle, key]

end Distinct67.WPF
end Src_Distinct67_WPF_SoundRow

section Src_Distinct67_WPF_SoundMom

open Finset

namespace Distinct67.WPF

attribute [local irreducible] PM OV OZ

section

variable {R : Type*} [CommRing R] (f : ℕ → R)

def sgn (a b : UTerm) : ℤ := cond (Bool.xor a.neg b.neg) (-1) 1

def tcode (a b : UTerm) : ℕ := pc (a.A + b.C) (a.C + b.A)

def Ent (u u' : List UTerm) : R := (u.map fun a => (u'.map fun b => ((sgn a b : ℤ) : R) * f (tcode a b)).sum).sum

theorem list_sum_comm {α β : Type*} (u : List α) (u' : List β) (F : α → β → R) :
    (u.map fun a => (u'.map fun b => F a b).sum).sum = (u'.map fun b => (u.map fun a => F a b).sum).sum := by
  induction u with
  | nil => simp
  | cons a u ih => simp only [List.map_cons, List.sum_cons, ih, ← List.sum_map_add]

theorem sgn_comm (a b : UTerm) : sgn a b = sgn b a := by unfold sgn; rw [Bool.xor_comm]

theorem tcode_comm (a b : UTerm) : tcode a b = tcode b a := by
  unfold tcode; rw [pc_comm, Nat.add_comm a.C, Nat.add_comm a.A]

theorem Ent_comm (u u' : List UTerm) : Ent f u u' = Ent f u' u := by
  unfold Ent; rw [list_sum_comm]; simp only [sgn_comm, tcode_comm]

theorem itm_eq (mk t : ℕ) (a b : UTerm) : (itm mk t a b).1 = tcode a b := rfl

theorem itm_snd (mk t : ℕ) (a b : UTerm) : (itm mk t a b).2 =
    cond (Bool.xor a.neg b.neg) (Nat.sub (Nat.add OV (Nat.mul mk OZ)) (Nat.mul mk t))
      (Nat.sub (Nat.add OV (Nat.mul mk t)) (Nat.mul mk OZ)) := by
  unfold itm; rfl

theorem iv_itm {mk t : ℕ} {z : ℤ} (ht : (t : ℤ) = z + OZ) (hz : |(mk : ℤ) * z| ≤ OV) (a b : UTerm) :
    iv (itm mk t a b) = sgn a b * (mk * z) := by
  unfold iv sgn
  rw [itm_snd]
  rw [abs_le] at hz
  rcases Bool.eq_false_or_eq_true (Bool.xor a.neg b.neg) with h | h
  · rw [h, cond_true, cond_true]
    rw [show (OV.add (mk.mul OZ)).sub (mk.mul t) = OV + mk * OZ - mk * t from rfl]
    have h1 : mk * t ≤ OV + mk * OZ := by
      have : (mk : ℤ) * t ≤ OV + mk * OZ := by rw [ht]; nlinarith
      exact_mod_cast this
    rw [Nat.cast_sub h1]; push_cast; rw [ht]; ring
  · rw [h, cond_false, cond_false]
    rw [show (OV.add (mk.mul t)).sub (mk.mul OZ) = OV + mk * t - mk * OZ from rfl]
    have h1 : mk * OZ ≤ OV + mk * t := by
      have : (mk : ℤ) * OZ ≤ OV + mk * t := by rw [ht]; nlinarith
      exact_mod_cast this
    rw [Nat.cast_sub h1]; push_cast; rw [ht]; ring
theorem sgn_abs (a b : UTerm) : |sgn a b| = 1 := by
  unfold sgn
  rcases Bool.eq_false_or_eq_true (Bool.xor a.neg b.neg) with h | h <;> rw [h] <;> simp

theorem momItems_lf {mk t : ℕ} {z : ℤ} (ht : (t : ℤ) = z + OZ) (hz : |(mk : ℤ) * z| ≤ OV)
    (uX uY : List UTerm) (hX : uX.length ≤ 2) (hY : uY.length ≤ 2) (tail : List Item) :
    lf f (momItems mk t uX uY tail) = ((mk * z : ℤ) : R) * Ent f uX uY + lf f tail ∧
      mass (momItems mk t uX uY tail) ≤ 4 * (mk * z).natAbs + mass tail := by
  have hi := fun a b => iv_itm (a := a) (b := b) ht hz
  have hm : ∀ a b, (iv (itm mk t a b)).natAbs = (mk * z).natAbs := fun a b => by
    rw [hi, Int.natAbs_mul]; have := sgn_abs a b; rw [Int.abs_eq_natAbs] at this
    rw [show (sgn a b).natAbs = 1 by omega, one_mul]
  match uX, uY, hX, hY with
  | [], _, _, _ => simp [momItems, Ent]
  | [_], [], _, _ => simp [momItems, Ent]
  | [_, _], [], _, _ => simp [momItems, Ent]
  | [a], [b], _, _ =>
    refine ⟨?_, ?_⟩
    · show lf f (itm mk t a b :: tail) = _
      simp only [lf_cons, hi, itm_eq, Ent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; ring
    · show mass (itm mk t a b :: tail) ≤ _
      rw [mass_cons, hm]; omega
  | [a], [b, b2], _, _ =>
    refine ⟨?_, ?_⟩
    · show lf f (itm mk t a b :: itm mk t a b2 :: tail) = _
      simp only [lf_cons, hi, itm_eq, Ent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; ring
    · show mass (itm mk t a b :: itm mk t a b2 :: tail) ≤ _
      rw [mass_cons, mass_cons, hm, hm]; omega
  | [a, a2], [b], _, _ =>
    refine ⟨?_, ?_⟩
    · show lf f (itm mk t a b :: itm mk t a2 b :: tail) = _
      simp only [lf_cons, hi, itm_eq, Ent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; ring
    · show mass (itm mk t a b :: itm mk t a2 b :: tail) ≤ _
      rw [mass_cons, mass_cons, hm, hm]; omega
  | [a, a2], [b, b2], _, _ =>
    refine ⟨?_, ?_⟩
    · show lf f (itm mk t a b :: itm mk t a b2 :: itm mk t a2 b :: itm mk t a2 b2 :: tail) = _
      simp only [lf_cons, hi, itm_eq, Ent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; ring
    · show mass (itm mk t a b :: itm mk t a b2 :: itm mk t a2 b :: itm mk t a2 b2 :: tail) ≤ _
      rw [mass_cons, mass_cons, mass_cons, mass_cons, hm, hm, hm, hm]; omega
  | _ :: _ :: _ :: _, _, h, _ => simp at h
  | [_], _ :: _ :: _ :: _, _, h => simp at h
  | [_, _], _ :: _ :: _ :: _, _, h => simp at h

abbrev MRow := List UTerm × ℕ

noncomputable def mkPG (bc : BConst) (p : MRow) : PGroup := ⟨0, p.1, [prepRow bc p.2 [0]]⟩

def MRowOK (n : ℕ) (p : MRow) : Prop := rowOK n p.2 = true ∧ p.1.length ≤ 2

def pairT (n k : ℕ) (p q : MRow) : R := ((k * zint n p.2 q.2 : ℤ) : R) * Ent f p.1 q.1

def TL (n k : ℕ) (L : List MRow) : R := (L.map fun p => (L.map fun q => pairT f n k p q).sum).sum

theorem pairT_comm (n k : ℕ) (p q : MRow) : pairT f n k p q = pairT f n k q p := by
  unfold pairT; rw [zint_comm, Ent_comm]

theorem entry_bound {n k : ℕ} {p q : MRow} (hp : MRowOK n p) (hq : MRowOK n q) (mk : ℕ) (hmk : mk ≤ 2 * k) :
    |(mk : ℤ) * zint n p.2 q.2| ≤ 2 * k * (n * 2 ^ 66) := by
  rw [abs_mul, Nat.abs_cast]
  have := zint_abs_le hp.1 hq.1
  have h0 : (0 : ℤ) ≤ n * 2 ^ 66 := by positivity
  calc (mk : ℤ) * |zint n p.2 q.2| ≤ (2 * k : ℤ) * (n * 2 ^ 66) :=
        mul_le_mul (by exact_mod_cast hmk) this (abs_nonneg _) (by positivity)
    _ = 2 * k * (n * 2 ^ 66) := by ring

def G1 (n k : ℕ) : List MRow → R
  | [] => 0
  | p :: L => pairT f n k p p + (L.map fun q => 2 * pairT f n k p q).sum + G1 n k L

def Cr (n k : ℕ) (L L' : List MRow) : R := (L.map fun p => (L'.map fun q => 2 * pairT f n k p q).sum).sum

theorem G1_eq_TL (n k : ℕ) : ∀ L : List MRow, G1 f n k L = TL f n k L
  | [] => rfl
  | p :: L => by
    rw [G1, G1_eq_TL n k L]
    have h1 : TL f n k (p :: L) = pairT f n k p p + (L.map fun q => pairT f n k p q).sum +
        (L.map fun q => pairT f n k q p).sum + TL f n k L := by
      unfold TL; simp only [List.map_cons, List.sum_cons, List.sum_map_add]; ring
    have h2 : (L.map fun q => pairT f n k q p).sum = (L.map fun q => pairT f n k p q).sum := by
      congr 1; exact List.map_congr_left fun q _ => pairT_comm f n k q p
    have e2 : (L.map fun q => 2 * pairT f n k p q).sum =
        (L.map fun q => pairT f n k p q).sum + (L.map fun q => pairT f n k p q).sum := by
      rw [← List.sum_map_add]; congr 1; exact List.map_congr_left fun q _ => two_mul _
    rw [h1, h2, e2]; ring

theorem TL_append (n k : ℕ) (C R' : List MRow) :
    TL f n k (C ++ R') = TL f n k C + Cr f n k C R' + TL f n k R' := by
  unfold TL Cr
  simp only [List.map_append, List.sum_append, List.sum_map_add]
  have : (R'.map fun p => (C.map fun q => pairT f n k p q).sum).sum =
      (C.map fun q => (R'.map fun p => pairT f n k q p).sum).sum := by
    rw [list_sum_comm]; simp only [pairT_comm f n k]
  rw [this]
  have e2 : (C.map fun p => (R'.map fun q => 2 * pairT f n k p q).sum).sum =
      (C.map fun p => (R'.map fun q => pairT f n k p q).sum).sum +
        (C.map fun p => (R'.map fun q => pairT f n k p q).sum).sum := by
    rw [← List.sum_map_add]; congr 1; refine List.map_congr_left fun p _ => ?_
    rw [← List.sum_map_add]; congr 1; exact List.map_congr_left fun q _ => two_mul _
  rw [e2]; ring

variable {f}

theorem momRest_lf {n k : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (hOV : 2 * k * (n * 2 ^ 66) ≤ (OV : ℤ))
    (p : MRow) (hp : MRowOK n p) :
    ∀ (L : List MRow) (tail : List Item), (∀ q ∈ L, MRowOK n q) →
      lf f (momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0]) (L.map (mkPG (bconst n))) tail) =
        (L.map fun q => 2 * pairT f n k p q).sum + lf f tail ∧
      mass (momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0]) (L.map (mkPG (bconst n))) tail) ≤
        L.length * (8 * k * (n * 2 ^ 66)) + mass tail
  | [], tail, _ => by simp [momRest]
  | q :: L, tail, hL => by
    have hq := hL q List.mem_cons_self
    obtain ⟨h1, h2⟩ := momRest_lf hn hn2 hOV p hp L tail (fun q' h' => hL q' (List.mem_cons_of_mem _ h'))
    have e : momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0])
        ((q :: L).map (mkPG (bconst n))) tail =
      momItems (Nat.mul 2 k) (zoff (bconst n) (prepRow (bconst n) p.2 [0]).A (prepRow (bconst n) p.2 [0]).dsO
        (prepRow (bconst n) q.2 [0]).B (prepRow (bconst n) q.2 [0]).dsO) p.1 q.1
        (momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0]) (L.map (mkPG (bconst n))) tail) := rfl
    have hb := entry_bound (k := k) hp hq (Nat.mul 2 k) (by rw [Nat.mul_eq])
    obtain ⟨h3, h4⟩ := momItems_lf f (by rw [zoff_eq [0] [0] hn hn2 hp.1 hq.1, OZ_eq]; push_cast; ring)
      (hb.trans hOV) p.1 q.1 hp.2 hq.2 _
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [h3, h1, List.map_cons, List.sum_cons, pairT, Nat.mul_eq]; push_cast; ring
    · refine h4.trans ?_
      rw [List.length_cons]
      have : (((Nat.mul 2 k : ℕ) : ℤ) * zint n p.2 q.2).natAbs ≤ 2 * k * (n * 2 ^ 66) := by
        have := hb; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
      nlinarith

theorem momGroups_lf {n k : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (hOV : 2 * k * (n * 2 ^ 66) ≤ (OV : ℤ)) :
    ∀ L : List MRow, (∀ q ∈ L, MRowOK n q) →
      lf f (momGroups (bconst n) k (L.map (mkPG (bconst n)))) = G1 f n k L ∧
      mass (momGroups (bconst n) k (L.map (mkPG (bconst n)))) ≤ L.length ^ 2 * (8 * k * (n * 2 ^ 66))
  | [], _ => by simp [momGroups, G1]
  | p :: L, hL => by
    have hp := hL p List.mem_cons_self
    have hL' : ∀ q ∈ L, MRowOK n q := fun q h => hL q (List.mem_cons_of_mem _ h)
    obtain ⟨h1, h2⟩ := momGroups_lf hn hn2 hOV L hL'
    obtain ⟨h3, h4⟩ := momRest_lf (f := f) hn hn2 hOV p hp L
      (momGroups (bconst n) k (L.map (mkPG (bconst n)))) hL'
    have e : momGroups (bconst n) k ((p :: L).map (mkPG (bconst n))) =
      momItems k (zoff (bconst n) (prepRow (bconst n) p.2 [0]).A (prepRow (bconst n) p.2 [0]).dsO
        (prepRow (bconst n) p.2 [0]).B (prepRow (bconst n) p.2 [0]).dsO) p.1 p.1
        (momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0]) (L.map (mkPG (bconst n)))
          (momGroups (bconst n) k (L.map (mkPG (bconst n))))) := rfl
    have hb := entry_bound (k := k) hp hp k (by omega)
    obtain ⟨h5, h6⟩ := momItems_lf f (by rw [zoff_eq [0] [0] hn hn2 hp.1 hp.1, OZ_eq]; push_cast; ring)
      (hb.trans hOV) p.1 p.1 hp.2 hp.2
      (momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0]) (L.map (mkPG (bconst n)))
          (momGroups (bconst n) k (L.map (mkPG (bconst n)))))
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [h5, h3, h1, G1, pairT]; ring
    · refine h6.trans ?_
      have hz : ((k : ℤ) * zint n p.2 p.2).natAbs ≤ 2 * k * (n * 2 ^ 66) := by
        have := hb; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
      rw [List.length_cons]
      have e0 : 4 * (2 * k * (n * 2 ^ 66)) = 8 * k * (n * 2 ^ 66) := by ring
      generalize hMb : 8 * k * (n * 2 ^ 66) = Mb at h2 h4 e0 ⊢
      have hz' : 4 * ((k : ℤ) * zint n p.2 p.2).natAbs ≤ Mb := by omega
      have e2 : (L.length + 1) ^ 2 * Mb = L.length ^ 2 * Mb + 2 * (L.length * Mb) + Mb := by ring
      omega

theorem momCross_lf {n k : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (hOV : 2 * k * (n * 2 ^ 66) ≤ (OV : ℤ))
    (L' : List MRow) (hL' : ∀ q ∈ L', MRowOK n q) :
    ∀ L : List MRow, (∀ q ∈ L, MRowOK n q) →
      lf f (momCross (bconst n) k (L.map (mkPG (bconst n))) (L'.map (mkPG (bconst n)))) = Cr f n k L L' ∧
      mass (momCross (bconst n) k (L.map (mkPG (bconst n))) (L'.map (mkPG (bconst n)))) ≤
        L.length * L'.length * (8 * k * (n * 2 ^ 66))
  | [], _ => by simp [momCross, Cr]
  | p :: L, hL => by
    have hp := hL p List.mem_cons_self
    obtain ⟨h1, h2⟩ := momCross_lf hn hn2 hOV L' hL' L (fun q h => hL q (List.mem_cons_of_mem _ h))
    obtain ⟨h3, h4⟩ := momRest_lf (f := f) hn hn2 hOV p hp L'
      (momCross (bconst n) k (L.map (mkPG (bconst n))) (L'.map (mkPG (bconst n)))) hL'
    have e : momCross (bconst n) k ((p :: L).map (mkPG (bconst n))) (L'.map (mkPG (bconst n))) =
      momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0]) (L'.map (mkPG (bconst n)))
        (momCross (bconst n) k (L.map (mkPG (bconst n))) (L'.map (mkPG (bconst n)))) := rfl
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [h3, h1, Cr, Cr, List.map_cons, List.sum_cons]
    · refine h4.trans ?_
      rw [List.length_cons]
      nlinarith

def mrow (g : Group) : MRow := (g.u, g.rows.headD 0)

theorem prepGroups_mom (bc : BConst) : ∀ gs : List Group, (∀ g ∈ gs, g.lo = 0 ∧ g.rows.length = 1) →
    prepGroups bc [[0]] gs = (gs.map mrow).map (mkPG bc)
  | [], _ => rfl
  | g :: gs, h => by
    obtain ⟨h1, h2⟩ := h g List.mem_cons_self
    have ih := prepGroups_mom bc gs fun g' h' => h g' (List.mem_cons_of_mem _ h')
    obtain ⟨lo, u, rows⟩ := g
    simp only at h1 h2
    subst h1
    match rows, h2 with
    | [A], _ =>
      show (⟨0, u, prepRows bc [A] [[0]]⟩ : PGroup) :: prepGroups bc [[0]] gs = _
      rw [ih]
      rfl

theorem momOut_lf (blk : Block) (hn : 1 ≤ blk.n) (hn2 : blk.n ≤ 1000)
    (hg : ∀ g ∈ blk.groups ++ blk.rest, g.lo = 0 ∧ g.rows.length = 1 ∧ MRowOK blk.n (mrow g))
    (hOV : ((blk.groups ++ blk.rest).length + 1) ^ 2 * (8 * blk.k * (blk.n * 2 ^ 66)) ≤ OV) :
    lf f (momOut blk) = TL f blk.n blk.k ((blk.groups ++ blk.rest).map mrow) ∧
      mass (momOut blk) ≤ (blk.groups ++ blk.rest).length ^ 2 * (8 * blk.k * (blk.n * 2 ^ 66)) := by
  have hC : ∀ g ∈ blk.groups, g.lo = 0 ∧ g.rows.length = 1 :=
    fun g h => ⟨(hg g (List.mem_append_left _ h)).1, (hg g (List.mem_append_left _ h)).2.1⟩
  have hR : ∀ g ∈ blk.rest, g.lo = 0 ∧ g.rows.length = 1 :=
    fun g h => ⟨(hg g (List.mem_append_right _ h)).1, (hg g (List.mem_append_right _ h)).2.1⟩
  have hC' : ∀ q ∈ blk.groups.map mrow, MRowOK blk.n q := by
    intro q hq; obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hq; exact (hg g (List.mem_append_left _ hg')).2.2
  have hR' : ∀ q ∈ blk.rest.map mrow, MRowOK blk.n q := by
    intro q hq; obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hq; exact (hg g (List.mem_append_right _ hg')).2.2
  have hlen : (blk.groups ++ blk.rest).length = blk.groups.length + blk.rest.length := List.length_append
  rw [hlen] at hOV ⊢
  have hent : 2 * (blk.k : ℤ) * (blk.n * 2 ^ 66) ≤ OV := by
    have h0 : 2 * blk.k * (blk.n * 2 ^ 66) ≤ OV := by
      have : 1 ≤ (blk.groups.length + blk.rest.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      calc 2 * blk.k * (blk.n * 2 ^ 66) ≤ 8 * blk.k * (blk.n * 2 ^ 66) := by
            apply Nat.mul_le_mul_right; omega
        _ ≤ (blk.groups.length + blk.rest.length + 1) ^ 2 * (8 * blk.k * (blk.n * 2 ^ 66)) :=
            Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ OV := hOV
    exact_mod_cast h0
  unfold momOut
  simp only
  rw [prepGroups_mom _ _ hC, prepGroups_mom _ _ hR]
  obtain ⟨g1, g2⟩ := momGroups_lf (f := f) hn hn2 hent _ hC'
  obtain ⟨r1, r2⟩ := momGroups_lf (f := f) hn hn2 hent _ hR'
  obtain ⟨c1, c2⟩ := momCross_lf (f := f) hn hn2 hent _ hR' _ hC'
  simp only [List.length_map] at g2 r2 c2
  generalize hMb : 8 * blk.k * (blk.n * 2 ^ 66) = Mb at g2 r2 c2 hOV ⊢
  generalize hc : blk.groups.length = c at g2 r2 c2 hOV ⊢
  generalize hr : blk.rest.length = r at g2 r2 c2 hOV ⊢
  have e1 : (c + r + 1) ^ 2 * Mb = c ^ 2 * Mb + 2 * (c * r * Mb) + r ^ 2 * Mb + 2 * (c * Mb) + 2 * (r * Mb) + Mb := by
    ring
  have e2 : (c + r) ^ 2 * Mb = c ^ 2 * Mb + 2 * (c * r * Mb) + r ^ 2 * Mb := by ring
  obtain ⟨s1, s2⟩ := msort_lf f (momCross (bconst blk.n) blk.k ((blk.groups.map mrow).map (mkPG (bconst blk.n)))
      ((blk.rest.map mrow).map (mkPG (bconst blk.n))) ++
      momGroups (bconst blk.n) blk.k ((blk.rest.map mrow).map (mkPG (bconst blk.n)))) (by rw [mass_append]; omega)
  rw [mass_append] at s2
  obtain ⟨m1, m2⟩ := merge_lf f (momGroups (bconst blk.n) blk.k ((blk.groups.map mrow).map (mkPG (bconst blk.n))))
    (msort (momCross (bconst blk.n) blk.k ((blk.groups.map mrow).map (mkPG (bconst blk.n)))
      ((blk.rest.map mrow).map (mkPG (bconst blk.n))) ++
      momGroups (bconst blk.n) blk.k ((blk.rest.map mrow).map (mkPG (bconst blk.n))))) (by omega)
  obtain ⟨d1, d2⟩ := dropZero_lf f (merge (momGroups (bconst blk.n) blk.k ((blk.groups.map mrow).map
    (mkPG (bconst blk.n)))) (msort (momCross (bconst blk.n) blk.k ((blk.groups.map mrow).map (mkPG (bconst blk.n)))
      ((blk.rest.map mrow).map (mkPG (bconst blk.n))) ++
      momGroups (bconst blk.n) blk.k ((blk.rest.map mrow).map (mkPG (bconst blk.n))))))
  refine ⟨?_, ?_⟩
  · rw [d1, m1, s1, lf_append, g1, c1, r1, G1_eq_TL, G1_eq_TL, List.map_append, TL_append]; ring
  · rw [d2]; omega

end

end Distinct67.WPF
end Src_Distinct67_WPF_SoundMom

section Src_Distinct67_WPF_SoundPairs

open Finset

namespace Distinct67.WPF

attribute [local irreducible] PM OV OZ

def pairs : List Coord → List (Coord × Coord)
  | [] => []
  | x :: ys => (x :: ys).map (fun y => (x, y)) ++ pairs ys

def pairCodes (cs : List Coord) : List ℕ := (pairs cs).map fun p => pc p.1.code p.2.code

def OrowOK : List Coord → Bool
  | [] => true
  | x :: ys => x.orow.length == ys.length + 1 && OrowOK ys

theorem cpRow_codes (x : Coord) : ∀ (ys : List Coord) (ks : List (ℤ × ℤ × ℤ)) (os : List (ℤ × ℕ)) (tail : List CPE),
    os.length = ys.length →
      (cpRow x ks ys os tail).map CPE.code = ys.map (fun y => pc x.code y.code) ++ tail.map CPE.code
  | [], ks, os, tail, _ => rfl
  | y :: ys, ks, [], tail, h => by simp at h
  | y :: ys, [], o :: os, tail, h => by
    have ih := cpRow_codes x ys [] os tail (by simpa using h)
    show (⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, 0, 0, 0⟩ :: cpRow x [] ys os tail).map CPE.code = _
    rw [List.map_cons, ih]; rfl
  | y :: ys, k :: ks, o :: os, tail, h => by
    have ih := cpRow_codes x ys ks os tail (by simpa using h)
    show (⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, k.1, k.2.1, k.2.2⟩ :: cpRow x ks ys os tail).map
      CPE.code = _
    rw [List.map_cons, ih]; rfl

theorem cpList_codes : ∀ (cs : List Coord) (ks : List (ℤ × ℤ × ℤ)), OrowOK cs = true →
    (cpList cs ks).map CPE.code = pairCodes cs
  | [], _, _ => rfl
  | x :: ys, ks, h => by
    simp only [OrowOK, Bool.and_eq_true, beq_iff_eq] at h
    show (cpRow x ks (x :: ys) x.orow (cpList ys [])).map CPE.code = _
    rw [cpRow_codes x (x :: ys) ks x.orow _ (by rw [h.1]; rfl), cpList_codes ys [] h.2]
    simp [pairCodes, pairs]

theorem mem_pairs : ∀ (cs : List Coord) (p : Coord × Coord), p ∈ pairs cs → p.1 ∈ cs ∧ p.2 ∈ cs
  | [], p, h => by simp [pairs] at h
  | x :: ys, p, h => by
    rw [pairs, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_cons_self, hy⟩
    · have := mem_pairs ys p h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩

theorem pairs_le : ∀ (cs : List Coord), (cs.map Coord.code).Pairwise (· < ·) →
    ∀ p ∈ pairs cs, p.1.code ≤ p.2.code
  | [], _, p, h => by simp [pairs] at h
  | x :: ys, hs, p, h => by
    rw [pairs, List.mem_append] at h
    rw [List.map_cons, List.pairwise_cons] at hs
    rcases h with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact (hs.1 y.code (List.mem_map_of_mem hy)).le
    · exact pairs_le ys hs.2 p h

theorem pairCodes_pairwise : ∀ (cs : List Coord), (cs.map Coord.code).Pairwise (· < ·) → (∀ x ∈ cs, x.code < PM) →
    (pairCodes cs).Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | x :: ys, hs, hP => by
    have hs' := hs
    rw [List.map_cons, List.pairwise_cons] at hs'
    have ih := pairCodes_pairwise ys hs'.2 fun y hy => hP y (List.mem_cons_of_mem _ hy)
    have hx := hP x List.mem_cons_self
    have hrow : ∀ y ∈ x :: ys, pc x.code y.code = y.code + x.code * PM := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [pc_eq, if_pos le_rfl]
      · rw [pc_eq, if_pos (hs'.1 y.code (List.mem_map_of_mem hy)).le]
    unfold pairCodes
    rw [pairs, List.map_append, List.map_map, List.pairwise_append]
    refine ⟨?_, ih, ?_⟩
    ·
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp hs)
      intro a b ha hb hab
      simp only [Function.comp, hrow a ha, hrow b hb]
      omega
    · intro n hn m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
      simp only [Function.comp] at *
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      have hp1 := (mem_pairs ys p hp).1
      have hle := pairs_le ys hs'.2 p hp
      have hlt : x.code < p.1.code := hs'.1 _ (List.mem_map_of_mem hp1)
      rw [hrow y hy, pc_eq, if_pos hle]
      have hy' := hP y hy
      have : (x.code + 1) * PM ≤ p.1.code * PM := Nat.mul_le_mul_right _ hlt
      nlinarith

theorem pairCodes_nodup (cs : List Coord) (hs : (cs.map Coord.code).Pairwise (· < ·)) (hP : ∀ x ∈ cs, x.code < PM) :
    (pairCodes cs).Nodup :=
  (pairCodes_pairwise cs hs hP).imp ne_of_lt

theorem pairs_sum {R : Type*} [AddCommMonoid R] (H : Coord → Coord → R) :
    ∀ cs : List Coord, ((pairs cs).map fun p => H p.1 p.2).sum =
      ∑ a : Fin cs.length, ∑ b : Fin cs.length, if a ≤ b then H (cs.get a) (cs.get b) else 0
  | [] => by
    rw [pairs, List.map_nil, List.sum_nil]
    exact (Finset.sum_eq_zero (fun i _ => absurd i.2 (Nat.not_lt_zero i.1))).symm
  | x :: ys => by
    rw [pairs, List.map_append, List.sum_append, pairs_sum H ys, List.map_map]
    show _ = ∑ a : Fin (ys.length + 1), ∑ b : Fin (ys.length + 1),
      if a ≤ b then H ((x :: ys).get a) ((x :: ys).get b) else 0
    rw [Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.zero_le, if_true]
      have e := Fin.sum_univ_fun_getElem (x :: ys) (H x)
      exact e.symm
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.sum_univ_succ]
      have h0 : ¬ (a.succ ≤ (0 : Fin (ys.length + 1))) := by
        rw [Fin.le_def]; simp
      rw [if_neg h0, zero_add]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Fin.succ_le_succ_iff]
      rfl

theorem coordsOK_sorted (QO : ℕ) : ∀ (cs : List Coord) (lo : ℕ),
    (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
      (fun c _ ih lo => decide ((0 : Int) ≤ (c.orow.headD (0, 0)).1) &&
        Nat.ble (Nat.shiftLeft (Int.toNat (c.orow.headD (0, 0)).1) (Nat.add (c.orow.headD (0, 0)).2 (Nat.mul 2 c.e)))
          (Nat.mul (Nat.mul c.m c.m) QO) &&
        Nat.ble c.e 52 && Nat.ble (len16 c.code) 16 && Nat.ble lo c.code && ih (Nat.add c.code 1)) cs) lo = true →
      (cs.map Coord.code).Pairwise (· < ·) ∧ ∀ x ∈ cs, lo ≤ x.code
  | [], _, _ => by simp
  | c :: cs, lo, h => by
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, h1⟩, h2⟩ := h
    have h1' : lo ≤ c.code := Nat.ble_eq.mp h1
    obtain ⟨ih1, ih2⟩ := coordsOK_sorted QO cs (Nat.add c.code 1) h2
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih1⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      have := ih2 y hy; rw [Nat.add_eq] at this; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1'
      · have := ih2 x hx; rw [Nat.add_eq] at this; omega

theorem coordsOK_sorted' {QO : ℕ} {cs : List Coord} (h : coordsOK QO cs = true) :
    (cs.map Coord.code).Pairwise (· < ·) := (coordsOK_sorted QO cs 0 h).1

end Distinct67.WPF
end Src_Distinct67_WPF_SoundPairs

section Src_Distinct67_WPF_ProgDef

open MvPolynomial

noncomputable section

namespace Distinct67.WPF

attribute [local irreducible] PM OV OZ

structure Base where
  nL : ℕ
  L : Fin nL → Letter
  factor : Fin 24 → MvPolynomial (Fin nL) ℚ
  W : Fin 17 → Window

def monoK (A C : K24) : FPoly 24 := monomial (Finsupp.sumFinsuppEquivProdFinsupp.symm (A, C)) 1

def tsg (t : UTerm) : ℤ := cond t.neg (-1) 1

def termP (t : UTerm) : FPoly 24 := ((tsg t : ℤ) : ℚ) • monoK (kd t.A) (kd t.C)

def uP (u : List UTerm) : FPoly 24 := (u.map termP).sum

def locP (u : List UTerm) : FPoly 24 := monoK (kd (uA u)) (kd (uC u))

def isMom (b : Block) : Bool := Kind.rec (motive := fun _ => Bool) true false b.kind
def isLoc (b : Block) : Bool := Kind.rec (motive := fun _ => Bool) false true b.kind

structure URow where
  bi : ℕ
  k : ℕ
  n : ℕ
  r : MRow

def uRows (ce : Cert) (c : ℕ) : List URow :=
  (ce.blocks.zipIdx.drop 1).flatMap fun bi =>
    if bi.1.cls = c ∧ isMom bi.1 = true then (bi.1.groups ++ bi.1.rest).map fun g => ⟨bi.2, bi.1.k, bi.1.n, mrow g⟩
    else []

structure LRow where
  w : ℕ
  u : List UTerm
  A : ℕ

def rowsFrom (lo : ℕ) (u : List UTerm) : List ℕ → List LRow
  | [] => []
  | A :: l => ⟨lo, u, A⟩ :: rowsFrom (lo + 1) u l

def lRows (blk : Block) : List LRow := blk.groups.flatMap fun g => rowsFrom g.lo g.u g.rows

def locB (ce : Cert) (c : ℕ) : List Block := ce.blocks.filter fun b => b.cls = c ∧ isLoc b = true

def winOf (w : ℕ) : Fin 17 := ⟨(1 + w) % 17, Nat.mod_lt _ (by norm_num)⟩

def nlC (ce : Cert) (c : ℕ) : Fin ((locB ce c).length + 1) → ℕ :=
  Fin.cons 1 fun b => (lRows (locB ce c)[b]).length

def locRowC (ce : Cert) (c : ℕ) : (b : Fin ((locB ce c).length + 1)) → Fin (nlC ce c b) → Fin 17 × FPoly 24 :=
  Fin.cases (motive := fun b => Fin (nlC ce c b) → Fin 17 × FPoly 24) (fun _ => (0, 1))
    fun b p => (winOf ((lRows (locB ce c)[b]).get p).w, locP ((lRows (locB ce c)[b]).get p).u)

def dy (x : ℤ × ℕ) : ℚ := (x.1 : ℚ) / 2 ^ x.2

def cvalC (ce : Cert) (j : Fin 17) : ℚ := Fin.cases 1 (fun a : Fin 16 => (lget 0 ce.wid a : ℚ) / 16) j

def fac (G : ℕ) : Fin 24 := ⟨G % 24, Nat.mod_lt _ (by norm_num)⟩

def qab (ce : Cert) (a b : ℕ) : MvPolynomial (Fin 24) ℚ :=
  C (((lget 0 (lget [] (lget [] ce.Lint a) b) 0 : ℤ) : ℚ) / ce.DL - (min (lget 0 ce.wid a) (lget 0 ce.wid b) : ℚ) / 32) +
    ((ce.Gs.zipIdx).map fun gi =>
      C (((lget 0 (lget [] (lget [] ce.Lint a) b) (gi.2 + 1) : ℤ) : ℚ) / ce.DL) * X (fac gi.1)).sum

def q00 (ce : Cert) : MvPolynomial (Fin 24) ℚ :=
  C (-1) + C (dy ce.sig) * monomial (kd (lget ⟨0, 1, 0, []⟩ ce.coords ce.bq).code) 1 +
    ((ce.coords.zip ce.cq).map fun x => C (dy x.2) * monomial (kd x.1.code) 1).sum

def qexpC (ce : Cert) (j k : Fin 17) : MvPolynomial (Fin 24) ℚ :=
  if j = 0 ∧ k = 0 then q00 ce else if j ≠ 0 ∧ k ≠ 0 then qab ce (j - 1) (k - 1) else 0

def toProgramme (bd : Base) (ce : Cert) : Programme where
  nL := bd.nL
  L := bd.L
  nF := 24
  factor := bd.factor
  flen i := (flen16 i : ℚ) / 16
  ν := 17
  W := bd.W
  cval := cvalC ce
  Qexp := qexpC ce
  N := ce.coords.length
  key a := kd (ce.coords.get a).code
  K := 4
  taper i := Polynomial.X ^ ((i : ℕ) + 1)
  nu c := (uRows ce c).length
  u c i := uP ((uRows ce c).get i).r.1
  nlb c := (locB ce c).length + 1
  nl c := nlC ce c
  locRow c := locRowC ce c

structure MomentHyp (bd : Base) (ce : Cert) : Prop where
  oval : ∀ a b : Fin ce.coords.length, a ≤ b →
    (toProgramme bd ce).Oval a b = ((lget (0, 0) (ce.coords.get a).orow (b - a)).1 : ℝ) *
      2 ^ (lget (0, 0) (ce.coords.get a).orow (b - a)).2 / ce.QO
  lmat : ∀ (i : Fin 4) (a : Fin ce.coords.length),
    (toProgramme bd ce).Lmat i a = ((lget 0 (lget [] ce.LN i) a : ℤ) : ℝ) / ce.QL
  dmat : ∀ i l : Fin 4, (toProgramme bd ce).Dmat i l = ((lget 0 (lget [] ce.DDN i) l : ℤ) : ℝ) / ce.QDD
  msq : ∀ nm ∈ ce.norms, nm.kind = 2 → (toProgramme bd ce).msq (kd nm.code) = (nm.pn : ℝ) / nm.qn

def dfltBlock : Block := ⟨0, Kind.mom, 0, 0, 0, 0, 0, [], []⟩

def dB : ℕ := 15

structure StructOK (ce : Cert) : Prop where

  z0 : ce.blocks ≠ [] ∧ (ce.blocks.headD dfltBlock).cls = 0 ∧ isMom (ce.blocks.headD dfltBlock) = true ∧
    (ce.blocks.headD dfltBlock).rest = [] ∧ (ce.blocks.headD dfltBlock).n = ce.coords.length ∧
    ce.Smom = (ce.blocks.headD dfltBlock).k * 2 ^ 64 ∧
    (ce.blocks.headD dfltBlock).groups.map (fun g => (g.lo, g.u.map (fun t => (t.neg, t.A, t.C)), g.rows)) =
      (ce.coords.zip ce.y1m).map (fun x => ((0 : ℕ), [(false, x.1.code, (0 : ℕ))], [x.2])) ∧
    ce.y1m.length = ce.coords.length

  mom : ∀ b ∈ ce.blocks, isMom b = true → 1 ≤ b.n ∧ b.n ≤ 1000 ∧ (∀ g ∈ b.groups ++ b.rest, g.lo = 0) ∧
    ((b.groups ++ b.rest).length + 1) ^ 2 * (8 * b.k * (b.n * 2 ^ 66)) ≤ OV

  loc : ∀ b ∈ ce.blocks, isLoc b = true → 1 ≤ b.n ∧ b.n ≤ 1000 ∧ (lRows b).length ≤ 2 ^ 10 ∧ b.k ≤ 2 ^ 10 ∧
    (b.groups.length + 1) ^ 2 * 2 ^ 1000 ≤ OV

  codes : (∀ b ∈ ce.blocks, ∀ g ∈ b.groups ++ b.rest, ∀ t ∈ g.u, Small dB t.A ∧ Small dB t.C) ∧
    (∀ x ∈ ce.coords, Small dB x.code) ∧ (∀ nm ∈ ce.norms, Small dB nm.code) ∧ (∀ G ∈ ce.Gs, G < 24)

  first : (ce.coords.headD ⟨1, 0, 0, []⟩).code = 0

  orow : OrowOK ce.coords = true

  win : ce.DL % 256 = 0 ∧ 0 < ce.DL ∧ ce.wid.length = 16 ∧ (∀ w ∈ ce.wid, w ≤ 16) ∧ ce.Lint.length = 16 ∧
    (∀ r ∈ ce.Lint, r.length = 16 ∧ ∀ l ∈ r, l.length = ce.Gs.length + 1)

  lam : ∀ x ∈ ce.lam, 0 ≤ x.1

  dims : ce.LN.length = 4 ∧ (∀ r ∈ ce.LN, r.length = ce.coords.length) ∧ ce.DN.length = 4 ∧ (∀ r ∈ ce.DN, r.length = 4) ∧
    ce.DDN.length = 4 ∧ (∀ r ∈ ce.DDN, r.length = 4) ∧ 0 < ce.QO ∧ 0 < ce.QL ∧ 0 < ce.QD ∧ 0 < ce.QDD ∧
    0 < ce.Smom ∧ 0 < ce.Sloc

  even : ∀ nm ∈ ce.norms, nm.kind ≠ 2 →
    (btGet ⟨0, 1, 0, []⟩ (mkBT 8 ⟨0, 1, 0, []⟩ ce.coords) 8 nm.ia).orow ≠ [] ∧
    (btGet ⟨0, 1, 0, []⟩ (mkBT 8 ⟨0, 1, 0, []⟩ ce.coords) 8 nm.ib).orow ≠ [] ∧
    (∀ i : Fin 24, 2 ∣ kd (btGet ⟨0, 1, 0, []⟩ (mkBT 8 ⟨0, 1, 0, []⟩ ce.coords) 8 nm.ia).code i) ∧
      (∀ i : Fin 24, 2 ∣ kd (btGet ⟨0, 1, 0, []⟩ (mkBT 8 ⟨0, 1, 0, []⟩ ce.coords) 8 nm.ib).code i)

  lnb : ∀ r ∈ ce.LN, ∀ x ∈ r, x.natAbs < 2 ^ 350

  locK : ∀ b ∈ ce.blocks, isLoc b = true → 1 ≤ b.k

  mu : ∀ b ∈ ce.blocks, isLoc b = true → b.mu = b.cls + 1

  bq : ce.bq < ce.coords.length

  tot : (ce.blocks.map fun b => ((b.groups ++ b.rest).length + 1) ^ 2 *
    (8 * b.k * (b.n * 2 ^ 66) + (2 * ce.Gs.length + 1) * 2 ^ 776)).sum ≤ OV

end Distinct67.WPF
end
end Src_Distinct67_WPF_ProgDef

section Src_Distinct67_WPF_ProgExpand

open MvPolynomial

noncomputable section

namespace Distinct67.WPF

attribute [local irreducible] PM OV OZ

variable (ι : Sym2 K24 → ℝ)

theorem expand_eq_of_subset (p : FPoly 24) (S : Finset ((Fin 24 ⊕ Fin 24) →₀ ℕ)) (h : p.support ⊆ S) :
    FPoly.expand ι p = ∑ m ∈ S, ((p.coeff m : ℚ) : ℝ) * ι (FPoly.pairOf m) := by
  unfold FPoly.expand
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]; simp

theorem expand_add (p q : FPoly 24) : FPoly.expand ι (p + q) = FPoly.expand ι p + FPoly.expand ι q := by
  classical
  rw [expand_eq_of_subset ι (p + q) _ support_add, expand_eq_of_subset ι p (p.support ∪ q.support)
    Finset.subset_union_left, expand_eq_of_subset ι q (p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_add]; push_cast; ring

theorem expand_zero : FPoly.expand ι (0 : FPoly 24) = 0 := by simp [FPoly.expand]

theorem expand_monomial (m : (Fin 24 ⊕ Fin 24) →₀ ℕ) (c : ℚ) :
    FPoly.expand ι (monomial m c) = (c : ℝ) * ι (FPoly.pairOf m) := by
  classical
  rw [expand_eq_of_subset ι _ {m} support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem expand_smul (r : ℚ) (p : FPoly 24) : FPoly.expand ι (r • p) = (r : ℝ) * FPoly.expand ι p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c => rw [smul_monomial, expand_monomial, expand_monomial, smul_eq_mul]; push_cast; ring
  | add p q hp hq => rw [smul_add, expand_add, expand_add, hp, hq]; ring

theorem expand_sum {α : Type*} (l : List α) (F : α → FPoly 24) :
    FPoly.expand ι (l.map F).sum = (l.map fun a => FPoly.expand ι (F a)).sum := by
  induction l with
  | nil => simp [expand_zero]
  | cons a l ih => simp [expand_add, ih]

theorem swap_inj : Function.Injective (Sum.swap : Fin 24 ⊕ Fin 24 → Fin 24 ⊕ Fin 24) :=
  Sum.swap_leftInverse.injective

theorem pairOf_swap (m : (Fin 24 ⊕ Fin 24) →₀ ℕ) :
    FPoly.pairOf (m.mapDomain Sum.swap) = FPoly.pairOf m := by
  unfold FPoly.pairOf
  rw [Sym2.eq_swap]
  congr 1
  · ext i
    simp only [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]
    rw [show (Sum.inr i : Fin 24 ⊕ Fin 24) = Sum.swap (Sum.inl i) from rfl,
      Finsupp.mapDomain_apply swap_inj]
  · ext i
    simp only [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]
    rw [show (Sum.inl i : Fin 24 ⊕ Fin 24) = Sum.swap (Sum.inr i) from rfl,
      Finsupp.mapDomain_apply swap_inj]

theorem expand_conj (p : FPoly 24) : FPoly.expand ι (FPoly.conj p) = FPoly.expand ι p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c => rw [FPoly.conj, rename_monomial, expand_monomial, expand_monomial, pairOf_swap]
  | add p q hp hq =>
    rw [show FPoly.conj (p + q) = FPoly.conj p + FPoly.conj q from map_add _ _ _, expand_add, expand_add, hp, hq]

theorem expand_re (p : FPoly 24) : FPoly.expand ι (FPoly.re p) = FPoly.expand ι p := by
  rw [FPoly.re, expand_smul, expand_add, expand_conj]; push_cast; ring

theorem pairOf_monoK (A C : K24) :
    FPoly.pairOf (Finsupp.sumFinsuppEquivProdFinsupp.symm (A, C)) = s(A, C) := by
  unfold FPoly.pairOf; rw [Equiv.apply_symm_apply]

theorem expand_monoK (A C : K24) : FPoly.expand ι (monoK A C) = ι s(A, C) := by
  rw [monoK, expand_monomial, pairOf_monoK]; simp

theorem monoK_mul (A C A' C' : K24) : monoK A C * monoK A' C' = monoK (A + A') (C + C') := by
  unfold monoK
  rw [monomial_mul, one_mul]
  congr 1
  ext x
  rcases x with i | i <;>
    simp [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]

theorem conj_monoK (A C : K24) : FPoly.conj (monoK A C) = monoK C A := by
  unfold FPoly.conj monoK
  rw [rename_monomial]
  have e : Finsupp.mapDomain Sum.swap (Finsupp.sumFinsuppEquivProdFinsupp.symm (A, C)) =
      Finsupp.sumFinsuppEquivProdFinsupp.symm (C, A) := by
    refine Finsupp.ext fun x => ?_
    rcases x with i | i
    · rw [show (Sum.inl i : Fin 24 ⊕ Fin 24) = Sum.swap (Sum.inr i) from rfl,
        Finsupp.mapDomain_apply swap_inj]
      simp [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
    · rw [show (Sum.inr i : Fin 24 ⊕ Fin 24) = Sum.swap (Sum.inl i) from rfl,
        Finsupp.mapDomain_apply swap_inj]
      simp [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
  rw [e]

theorem conj_smul (r : ℚ) (p : FPoly 24) : FPoly.conj (r • p) = r • FPoly.conj p := by
  unfold FPoly.conj; exact map_smul _ _ _

theorem conj_sum {α : Type*} (l : List α) (F : α → FPoly 24) :
    FPoly.conj (l.map F).sum = (l.map fun a => FPoly.conj (F a)).sum := by
  unfold FPoly.conj; rw [map_list_sum, List.map_map]; rfl

theorem tsg_mul (a b : UTerm) : tsg a * tsg b = sgn a b := by
  unfold tsg sgn
  rcases Bool.eq_false_or_eq_true a.neg with h | h <;> rcases Bool.eq_false_or_eq_true b.neg with h' | h' <;>
    simp [h, h']

theorem uP_mul_conj (u u' : List UTerm) :
    uP u * FPoly.conj (uP u') = (u.map fun a => (u'.map fun b =>
      ((sgn a b : ℤ) : ℚ) • monoK (kd a.A + kd b.C) (kd a.C + kd b.A)).sum).sum := by
  unfold uP
  rw [conj_sum, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  unfold termP
  rw [conj_smul, conj_monoK, smul_mul_smul_comm, monoK_mul, ← tsg_mul]
  push_cast
  rfl

theorem dp_tcode {a b : UTerm} (ha : Small dB a.A ∧ Small dB a.C) (hb : Small dB b.A ∧ Small dB b.C) :
    dp (tcode a b) = s(kd a.A + kd b.C, kd a.C + kd b.A) := by
  obtain ⟨h1, h1'⟩ := kd_add ha.1 hb.2 (by norm_num [dB])
  obtain ⟨h2, h2'⟩ := kd_add ha.2 hb.1 (by norm_num [dB])
  unfold tcode
  rw [dp_pc h1'.lt_PM h2'.lt_PM, h1, h2]

theorem expand_uEntry (u u' : List UTerm) (hu : ∀ t ∈ u, Small dB t.A ∧ Small dB t.C)
    (hu' : ∀ t ∈ u', Small dB t.A ∧ Small dB t.C) :
    FPoly.expand ι (FPoly.re (uP u * FPoly.conj (uP u'))) = Ent (fun n => ι (dp n)) u u' := by
  rw [expand_re, uP_mul_conj, expand_sum, Ent]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  rw [expand_sum]
  congr 1
  refine List.map_congr_left fun b hb => ?_
  rw [expand_smul, expand_monoK, dp_tcode (hu a ha) (hu' b hb)]
  push_cast
  rfl

end Distinct67.WPF
end
end Src_Distinct67_WPF_ProgExpand

section Src_Distinct67_WPF_SoundEv

namespace Distinct67.WPF

attribute [local irreducible] PM OV OZ

theorem mergeEv_cons_cons (x : Ev) (xs : List Ev) (y : Ev) (ys : List Ev) :
    mergeEv (x :: xs) (y :: ys) = cond (Nat.ble x.code y.code)
      (cond (Nat.beq x.code y.code) (Ev.comb x y :: mergeEv xs ys) (x :: mergeEv xs (y :: ys)))
      (y :: mergeEv (x :: xs) ys) := rfl

def EvFrom (xs ys : List Ev) (e : Ev) : Prop := e ∈ xs ∨ e ∈ ys ∨ ∃ x ∈ xs, ∃ y ∈ ys, e = Ev.comb x y

theorem EvFrom.lift {xs ys xs' ys' : List Ev} (hx : ∀ x ∈ xs, x ∈ xs') (hy : ∀ y ∈ ys, y ∈ ys') {e : Ev}
    (h : EvFrom xs ys e) : EvFrom xs' ys' e := by
  rcases h with h | h | ⟨x, hx', y, hy', rfl⟩
  · exact Or.inl (hx e h)
  · exact Or.inr (Or.inl (hy e h))
  · exact Or.inr (Or.inr ⟨x, hx x hx', y, hy y hy', rfl⟩)

theorem mergeEv_mem : ∀ (xs ys : List Ev), ∀ e ∈ mergeEv xs ys, EvFrom xs ys e
  | [], ys, e, h => Or.inr (Or.inl h)
  | x :: xs, ys, e, h => by
    induction ys generalizing e with
    | nil => exact Or.inl h
    | cons y ys ihy =>
      have sx : ∀ z ∈ xs, z ∈ x :: xs := fun z hz => List.mem_cons_of_mem _ hz
      have sy : ∀ z ∈ ys, z ∈ y :: ys := fun z hz => List.mem_cons_of_mem _ hz
      have rx : ∀ z ∈ x :: xs, z ∈ x :: xs := fun z hz => hz
      have ry : ∀ z ∈ y :: ys, z ∈ y :: ys := fun z hz => hz
      rw [mergeEv_cons_cons] at h
      cases hb : Nat.ble x.code y.code
      · rw [hb, cond_false] at h
        rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (Or.inl List.mem_cons_self)
        · exact (ihy e h).lift rx sy
      · rw [hb, cond_true] at h
        cases he : Nat.beq x.code y.code
        · rw [he, cond_false] at h
          rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl List.mem_cons_self
          · exact (mergeEv_mem xs (y :: ys) e h).lift sx ry
        · rw [he, cond_true] at h
          rcases List.mem_cons.mp h with rfl | h
          · exact Or.inr (Or.inr ⟨x, List.mem_cons_self, y, List.mem_cons_self, rfl⟩)
          · exact (mergeEv_mem xs ys e h).lift sx sy

theorem mergeEv_code_left : ∀ (xs ys : List Ev), ∀ x ∈ xs, ∃ e ∈ mergeEv xs ys, e.code = x.code
  | [], ys, x, h => by simp at h
  | x :: xs, ys, z, hz => by
    induction ys with
    | nil => exact ⟨z, hz, rfl⟩
    | cons y ys ihy =>
      rw [mergeEv_cons_cons]
      cases hb : Nat.ble x.code y.code
      · obtain ⟨e, he, hc⟩ := ihy
        exact ⟨e, List.mem_cons_of_mem _ he, hc⟩
      · cases he : Nat.beq x.code y.code
        · simp only [cond_false, cond_true]
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨z, List.mem_cons_self, rfl⟩
          · obtain ⟨e, he', hc⟩ := mergeEv_code_left xs (y :: ys) z hz
            exact ⟨e, List.mem_cons_of_mem _ he', hc⟩
        · simp only [cond_true]
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨Ev.comb z y, List.mem_cons_self, rfl⟩
          · obtain ⟨e, he', hc⟩ := mergeEv_code_left xs ys z hz
            exact ⟨e, List.mem_cons_of_mem _ he', hc⟩

theorem alignOK_mem : ∀ (U : List Ev) (l : List Item), alignOK U l = true → ∀ x ∈ l, ∃ u ∈ U, u.code = x.1
  | [], l, h, x, hx => by
    have : l.isEmpty = true := h
    rw [List.isEmpty_iff] at this; subst this; simp at hx
  | u :: U, [], _, x, hx => by simp at hx
  | u :: U, y :: l, h, x, hx => by
    have e : alignOK (u :: U) (y :: l) = cond (Nat.beq y.1 u.code) (alignOK U l)
        (Nat.blt u.code y.1 && alignOK U (y :: l)) := rfl
    rw [e] at h
    cases hb : Nat.beq y.1 u.code
    · rw [hb, cond_false, Bool.and_eq_true] at h
      obtain ⟨v, hv, hc⟩ := alignOK_mem U (y :: l) h.2 x hx
      exact ⟨v, List.mem_cons_of_mem _ hv, hc⟩
    · rw [hb, cond_true] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨u, List.mem_cons_self, (Nat.beq_eq.mp hb).symm⟩
      · obtain ⟨v, hv, hc⟩ := alignOK_mem U l h x hx
        exact ⟨v, List.mem_cons_of_mem _ hv, hc⟩

def BT.All {α : Type} (P : α → Prop) : BT α → Prop
  | .leaf a => P a
  | .node l r => BT.All P l ∧ BT.All P r

theorem pairUp_all {α : Type} (P : α → Prop) :
    ∀ (ls : List (BT α)) (o : Option (BT α)), (∀ t ∈ ls, BT.All P t) → (∀ t ∈ o, BT.All P t) →
      ∀ t ∈ (List.rec (motive := fun _ => Option (BT α) → List (BT α))
        (fun o => Option.rec [] (fun a => [a]) o)
        (fun t _ ih o => Option.rec (ih (some t)) (fun a => BT.node a t :: ih none) o) ls) o, BT.All P t
  | [], none, _, _, t, ht => by simp at ht
  | [], some a, _, ho, t, ht => by
    have : t = a := by simpa using ht
    exact this ▸ ho a rfl
  | s :: ls, none, hl, _, t, ht =>
    pairUp_all P ls (some s) (fun t' h' => hl t' (List.mem_cons_of_mem _ h'))
      (fun t' h' => by cases h'; exact hl s List.mem_cons_self) t ht
  | s :: ls, some a, hl, ho, t, ht => by
    have ht' : t ∈ BT.node a s :: (List.rec (motive := fun _ => Option (BT α) → List (BT α))
        (fun o => Option.rec [] (fun a => [a]) o)
        (fun t _ ih o => Option.rec (ih (some t)) (fun a => BT.node a t :: ih none) o) ls) none := ht
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact ⟨ho a rfl, hl s List.mem_cons_self⟩
    · exact pairUp_all P ls none (fun t' h' => hl t' (List.mem_cons_of_mem _ h')) (by simp) t ht'

theorem mkBT_all {α : Type} (P : α → Prop) (d : ℕ) (dflt : α) (l : List α) (hl : ∀ a ∈ l, P a) (hd : P dflt) :
    BT.All P (mkBT d dflt l) := by
  unfold mkBT
  have h : ∀ k, ∀ t ∈ (Nat.rec (motive := fun _ => List (BT α))
      ((l ++ List.replicate (Nat.sub (Nat.shiftLeft 1 d) l.length) dflt).map BT.leaf) (fun _ ls => pairUp ls) k),
      BT.All P t := by
    intro k
    induction k with
    | zero =>
      intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      rcases List.mem_append.mp ha with ha | ha
      · exact hl a ha
      · rw [List.eq_of_mem_replicate ha]; exact hd
    | succ k ih => exact pairUp_all P _ none ih (by simp)
  cases hh : (Nat.rec (motive := fun _ => List (BT α))
      ((l ++ List.replicate (Nat.sub (Nat.shiftLeft 1 d) l.length) dflt).map BT.leaf) (fun _ ls => pairUp ls) d) with
  | nil => exact hd
  | cons t ts => exact h d t (by rw [hh]; exact List.mem_cons_self)

theorem btGet_all {α : Type} (P : α → Prop) (dflt : α) (hd : P dflt) (i : ℕ) :
    ∀ (d : ℕ) (t : BT α), BT.All P t → P (btGet dflt t d i)
  | 0, .leaf a, h => h
  | 0, .node l r, _ => hd
  | k + 1, .leaf a, h => h
  | k + 1, .node l r, h => by
    show P (cond (Nat.beq (Nat.mod (Nat.shiftRight i k) 2) 0) (btGet dflt l k i) (btGet dflt r k i))
    cases Nat.beq (Nat.mod (Nat.shiftRight i k) 2) 0
    · exact btGet_all P dflt hd i k r h.2
    · exact btGet_all P dflt hd i k l h.1

theorem btGet_mkBT_mem {α : Type} (dflt : α) (l : List α) (d i : ℕ) :
    btGet dflt (mkBT d dflt l) d i ∈ l ∨ btGet dflt (mkBT d dflt l) d i = dflt :=
  btGet_all (fun a => a ∈ l ∨ a = dflt) dflt (Or.inr rfl) i d _
    (mkBT_all _ d dflt l (fun a h => Or.inl h) (Or.inr rfl))

def CPOf (cs : List Coord) (c : CPE) : Prop :=
  ∃ x ∈ cs, ∃ y ∈ cs, c.code = pc x.code y.code ∧ c.ma = x.m ∧ c.ea = x.e ∧ c.mb = y.m ∧ c.eb = y.e

theorem cpRow_mem (cs : List Coord) (x : Coord) (hx : x ∈ cs) : ∀ (ys : List Coord), (∀ y ∈ ys, y ∈ cs) →
    ∀ (ks : List (ℤ × ℤ × ℤ)) (os : List (ℤ × ℕ)) (tail : List CPE), (∀ c ∈ tail, CPOf cs c) →
      ∀ c ∈ cpRow x ks ys os tail, CPOf cs c
  | [], _, ks, os, tail, ht, c, hc => ht c hc
  | y :: ys, hy, ks, [], tail, ht, c, hc => ht c hc
  | y :: ys, hy, [], o :: os, tail, ht, c, hc => by
    have e : cpRow x [] (y :: ys) (o :: os) tail =
      ⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, 0, 0, 0⟩ :: cpRow x [] ys os tail := rfl
    rw [e] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨x, hx, y, hy y List.mem_cons_self, rfl, rfl, rfl, rfl, rfl⟩
    · exact cpRow_mem cs x hx ys (fun y' h' => hy y' (List.mem_cons_of_mem _ h')) [] os tail ht c hc
  | y :: ys, hy, k :: ks, o :: os, tail, ht, c, hc => by
    have e : cpRow x (k :: ks) (y :: ys) (o :: os) tail =
      ⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, k.1, k.2.1, k.2.2⟩ :: cpRow x ks ys os tail := rfl
    rw [e] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨x, hx, y, hy y List.mem_cons_self, rfl, rfl, rfl, rfl, rfl⟩
    · exact cpRow_mem cs x hx ys (fun y' h' => hy y' (List.mem_cons_of_mem _ h')) ks os tail ht c hc

theorem cpList_mem (cs : List Coord) : ∀ (ds : List Coord), (∀ d ∈ ds, d ∈ cs) → ∀ (ks : List (ℤ × ℤ × ℤ)),
    ∀ c ∈ cpList ds ks, CPOf cs c
  | [], _, ks, c, hc => by simp [cpList] at hc
  | x :: ys, h, ks, c, hc => by
    have e : cpList (x :: ys) ks = cpRow x ks (x :: ys) x.orow (cpList ys []) := rfl
    rw [e] at hc
    exact cpRow_mem cs x (h x List.mem_cons_self) (x :: ys) h ks x.orow _
      (cpList_mem cs ys (fun d hd => h d (List.mem_cons_of_mem _ hd)) []) c hc

def CoordFact (QO : ℕ) (c : Coord) : Prop :=
  0 ≤ (c.orow.headD (0, 0)).1 ∧
    (Int.toNat (c.orow.headD (0, 0)).1) * 2 ^ ((c.orow.headD (0, 0)).2 + 2 * c.e) ≤ c.m * c.m * QO ∧
    c.e ≤ 52 ∧ len16 c.code ≤ 16

theorem coordsOK_facts (QO : ℕ) : ∀ (cs : List Coord) (lo : ℕ),
    (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
      (fun c _ ih lo => decide ((0 : Int) ≤ (c.orow.headD (0, 0)).1) &&
        Nat.ble (Nat.shiftLeft (Int.toNat (c.orow.headD (0, 0)).1) (Nat.add (c.orow.headD (0, 0)).2 (Nat.mul 2 c.e)))
          (Nat.mul (Nat.mul c.m c.m) QO) &&
        Nat.ble c.e 52 && Nat.ble (len16 c.code) 16 && Nat.ble lo c.code && ih (Nat.add c.code 1)) cs) lo = true →
      ∀ x ∈ cs, CoordFact QO x
  | [], _, _ => by simp
  | c :: cs, lo, h => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, -⟩, h5⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨h0, ?_, Nat.ble_eq.mp h2, Nat.ble_eq.mp h3⟩
      have := Nat.ble_eq.mp h1
      simp only [shl_eq, Nat.add_eq, Nat.mul_eq] at this; exact this
    · exact coordsOK_facts QO cs _ h5 x hx

theorem coordsOK_facts' {QO : ℕ} {cs : List Coord} (h : coordsOK QO cs = true) : ∀ x ∈ cs, CoordFact QO x :=
  coordsOK_facts QO cs 0 h

def NormFact (QO : ℕ) (ct : BT Coord) (n : NormE) : Prop :=
  n.e ≤ 52 ∧ len16 n.code ≤ 16 ∧
    (n.kind = 2 → 0 ≤ n.pn ∧ Int.toNat n.pn * 2 ^ (2 * n.e) ≤ n.m * n.m * n.qn) ∧
    (n.kind ≠ 2 → n.kind = 4 ∧ 2 * n.code = (btGet ⟨0, 1, 0, []⟩ ct 8 n.ia).code + (btGet ⟨0, 1, 0, []⟩ ct 8 n.ib).code ∧
      len16 (btGet ⟨0, 1, 0, []⟩ ct 8 n.ia).code ≤ 16 ∧ len16 (btGet ⟨0, 1, 0, []⟩ ct 8 n.ib).code ≤ 16 ∧
      (Int.toNat ((btGet ⟨0, 1, 0, []⟩ ct 8 n.ia).orow.headD (0, 0)).1 *
        Int.toNat ((btGet ⟨0, 1, 0, []⟩ ct 8 n.ib).orow.headD (0, 0)).1) *
        2 ^ (((btGet ⟨0, 1, 0, []⟩ ct 8 n.ia).orow.headD (0, 0)).2 +
          ((btGet ⟨0, 1, 0, []⟩ ct 8 n.ib).orow.headD (0, 0)).2 + 4 * n.e) ≤ n.m * n.m * (n.m * n.m) * (QO * QO))

theorem normsOK_facts (QO : ℕ) (ct : BT Coord) : ∀ ns : List NormE, normsOK QO ct ns = true →
    ∀ n ∈ ns, NormFact QO ct n
  | [], _ => by simp
  | n :: ns, h => by
    have e : normsOK QO ct (n :: ns) = (Nat.ble n.e 52 && Nat.ble (len16 n.code) 16 &&
      cond (Nat.beq n.kind 2)
        (decide ((0 : Int) ≤ n.pn) && Nat.ble (Nat.mul (Int.toNat n.pn) (Nat.shiftLeft 1 (Nat.mul 2 n.e)))
          (Nat.mul (Nat.mul n.m n.m) n.qn))
        (let a := btGet ⟨0, 1, 0, []⟩ ct 8 n.ia
         let b := btGet ⟨0, 1, 0, []⟩ ct 8 n.ib
         Nat.beq n.kind 4 && Nat.beq (Nat.mul 2 n.code) (Nat.add a.code b.code) &&
         Nat.ble (len16 a.code) 16 && Nat.ble (len16 b.code) 16 &&
         Nat.ble (Nat.shiftLeft (Nat.mul (Int.toNat (a.orow.headD (0, 0)).1) (Int.toNat (b.orow.headD (0, 0)).1))
             (Nat.add (Nat.add (a.orow.headD (0, 0)).2 (b.orow.headD (0, 0)).2) (Nat.mul 4 n.e)))
           (Nat.mul (Nat.mul (Nat.mul n.m n.m) (Nat.mul n.m n.m)) (Nat.mul QO QO))) && normsOK QO ct ns) := rfl
    rw [e, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2, fun hk => ?_, fun hk => ?_⟩
      · rw [show Nat.beq x.kind 2 = true from Nat.beq_eq.mpr hk, cond_true, Bool.and_eq_true,
          decide_eq_true_eq] at h3
        refine ⟨h3.1, ?_⟩
        have := Nat.ble_eq.mp h3.2
        simp only [shiftLeft_one, Nat.mul_eq] at this; exact this
      · rw [show Nat.beq x.kind 2 = false from by
          rcases h' : Nat.beq x.kind 2 with _ | _
          · rfl
          · exact absurd (Nat.beq_eq.mp h') hk, cond_false] at h3
        simp only [Bool.and_eq_true] at h3
        obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := h3
        refine ⟨Nat.beq_eq.mp g1, ?_, Nat.ble_eq.mp g3, Nat.ble_eq.mp g4, ?_⟩
        · have := Nat.beq_eq.mp g2; rwa [Nat.mul_eq, Nat.add_eq] at this
        · have := Nat.ble_eq.mp g5
          simp only [shl_eq, Nat.add_eq, Nat.mul_eq] at this; exact this
    · exact normsOK_facts QO ct ns h4 x hx

def TS (u : List UTerm) : Prop := ∀ t ∈ u, Small 15 t.A ∧ Small 15 t.C

theorem PSmall.mono {d d' n : ℕ} (h : PSmall d n) (hd : d ≤ d') : PSmall d' n := by
  obtain ⟨a, c, ha, hc, rfl⟩ := h
  exact ⟨a, c, ha.mono hd, hc.mono hd, rfl⟩

theorem tcode_small {a b : UTerm} (ha : Small 15 a.A ∧ Small 15 a.C) (hb : Small 15 b.A ∧ Small 15 b.C) :
    PSmall 45 (tcode a b) :=
  ⟨_, _, ((kd_add ha.1 hb.2 (by norm_num)).2).mono (by norm_num),
    ((kd_add ha.2 hb.1 (by norm_num)).2).mono (by norm_num), rfl⟩

theorem momItems_codes {mk t : ℕ} {uX uY : List UTerm} (hX : TS uX) (hY : TS uY) {tail : List Item}
    (ht : ∀ x ∈ tail, PSmall 45 x.1) : ∀ x ∈ momItems mk t uX uY tail, PSmall 45 x.1 := by
  have hi : ∀ a ∈ uX, ∀ b ∈ uY, PSmall 45 (itm mk t a b).1 := fun a ha b hb => tcode_small (hX a ha) (hY b hb)
  rcases uX with _ | ⟨a, _ | ⟨a2, ux⟩⟩
  · exact ht
  · rcases uY with _ | ⟨b, _ | ⟨b2, uy⟩⟩
    · exact ht
    · intro x hx
      have hx' : x ∈ itm mk t a b :: tail := hx
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact hi a List.mem_cons_self b List.mem_cons_self
      · exact ht x hx'
    · intro x hx
      have hx' : x ∈ itm mk t a b :: itm mk t a b2 :: tail := hx
      simp only [List.mem_cons] at hx'
      rcases hx' with rfl | rfl | hx'
      · exact hi a List.mem_cons_self b List.mem_cons_self
      · exact hi a List.mem_cons_self b2 (by simp)
      · exact ht x hx'
  · rcases uY with _ | ⟨b, _ | ⟨b2, uy⟩⟩
    · exact ht
    · intro x hx
      have hx' : x ∈ itm mk t a b :: itm mk t a2 b :: tail := hx
      simp only [List.mem_cons] at hx'
      rcases hx' with rfl | rfl | hx'
      · exact hi a List.mem_cons_self b List.mem_cons_self
      · exact hi a2 (by simp) b List.mem_cons_self
      · exact ht x hx'
    · intro x hx
      have hx' : x ∈ itm mk t a b :: itm mk t a b2 :: itm mk t a2 b :: itm mk t a2 b2 :: tail := hx
      simp only [List.mem_cons] at hx'
      rcases hx' with rfl | rfl | rfl | rfl | hx'
      · exact hi a List.mem_cons_self b List.mem_cons_self
      · exact hi a List.mem_cons_self b2 (by simp)
      · exact hi a2 (by simp) b List.mem_cons_self
      · exact hi a2 (by simp) b2 (by simp)
      · exact ht x hx'

theorem momRest_codes (bc : BConst) (mk2 : ℕ) (u : List UTerm) (hu : TS u) (r : PRow) :
    ∀ (Ys : List PGroup), (∀ Y ∈ Ys, TS Y.u) → ∀ (tail : List Item), (∀ x ∈ tail, PSmall 45 x.1) →
      ∀ x ∈ momRest bc mk2 u r Ys tail, PSmall 45 x.1
  | [], _, tail, ht => ht
  | Y :: Ys, hY, tail, ht => by
    have ih := momRest_codes bc mk2 u hu r Ys (fun Y' h' => hY Y' (List.mem_cons_of_mem _ h')) tail ht
    have hY0 := hY Y List.mem_cons_self
    show ∀ x ∈ (List.rec (motive := fun _ => List Item) (momRest bc mk2 u r Ys tail)
      (fun s _ ih2 => momItems mk2 (zoff bc r.A r.dsO s.B s.dsO) u Y.u ih2) Y.rows), PSmall 45 x.1
    induction Y.rows with
    | nil => exact ih
    | cons s rows ih2 => exact momItems_codes hu hY0 ih2

theorem momGroups_codes (bc : BConst) (k : ℕ) :
    ∀ (Xs : List PGroup), (∀ X ∈ Xs, TS X.u) → ∀ x ∈ momGroups bc k Xs, PSmall 45 x.1
  | [], _ => by simp [momGroups]
  | X :: Ys, hX => by
    have ih := momGroups_codes bc k Ys (fun Y h => hX Y (List.mem_cons_of_mem _ h))
    have hX0 := hX X List.mem_cons_self
    have hYs : ∀ Y ∈ Ys, TS Y.u := fun Y h => hX Y (List.mem_cons_of_mem _ h)
    show ∀ x ∈ (List.rec (motive := fun _ => List Item) (momGroups bc k Ys)
      (fun r _ ih2 => momItems k (zoff bc r.A r.dsO r.B r.dsO) X.u X.u (momRest bc (Nat.mul 2 k) X.u r Ys ih2))
      X.rows), PSmall 45 x.1
    induction X.rows with
    | nil => exact ih
    | cons r rows ih2 => exact momItems_codes hX0 hX0 (momRest_codes bc _ X.u hX0 r Ys hYs _ ih2)

theorem momCross_codes (bc : BConst) (k : ℕ) (Ys : List PGroup) (hYs : ∀ Y ∈ Ys, TS Y.u) :
    ∀ (Xs : List PGroup), (∀ X ∈ Xs, TS X.u) → ∀ x ∈ momCross bc k Xs Ys, PSmall 45 x.1
  | [], _ => by simp [momCross]
  | X :: Xs, hX => by
    have ih := momCross_codes bc k Ys hYs Xs (fun Y h => hX Y (List.mem_cons_of_mem _ h))
    have hX0 := hX X List.mem_cons_self
    show ∀ x ∈ (List.rec (motive := fun _ => List Item) (momCross bc k Xs Ys)
      (fun r _ ih2 => momRest bc (Nat.mul 2 k) X.u r Ys ih2) X.rows), PSmall 45 x.1
    induction X.rows with
    | nil => exact ih
    | cons r rows ih2 => exact momRest_codes bc _ X.u hX0 r Ys hYs _ ih2

theorem prepGroups_u (bc : BConst) (PW : List (List ℕ)) : ∀ (gs : List Group), (∀ g ∈ gs, TS g.u) →
    ∀ X ∈ prepGroups bc PW gs, TS X.u
  | [], _, X, h => by simp [prepGroups] at h
  | g :: gs, hg, X, h => by
    have h' : X ∈ (⟨g.lo, g.u, prepRows bc g.rows (PW.drop g.lo)⟩ : PGroup) :: prepGroups bc PW gs := h
    rcases List.mem_cons.mp h' with rfl | h'
    · exact hg g List.mem_cons_self
    · exact prepGroups_u bc PW gs (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) X h'

theorem momOut_codes (blk : Block) (hg : ∀ g ∈ blk.groups ++ blk.rest, TS g.u) : ∀ x ∈ momOut blk, PSmall 45 x.1 := by
  have hC := prepGroups_u (bconst blk.n) [[0]] blk.groups (fun g h => hg g (List.mem_append_left _ h))
  have hR := prepGroups_u (bconst blk.n) [[0]] blk.rest (fun g h => hg g (List.mem_append_right _ h))
  intro x hx
  unfold momOut at hx
  refine merge_codes _ _ _ (momGroups_codes _ _ _ hC)
    (msort_codes _ _ fun y hy => ?_) x (dropZero_sub _ x hx)
  rcases List.mem_append.mp hy with hy | hy
  · exact momCross_codes _ _ _ hR _ hC y hy
  · exact momGroups_codes _ _ _ hR y hy

theorem small_pow (G : ℕ) (hG : G < 24) : Small 1 (257 ^ G) := by
  have e : enc (Finsupp.single (⟨G, hG⟩ : Fin 24) 1) = 257 ^ G := by
    unfold enc
    rw [Finset.sum_eq_single (⟨G, hG⟩ : Fin 24)]
    · simp
    · intro i _ hi; rw [Finsupp.single_apply, if_neg (fun h => hi h.symm)]; simp
    · simp
  have hK : ∀ i, (Finsupp.single (⟨G, hG⟩ : Fin 24) 1) i < 257 := fun i => by
    rw [Finsupp.single_apply]; split_ifs <;> norm_num
  rw [← e]
  refine ⟨enc_lt _ hK, fun i => ?_⟩
  rw [kd_enc _ hK, Finsupp.single_apply]; split_ifs <;> norm_num

theorem uA_small {u : List UTerm} (hu : TS u) : Small 15 (uA u) := by
  rcases u with _ | ⟨t, u⟩
  · exact small_zero _
  · exact (hu t List.mem_cons_self).1

theorem uC_small {u : List UTerm} (hu : TS u) : Small 15 (uC u) := by
  rcases u with _ | ⟨t, u⟩
  · exact small_zero _
  · exact (hu t List.mem_cons_self).2

theorem locSlots_small (Gs : List ℕ) (hG : ∀ G ∈ Gs, G < 24) : ∀ g ∈ locSlots Gs, Small 1 g.1 ∧ Small 1 g.2 := by
  intro g hg
  unfold locSlots at hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact ⟨small_zero _, small_zero _⟩
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨G, hG', rfl⟩ := List.mem_map.mp hg
    exact ⟨small_pow G (hG G hG'), small_zero _⟩
  · obtain ⟨G, hG', rfl⟩ := List.mem_map.mp hg
    exact ⟨small_zero _, small_pow G (hG G hG')⟩

theorem mem_cond {b : Bool} {l1 l2 : List Item} {x : Item} (h : x ∈ cond b l1 l2) : x ∈ l1 ∨ x ∈ l2 := by
  cases b
  · exact Or.inr h
  · exact Or.inl h

theorem locItems_codes (mk HA HC : ℕ) (acc : Acc) (tail : List Item) :
    ∀ (slots : List (ℕ × ℕ)) (a p : ℕ), ∀ x ∈ (List.rec (motive := fun _ => Nat → Nat → List Item) (fun _ _ => tail)
      (fun g _ ih a p =>
        let v := Nat.sub (Nat.add (Nat.mod a (Nat.shiftLeft 1 w2loc))
            (Nat.add (Nat.mul (Nat.mul OZ (Nat.shiftLeft 1 wB)) acc.c) OV))
          (Nat.add (Nat.mul (Nat.shiftLeft 1 wB) acc.s) (Nat.mul OZ (Nat.mod p (Nat.shiftLeft 1 w2loc))))
        cond (Nat.beq v OV) (ih (Nat.shiftRight a w2loc) (Nat.shiftRight p w2loc))
          ((pc (Nat.add g.1 HA) (Nat.add g.2 HC), Nat.sub (Nat.mul mk v) (Nat.mul (Nat.sub mk 1) OV)) ::
            ih (Nat.shiftRight a w2loc) (Nat.shiftRight p w2loc))) slots) a p,
      x ∈ tail ∨ ∃ g ∈ slots, x.1 = pc (g.1 + HA) (g.2 + HC)
  | [], a, p, x, hx => Or.inl hx
  | g :: slots, a, p, x, hx => by
    have ih := locItems_codes mk HA HC acc tail slots
    rcases mem_cond hx with hx | hx
    · rcases ih _ _ x hx with h | ⟨g', hg', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', h⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr ⟨g, List.mem_cons_self, rfl⟩
      · rcases ih _ _ x hx with h | ⟨g', hg', h⟩
        · exact Or.inl h
        · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', h⟩

theorem locItems_small {mk HA HC : ℕ} {acc : Acc} {slots : List (ℕ × ℕ)} {tail : List Item}
    (hs : ∀ g ∈ slots, Small 1 g.1 ∧ Small 1 g.2) (hA : Small 30 HA) (hC : Small 30 HC)
    (ht : ∀ x ∈ tail, PSmall 45 x.1) : ∀ x ∈ locItems mk HA HC acc slots tail, PSmall 45 x.1 := by
  intro x hx
  rcases locItems_codes mk HA HC acc tail slots acc.a acc.p x hx with h | ⟨g, hg, h⟩
  · exact ht x h
  · rw [h]
    exact ⟨_, _, ((kd_add (hs g hg).1 hA (by norm_num)).2).mono (by norm_num),
      ((kd_add (hs g hg).2 hC (by norm_num)).2).mono (by norm_num), rfl⟩

theorem locGroups_codes (bc : BConst) (k : ℕ) (slots : List (ℕ × ℕ)) (hs : ∀ g ∈ slots, Small 1 g.1 ∧ Small 1 g.2) :
    ∀ (Xs : List PGroup), (∀ X ∈ Xs, TS X.u) → ∀ x ∈ locGroups bc k slots Xs, PSmall 45 x.1
  | [], _ => by simp [locGroups]
  | X :: Ys, hX => by
    have ih := locGroups_codes bc k slots hs Ys (fun Y h => hX Y (List.mem_cons_of_mem _ h))
    have hX0 := hX X List.mem_cons_self
    have hYs : ∀ Y ∈ Ys, TS Y.u := fun Y h => hX Y (List.mem_cons_of_mem _ h)
    have hin : ∀ (Zs : List PGroup), (∀ Y ∈ Zs, TS Y.u) → ∀ x ∈ (List.rec (motive := fun _ => List Item)
        (locGroups bc k slots Ys) (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u))
          (Nat.add (uC X.u) (uA Y.u)) (accXY bc X Y) slots ih2) Zs), PSmall 45 x.1 := by
      intro Zs
      induction Zs with
      | nil => intro _; exact ih
      | cons Y Zs ih2 =>
        intro hZ
        have hY := hZ Y List.mem_cons_self
        exact locItems_small hs ((kd_add (uA_small hX0) (uC_small hY) (by norm_num)).2)
          ((kd_add (uC_small hX0) (uA_small hY) (by norm_num)).2)
          (ih2 fun Y' h' => hZ Y' (List.mem_cons_of_mem _ h'))
    exact locItems_small hs ((kd_add (uA_small hX0) (uC_small hX0) (by norm_num)).2)
      ((kd_add (uC_small hX0) (uA_small hX0) (by norm_num)).2) (hin Ys hYs)

theorem locOut_codes (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (Gs : List ℕ) (blk : Block)
    (hG : ∀ G ∈ Gs, G < 24) (hg : ∀ g ∈ blk.groups, TS g.u) : ∀ x ∈ locOut DL wid Lint Gs blk, PSmall 45 x.1 :=
  msort_codes _ _ (locGroups_codes _ _ _ (locSlots_small Gs hG) _
    (prepGroups_u _ _ blk.groups hg))

theorem blockOut_codes (ce : Cert) (blk : Block) (hG : ∀ G ∈ ce.Gs, G < 24)
    (hg : ∀ g ∈ blk.groups ++ blk.rest, TS g.u) : ∀ x ∈ blockOut ce blk, PSmall 45 x.1 := by
  unfold blockOut
  cases blk.kind
  · exact momOut_codes blk hg
  · exact locOut_codes _ _ _ _ blk hG fun g h => hg g (List.mem_append_left _ h)

end Distinct67.WPF
end Src_Distinct67_WPF_SoundEv

section Src_Distinct67_WPF_SoundDefs

open MvPolynomial Matrix

noncomputable section

namespace Distinct67.WPF

attribute [local irreducible] PM OV OZ

theorem gram_psd {ι κ : Type*} [Fintype ι] [Fintype κ] (v : ι → κ → ℝ) :
    (Matrix.of fun i j => ∑ k, v i k * v j k).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (Matrix.of v)
  convert h using 1
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]

variable (ce : Cert)

def Tsc : ℕ := Nat.shiftLeft ce.S KB
def cmS : ℕ := Nat.div (Tsc ce) ce.Smom
def clS : ℕ := Nat.div (Tsc ce) ce.Sloc

def outsC : List (List Item) := ce.blocks.map (blockOut ce)

def Xc (c : ℕ) : List Item := classList c false ce.blocks (outsC ce)
def Yc (c : ℕ) : List Item := classList c true ce.blocks (outsC ce)

def valAt (l : List Item) (n : ℕ) : ℤ := ((l.filter fun x => x.1 = n).map iv).sum

def cpsC : List CPE := cpList ce.coords (corrRow (Tsc ce) ce.lam ce.bq ce.sig ce.cq)

def kOf (c : ℕ) (e : CPE) : ℤ := if c = 0 then e.k0 else if c = 1 then e.k1 else e.k2

def corrAt (c n : ℕ) : ℤ := (((cpsC ce).filter fun e => e.code = n).map (kOf c)).sum

def Vc (c n : ℕ) : ℤ := corrAt ce c n - cmS ce * valAt (Xc ce c) n - clS ce * valAt (Yc ce c) n

def codesC : Finset ℕ :=
  (((Xc ce 0 ++ Xc ce 1 ++ Xc ce 2 ++ Yc ce 0 ++ Yc ce 1 ++ Yc ce 2).map Prod.fst) ++ (cpsC ce).map CPE.code).toFinset

def cpCodes : Finset ℕ := ((cpsC ce).map CPE.code).toFinset

def kapN (c n : ℕ) : ℝ := ((Vc ce c n : ℝ) - if n ∈ cpCodes ce then (Vc ce 2 n : ℝ) else 0) / Tsc ce

def cpc (a b : Fin ce.coords.length) : ℕ := pc (ce.coords.get a).code (ce.coords.get b).code

noncomputable def ctC : BT Coord := mkBT 8 ⟨0, 1, 0, []⟩ ce.coords
noncomputable def ntC : BT NormE := mkBT 8 ⟨0, 0, 1, 0, 0, 1, 0, 0⟩ ce.norms

noncomputable def UC : List Ev := mergeEv ((cpsC ce).map evCP) (ce.splits.map (evSplit (ctC ce) (ntC ce)))

def bndE (e : Ev) : ℝ := (e.bnd : ℝ) / 2 ^ EB

variable (bd : Base)

def Z0W : Matrix (Fin ce.coords.length) (Fin ce.coords.length) ℝ :=
  Matrix.of fun a b => ∑ d : Fin ce.coords.length,
    ((fint (lget 0 ce.y1m a) d : ℝ) / 2 ^ 32) * ((fint (lget 0 ce.y1m b) d : ℝ) / 2 ^ 32)

def uVec (r : URow) (x : Fin ce.blocks.length × Fin 1000) : ℝ :=
  if (x.1 : ℕ) = r.bi ∧ (x.2 : ℕ) < r.n then Real.sqrt (r.k / ce.Smom) * fint r.r.2 x.2 else 0

def ZuW (c : Fin 3) : Matrix (Fin (uRows ce c).length) (Fin (uRows ce c).length) ℝ :=
  Matrix.of fun i l => ∑ x, uVec ce ((uRows ce c).get i) x * uVec ce ((uRows ce c).get l) x

def lVec (blk : Block) (r : LRow) (d : Fin 1000) : ℝ :=
  if (d : ℕ) < blk.n then Real.sqrt (blk.k * ce.DL / ce.Sloc) * fint r.A d else 0

def HW (c : Fin 3) : (b : Fin ((locB ce c).length + 1)) → Matrix (Fin (nlC ce c b)) (Fin (nlC ce c b)) ℝ :=
  Fin.cases (motive := fun b => Matrix (Fin (nlC ce c b)) (Fin (nlC ce c b)) ℝ)
    (Matrix.of fun _ _ => dy (lget (0, 0) ce.lam c) / 2)
    fun b => Matrix.of fun p q => ∑ d : Fin 1000,
      lVec ce (locB ce c)[b] ((lRows (locB ce c)[b]).get p) d * lVec ce (locB ce c)[b] ((lRows (locB ce c)[b]).get q) d

def sW (a b : Fin ce.coords.length) : ℝ := (Vc ce 2 (cpc ce a b) : ℝ) / Tsc ce

def kapW (c : Fin 3) : Sym2 K24 →₀ ℝ := ∑ n ∈ codesC ce, Finsupp.single (dp n) (kapN ce c n)

open Classical in
def BW (_c : Fin 3) (t : Sym2 K24) : ℝ :=
  if h : ∃ e ∈ UC ce, dp e.code = t ∧ PSmall 45 e.code then bndE (Classical.choose h) else 0

def betaW : ℝ :=
  (∑ a, ∑ b, Z0W ce a b * (toProgramme bd ce).Mtap a b) +
    ∑ a : Fin (toProgramme bd ce).N, ∑ b : Fin (toProgramme bd ce).N,
      if a ≤ b then sW ce a b * (toProgramme bd ce).Oval a b else 0

theorem Z0W_psd : (Z0W ce).PosSemidef := gram_psd _

theorem ZuW_psd (c : Fin 3) : (ZuW ce c).PosSemidef := gram_psd (fun i => uVec ce ((uRows ce c).get i))

theorem HW_psd (hs : StructOK ce) (c : Fin 3) (b : Fin ((locB ce c).length + 1)) : (HW ce c b).PosSemidef := by
  refine Fin.cases ?_ (fun b => ?_) b
  · have hl : 0 ≤ dy (lget (0, 0) ce.lam c) / 2 := by
      have h0 : 0 ≤ (lget (0, 0) ce.lam c).1 := by
        have : ∀ (l : List (ℤ × ℕ)) (k : ℕ), (∀ x ∈ l, 0 ≤ x.1) → 0 ≤ (lget (0, 0) l k).1 := by
          intro l
          induction l with
          | nil => intro k _; cases k <;> simp [lget]
          | cons x l ih =>
            intro k hl
            cases k with
            | zero => exact hl x List.mem_cons_self
            | succ k => exact ih k fun y hy => hl y (List.mem_cons_of_mem _ hy)
        exact this _ _ hs.lam
      unfold dy; positivity
    have := gram_psd (ι := Fin (nlC ce c 0)) (κ := Fin 1)
      (fun _ _ => Real.sqrt (dy (lget (0, 0) ce.lam c) / 2))
    have hl' : (0 : ℝ) ≤ (dy (lget (0, 0) ce.lam c) : ℝ) / 2 := by exact_mod_cast hl
    have e : HW ce c 0 = Matrix.of fun (i j : Fin (nlC ce c 0)) => ∑ _k : Fin 1,
        Real.sqrt ((dy (lget (0, 0) ce.lam c) : ℝ) / 2) * Real.sqrt ((dy (lget (0, 0) ce.lam c) : ℝ) / 2) := by
      ext i j
      simp only [Finset.univ_unique, Finset.sum_singleton, Real.mul_self_sqrt hl']
      rfl
    rw [e]; exact this
  · exact gram_psd _

theorem check_coordsOK (hc : check ce = true) : coordsOK ce.QO ce.coords = true := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.2

theorem cpCodes_eq (hs : StructOK ce) : cpCodes ce = (pairCodes ce.coords).toFinset := by
  unfold cpCodes cpsC; rw [cpList_codes _ _ hs.orow]

theorem cpCodes_sub : cpCodes ce ⊆ codesC ce := by
  intro n hn
  unfold cpCodes at hn; unfold codesC
  rw [List.mem_toFinset] at hn ⊢
  exact List.mem_append_right _ hn

theorem coef_split (hc : check ce = true) (hs : StructOK ce) (ι : Fin 3 → Sym2 K24 → ℝ) :
    ∑ c : Fin 3, ∑ n ∈ codesC ce, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) =
      (∑ a, ∑ b, if a ≤ b then sW ce a b * ∑ c : Fin 3, ι c s((toProgramme bd ce).key a, (toProgramme bd ce).key b)
        else 0) + ∑ c, (kapW ce c).sum fun t k => k * ι c t := by

  have hA : ∀ c : Fin 3, ((kapW ce c).sum fun t k => k * ι c t) =
      ∑ n ∈ codesC ce, kapN ce c n * ι c (dp n) := by
    intro c
    unfold kapW
    rw [← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by ring)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finsupp.sum_single_index (by simp)]
  simp only [hA]

  have hB : ∀ c : Fin 3, ∑ n ∈ codesC ce, kapN ce c n * ι c (dp n) =
      ∑ n ∈ codesC ce, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) -
        ∑ n ∈ cpCodes ce, (Vc ce 2 n : ℝ) / Tsc ce * ι c (dp n) := by
    intro c
    have e : ∀ n, kapN ce c n * ι c (dp n) = (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) -
        (if n ∈ cpCodes ce then (Vc ce 2 n : ℝ) / Tsc ce * ι c (dp n) else 0) := by
      intro n; unfold kapN; split_ifs <;> ring
    simp only [e, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (cpCodes_sub ce)]
  simp only [hB, Finset.sum_sub_distrib]

  have hsorted := coordsOK_sorted' (check_coordsOK ce hc)
  have hP : ∀ x ∈ ce.coords, x.code < PM := fun x hx => (hs.codes.2.1 x hx).lt_PM
  have hC : ∑ c : Fin 3, ∑ n ∈ cpCodes ce, (Vc ce 2 n : ℝ) / Tsc ce * ι c (dp n) =
      ∑ a : Fin ce.coords.length, ∑ b : Fin ce.coords.length, if a ≤ b then
        sW ce a b * ∑ c : Fin 3, ι c s(kd (ce.coords.get a).code, kd (ce.coords.get b).code) else 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [cpCodes_eq ce hs, List.sum_toFinset _ (pairCodes_nodup _ hsorted hP), pairCodes, List.map_map]
    refine (Eq.trans ?_ (pairs_sum (fun x y => (Vc ce 2 (pc x.code y.code) : ℝ) / Tsc ce *
      ∑ c : Fin 3, ι c (dp (pc x.code y.code))) ce.coords)).trans ?_
    · rfl
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a ≤ b
    · rw [if_pos hab, if_pos hab, dp_pc (hP _ (List.get_mem _ _)) (hP _ (List.get_mem _ _))]
      rfl
    · rw [if_neg hab, if_neg hab]
  have hS : (∑ a, ∑ b, if a ≤ b then sW ce a b * ∑ c : Fin 3,
      ι c s((toProgramme bd ce).key a, (toProgramme bd ce).key b) else 0) =
      ∑ c : Fin 3, ∑ n ∈ cpCodes ce, (Vc ce 2 n : ℝ) / Tsc ce * ι c (dp n) := by
    rw [hC]; rfl
  rw [hS]
  ring

end Distinct67.WPF
end
end Src_Distinct67_WPF_SoundDefs
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
