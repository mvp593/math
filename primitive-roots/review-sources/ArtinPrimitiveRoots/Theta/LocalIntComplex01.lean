import ArtinPrimitiveRoots.A1.ThetaInterface
import ArtinPrimitiveRoots.Theta.TorusInd
import ArtinPrimitiveRoots.Theta.Shared
import ArtinPrimitiveRoots.Theta.Proofs.«TH-C-SHEET».CoshControl
import ArtinPrimitiveRoots.Theta.Proofs.«TH-C-SHEET».PolynomialControl
import ArtinPrimitiveRoots.Theta.Proofs.«TH-C-SHEET».LogDerivative
import ArtinPrimitiveRoots.Theta.Proofs.«TH-C-SHEET».LogProfile
import ArtinPrimitiveRoots.Theta.Proofs.«TH-C-SHEET».LogBounds
import ArtinPrimitiveRoots.Theta.Proofs.«TH-C-SHEET».LogSmooth
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import ArtinPrimitiveRoots.Theta.Proofs.TH_JACQUET.SectionLinear
import OAI.NumberTheory.DirichletL.Eisenstein.CuspAverage

open MeasureTheory Filter
open Topology

set_option autoImplicit false

open NumberField IsDedekindDomain
open ArtinPrimitiveRoots.Proofs.th_jacquet_p
open scoped Classical Valued

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-INT at complex places -/

section ComplexInt

/-- `n(x)`, `a(y)`, `w` in `PGL₂(ℂ)`. -/
def nC (x : ℂ) : PGL2 ℂ := QuotientGroup.mk (upperM ℂ x)
def aC (y : ℂˣ) : PGL2 ℂ := QuotientGroup.mk (diagM ℂ y)
def wC : PGL2 ℂ := QuotientGroup.mk (weylM ℂ)

/-- The spherical section on `PGL₂(ℂ)` (through a representative; `sphericalC` is scalar invariant). -/
def sphC (s : ℂ) (g : PGL2 ℂ) : ℂ := sphericalC s (Quotient.out g)

theorem sphC_mk (s : ℂ) (g : GL (Fin 2) ℂ) : sphC s (QuotientGroup.mk g) = sphericalC s g := by
  obtain ⟨f, _, hrep⟩ := sphericalC_isSection s
  have hq : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk g : PGL2 ℂ)) : PGL2 ℂ) =
      QuotientGroup.mk g := by
    simp
  have hout := hrep (Quotient.out (QuotientGroup.mk g : PGL2 ℂ))
  have hg := hrep g
  rw [hq] at hout
  change sphericalC s (Quotient.out (QuotientGroup.mk g : PGL2 ℂ)) = sphericalC s g
  exact hout.symm.trans hg

theorem sphC_isSection (s : ℂ) : IsSectionC s (sphC s) ∧ Continuous (sphC s) := by
  obtain ⟨f, hf, hrep⟩ := sphericalC_isSection s
  have heq : sphC s = f := by
    funext q
    refine QuotientGroup.induction_on q ?_
    intro g
    exact (sphC_mk s g).trans (hrep g).symm
  let base : GL (Fin 2) ℂ → ℝ := fun g =>
    ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ /
      (‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
        ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2)
  have hden : ∀ g : GL (Fin 2) ℂ,
      ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
        ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 ≠ 0 := by
    intro g h
    have h00 : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ = 0 := by
      have h0 := norm_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
      have h1 := norm_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
      nlinarith
    have h01 : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ = 0 := by
      have h0 := norm_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
      have h1 := norm_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
      nlinarith
    have he0 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := norm_eq_zero.mp h00
    have he1 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := norm_eq_zero.mp h01
    apply g.det_ne_zero
    simp [Matrix.det_fin_two, he0, he1]
  have hbase : Continuous base := by
    apply (by fun_prop : Continuous fun g : GL (Fin 2) ℂ =>
      ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖).div
        (by fun_prop : Continuous fun g : GL (Fin 2) ℂ =>
          ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
            ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2) hden
  have hbase_ne (g : GL (Fin 2) ℂ) : base g ≠ 0 := by
    apply div_ne_zero
    · exact norm_ne_zero_iff.mpr g.det_ne_zero
    · exact hden g
  have hsph : Continuous (sphericalC s) := by
    have hpow : Continuous fun g : GL (Fin 2) ℂ =>
        ((base g : ℝ) : ℂ) ^ (1 + 2 * s) := by
      rw [continuous_iff_continuousAt]
      intro g
      have hbaseAt : ContinuousAt base g := hbase.continuousAt (x := g)
      have hpowAt : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (1 + 2 * s)) (base g) :=
        Complex.continuousAt_ofReal_cpow_const (base g) (1 + 2 * s)
          (Or.inr (hbase_ne g))
      exact hpowAt.comp hbaseAt
    change Continuous (fun g : GL (Fin 2) ℂ =>
      ((base g : ℝ) : ℂ) ^ (1 + 2 * s))
    exact hpow
  have hcont : Continuous (sphC s) := by
    apply (QuotientGroup.isQuotientMap_mk (Subgroup.center (GL (Fin 2) ℂ))).continuous_iff.mpr
    convert hsph using 1
    funext g
    exact sphC_mk s g
  exact ⟨by simpa [heq] using hf, hcont⟩

theorem localIntAux_sphericalC_continuous (s : ℂ) : Continuous (sphericalC s) := by
  have hmk : Continuous (fun g : GL (Fin 2) ℂ =>
      (QuotientGroup.mk g : PGL2 ℂ)) :=
    (QuotientGroup.isQuotientMap_mk
      (Subgroup.center (GL (Fin 2) ℂ))).continuous
  have h := (sphC_isSection s).2.comp hmk
  convert h using 1
  funext g
  exact (sphC_mk s g).symm

/-- **def:jacquet-C**: `𝒥_ℂ f = ∫_ℂ ψ_w(-x) f(w n(x)) dx` (Lebesgue measure). -/
def jacquetC (f : PGL2 ℂ → ℂ) : ℂ := ∫ x : ℂ, psiC (-x) * f (wC * nC x)

/-- **def:intertwine-C**. -/
def intertwineC (f : PGL2 ℂ → ℂ) (g : PGL2 ℂ) : ℂ := ∫ x : ℂ, f (wC * nC x * g)

theorem localIntAux_sphC_w_n_right_mk (s : ℂ) (g : GL (Fin 2) ℂ) (x : ℂ) :
    sphC s (wC * nC x * QuotientGroup.mk g) =
      (↑(‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ /
          (‖(g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
              x * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
            ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 +
              x * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2)) : ℂ) ^ (1 + 2 * s) := by
  have hq : wC * nC x * QuotientGroup.mk g =
      QuotientGroup.mk (weylM ℂ * upperM ℂ x * g) := by
    change (QuotientGroup.mk (weylM ℂ) * QuotientGroup.mk (upperM ℂ x)) *
      QuotientGroup.mk g = _
    simp only [QuotientGroup.mk_mul]
  rw [hq, sphC_mk]
  unfold sphericalC
  have hdet : ‖Matrix.det ((weylM ℂ * upperM ℂ x * g : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)‖ = ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ := by
    change ‖((Matrix.GeneralLinearGroup.det (weylM ℂ * upperM ℂ x * g) : ℂˣ) : ℂ)‖ = _
    rw [map_mul, map_mul]
    simp [weylM, upperM]
  have hrow :
      ‖((weylM ℂ * upperM ℂ x * g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
        ‖((weylM ℂ * upperM ℂ x * g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 =
      ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + x * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
        ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 + x * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 := by
    simp [weylM, upperM, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hdet, hrow]

theorem localIntAux_complex_complete_square (a b c d x : ℂ)
    (hA : Complex.normSq c + Complex.normSq d ≠ 0) :
    Complex.normSq (a + x * c) + Complex.normSq (b + x * d) =
      (Complex.normSq c + Complex.normSq d) *
          Complex.normSq (x + (a * star c + b * star d) /
            ((Complex.normSq c + Complex.normSq d : ℝ) : ℂ)) +
        (Complex.normSq (a * d - b * c)) /
          (Complex.normSq c + Complex.normSq d) := by
  let A : ℝ := Complex.normSq c + Complex.normSq d
  have hAcne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simpa [A] using hA)
  have hAcomplex : (A : ℂ) = star c * c + star d * d := by
    simp [A, Complex.normSq_eq_conj_mul_self]
  have hcast :
      ((Complex.normSq (a + x * c) + Complex.normSq (b + x * d) : ℝ) : ℂ) =
        ((A * Complex.normSq (x + (a * star c + b * star d) / (A : ℂ)) +
          Complex.normSq (a * d - b * c) / A : ℝ) : ℂ) := by
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.normSq_eq_conj_mul_self]
    simp only [map_add, map_mul, map_sub, map_div₀, starRingEnd_apply, star_star,
      Complex.conj_ofReal]
    field_simp [hAcne]
    rw [hAcomplex]
    simp only [star_add, star_mul, star_star]
    ring_nf
  exact Complex.ofReal_injective hcast

theorem localIntAux_integral_sphC_radial (s : ℂ) (hs : 0 < s.re) (r : ℝ) (hr : 0 < r) :
    (∫ x : ℂ, (((r / (r ^ 2 + ‖x‖ ^ 2) : ℝ) : ℂ) ^ (1 + 2 * s))) =
      (Real.pi / (2 * s)) * (r : ℂ) ^ (1 - 2 * s) := by
  let lam : ℂ := 1 + 2 * s
  let H : ℂ → ℂ := fun z => OAI.CubicEisenstein.hyperbolicKernel lam z
  let F : ℂ → ℂ := fun z => (((r / (r ^ 2 + ‖z‖ ^ 2) : ℝ) : ℂ) ^ lam)
  have hlam : 1 < lam.re := by
    dsimp [lam]
    simp
    linarith
  have hD (z : ℂ) : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hnorm (z : ℂ) : ‖(r • z : ℂ)‖ = r * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hratio (z : ℂ) : r / (r ^ 2 + ‖r • z‖ ^ 2) =
      r⁻¹ * (1 + ‖z‖ ^ 2)⁻¹ := by
    rw [hnorm]
    field_simp [hr.ne']
  have hF (z : ℂ) : F (r • z) = (r : ℂ) ^ (-lam) * H z := by
    change (((r / (r ^ 2 + ‖r • z‖ ^ 2) : ℝ) : ℂ) ^ lam) = _
    rw [hratio z, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hr.le)
        (inv_nonneg.mpr (le_of_lt (hD z))) lam]
    rw [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hr.le,
      ← Complex.cpow_neg, Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg (le_of_lt (hD z)), ← Complex.cpow_neg]
    simp [H, OAI.CubicEisenstein.hyperbolicKernel, lam]
  have hscale : (∫ x : ℂ, F x) = (r ^ 2 : ℝ) • ∫ z : ℂ, F (r • z) := by
    have h := Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
      (fun z : ℂ => F (r • z)) (R := r) hr.le
    simpa [Complex.finrank_real_complex, smul_smul, hr.ne'] using h
  have hscaled : (∫ z : ℂ, F (r • z)) = (r : ℂ) ^ (-lam) * ∫ z : ℂ, H z := by
    calc
      (∫ z : ℂ, F (r • z)) = ∫ z : ℂ, (r : ℂ) ^ (-lam) * H z := by
        apply integral_congr_ae
        filter_upwards [] with z
        exact hF z
      _ = _ := by rw [integral_const_mul]
  have hresult : (∫ x : ℂ, F x) =
      (r : ℂ) ^ (2 - lam) * ∫ z : ℂ, H z := by
    calc
      (∫ x : ℂ, F x) = (r ^ 2 : ℝ) • ∫ z : ℂ, F (r • z) := hscale
      _ = (r : ℂ) ^ (2 : ℂ) * ((r : ℂ) ^ (-lam) * ∫ z : ℂ, H z) := by
        rw [hscaled]
        simp [Complex.ofReal_pow, Complex.cpow_natCast]
      _ = _ := by
        rw [← mul_assoc]
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
        congr 2 <;> ring
  have hkernel := OAI.CubicEisenstein.integral_hyperbolicKernel lam hlam
  have hden : lam - 1 = 2 * s := by dsimp [lam]; ring
  have hexp : (2 : ℂ) - lam = 1 - 2 * s := by dsimp [lam]; ring
  calc
    (∫ x : ℂ, (((r / (r ^ 2 + ‖x‖ ^ 2) : ℝ) : ℂ) ^ (1 + 2 * s))) =
        ∫ x : ℂ, F x := by simp [F, lam]
    _ = (r : ℂ) ^ (2 - lam) * ∫ z : ℂ, H z := hresult
    _ = (r : ℂ) ^ (1 - 2 * s) * (Real.pi : ℂ) / (2 * s) := by
      rw [hexp, hkernel, hden]
      ring
    _ = _ := by ring


end ComplexInt

end ArtinPrimitiveRoots.A1.Theta
