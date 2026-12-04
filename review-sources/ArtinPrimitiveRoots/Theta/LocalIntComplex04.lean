import ArtinPrimitiveRoots.Theta.LocalIntComplex03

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

theorem localIntAux_derivVecC_spherical_mk (m : ℤ) (s : ℂ) (g : GL (Fin 2) ℂ) :
    derivVecC m (sphC s) (QuotientGroup.mk g) =
      -(2 * (1 + 2 * s) /
          ((Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
            Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) : ℝ) : ℂ)) *
        sphericalC s g *
          (Complex.ofReal (((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) *
              star ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)).re +
            (m : ℂ) * Complex.I * Complex.ofReal ((((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) *
              star ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)).im)) := by
  let c : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  let d : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  let B : ℝ := Complex.normSq c + Complex.normSq d
  let z : ℂ := c * star d
  let lam : ℂ := 1 + 2 * s
  have hzI : (Complex.I * c * star d).re = -z.im := by
    rw [mul_assoc]
    simpa [z] using (RCLike.I_mul_re (z := c * star d))
  have h1' : fderiv ℝ (fun w : ℂ => sphC s (QuotientGroup.mk g * nC w)) 0 1 =
      -(lam / (B : ℂ)) * sphericalC s g * ((2 * z.re : ℝ) : ℂ) := by
    simpa [B, c, d, z, lam, one_mul] using localIntAux_sphC_right_n_fderiv s g 1
  have hI' : fderiv ℝ (fun w : ℂ => sphC s (QuotientGroup.mk g * nC w)) 0 Complex.I =
      -(lam / (B : ℂ)) * sphericalC s g * ((-2 * z.im : ℝ) : ℂ) := by
    have hI0 : fderiv ℝ (fun w : ℂ => sphC s (QuotientGroup.mk g * nC w)) 0 Complex.I =
        -(lam / (B : ℂ)) * sphericalC s g *
          ((2 * (Complex.I * c * star d).re : ℝ) : ℂ) := by
      simpa [B, c, d, lam] using localIntAux_sphC_right_n_fderiv s g Complex.I
    calc
      _ = -(lam / (B : ℂ)) * sphericalC s g *
            ((2 * (Complex.I * c * star d).re : ℝ) : ℂ) := hI0
      _ = _ := by rw [hzI]; push_cast; ring
  unfold derivVecC
  rw [h1', hI']
  change -(lam / (B : ℂ)) * sphericalC s g * ((2 * z.re : ℝ) : ℂ) -
      (m : ℂ) * Complex.I *
        (-(lam / (B : ℂ)) * sphericalC s g * ((-2 * z.im : ℝ) : ℂ)) =
      -(2 * lam / (B : ℂ)) * sphericalC s g *
        (Complex.ofReal z.re + (m : ℂ) * Complex.I * Complex.ofReal z.im)
  push_cast
  ring_nf

theorem localIntAux_sphC_right_n_differentiableAt (g : GL (Fin 2) ℂ) (z : ℂ) :
    DifferentiableAt ℝ (fun w : ℂ =>
      sphC (1 / 6) (QuotientGroup.mk g * nC w)) z := by
  let N : ℝ := ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖
  let c : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  let d : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  let D : ℂ → ℝ := fun w => ‖c‖ ^ 2 + ‖c * w + d‖ ^ 2
  let R : ℂ → ℝ := fun w => N / D w
  have hNpos : 0 < N := by
    dsimp [N]
    exact norm_pos_iff.mpr g.det_ne_zero
  have hDpos (w : ℂ) : 0 < D w := by
    have h := localIntAux_sphC_bottom_norm_pos (g * upperM ℂ w)
    simpa [D, c, d, upperM, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.normSq_eq_norm_sq] using h
  have hRpos (w : ℂ) : 0 < R w := div_pos hNpos (hDpos w)
  have haff : DifferentiableAt ℝ (fun w : ℂ => c * w + d) z := by
    fun_prop
  have hDdiff : DifferentiableAt ℝ D z := by
    unfold D
    exact (DifferentiableAt.norm_sq (𝕜 := ℂ) haff).const_add (‖c‖ ^ 2)
  have hInvR : DifferentiableAt ℝ (fun t : ℝ => t⁻¹) (D z) :=
    (differentiableAt_inv_iff).2 (ne_of_gt (hDpos z))
  have hInv : DifferentiableAt ℝ (fun w : ℂ => (D w)⁻¹) z :=
    hInvR.comp z hDdiff
  have hRdiff : DifferentiableAt ℝ R z := by
    simpa [R, div_eq_mul_inv] using hInv.const_mul N
  have hQ : DifferentiableAt ℝ (fun r : ℝ =>
      ((r : ℝ) : ℂ) ^ (4 / 3 : ℂ)) (R z) :=
    (hasDerivAt_ofReal_cpow_const (ne_of_gt (hRpos z)) (by norm_num)).differentiableAt
  have hcomp := hQ.comp z hRdiff
  have heq : (fun w : ℂ => sphC (1 / 6) (QuotientGroup.mk g * nC w)) =
      fun w => ((R w : ℝ) : ℂ) ^ (4 / 3 : ℂ) := by
    funext w
    rw [localIntAux_sphC_right_n_mk]
    simp [R, D, N, c, d]
    norm_num
  rw [heq]
  change DifferentiableAt ℝ ((fun r : ℝ =>
    ((r : ℝ) : ℂ) ^ (4 / 3 : ℂ)) ∘ R) z
  exact hcomp

theorem localIntAux_sphC_right_n_fderiv_at (s : ℂ) (g : GL (Fin 2) ℂ)
    (u v : ℂ) :
    fderiv ℝ (fun z : ℂ => sphC s (QuotientGroup.mk g * nC z)) u v =
      fderiv ℝ (fun z : ℂ =>
        sphC s (QuotientGroup.mk (g * upperM ℂ u) * nC z)) 0 v := by
  have hn (a b : ℂ) : nC a * nC b = nC (a + b) := by
    have hmat : upperM ℂ a * upperM ℂ b = upperM ℂ (a + b) := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [upperM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    change ((upperM ℂ a : GL (Fin 2) ℂ) : PGL2 ℂ) *
        ((upperM ℂ b : GL (Fin 2) ℂ) : PGL2 ℂ) =
      ((upperM ℂ (a + b) : GL (Fin 2) ℂ) : PGL2 ℂ)
    rw [← QuotientGroup.mk_mul]
    exact congrArg (fun A : GL (Fin 2) ℂ => (A : PGL2 ℂ)) hmat
  have hG : QuotientGroup.mk g * nC u = QuotientGroup.mk (g * upperM ℂ u) := by
    change (g : PGL2 ℂ) * ((upperM ℂ u : GL (Fin 2) ℂ) : PGL2 ℂ) =
      ((g * upperM ℂ u : GL (Fin 2) ℂ) : PGL2 ℂ)
    rw [← QuotientGroup.mk_mul]
  let h : ℂ → ℂ := fun z => sphC s (QuotientGroup.mk g * nC z)
  have hshift : (fun z : ℂ =>
      sphC s ((QuotientGroup.mk g * nC u) * nC z)) =
      fun z => h (z + u) := by
    funext z
    dsimp [h]
    calc
      sphC s ((QuotientGroup.mk g * nC u) * nC z) =
          sphC s (QuotientGroup.mk g * (nC u * nC z)) := by rw [mul_assoc]
      _ = sphC s (QuotientGroup.mk g * nC (u + z)) := by rw [hn]
      _ = sphC s (QuotientGroup.mk g * nC (z + u)) := by rw [add_comm]
  have hGfunc : (fun z : ℂ =>
      sphC s ((QuotientGroup.mk g * nC u) * nC z)) =
      fun z => sphC s (QuotientGroup.mk (g * upperM ℂ u) * nC z) := by
    funext z
    rw [hG]
  have hfd : fderiv ℝ h u = fderiv ℝ (fun z => h (z + u)) 0 := by
    simpa using (fderiv_comp_add_right (𝕜 := ℝ) (f := h) (x := (0 : ℂ)) u).symm
  calc
    fderiv ℝ h u v = fderiv ℝ (fun z => h (z + u)) 0 v :=
      congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hfd
    _ = fderiv ℝ (fun z : ℂ =>
          sphC s ((QuotientGroup.mk g * nC u) * nC z)) 0 v := by
      exact congrArg (fun f : ℂ → ℂ => fderiv ℝ f 0 v) hshift.symm
    _ = fderiv ℝ (fun z : ℂ =>
          sphC s (QuotientGroup.mk (g * upperM ℂ u) * nC z)) 0 v := by
      exact congrArg (fun f : ℂ → ℂ => fderiv ℝ f 0 v) hGfunc

def localIntAux_jacquetKernelC (y : ℂˣ) (v : ℂ) (t : ℝ) (x : ℂ) : ℂ :=
  psiC (-x) * sphC (1 / 6) (wC * nC x * aC y * nC ((t : ℝ) • v))

theorem localIntAux_jacquetKernelC_continuous (y : ℂˣ) (v : ℂ) (t : ℝ) :
    Continuous (localIntAux_jacquetKernelC y v t) := by
  have hnCcont : Continuous nC := localIntAux_continuous_nC_complex
  have harg : Continuous (fun x : ℂ =>
      wC * nC x * aC y * nC ((t : ℝ) • v)) := by
    fun_prop
  have hphase : Continuous fun x : ℂ => psiC (-x) := by
    unfold psiC
    fun_prop
  change Continuous fun x : ℂ =>
    psiC (-x) * sphC (1 / 6) (wC * nC x * aC y * nC ((t : ℝ) • v))
  exact hphase.mul ((sphC_isSection (1 / 6)).2.comp harg)

def localIntAux_jacquetKernelC_deriv (y : ℂˣ) (v : ℂ) (t : ℝ) (x : ℂ) : ℂ :=
  let G : GL (Fin 2) ℂ := localIntAux_jacquetMatrixC y x
  let G' : GL (Fin 2) ℂ := G * upperM ℂ ((t : ℝ) • v)
  psiC (-x) *
    (-((4 / 3 : ℂ) /
        ((Complex.normSq ((G' : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
          Complex.normSq ((G' : Matrix (Fin 2) (Fin 2) ℂ) 1 1) : ℝ) : ℂ))) *
    sphericalC (1 / 6) G' *
      ((2 * (v * (G' : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
        star ((G' : Matrix (Fin 2) (Fin 2) ℂ) 1 1)).re : ℝ) : ℂ)


end ComplexInt

end ArtinPrimitiveRoots.A1.Theta
