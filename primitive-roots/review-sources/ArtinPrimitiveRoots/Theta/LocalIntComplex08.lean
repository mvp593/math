import ArtinPrimitiveRoots.Theta.LocalIntComplex07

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

/-- **jq:complex-rotation**: `π(w) f_m = f_{-m}` (`Ad(w)E_a ≡ E_{ā}` modulo `𝔰𝔲(2)`). -/
theorem localIntAux_sphericalC_right_w (s : ℂ) (g : GL (Fin 2) ℂ) :
    sphericalC s (g * weylM ℂ) = sphericalC s g := by
  have hdet :
      ‖Matrix.det ((g * weylM ℂ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)‖ =
        ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ := by
    change ‖((Matrix.GeneralLinearGroup.det (g * weylM ℂ) : ℂˣ) : ℂ)‖ = _
    rw [map_mul]
    simp [weylM]
  have hrow :
      ‖((g * weylM ℂ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
        ‖((g * weylM ℂ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 =
      ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
        ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 := by
    simp [weylM, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  unfold sphericalC
  rw [hdet, hrow]

theorem derivVecC_rotate (m : ℤ) (s : ℂ) :
    rtr wC (derivVecC m (sphC s)) = derivVecC (-m) (sphC s) := by
  funext q
  refine QuotientGroup.induction_on q ?_
  intro g
  change derivVecC m (sphC s) (QuotientGroup.mk g * wC) =
    derivVecC (-m) (sphC s) (QuotientGroup.mk g)
  have hq : QuotientGroup.mk g * wC = QuotientGroup.mk (g * weylM ℂ) := by
    change QuotientGroup.mk g * QuotientGroup.mk (weylM ℂ) = _
    simp only [QuotientGroup.mk_mul]
  rw [hq, localIntAux_derivVecC_spherical_mk, localIntAux_derivVecC_spherical_mk, localIntAux_sphericalC_right_w]
  simp [Matrix.GeneralLinearGroup.coe_mul, weylM, Matrix.mul_apply, Fin.sum_univ_two,
    RCLike.star_def, Complex.conj_re, Complex.conj_im]
  push_cast
  ring_nf

theorem derivVecC_isSection (m : ℤ) (s : ℂ) :
    IsSectionC s (derivVecC m (sphC s)) ∧ Continuous (derivVecC m (sphC s)) := by
  let χ : ℂˣ → ℂ := fun y =>
    (Complex.normSq (y : ℂ) : ℂ) ^ ((1 : ℂ) / 2 + s)
  constructor
  · intro x y g
    refine QuotientGroup.induction_on g ?_
    intro G
    let G' : GL (Fin 2) ℂ := upperM ℂ x * diagM ℂ y * G
    have hq : (QuotientGroup.mk (upperM ℂ x) : PGL2 ℂ) *
        QuotientGroup.mk (diagM ℂ y) * QuotientGroup.mk G =
          QuotientGroup.mk (upperM ℂ x * diagM ℂ y * G) := by
      change (QuotientGroup.mk (upperM ℂ x) * QuotientGroup.mk (diagM ℂ y)) *
        QuotientGroup.mk G = _
      simp only [QuotientGroup.mk_mul]
    have hsph : sphericalC s G' = χ y * sphericalC s G := by
      have h := (sphC_isSection s).1 x y (QuotientGroup.mk G)
      rw [hq, sphC_mk, sphC_mk] at h
      exact h
    have hrow0 : (G' : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
        (G : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
      simp [G', Matrix.GeneralLinearGroup.coe_mul, upperM, diagM,
        Matrix.mul_apply, Fin.sum_univ_two]
    have hrow1 : (G' : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
        (G : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
      simp [G', Matrix.GeneralLinearGroup.coe_mul, upperM, diagM,
        Matrix.mul_apply, Fin.sum_univ_two]
    change derivVecC m (sphC s) (QuotientGroup.mk G') =
      χ y * derivVecC m (sphC s) (QuotientGroup.mk G)
    rw [localIntAux_derivVecC_spherical_mk, localIntAux_derivVecC_spherical_mk]
    simp only [hrow0, hrow1, hsph]
    ring
  · let B : GL (Fin 2) ℂ → ℝ := fun g =>
      Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
        Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
    let Z : GL (Fin 2) ℂ → ℂ := fun g =>
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) *
        star ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
    let rep : GL (Fin 2) ℂ → ℂ := fun g =>
      -(2 * (1 + 2 * s) / (B g : ℂ)) * sphericalC s g *
        (Complex.ofReal (Z g).re + (m : ℂ) * Complex.I * Complex.ofReal (Z g).im)
    have hrep (g : GL (Fin 2) ℂ) :
        derivVecC m (sphC s) (QuotientGroup.mk g) = rep g := by
      simpa [rep, B, Z] using localIntAux_derivVecC_spherical_mk m s g
    have hBcont : Continuous B := by
      dsimp [B]
      fun_prop
    have hBpos (g : GL (Fin 2) ℂ) : 0 < B g := by
      simpa [B] using localIntAux_sphC_bottom_norm_pos g
    have hZcont : Continuous Z := by
      dsimp [Z]
      fun_prop
    have hsphGL : Continuous (sphericalC s) := by
      have hmk : Continuous (fun g : GL (Fin 2) ℂ =>
          (QuotientGroup.mk g : PGL2 ℂ)) :=
        (QuotientGroup.isQuotientMap_mk
          (Subgroup.center (GL (Fin 2) ℂ))).continuous
      have h := (sphC_isSection s).2.comp hmk
      convert h using 1
      funext g
      exact (sphC_mk s g).symm
    have hden (g : GL (Fin 2) ℂ) : (B g : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (hBpos g))
    have hcoef : Continuous fun g : GL (Fin 2) ℂ =>
        (2 * (1 + 2 * s) : ℂ) / (B g : ℂ) := by
      exact continuous_const.div (Complex.continuous_ofReal.comp hBcont) hden
    have hlin : Continuous fun g : GL (Fin 2) ℂ =>
        Complex.ofReal (Z g).re + (m : ℂ) * Complex.I * Complex.ofReal (Z g).im := by
      fun_prop
    have hrepcont : Continuous rep := by
      dsimp [rep]
      exact hcoef.neg.mul hsphGL |>.mul hlin
    have hcont : Continuous (derivVecC m (sphC s)) := by
      apply (QuotientGroup.isQuotientMap_mk
        (Subgroup.center (GL (Fin 2) ℂ))).continuous_iff.mpr
      convert hrepcont using 1
      funext g
      exact hrep g
    exact hcont

/-- **jq:complex-sheet** (eq:theta-complex-bounds, T6 at complex places, `δ = 1/3`). -/
theorem sheetHypC_bessel (m : ℤ) (hm : m = 1 ∨ m = -1) (c : ℂ) :
    SheetHypC (1 / 3) (fun y : ℂ => c * (Complex.normSq y : ℂ) * omegaAng m y *
      (besselK (1 / 3) (4 * Real.pi * ‖y‖) : ℂ)) := by
  obtain ⟨hK, hctrl⟩ := ArtinPrimitiveRoots.Proofs.thsol_smooth.bessel_cubic_log_control
  exact ⟨ArtinPrimitiveRoots.Proofs.thsol_smooth.th_c_sheet_log_smooth m hm c hK,
    ArtinPrimitiveRoots.Proofs.thsol_smooth.th_c_sheet_log_bounds m hm c (hctrl 1).2⟩

/-- **int:complex-spherical**: `M_ℂ(s) f°_s = (π/(2s)) f°_{-s}` for `Re s > 0`. -/
theorem intertwineC_spherical (s : ℂ) (hs : 0 < s.re) :
    intertwineC (sphC s) = fun g => (Real.pi / (2 * s)) * sphC (-s) g := by
  funext q
  refine QuotientGroup.induction_on q ?_
  intro g
  let M : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ)
  let a : ℂ := M 0 0
  let b : ℂ := M 0 1
  let c : ℂ := M 1 0
  let d : ℂ := M 1 1
  let A : ℝ := Complex.normSq c + Complex.normSq d
  have hApos : 0 < A := by
    have hAnonneg : 0 ≤ A := by
      dsimp [A]
      exact add_nonneg (Complex.normSq_nonneg c) (Complex.normSq_nonneg d)
    by_contra hn
    have hAz : A = 0 := le_antisymm (not_lt.mp hn) hAnonneg
    have hcN : Complex.normSq c = 0 := by
      dsimp [A] at hAz
      nlinarith [Complex.normSq_nonneg c, Complex.normSq_nonneg d]
    have hdN : Complex.normSq d = 0 := by
      dsimp [A] at hAz
      nlinarith [Complex.normSq_nonneg c, Complex.normSq_nonneg d]
    have hc0 : c = 0 := Complex.normSq_eq_zero.mp hcN
    have hd0 : d = 0 := Complex.normSq_eq_zero.mp hdN
    apply g.det_ne_zero
    simp [Matrix.det_fin_two, M, a, b, c, d, hc0, hd0]
  have hAne : Complex.normSq c + Complex.normSq d ≠ 0 := by
    exact ne_of_gt hApos
  let shift : ℂ := (a * star c + b * star d) / (A : ℂ)
  let r : ℝ := ‖M.det‖ / A
  have hrpos : 0 < r := by
    dsimp [r]
    exact div_pos (norm_pos_iff.mpr g.det_ne_zero) hApos
  let lam : ℂ := 1 + 2 * s
  let F : ℂ → ℂ := fun z => (((r / (r ^ 2 + ‖z‖ ^ 2) : ℝ) : ℂ) ^ lam)
  have hdet : M.det = a * d - b * c := by
    simp [Matrix.det_fin_two, M, a, b, c, d]
  have hconst : Complex.normSq (a * d - b * c) / A = A * r ^ 2 := by
    rw [← hdet]
    dsimp [r]
    rw [Complex.normSq_eq_norm_sq]
    field_simp [hApos.ne']
  have hden (x : ℂ) :
      Complex.normSq (a + x * c) + Complex.normSq (b + x * d) =
        A * (Complex.normSq (x + shift) + r ^ 2) := by
    rw [localIntAux_complex_complete_square a b c d x hAne, hconst]
    ring
  have hdenNorm (x : ℂ) :
      ‖a + x * c‖ ^ 2 + ‖b + x * d‖ ^ 2 = A * (‖x + shift‖ ^ 2 + r ^ 2) := by
    simpa only [Complex.normSq_eq_norm_sq] using hden x
  have hbase (x : ℂ) :
      ‖M.det‖ / (‖a + x * c‖ ^ 2 + ‖b + x * d‖ ^ 2) =
        r / (r ^ 2 + ‖x + shift‖ ^ 2) := by
    rw [hdenNorm x]
    dsimp [r]
    field_simp [hApos.ne']
    ring
  have hpoint (x : ℂ) : sphC s (wC * nC x * QuotientGroup.mk g) = F (x + shift) := by
    rw [localIntAux_sphC_w_n_right_mk]
    have hb := congrArg (fun t : ℝ => ((t : ℂ) ^ (1 + 2 * s))) (hbase x)
    simpa [F, lam, M, a, b, c, d] using hb
  have hshift : (∫ x : ℂ, F (x + shift)) = ∫ x : ℂ, F x := by
    have hMP : MeasurePreserving (MeasurableEquiv.addRight shift) volume volume := by
      exact measurePreserving_add_right volume shift
    exact hMP.integral_comp (MeasurableEquiv.addRight shift).measurableEmbedding F
  have hnegative : sphC (-s) (QuotientGroup.mk g) = (r : ℂ) ^ (1 - 2 * s) := by
    rw [sphC_mk]
    unfold sphericalC
    have hb0 : ‖M.det‖ / (‖c‖ ^ 2 + ‖d‖ ^ 2) = r := by
      dsimp [r, A, M, c, d]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    rw [hb0, show 1 + 2 * -s = 1 - 2 * s by ring]
  calc
    intertwineC (sphC s) (QuotientGroup.mk g) = ∫ x : ℂ, F (x + shift) := by
      rw [intertwineC]
      apply integral_congr_ae
      filter_upwards [] with x
      exact hpoint x
    _ = ∫ x : ℂ, F x := hshift
    _ = (Real.pi / (2 * s)) * (r : ℂ) ^ (1 - 2 * s) := by
      simpa [F, lam] using localIntAux_integral_sphC_radial s hs r hrpos
    _ = (Real.pi / (2 * s)) * sphC (-s) (QuotientGroup.mk g) := by rw [hnegative]


end ComplexInt

end ArtinPrimitiveRoots.A1.Theta
