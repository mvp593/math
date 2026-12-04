import ArtinPrimitiveRoots.Theta.TorusIndPart16

set_option autoImplicit false

open NumberField IsDedekindDomain ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-TORUS-IND -/

section Torus

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

theorem torusIndAux_muThree_hilb_square_inv_square_ind (a : (v.adicCompletion F)ˣ) :
    muThree D (H.hilb v (a ^ 2) (a⁻¹ * a⁻¹)) = 1 := by
  have hself := torusIndAux_muThree_hilb_self_one_ind (D := D) (H := H) (v := v) a
  have hinv : muThree D (H.hilb v a a⁻¹) = 1 := by
    calc
      _ = (muThree D (H.hilb v a a))⁻¹ :=
        torusIndAux_muThree_hilb_inv_right_ind (D := D) (H := H) (v := v) a a
      _ = 1 := by simp [hself]
  have hpowleft : muThree D (H.hilb v (a ^ 2) a⁻¹) = 1 := by
    rw [show a ^ 2 = a * a by simp [pow_two], torusIndAux_muThree_hilb_mul_left_ind]
    simp [hinv]
  rw [torusIndAux_muThree_hilb_mul_right_ind]
  simp [hpowleft]

theorem torusIndAux_kpCocycle_upper_diag_ind (x : v.adicCompletion F)
    (y : (v.adicCompletion F)ˣ) :
    kpCocycle D H v (upperM (v.adicCompletion F) x) (diagM (v.adicCompletion F) y) = 1 := by
  have hx : xU v (upperM (v.adicCompletion F) x) = 1 := torusIndAux_xU_upperM_ind x
  have hy : xU v (diagM (v.adicCompletion F) y) = 1 := by
    apply Units.ext
    simp [xU, xEntry, diagM]
  have hxy : xU v (upperM (v.adicCompletion F) x * diagM (v.adicCompletion F) y) = 1 := by
    apply Units.ext
    simp [xU, xEntry, upperM, diagM, Matrix.mul_apply, Fin.sum_univ_two]
  have hdetx : detU v (upperM (v.adicCompletion F) x) = 1 := by
    apply Units.ext
    simp [detU, upperM, Matrix.det_fin_two]
  rw [kpCocycle, hx, hy, hxy, hdetx]
  simp [torusIndAux_muThree_hilb_one_left_ind]

theorem torusIndAux_kpCocycle_upper_diag_w_ind (x : v.adicCompletion F)
    (y : (v.adicCompletion F)ˣ) :
    kpCocycle D H v (upperM (v.adicCompletion F) x * diagM (v.adicCompletion F) y)
      (weylM (v.adicCompletion F)) = 1 := by
  have hx : xU v (upperM (v.adicCompletion F) x * diagM (v.adicCompletion F) y) = 1 := by
    apply Units.ext
    simp [xU, xEntry, upperM, diagM, Matrix.mul_apply, Fin.sum_univ_two]
  have hy : xU v (weylM (v.adicCompletion F)) = 1 := by
    apply Units.ext
    simp [xU, xEntry, weylM]
  have hxy : xU v
      (upperM (v.adicCompletion F) x * diagM (v.adicCompletion F) y *
        weylM (v.adicCompletion F)) = 1 := by
    apply Units.ext
    simp [xU, xEntry, upperM, diagM, weylM, Matrix.mul_apply, Fin.sum_univ_two]
  have hdetx : detU v (upperM (v.adicCompletion F) x * diagM (v.adicCompletion F) y) = y := by
    apply Units.ext
    simp [detU, upperM, diagM, Matrix.det_fin_two]
  have hdetw : detU v (weylM (v.adicCompletion F)) = -1 := by
    apply Units.ext
    simp [detU, weylM, Matrix.det_fin_two]
  rw [kpCocycle, hx, hy, hxy]
  rw [hdetx, hdetw]
  simp [torusIndAux_muThree_hilb_one_right_ind, torusIndAux_muThree_hilb_neg_one_right_ind]

theorem torusIndAux_kpCocycle_upper_diag_w_upper_ind (x : v.adicCompletion F)
    (y : (v.adicCompletion F)ˣ) (t : v.adicCompletion F) :
    kpCocycle D H v
      (upperM (v.adicCompletion F) x * diagM (v.adicCompletion F) y *
        weylM (v.adicCompletion F))
      (upperM (v.adicCompletion F) t) = 1 := by
  have hx : xU v
      (upperM (v.adicCompletion F) x * diagM (v.adicCompletion F) y *
        weylM (v.adicCompletion F)) = 1 := by
    apply Units.ext
    simp [xU, xEntry, upperM, diagM, weylM, Matrix.mul_apply, Fin.sum_univ_two]
  have hy : xU v (upperM (v.adicCompletion F) t) = 1 := torusIndAux_xU_upperM_ind t
  have hxy : xU v
      (upperM (v.adicCompletion F) x * diagM (v.adicCompletion F) y *
        weylM (v.adicCompletion F) * upperM (v.adicCompletion F) t) = 1 := by
    apply Units.ext
    simp [xU, xEntry, upperM, diagM, weylM, Matrix.mul_apply, Fin.sum_univ_two]
  have hdetx : detU v
      (upperM (v.adicCompletion F) x * diagM (v.adicCompletion F) y *
        weylM (v.adicCompletion F)) = -y := by
    apply Units.ext
    simp [detU, upperM, diagM, weylM, Matrix.det_fin_two]
  have hdety : detU v (upperM (v.adicCompletion F) t) = 1 := by
    apply Units.ext
    simp [detU, upperM, Matrix.det_fin_two]
  rw [kpCocycle, hx, hy, hxy, hdety]
  simp [hdetx, torusIndAux_muThree_hilb_one_right_ind]

theorem torusIndAux_muThree_hilb_square_neg_square_ind (a : (v.adicCompletion F)ˣ) :
    muThree D (H.hilb v (a ^ 2) (-(a⁻¹ * a⁻¹))) = 1 := by
  have hneg := torusIndAux_muThree_hilb_neg_one_right_ind (D := D) (H := H) (v := v) (a ^ 2)
  have hpow := torusIndAux_muThree_hilb_square_inv_square_ind (D := D) (H := H) (v := v) a
  have hmul := torusIndAux_muThree_hilb_mul_right_ind (D := D) (H := H) (v := v)
    (a ^ 2) (-1) (a⁻¹ * a⁻¹)
  have hnegmul : (-1 : (v.adicCompletion F)ˣ) * (a⁻¹ * a⁻¹) =
      -(a⁻¹ * a⁻¹) := by simp
  rw [← hnegmul, hmul, hneg, hpow]
  simp

theorem torusIndAux_kpCocycle_scalar_upper_diag_w_upper_ind
    (a : (v.adicCompletion F)ˣ) (b r : v.adicCompletion F) :
    kpCocycle D H v (Matrix.GeneralLinearGroup.scalar (Fin 2) a)
      (upperM (v.adicCompletion F) b * diagM (v.adicCompletion F) (a⁻¹ * a⁻¹) *
        weylM (v.adicCompletion F) * upperM (v.adicCompletion F) r) = 1 := by
  let M := upperM (v.adicCompletion F) b * diagM (v.adicCompletion F) (a⁻¹ * a⁻¹) *
    weylM (v.adicCompletion F) * upperM (v.adicCompletion F) r
  have hx : xU v (Matrix.GeneralLinearGroup.scalar (Fin 2) a) = a := by
    apply Units.ext
    simp [xU, xEntry, Matrix.GeneralLinearGroup.scalar]
  have hxm : xU v M = 1 := by
    apply Units.ext
    simp [M, xU, xEntry, upperM, diagM, weylM, Matrix.mul_apply, Fin.sum_univ_two]
  have hxprod : xU v (Matrix.GeneralLinearGroup.scalar (Fin 2) a * M) = a := by
    apply Units.ext
    simp [M, xU, xEntry, upperM, diagM, weylM, Matrix.GeneralLinearGroup.scalar,
      Matrix.mul_apply, Fin.sum_univ_two, a.ne_zero]
  have hdets : detU v (Matrix.GeneralLinearGroup.scalar (Fin 2) a) = a ^ 2 := by
    apply Units.ext
    simp [detU, Matrix.GeneralLinearGroup.scalar, Matrix.det_fin_two]
  have hdetm : detU v M = -(a⁻¹ * a⁻¹) := by
    apply Units.ext
    simp [M, detU, upperM, diagM, weylM, Matrix.det_fin_two]
  rw [kpCocycle, hx, hxm, hxprod, hdets, hdetm]
  have hratio : a / a ^ 2 = a⁻¹ := by
    apply Units.ext
    simp [div_eq_mul_inv, pow_two]
  have hratio' : a / a = 1 := by
    rw [div_eq_mul_inv]
    exact mul_inv_cancel a
  simp only [one_mul]
  rw [hratio, hratio']
  rw [torusIndAux_muThree_hilb_one_right_ind, torusIndAux_muThree_hilb_square_neg_square_ind]
  simp

theorem torusIndAux_lower_upper_w_matrix_gauss (q c : v.adicCompletion F)
    (A : (v.adicCompletion F)ˣ) (hA : (A : v.adicCompletion F) = 1 + q * c) :
    lowerM (v.adicCompletion F) q * upperM (v.adicCompletion F) c *
        weylM (v.adicCompletion F) =
    Matrix.GeneralLinearGroup.scalar (Fin 2) A *
        (upperM (v.adicCompletion F) (c / A) *
          diagM (v.adicCompletion F) (A⁻¹ * A⁻¹) *
          weylM (v.adicCompletion F) * upperM (v.adicCompletion F) (q / A)) := by
  have hAto : (A : v.adicCompletion F).toCompletion =
      1 + q.toCompletion * c.toCompletion := by
    calc
      _ = (1 + q * c).toCompletion := congrArg (fun z : v.adicCompletion F => z.toCompletion) hA
      _ = 1 + q.toCompletion * c.toCompletion := by
        rw [torusIndAux_adicCompletion_toCompletion_add_ind, torusIndAux_adicCompletion_toCompletion_mul_ind]
        simp
  have hAto_ne : (A : v.adicCompletion F).toCompletion ≠ 0 :=
    (map_ne_zero (HeightOneSpectrum.adicCompletion.equiv F v)).2 A.ne_zero
  have hden' : 1 + q.toCompletion * c.toCompletion ≠ 0 := by
    rw [← hAto]
    exact hAto_ne
  have hden : 1 + c.toCompletion * q.toCompletion ≠ 0 := by
    have hdenEq : 1 + c.toCompletion * q.toCompletion = (A : v.adicCompletion F).toCompletion := by
      rw [hAto]
      ring
    rw [hdenEq]
    exact (map_ne_zero (HeightOneSpectrum.adicCompletion.equiv F v)).2 A.ne_zero
  have hb : (c / A).toCompletion = c.toCompletion / (A : v.adicCompletion F).toCompletion :=
    torusIndAux_adicCompletion_toCompletion_divUnit_ind c A
  have hr : (q / A).toCompletion = q.toCompletion / (A : v.adicCompletion F).toCompletion :=
    torusIndAux_adicCompletion_toCompletion_divUnit_ind q A
  have hb' : (c * (A : v.adicCompletion F)⁻¹).toCompletion =
      c.toCompletion * ((A : v.adicCompletion F).toCompletion)⁻¹ := by
    rw [torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind]
  have hr' : (q * (A : v.adicCompletion F)⁻¹).toCompletion =
      q.toCompletion * ((A : v.adicCompletion F).toCompletion)⁻¹ := by
    rw [torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind]
  have hu₁ : ((A⁻¹ * A⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F).toCompletion =
      ((A⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F).toCompletion *
        ((A⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F).toCompletion :=
    torusIndAux_adicCompletion_toCompletion_unitMul_ind A⁻¹ A⁻¹
  have hu₂ : ((A⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F).toCompletion =
      ((A : v.adicCompletion F).toCompletion)⁻¹ :=
    torusIndAux_adicCompletion_toCompletion_unitInv_ind A
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerM, upperM, diagM, weylM, Matrix.GeneralLinearGroup.scalar,
      Matrix.mul_apply, Fin.sum_univ_two, Units.val_inv_eq_inv_val,
      torusIndAux_adicCompletion_toCompletion_add_ind, torusIndAux_adicCompletion_toCompletion_mul_ind,
      torusIndAux_adicCompletion_toCompletion_inv_ind, hb, hr, hb', hr', hu₁, hu₂, hAto] <;>
    field_simp [hden, hden'] <;> ring_nf

theorem torusIndAux_weyl_upper_lower_matrix_ind (t c : v.adicCompletion F) :
    weylM (v.adicCompletion F) * upperM (v.adicCompletion F) t *
        lowerM (v.adicCompletion F) c =
      lowerM (v.adicCompletion F) t * upperM (v.adicCompletion F) c *
        weylM (v.adicCompletion F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylM, upperM, lowerM, Matrix.mul_apply, Fin.sum_univ_two,
      torusIndAux_adicCompletion_toCompletion_mul_ind]
  all_goals ring

theorem torusIndAux_diag_upper_matrix_ind (y : (v.adicCompletion F)ˣ)
    (b : v.adicCompletion F) :
    diagM (v.adicCompletion F) y * upperM (v.adicCompletion F) b =
      upperM (v.adicCompletion F) (b * (y : v.adicCompletion F)) *
        diagM (v.adicCompletion F) y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagM, upperM, Matrix.mul_apply, Fin.sum_univ_two,
      torusIndAux_adicCompletion_toCompletion_mul_ind, Units.val_mul]
  all_goals ring

theorem torusIndAux_upper_upper_matrix_ind (x y : v.adicCompletion F) :
    upperM (v.adicCompletion F) x * upperM (v.adicCompletion F) y =
      upperM (v.adicCompletion F) (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperM, Matrix.mul_apply, Fin.sum_univ_two,
      torusIndAux_adicCompletion_toCompletion_add_ind, torusIndAux_adicCompletion_toCompletion_mul_ind]
  all_goals ring

theorem torusIndAux_diag_diag_matrix_ind (y z : (v.adicCompletion F)ˣ) :
    diagM (v.adicCompletion F) y * diagM (v.adicCompletion F) z =
      diagM (v.adicCompletion F) (y * z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagM, Matrix.mul_apply, Fin.sum_univ_two, Units.val_mul,
      torusIndAux_adicCompletion_toCompletion_mul_ind]
  all_goals ring

theorem torusIndAux_bigCell_right_nbar_projective_ind
    (x : v.adicCompletion F) (y : (v.adicCompletion F)ˣ)
    (t c : v.adicCompletion F) (A : (v.adicCompletion F)ˣ)
    (hA : (A : v.adicCompletion F) = 1 + t * c) :
    (QuotientGroup.mk
        (torusIndAux_bigCellMatrix (F := F) x y t * lowerM (v.adicCompletion F) c) :
          PGL2 (v.adicCompletion F)) =
      QuotientGroup.mk (torusIndAux_bigCellMatrix (F := F)
        (x + (y : v.adicCompletion F) * (c / (A : v.adicCompletion F)))
        (y * (A⁻¹ * A⁻¹)) (t / (A : v.adicCompletion F))) := by
  let K := v.adicCompletion F
  let b : K := c / (A : K)
  let r : K := t / (A : K)
  let u : Kˣ := A⁻¹ * A⁻¹
  let x' : K := x + (y : K) * b
  let y' : Kˣ := y * u
  let P : GL (Fin 2) K := upperM K x * diagM K y * weylM K * upperM K t * lowerM K c
  let Q : GL (Fin 2) K := upperM K x' * diagM K y' * weylM K * upperM K r
  have hW : weylM K * upperM K t * lowerM K c =
      lowerM K t * upperM K c * weylM K := torusIndAux_weyl_upper_lower_matrix_ind t c
  have hGauss := torusIndAux_lower_upper_w_matrix_gauss t c A hA
  have hdiagU := torusIndAux_diag_upper_matrix_ind y b
  have hUU := torusIndAux_upper_upper_matrix_ind x (b * (y : K))
  have hdiagD := torusIndAux_diag_diag_matrix_ind y u
  have hcore : upperM K x * diagM K y *
        upperM K b * diagM K u * weylM K * upperM K r = Q := by
    dsimp [Q, x', y']
    calc
      _ = upperM K x *
          (diagM K y * upperM K b) * diagM K u * weylM K * upperM K r := by group
      _ = upperM K x *
          (upperM K (b * (y : K)) * diagM K y) * diagM K u * weylM K * upperM K r := by
            rw [hdiagU]
      _ = (upperM K x * upperM K (b * (y : K))) *
          (diagM K y * diagM K u) * weylM K * upperM K r := by group
      _ = (upperM K x * upperM K (b * (y : K))) *
          diagM K (y * u) * weylM K * upperM K r := by rw [hdiagD]
      _ = upperM K (x + b * (y : K)) * diagM K (y * u) * weylM K * upperM K r := by
            rw [hUU]
      _ = Q := by
            have hx' : x + b * (y : K) = x + (y : K) * (c / (A : K)) := by
              dsimp [b]
              ring
            simp [Q, x', y', b, u, r, hx']
  have hscalar : P = Matrix.GeneralLinearGroup.scalar (Fin 2) A * Q := by
    dsimp [P]
    calc
      _ = upperM K x * diagM K y * (weylM K * upperM K t * lowerM K c) := by group
      _ = upperM K x * diagM K y * (lowerM K t * upperM K c * weylM K) := by rw [hW]
      _ = upperM K x * diagM K y *
          (Matrix.GeneralLinearGroup.scalar (Fin 2) A *
            (upperM K b * diagM K u * weylM K * upperM K r)) := by rw [hGauss]
      _ = Matrix.GeneralLinearGroup.scalar (Fin 2) A *
          (upperM K x * diagM K y * upperM K b * diagM K u * weylM K * upperM K r) := by
            have hc := Matrix.GeneralLinearGroup.scalar_commute A (upperM K x * diagM K y)
            calc
              _ = (upperM K x * diagM K y * Matrix.GeneralLinearGroup.scalar (Fin 2) A) *
                  (upperM K b * diagM K u * weylM K * upperM K r) := by group
              _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) A *
                  (upperM K x * diagM K y)) *
                  (upperM K b * diagM K u * weylM K * upperM K r) := by rw [← hc]
              _ = _ := by group
      _ = Matrix.GeneralLinearGroup.scalar (Fin 2) A * Q := by rw [hcore]
  apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨A⁻¹, ?_⟩
  have hscalarInv : Matrix.GeneralLinearGroup.scalar (Fin 2) A *
      Matrix.GeneralLinearGroup.scalar (Fin 2) A⁻¹ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two]
  calc
    P * Matrix.GeneralLinearGroup.scalar (Fin 2) A⁻¹ =
      (Matrix.GeneralLinearGroup.scalar (Fin 2) A * Q) *
          Matrix.GeneralLinearGroup.scalar (Fin 2) A⁻¹ := by rw [hscalar]
    _ = Q := by
      calc
        _ = Matrix.GeneralLinearGroup.scalar (Fin 2) A *
            (Q * Matrix.GeneralLinearGroup.scalar (Fin 2) A⁻¹) := by group
        _ = Matrix.GeneralLinearGroup.scalar (Fin 2) A *
            (Matrix.GeneralLinearGroup.scalar (Fin 2) A⁻¹ * Q) := by
              rw [← Matrix.GeneralLinearGroup.scalar_commute A⁻¹ Q]
        _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) A *
            Matrix.GeneralLinearGroup.scalar (Fin 2) A⁻¹) * Q := by group
        _ = Q := by rw [hscalarInv]; simp


end Torus

end ArtinPrimitiveRoots.A1.Theta
