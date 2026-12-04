import ArtinPrimitiveRoots.Theta.TorusIndPart18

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

theorem torusIndAux_valued_one_add_eq_one_ind (x : v.adicCompletion F)
    (hx : Valued.v x < 1) : Valued.v (1 + x) = 1 := by
  have hneg : Valued.v (-x) < Valued.v (1 : v.adicCompletion F) := by simpa using hx
  have hval : Valued.v (1 - (-x)) = Valued.v (1 : v.adicCompletion F) :=
    Valuation.map_sub_eq_of_lt_left _ hneg
  simpa using hval

def torusIndAux_nearIdMat (N : ℕ) : Set (GL (Fin 2) (v.adicCompletion F)) :=
  {G | (((G : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 0 0) - 1 ∈ ball v N) ∧
    ((G : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 0 1 ∈ ball v N) ∧
    ((G : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 1 0 ∈ ball v N) ∧
    (((G : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 1 1) - 1 ∈ ball v N)}

theorem torusIndAux_nearIdMat_factor (N : ℕ) (hN : 1 ≤ N)
    (G : GL (Fin 2) (v.adicCompletion F))
    (hG : G ∈ torusIndAux_nearIdMat (F := F) (v := v) N) :
    ∃ b c : v.adicCompletion F, ∃ u : (v.adicCompletion F)ˣ,
      b ∈ ball v N ∧ c ∈ ball v N ∧
      ((u : v.adicCompletion F) - 1) ∈ ball v N ∧
      (QuotientGroup.mk G : PGL2 (v.adicCompletion F)) =
        QuotientGroup.mk (upperM (v.adicCompletion F) b * diagM (v.adicCompletion F) u *
          lowerM (v.adicCompletion F) c) := by
  classical
  let K := v.adicCompletion F
  let M : Matrix (Fin 2) (Fin 2) K := G
  let a : K := M 0 0
  let b₀ : K := M 0 1
  let c₀ : K := M 1 0
  let d : K := M 1 1
  have h00 : a - 1 ∈ ball v N := hG.1
  have h01 : b₀ ∈ ball v N := hG.2.1
  have h10 : c₀ ∈ ball v N := hG.2.2.1
  have h11 : d - 1 ∈ ball v N := hG.2.2.2
  have hN' : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have h11one : d - 1 ∈ ball v 1 := torusIndAux_ball_mono_ind hN' h11
  have hsmall : Valued.v (d - 1) < 1 := by
    have hb : Valued.v (d - 1) ≤ WithZero.exp (-1 : ℤ) := by
      change Valued.v (d - 1) ≤ WithZero.exp (-1 : ℤ) at h11one
      exact h11one
    exact hb.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
  have hdVal : Valued.v d = 1 := by
    have := torusIndAux_valued_one_add_eq_one_ind (d - 1) hsmall
    convert this using 1 <;> ring
  have hd : d ≠ 0 := by
    intro hd0
    rw [hd0, map_zero] at hdVal
    simp at hdVal
  let du : Kˣ := Units.mk0 d hd
  let b : K := b₀ * d⁻¹
  let c : K := c₀ * d⁻¹
  let δ : K := a * d - b₀ * c₀
  have hδ : δ ≠ 0 := by
    intro hδ0
    apply G.det_ne_zero
    rw [Matrix.det_fin_two]
    change a * d - b₀ * c₀ = 0
    exact hδ0
  let δU : Kˣ := Units.mk0 δ hδ
  let u : Kˣ := δU / du ^ 2
  have hInvSquare : d⁻¹ * d⁻¹ = (d ^ 2)⁻¹ := by
    simpa [pow_two] using (inv_pow d 2)
  have hdi : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
  have hdInvTwo : d * (d⁻¹) ^ 2 = d⁻¹ := by
    rw [pow_two]
    calc
      d * (d⁻¹ * d⁻¹) = (d * d⁻¹) * d⁻¹ := by ring
      _ = d⁻¹ := by rw [hdi]; simp
  have hdTwoInvTwo : d ^ 2 * (d⁻¹) ^ 2 = 1 := by
    calc
      d ^ 2 * (d⁻¹) ^ 2 = (d * d⁻¹) ^ 2 := by ring
      _ = 1 := by rw [hdi]; simp
  have hdInvVal : Valued.v (d⁻¹) = 1 := by rw [map_inv₀, hdVal]; simp
  have hdInvBall : d⁻¹ ∈ ball v 0 := by
    change Valued.v (d⁻¹) ≤ WithZero.exp (0 : ℤ)
    rw [hdInvVal]
    simp
  have hbmem : b ∈ ball v N := by
    have h := torusIndAux_ball_mul_ind h01 hdInvBall
    simpa using h
  have hcmem : c ∈ ball v N := by
    have h := torusIndAux_ball_mul_ind h10 hdInvBall
    simpa using h
  have hdmem : d ∈ ball v 0 := by
    change Valued.v d ≤ WithZero.exp (0 : ℤ)
    rw [hdVal]
    simp
  have hdiff : a - d ∈ ball v N := by
    have hneg : -(d - 1) ∈ ball v N := torusIndAux_ball_neg_ind h11
    have hsub : a - d = (a - 1) + -(d - 1) := by ring
    rw [hsub]
    exact torusIndAux_ball_add_ind h00 hneg
  have hbc : b₀ * c₀ ∈ ball v (N + N) := torusIndAux_ball_mul_ind h01 h10
  have hbc' : b₀ * c₀ ∈ ball v N := by
    exact torusIndAux_ball_mono_ind (by omega) hbc
  have hnum : (a - d) * d - b₀ * c₀ ∈ ball v N := by
    have hmul : (a - d) * d ∈ ball v N := by
      have h := torusIndAux_ball_mul_ind hdiff hdmem
      simpa using h
    have hneg : -(b₀ * c₀) ∈ ball v N := torusIndAux_ball_neg_ind hbc'
    have hEq : (a - d) * d - b₀ * c₀ = (a - d) * d + -(b₀ * c₀) := by ring
    rw [hEq]
    exact torusIndAux_ball_add_ind hmul hneg
  have hduInvBall : (d⁻¹ * d⁻¹) ∈ ball v 0 := by
    have h := torusIndAux_ball_mul_ind hdInvBall hdInvBall
    simpa using h
  have huVal : (u : K) = δ / d ^ 2 := by
    simp [u, δU, du, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
  have huMinus : (u : K) - 1 = ((a - d) * d - b₀ * c₀) * (d⁻¹ * d⁻¹) := by
    rw [huVal]
    rw [div_eq_mul_inv, ← hInvSquare, ← hdTwoInvTwo]
    dsimp [δ]
    ring
  have humem : ((u : K) - 1) ∈ ball v N := by
    rw [huMinus]
    have h := torusIndAux_ball_mul_ind hnum hduInvBall
    simpa using h
  have hbto : b.toCompletion = b₀.toCompletion * d.toCompletion⁻¹ := by
    dsimp [b]
    rw [torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind]
  have hcto : c.toCompletion = c₀.toCompletion * d.toCompletion⁻¹ := by
    dsimp [c]
    rw [torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind]
  have hduTo : (du : K).toCompletion = d.toCompletion := by simp [du]
  have hInvD : (d⁻¹).toCompletion = d.toCompletion⁻¹ :=
    torusIndAux_adicCompletion_toCompletion_inv_ind d
  have huTo : (u : K).toCompletion =
      δ.toCompletion / (d.toCompletion ^ 2) := by
    dsimp [u, δU]
    rw [torusIndAux_adicCompletion_toCompletion_unitDiv_ind, torusIndAux_adicCompletion_toCompletion_unitPow_two_ind,
      hduTo]
    simp [du]
  have h00field : a * d⁻¹ = δ / d ^ 2 + b * c := by
    symm
    rw [div_eq_mul_inv, ← hInvSquare]
    dsimp [b, c, δ]
    calc
      (a * d - b₀ * c₀) * (d⁻¹ * d⁻¹) +
          (b₀ * d⁻¹) * (c₀ * d⁻¹) = a * d * (d⁻¹ * d⁻¹) := by ring
      _ = a * (d * (d⁻¹ * d⁻¹)) := by ring
      _ = a * d⁻¹ := by
        congr 1
        calc
          d * (d⁻¹ * d⁻¹) = (d * d⁻¹) * d⁻¹ := by ac_rfl
          _ = d⁻¹ := by rw [hdi]; simp
  have h00comp : a.toCompletion * d.toCompletion⁻¹ =
      (δ / d ^ 2 + b * c).toCompletion := by
    calc
      _ = (a * d⁻¹).toCompletion := by
        rw [torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind]
      _ = _ := congrArg (fun z : K => z.toCompletion) h00field
  have h01comp : b₀.toCompletion * d.toCompletion⁻¹ =
      (b₀ * d⁻¹).toCompletion := by
    rw [torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind]
  have h10comp : c₀.toCompletion * d.toCompletion⁻¹ =
      (c₀ * d⁻¹).toCompletion := by
    rw [torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind]
  have h11comp : d.toCompletion * d.toCompletion⁻¹ = 1 := by
    calc
      _ = (d * d⁻¹).toCompletion := by
        rw [torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind]
      _ = 1 := by
        rw [hdi]
        simp
  have h01field : b₀ * d⁻¹ = b := by rfl
  have h10field : c₀ * d⁻¹ = c := by rfl
  have hmat : G * Matrix.GeneralLinearGroup.scalar (Fin 2) du⁻¹ =
      upperM K b * diagM K u * lowerM K c := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [M, a, b₀, c₀, d, b, c, u, δ, du, δU, upperM, diagM, lowerM,
        Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two,
        Units.val_inv_eq_inv_val, hbto, hcto, huTo, hduTo, hInvD,
        torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind] using h00comp
    · simpa [M, a, b₀, c₀, d, b, c, u, δ, du, δU, upperM, diagM, lowerM,
        Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two,
        Units.val_inv_eq_inv_val, hbto, hcto, huTo, hduTo, hInvD,
        torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind] using h01comp
    · simpa [M, a, b₀, c₀, d, b, c, u, δ, du, δU, upperM, diagM, lowerM,
        Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two,
        Units.val_inv_eq_inv_val, hbto, hcto, huTo, hduTo, hInvD,
        torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind] using h10comp
    · simpa [M, a, b₀, c₀, d, b, c, u, δ, du, δU, upperM, diagM, lowerM,
        Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two,
        Units.val_inv_eq_inv_val, hbto, hcto, huTo, hduTo, hInvD,
        torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind] using h11comp
  have hclass : (QuotientGroup.mk G : PGL2 K) =
      QuotientGroup.mk (upperM K b * diagM K u * lowerM K c) := by
    apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
    exact ⟨du⁻¹, hmat⟩
  exact ⟨b, c, u, hbmem, hcmem, humem, hclass⟩

theorem torusIndAux_nearIdMat_isOpen (N : ℕ) :
    IsOpen (torusIndAux_nearIdMat (F := F) (v := v) N) := by
  have hball : IsOpen (ball v N) := by
    exact IsDedekindDomain.HeightOneSpectrum.isOpen_setOf_valued_le
      (K := F) (v := v) WithZero.exp_ne_zero
  have h00 : IsOpen {G : GL (Fin 2) (v.adicCompletion F) |
      ((G : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 0 0) - 1 ∈ ball v N} := by
    apply hball.preimage
    fun_prop
  have h01 : IsOpen {G : GL (Fin 2) (v.adicCompletion F) |
      ((G : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 0 1) ∈ ball v N} := by
    apply hball.preimage
    fun_prop
  have h10 : IsOpen {G : GL (Fin 2) (v.adicCompletion F) |
      ((G : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 1 0) ∈ ball v N} := by
    apply hball.preimage
    fun_prop
  have h11 : IsOpen {G : GL (Fin 2) (v.adicCompletion F) |
      (((G : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 1 1) - 1) ∈ ball v N} := by
    apply hball.preimage
    fun_prop
  have hset : torusIndAux_nearIdMat (F := F) (v := v) N =
      {G : GL (Fin 2) (v.adicCompletion F) |
        ((G : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 0 0) - 1 ∈ ball v N} ∩
        ({G : GL (Fin 2) (v.adicCompletion F) |
          ((G : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 0 1) ∈ ball v N} ∩
          ({G : GL (Fin 2) (v.adicCompletion F) |
            ((G : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 1 0) ∈ ball v N} ∩
            {G : GL (Fin 2) (v.adicCompletion F) |
              (((G : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 1 1) - 1) ∈ ball v N})) := by
    ext G
    simp [torusIndAux_nearIdMat]
  rw [hset]
  exact h00.inter (h01.inter (h10.inter h11))

theorem torusIndAux_ball_one_valued_lt_one_ind {x : v.adicCompletion F}
    (hx : x ∈ ball v 1) : Valued.v x < 1 := by
  change Valued.v x ≤ WithZero.exp (-1 : ℤ) at hx
  exact hx.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)


end Torus

end ArtinPrimitiveRoots.A1.Theta
