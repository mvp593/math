import ArtinPrimitiveRoots.Theta.TorusIndPart20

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

theorem torusIndAux_bigCell_borel_zero_ind (L : FinLocalCover D H v)
    (T : TorusRep D H v) (s : ℂ) (φ : v.adicCompletion F → T.V)
    (x : v.adicCompletion F) (ζ : rootsOfUnity 3 ℂ)
    (y : (v.adicCompletion F)ˣ) :
    bigCell L T s φ (torusIndAux_borelElem L x ζ y) = 0 := by
  classical
  unfold bigCell
  split_ifs with h
  · let x₀ := h.choose
    let ζ₀ := h.choose_spec.choose
    let y₀ := h.choose_spec.choose_spec.choose
    let t₀ := h.choose_spec.choose_spec.choose_spec.choose
    have hdecomp := h.choose_spec.choose_spec.choose_spec.choose_spec
    exact (torusIndAux_bigcell_ne_borel L x₀ x ζ₀ ζ y₀ y t₀ hdecomp.symm).elim
  · rfl

theorem torusIndAux_bigCell_right_nbar_nonzero
    (L : FinLocalCover D H v) (T : TorusRep D H v) [Nontrivial T.V]
    (s : ℂ) (φ : v.adicCompletion F → T.V) (R M k mT : ℕ)
    (hS : tsupport φ ⊆ ball v (-(R : ℤ)))
    (hadd : ∀ t z, z ∈ ball v (k : ℤ) → φ (t + z) = φ t)
    (hR2k : 2 * R + k ≤ M) (hRmT : R + mT ≤ M) (hR1 : R + 1 ≤ M)
    (hmT : 0 < mT)
    (hsm : ∀ u : (v.adicCompletion F)ˣ,
      ((u : v.adicCompletion F) - 1) ∈ ball v (mT : ℤ) → T.σa u = LinearMap.id)
    (c : v.adicCompletion F) (hc : c ∈ ball v (M : ℤ))
    (x : v.adicCompletion F) (ζ : rootsOfUnity 3 ℂ) (y : (v.adicCompletion F)ˣ)
    (t : v.adicCompletion F) (A : (v.adicCompletion F)ˣ)
    (hA : (A : v.adicCompletion F) = 1 + t * c)
    (t' : v.adicCompletion F) (htcoord : t' = t / (A : v.adicCompletion F))
    (htSupport : t ∈ tsupport φ ∨ t' ∈ tsupport φ) :
    bigCell L T s φ
        ((L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
          L.n (Multiplicative.ofAdd t)) * L.nbar (Multiplicative.ofAdd c)) =
      bigCell L T s φ
        (L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
          L.n (Multiplicative.ofAdd t)) := by
  classical
  let K := v.adicCompletion F
  have hAval : Valued.v (A : K) = 1 := by
    rcases htSupport with htS | ht'S
    · have htBound := hS htS
      have htcBound := torusIndAux_ball_mul_ind htBound hc
      have htcBound' : t * c ∈ ball v ((M - R : ℕ) : ℤ) := by
        have hexp : -(R : ℤ) + (M : ℤ) = ((M - R : ℕ) : ℤ) := by omega
        simpa [hexp] using htcBound
      have hR1' : (1 : ℤ) ≤ ((M - R : ℕ) : ℤ) := by
        have hR1Nat : 1 ≤ M - R := by omega
        exact_mod_cast hR1Nat
      have htcOne : t * c ∈ ball v 1 := torusIndAux_ball_mono_ind hR1' htcBound'
      have hsmall := torusIndAux_ball_one_valued_lt_one_ind htcOne
      calc
        Valued.v (A : K) = Valued.v (1 + t * c) := by rw [hA]
        _ = 1 := torusIndAux_valued_one_add_eq_one_ind (t * c) hsmall
    · have ht'Bound := hS ht'S
      have htcBound : t' * c ∈ ball v (mT : ℤ) := by
        have h := torusIndAux_ball_mul_ind ht'Bound hc
        have hexp : -(R : ℤ) + (M : ℤ) = ((M - R : ℕ) : ℤ) := by omega
        have h' : t' * c ∈ ball v ((M - R : ℕ) : ℤ) := by simpa [hexp] using h
        have hmTNat : mT ≤ M - R := by omega
        exact torusIndAux_ball_mono_ind (by exact_mod_cast hmTNat) h'
      have hmT1 : (1 : ℤ) ≤ (mT : ℤ) := by exact_mod_cast (Nat.succ_le_iff.mpr hmT)
      have htcOne : t' * c ∈ ball v 1 := torusIndAux_ball_mono_ind hmT1 htcBound
      have hsmall := torusIndAux_ball_one_valued_lt_one_ind htcOne
      have htMul : t' * (A : K) = t := by
        calc
          t' * (A : K) = (t / (A : K)) * (A : K) := by rw [htcoord]
          _ = t := by field_simp [A.ne_zero]
      have hrel : (A : K) * (1 - t' * c) = 1 := by
        calc
          (A : K) * (1 - t' * c) = (A : K) - (t' * (A : K)) * c := by ring
          _ = 1 := by rw [htMul, hA]; ring
      have hAinv : ((A⁻¹ : Kˣ) : K) = 1 - t' * c := by
        simpa using (eq_inv_of_mul_eq_one_right hrel).symm
      have hsmallNeg : Valued.v (-(t' * c)) < 1 := by simpa using hsmall
      have hInvVal : Valued.v ((A⁻¹ : Kˣ) : K) = 1 := by
        rw [hAinv]
        simpa [sub_eq_add_neg] using torusIndAux_valued_one_add_eq_one_ind (-(t' * c)) hsmallNeg
      calc
        Valued.v (A : K) = Valued.v (A : K) * 1 := by simp
        _ = Valued.v (A : K) * Valued.v ((A⁻¹ : Kˣ) : K) := by rw [hInvVal]
        _ = Valued.v ((A : K) * ((A⁻¹ : Kˣ) : K)) := by rw [← map_mul]
        _ = 1 := by simp
  have htBound : t ∈ ball v (-(R : ℤ)) := by
    rcases htSupport with htS | ht'S
    · exact hS htS
    · have ht'Bound := hS ht'S
      have hABall : (A : K) ∈ ball v 0 := by
        change Valued.v (A : K) ≤ WithZero.exp 0
        rw [hAval]
        simp
      have htMul : t' * (A : K) = t := by
        calc
          t' * (A : K) = (t / (A : K)) * (A : K) := by rw [htcoord]
          _ = t := by field_simp [A.ne_zero]
      rw [← htMul]
      simpa using torusIndAux_ball_mul_ind ht'Bound hABall
  have hRM : R ≤ M := by omega
  have hM2R : 2 * R ≤ M := by omega
  have htcBound : t * c ∈ ball v ((M - R : ℕ) : ℤ) := by
    have h := torusIndAux_ball_mul_ind htBound hc
    have hexp : -(R : ℤ) + (M : ℤ) = ((M - R : ℕ) : ℤ) := by omega
    simpa [hexp] using h
  have hAminusMR : (A : K) - 1 ∈ ball v ((M - R : ℕ) : ℤ) := by
    have heq : (A : K) - 1 = t * c := by rw [hA]; ring
    rw [heq]
    exact htcBound
  have hAminusMT : (A : K) - 1 ∈ ball v (mT : ℤ) := by
    have hmTNat : mT ≤ M - R := by omega
    have hmTle : (mT : ℤ) ≤ ((M - R : ℕ) : ℤ) := by exact_mod_cast hmTNat
    exact torusIndAux_ball_mono_ind hmTle hAminusMR
  have hσA : T.σa A = LinearMap.id := hsm A hAminusMT
  have hσInvSq := torusIndAux_torus_sigma_inv_square_of_id_ind T A hσA
  let u : Kˣ := A⁻¹ * A⁻¹
  have hσu : T.σa u = LinearMap.id := by simpa [u] using hσInvSq.2
  have hAinvVal : Valued.v ((A⁻¹ : Kˣ) : K) = 1 := by simpa [hAval]
  have hUVal : Valued.v (u : K) = 1 := by
    change Valued.v (((A⁻¹ : Kˣ) : K) * ((A⁻¹ : Kˣ) : K)) = 1
    rw [map_mul]
    simp [hAval]
  have huLoc : IsLocUnit v u := torusIndAux_isLocUnit_of_valued_one_ind u hUVal
  have hphase : muThree D (H.hilb v y u) = 1 :=
    torusIndAux_muThree_hilb_one_of_sigmaa_id T y u hσu
  have hact : T.σa (y * u) = T.σa y := by
    have hmul := T.σa_mul y u
    rw [hσu] at hmul
    have hmul' : T.σa y =
        ((muThree D (H.hilb v y u) : ℂˣ) : ℂ) • T.σa (y * u) := by
      simpa [LinearMap.comp_id] using hmul
    simpa [hphase] using hmul'.symm
  have habs : absFin v (y * u) = absFin v y := by
    rw [torusIndAux_absFin_mul_ind v y u, torusIndAux_absFin_one_of_locUnit u huLoc]
    simp
  have hAinvBall : ((A⁻¹ : Kˣ) : K) ∈ ball v 0 := by
    change Valued.v ((A⁻¹ : Kˣ) : K) ≤ WithZero.exp 0
    have hval : Valued.v ((A⁻¹ : Kˣ) : K) = 1 := by simpa [hAval]
    rw [hval]
    simp
  have ht2cBound : t * (t * c) ∈ ball v ((M - 2 * R : ℕ) : ℤ) := by
    have h := torusIndAux_ball_mul_ind htBound htcBound
    have hexp : -(R : ℤ) + ((M - R : ℕ) : ℤ) = ((M - 2 * R : ℕ) : ℤ) := by omega
    simpa [hexp] using h
  have hshiftEq : t / (A : K) - t = -(t * (t * c) * ((A⁻¹ : Kˣ) : K)) := by
    rw [div_eq_mul_inv, Units.val_inv_eq_inv_val]
    field_simp [A.ne_zero]
    rw [hA]
    ring
  have hshiftBound : t / (A : K) - t ∈ ball v ((M - 2 * R : ℕ) : ℤ) := by
    have h := torusIndAux_ball_mul_ind ht2cBound hAinvBall
    have hneg := torusIndAux_ball_neg_ind h
    have hexp : ((M - 2 * R : ℕ) : ℤ) + 0 = ((M - 2 * R : ℕ) : ℤ) := by omega
    have hneg' : -(t * (t * c) * ((A⁻¹ : Kˣ) : K)) ∈
        ball v ((M - 2 * R : ℕ) : ℤ) := by simpa [hexp] using hneg
    rw [hshiftEq]
    exact hneg'
  have hshiftK : t / (A : K) - t ∈ ball v (k : ℤ) :=
    torusIndAux_ball_mono_ind (by omega) hshiftBound
  have hphi : φ (t / (A : K)) = φ t := by
    have h := hadd t (t / (A : K) - t) hshiftK
    calc
      φ (t / (A : K)) = φ (t + (t / (A : K) - t)) := by congr 1 <;> ring
      _ = φ t := h
  let b : K := c / (A : K)
  let r : K := t / (A : K)
  let x' : K := x + b * (y : K)
  let y' : Kˣ := y * u
  have hWbar : L.w * L.nbar (Multiplicative.ofAdd c) =
      L.n (Multiplicative.ofAdd c) * L.w := by
    calc
      L.w * L.nbar (Multiplicative.ofAdd c) = L.w *
          (L.w * L.n (Multiplicative.ofAdd c) * L.w) := by rw [← L.w_n_w c]
      _ = L.n (Multiplicative.ofAdd c) * L.w := by
        calc
          _ = (L.w * L.w) * L.n (Multiplicative.ofAdd c) * L.w := by group
          _ = _ := by rw [L.w_sq]; simp
  have hWtail : L.w * L.n (Multiplicative.ofAdd t) *
      L.nbar (Multiplicative.ofAdd c) =
        L.nbar (Multiplicative.ofAdd t) * L.n (Multiplicative.ofAdd c) * L.w := by
    calc
      _ = L.w * L.n (Multiplicative.ofAdd t) * (L.w * L.w) *
          L.nbar (Multiplicative.ofAdd c) := by rw [L.w_sq]; group
      _ = (L.w * L.n (Multiplicative.ofAdd t) * L.w) *
          (L.w * L.nbar (Multiplicative.ofAdd c)) := by group
      _ = _ := by rw [L.w_n_w t, hWbar]; group
  have hgauss := torusIndAux_bigCell_gauss_lift L T t c A hA hσA
  have hmove : L.a y * L.n (Multiplicative.ofAdd b) =
      L.n (Multiplicative.ofAdd (b * (y : K))) * L.a y := by
    simpa [b, Units.val_inv_eq_inv_val] using
      (L.lift_na (b * (y : K)) y).symm
  have hmulN : L.n (Multiplicative.ofAdd x) *
      L.n (Multiplicative.ofAdd (b * (y : K))) =
        L.n (Multiplicative.ofAdd (x + b * (y : K))) := by
    rw [← map_mul]
    simp
  have hmulA : L.a y * L.a u = L.a (y * u) := by
    calc
      L.a y * L.a u = L.z (muThree D (H.hilb v y u)) * L.a (y * u) := L.a_mul y u
      _ = L.a (y * u) := by rw [hphase]; simp
  have hprod : (L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
      L.n (Multiplicative.ofAdd t)) * L.nbar (Multiplicative.ofAdd c) =
        L.n (Multiplicative.ofAdd x') * L.z ζ * L.a y' * L.w *
          L.n (Multiplicative.ofAdd r) := by
    calc
      _ = L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y *
          (L.w * L.n (Multiplicative.ofAdd t) * L.nbar (Multiplicative.ofAdd c)) := by group
      _ = L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y *
          (L.nbar (Multiplicative.ofAdd t) * L.n (Multiplicative.ofAdd c) * L.w) := by
            rw [hWtail]
      _ = L.n (Multiplicative.ofAdd x) * L.z ζ *
          (L.a y * L.n (Multiplicative.ofAdd b)) * L.a u * L.w *
            L.n (Multiplicative.ofAdd r) := by rw [hgauss]; dsimp [b, u, r]; group
      _ = L.n (Multiplicative.ofAdd x) * L.z ζ *
          (L.n (Multiplicative.ofAdd (b * (y : K))) * L.a y) * L.a u * L.w *
            L.n (Multiplicative.ofAdd r) := by rw [hmove]
      _ = L.n (Multiplicative.ofAdd x) * L.z ζ *
          L.n (Multiplicative.ofAdd (b * (y : K))) *
          (L.a y * L.a u) * L.w * L.n (Multiplicative.ofAdd r) := by
              group
      _ = L.n (Multiplicative.ofAdd x) * L.z ζ *
          L.n (Multiplicative.ofAdd (b * (y : K))) * L.a (y * u) * L.w *
            L.n (Multiplicative.ofAdd r) := by rw [hmulA]
      _ = (L.n (Multiplicative.ofAdd x) *
          L.n (Multiplicative.ofAdd (b * (y : K)))) * L.z ζ * L.a (y * u) *
            L.w * L.n (Multiplicative.ofAdd r) := by
              have hz := L.z_central ζ (L.n (Multiplicative.ofAdd (b * (y : K))))
              calc
                _ = L.n (Multiplicative.ofAdd x) *
                    (L.z ζ * L.n (Multiplicative.ofAdd (b * (y : K)))) *
                      L.a (y * u) * L.w * L.n (Multiplicative.ofAdd r) := by group
                _ = L.n (Multiplicative.ofAdd x) *
                    (L.n (Multiplicative.ofAdd (b * (y : K))) * L.z ζ) *
                      L.a (y * u) * L.w * L.n (Multiplicative.ofAdd r) := by rw [hz]
                _ = _ := by group
      _ = L.n (Multiplicative.ofAdd x') * L.z ζ * L.a y' * L.w *
          L.n (Multiplicative.ofAdd r) := by
            simpa [x', y'] using
              (congrArg (fun q : L.L => q * L.z ζ * L.a (y * u) * L.w *
                L.n (Multiplicative.ofAdd r)) hmulN)
  calc
    bigCell L T s φ _ =
        ((ζ : ℂˣ) : ℂ) • ((absFin v y' : ℂ) ^ ((1 : ℂ) / 2 + s)) •
          T.σa y' (φ r) := by
            rw [hprod]
            exact torusIndAux_bigCell_eval_decomp L T s φ _ x' ζ y' r rfl
    _ = ((ζ : ℂˣ) : ℂ) • ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 + s)) •
          T.σa y (φ t) := by
            dsimp [y']
            rw [habs, hact, hphi]
    _ = bigCell L T s φ _ := (torusIndAux_bigCell_eval_decomp L T s φ _ x ζ y t rfl).symm


end Torus

end ArtinPrimitiveRoots.A1.Theta
