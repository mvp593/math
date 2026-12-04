import ArtinPrimitiveRoots.Theta.TorusIndPart15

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

theorem torusIndAux_bigCell_leftBorel (L : FinLocalCover D H v) (T : TorusRep D H v)
    (s : ℂ) (φ : v.adicCompletion F → T.V)
    (x₀ : v.adicCompletion F) (ζ₀ : rootsOfUnity 3 ℂ) (y₀ : (v.adicCompletion F)ˣ)
    (g : L.L) :
    bigCell L T s φ (torusIndAux_borelElem L x₀ ζ₀ y₀ * g) =
      torusIndAux_sphericalBorelAction T s x₀ ζ₀ y₀ (bigCell L T s φ g) := by
  classical
  by_cases hg : ∃ x ζ y t,
      g = L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w * L.n (Multiplicative.ofAdd t)
  · obtain ⟨x, ζ, y, t, hdecomp⟩ := hg
    let x' := x₀ + x * (y₀ : v.adicCompletion F)
    let ζ' := ζ₀ * ζ * muThree D (H.hilb v y₀ y)
    let y' := y₀ * y
    have hprod : torusIndAux_borelElem L x₀ ζ₀ y₀ * g =
        L.n (Multiplicative.ofAdd x') * L.z ζ' * L.a y' * L.w *
          L.n (Multiplicative.ofAdd t) := by
      calc
        torusIndAux_borelElem L x₀ ζ₀ y₀ * g =
            (torusIndAux_borelElem L x₀ ζ₀ y₀ * torusIndAux_borelElem L x ζ y) * L.w *
              L.n (Multiplicative.ofAdd t) := by rw [hdecomp]; dsimp [torusIndAux_borelElem]; group
        _ = torusIndAux_borelElem L x' ζ' y' * L.w * L.n (Multiplicative.ofAdd t) := by
              rw [torusIndAux_borelElem_mul]
        _ = _ := rfl
    calc
      bigCell L T s φ (torusIndAux_borelElem L x₀ ζ₀ y₀ * g) =
          ((ζ' : ℂˣ) : ℂ) • ((absFin v y' : ℂ) ^ ((1 : ℂ) / 2 + s)) •
            T.σa y' (φ t) := torusIndAux_bigCell_eval_decomp L T s φ _ x' ζ' y' t hprod
      _ = torusIndAux_sphericalBorelAction T s x₀ ζ₀ y₀ (bigCell L T s φ g) := by
          rw [torusIndAux_bigCell_eval_decomp L T s φ g x ζ y t hdecomp]
          have hmul := torusIndAux_sphericalBorelAction_mul T s x₀ x ζ₀ ζ y₀ y
          have happly := congrArg (fun A : T.V →ₗ[ℂ] T.V => A (φ t)) hmul
          simpa [x', ζ', y', torusIndAux_sphericalBorelAction, LinearMap.comp_apply,
            LinearMap.smul_apply, map_smul, smul_smul] using happly
  · have hleft : ¬ ∃ x ζ y t,
        torusIndAux_borelElem L x₀ ζ₀ y₀ * g =
          L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
            L.n (Multiplicative.ofAdd t) := by
      intro hnew
      obtain ⟨x, ζ, y, t, hnew⟩ := hnew
      let yi := y₀⁻¹
      let xi := -x₀ * (yi : v.adicCompletion F)
      let ζi := ζ₀⁻¹ * (muThree D (H.hilb v y₀ y₀⁻¹))⁻¹
      have hdecomp : g = torusIndAux_borelElem L
          (xi + x * (yi : v.adicCompletion F))
          (ζi * ζ * muThree D (H.hilb v yi y)) (yi * y) *
            L.w * L.n (Multiplicative.ofAdd t) := by
        calc
          g = (torusIndAux_borelElem L x₀ ζ₀ y₀)⁻¹ *
              (torusIndAux_borelElem L x₀ ζ₀ y₀ * g) := by group
          _ = (torusIndAux_borelElem L x₀ ζ₀ y₀)⁻¹ *
              (L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
                L.n (Multiplicative.ofAdd t)) := by rw [hnew]
          _ = ((torusIndAux_borelElem L x₀ ζ₀ y₀)⁻¹ * torusIndAux_borelElem L x ζ y) *
                L.w * L.n (Multiplicative.ofAdd t) := by
                  dsimp [torusIndAux_borelElem]
                  group
          _ = torusIndAux_borelElem L xi ζi yi * torusIndAux_borelElem L x ζ y *
                L.w * L.n (Multiplicative.ofAdd t) := by
                  rw [torusIndAux_borelElem_inv]
                  dsimp [xi, ζi, yi]
                  simpa only [Units.val_inv_eq_inv_val]
          _ = torusIndAux_borelElem L (xi + x * (yi : v.adicCompletion F))
                (ζi * ζ * muThree D (H.hilb v yi y)) (yi * y) *
                  L.w * L.n (Multiplicative.ofAdd t) := by rw [torusIndAux_borelElem_mul]
      exact hg ⟨xi + x * (yi : v.adicCompletion F),
        ζi * ζ * muThree D (H.hilb v yi y), yi * y, t, by
          simpa [torusIndAux_borelElem] using hdecomp⟩
    unfold bigCell
    rw [dif_neg hleft, dif_neg hg]
    simp [torusIndAux_sphericalBorelAction]

theorem torusIndAux_muThree_hilb_one_of_sigmaa_id
    (T : TorusRep D H v) [Nontrivial T.V] (a u : (v.adicCompletion F)ˣ)
    (hu : T.σa u = LinearMap.id) : muThree D (H.hilb v a u) = 1 := by
  let C₁ := muThree D (H.hilb v a u)
  let C₂ := muThree D (H.hilb v u a)
  have h1 : T.σa a = ((C₁ : ℂˣ) : ℂ) • T.σa (a * u) := by
    simpa [C₁, hu] using T.σa_mul a u
  have h2 : T.σa a = ((C₂ : ℂˣ) : ℂ) • T.σa (a * u) := by
    simpa [C₂, hu, mul_comm u a] using T.σa_mul u a
  have hσa : T.σa a ≠ 0 := by
    intro hz
    obtain ⟨w, hw⟩ := exists_ne (0 : T.V)
    have h := congrArg (fun A : T.V →ₗ[ℂ] T.V => A w) (T.σa_mul a a⁻¹)
    have hc : (((muThree D (H.hilb v a a⁻¹) : ℂˣ) : ℂ)) ≠ 0 := by simp
    have hwzero : ((muThree D (H.hilb v a a⁻¹) : ℂˣ) : ℂ) • w = 0 := by
      simpa [hz, T.σa_one, LinearMap.comp_apply, LinearMap.smul_apply] using h.symm
    exact hw ((smul_eq_zero.mp hwzero).resolve_left hc)
  have hM : T.σa (a * u) ≠ 0 := by
    intro hzero
    apply hσa
    rw [h1, hzero]
    simp
  have hCval : ((C₁ : ℂˣ) : ℂ) = ((C₂ : ℂˣ) : ℂ) := by
    apply (smul_left_injective ℂ hM)
    calc
      ((C₁ : ℂˣ) : ℂ) • T.σa (a * u) = T.σa a := h1.symm
      _ = ((C₂ : ℂˣ) : ℂ) • T.σa (a * u) := h2
  have hC : C₁ = C₂ := by
    apply Subtype.ext
    exact Units.ext hCval
  have hprod : C₁ * C₂ = 1 := by
    calc
      C₁ * C₂ = muThree D (H.hilb v a u * H.hilb v u a) :=
        (torusIndAux_muThree_mul_ind _ _).symm
      _ = muThree D 1 := by rw [H.skew]
      _ = 1 := torusIndAux_muThree_one_ind
  rw [← hC] at hprod
  have hsq : C₁ ^ 2 = 1 := by simpa [pow_two] using hprod
  have hcubeVal : (C₁ : ℂˣ) ^ 3 = 1 := by
    change (C₁ : ℂˣ) ^ 3 = 1
    exact C₁.property
  have hcube : C₁ ^ 3 = 1 := by
    apply Subtype.ext
    exact hcubeVal
  calc
    C₁ = C₁ ^ 3 * (C₁ ^ 2)⁻¹ := by group
    _ = 1 := by rw [hcube, hsq]; simp

theorem torusIndAux_muThree_hilb_one_left_of_sigmaa_id
    (T : TorusRep D H v) [Nontrivial T.V] (a : (v.adicCompletion F)ˣ)
    (ha : T.σa a = LinearMap.id) (u : (v.adicCompletion F)ˣ) :
    muThree D (H.hilb v a u) = 1 := by
  have hright := torusIndAux_muThree_hilb_one_of_sigmaa_id T u a ha
  have hskew := H.skew v a u
  have hprod : muThree D (H.hilb v a u) * muThree D (H.hilb v u a) = 1 := by
    calc
      _ = muThree D (H.hilb v a u * H.hilb v u a) :=
        (torusIndAux_muThree_mul_ind _ _).symm
      _ = muThree D 1 := by rw [hskew]
      _ = 1 := torusIndAux_muThree_one_ind
  simpa [hright] using hprod

theorem torusIndAux_muThree_hilb_sq_eq_one_ind (z : rootsOfUnity 6 F)
    (hz : z ^ 2 = 1) : muThree D z = 1 := by
  apply rootsOfUnity.coe_injective
  change D.σ0 ((((z ^ 2 : rootsOfUnity 6 F) : Fˣ) : F)) = 1
  rw [hz]
  simp

theorem torusIndAux_hilb_one_right_ind (a : (v.adicCompletion F)ˣ) :
    H.hilb v a 1 = 1 := by
  have h := H.skew v a 1
  rw [torusIndAux_hilb_one_left_ind] at h
  simpa using h

theorem torusIndAux_muThree_hilb_one_right_ind (a : (v.adicCompletion F)ˣ) :
    muThree D (H.hilb v a 1) = 1 := by
  rw [torusIndAux_hilb_one_right_ind, torusIndAux_muThree_one_ind]

theorem torusIndAux_muThree_hilb_one_left_ind (b : (v.adicCompletion F)ˣ) :
    muThree D (H.hilb v 1 b) = 1 := by
  rw [torusIndAux_hilb_one_left_ind, torusIndAux_muThree_one_ind]

theorem torusIndAux_muThree_hilb_self_one_ind (a : (v.adicCompletion F)ˣ) :
    muThree D (H.hilb v a a) = 1 := by
  have h := H.skew v a a
  have hsq : H.hilb v a a ^ 2 = 1 := by simpa [pow_two] using h
  exact torusIndAux_muThree_hilb_sq_eq_one_ind _ hsq

theorem torusIndAux_muThree_hilb_neg_one_right_ind (a : (v.adicCompletion F)ˣ) :
    muThree D (H.hilb v a (-1)) = 1 := by
  have h := H.mul_right v a (-1) (-1)
  have hneg : (-1 : (v.adicCompletion F)ˣ) * (-1) = 1 := by
    ext
    simp
  rw [hneg, torusIndAux_hilb_one_right_ind a] at h
  have hsq : H.hilb v a (-1) ^ 2 = 1 := by simpa [pow_two] using h.symm
  exact torusIndAux_muThree_hilb_sq_eq_one_ind _ hsq

theorem torusIndAux_xU_upperM_ind (x : v.adicCompletion F) :
    xU v (upperM (v.adicCompletion F) x) = 1 := by
  apply Units.ext
  simp [xU, xEntry, upperM]

theorem torusIndAux_xU_lower_upper_ind (x y : v.adicCompletion F) :
    xU v (lowerM (v.adicCompletion F) x * upperM (v.adicCompletion F) y) =
      xU v (lowerM (v.adicCompletion F) x) := by
  apply Units.ext
  by_cases hx : x = 0 <;>
    simp [xU, xEntry, lowerM, upperM, Matrix.mul_apply, Fin.sum_univ_two, hx]

theorem torusIndAux_kpCocycle_lower_upper_ind (x y : v.adicCompletion F) :
    kpCocycle D H v (lowerM (v.adicCompletion F) x) (upperM (v.adicCompletion F) y) = 1 := by
  have hx := torusIndAux_xU_lower_upper_ind (F := F) (v := v) x y
  have hy := torusIndAux_xU_upperM_ind (F := F) (v := v) y
  have hdx : detU v (lowerM (v.adicCompletion F) x) = 1 := by
    apply Units.ext
    simp [detU, lowerM, Matrix.det_fin_two]
  have hdy : detU v (upperM (v.adicCompletion F) y) = 1 := by
    apply Units.ext
    simp [detU, upperM, Matrix.det_fin_two]
  rw [kpCocycle, hx, hy, hdx, hdy]
  simp [torusIndAux_muThree_hilb_one_right_ind]

theorem torusIndAux_kpCocycle_lower_upper_w_ind (T : TorusRep D H v) [Nontrivial T.V]
    (x y : v.adicCompletion F) (A : (v.adicCompletion F)ˣ)
    (hA : (A : v.adicCompletion F) = 1 + x * y)
    (hσ : T.σa A = LinearMap.id) :
    kpCocycle D H v
      (lowerM (v.adicCompletion F) x * upperM (v.adicCompletion F) y)
      (weylM (v.adicCompletion F)) = 1 := by
  have hx : xU v (weylM (v.adicCompletion F)) = 1 := by
    apply Units.ext
    simp [xU, xEntry, weylM]
  have hdet : detU v
      (lowerM (v.adicCompletion F) x * upperM (v.adicCompletion F) y) = 1 := by
    apply Units.ext
    simp [detU, lowerM, upperM, Matrix.det_fin_two]
  have hprod : xU v
      (lowerM (v.adicCompletion F) x * upperM (v.adicCompletion F) y *
        weylM (v.adicCompletion F)) = A := by
    have hAne : x * y + 1 ≠ 0 := by
      have hAne' : 1 + x * y ≠ 0 := by rw [← hA]; exact A.ne_zero
      simpa [add_comm] using hAne'
    apply Units.ext
    simp [xU, xEntry, lowerM, upperM, weylM, Matrix.mul_apply, Fin.sum_univ_two,
      hA, hAne]
    ring
  rw [kpCocycle, hprod, hx, hdet]
  have hfirst := torusIndAux_muThree_hilb_one_left_of_sigmaa_id T A hσ
    (A / xU v (lowerM (v.adicCompletion F) x * upperM (v.adicCompletion F) y))
  have hsecond := torusIndAux_muThree_hilb_one_left_ind (D := D) (H := H) (v := v)
    (detU v (weylM (v.adicCompletion F)))
  simp only [one_mul, div_one]
  rw [hfirst, hsecond]
  simp

theorem torusIndAux_muThree_hilb_inv_right_ind (a b : (v.adicCompletion F)ˣ) :
    muThree D (H.hilb v a b⁻¹) = (muThree D (H.hilb v a b))⁻¹ := by
  have h := H.mul_right v a b b⁻¹
  rw [mul_inv_cancel, torusIndAux_hilb_one_right_ind a] at h
  have hprod : H.hilb v a b * H.hilb v a b⁻¹ = 1 := h.symm
  have hC : muThree D (H.hilb v a b) * muThree D (H.hilb v a b⁻¹) = 1 := by
    calc
      _ = muThree D (H.hilb v a b * H.hilb v a b⁻¹) :=
        (torusIndAux_muThree_mul_ind _ _).symm
      _ = muThree D 1 := by rw [hprod]
      _ = 1 := torusIndAux_muThree_one_ind
  exact eq_inv_of_mul_eq_one_right hC


end Torus

end ArtinPrimitiveRoots.A1.Theta
