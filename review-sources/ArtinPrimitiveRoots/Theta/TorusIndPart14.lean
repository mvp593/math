import ArtinPrimitiveRoots.Theta.TorusIndPart13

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

theorem torusIndAux_borelElem_mul (L : FinLocalCover D H v)
    (x₁ x₂ : v.adicCompletion F) (ζ₁ ζ₂ : rootsOfUnity 3 ℂ)
    (y₁ y₂ : (v.adicCompletion F)ˣ) :
    torusIndAux_borelElem L x₁ ζ₁ y₁ * torusIndAux_borelElem L x₂ ζ₂ y₂ =
      torusIndAux_borelElem L (x₁ + x₂ * (y₁ : v.adicCompletion F))
        (ζ₁ * ζ₂ * muThree D (H.hilb v y₁ y₂)) (y₁ * y₂) := by
  have hmove : L.a y₁ * L.n (Multiplicative.ofAdd x₂) =
      L.n (Multiplicative.ofAdd (x₂ * (y₁ : v.adicCompletion F))) * L.a y₁ := by
    have h := L.lift_na (x₂ * (y₁ : v.adicCompletion F)) y₁
    simpa using h.symm
  have hn : L.n (Multiplicative.ofAdd x₁) *
      L.n (Multiplicative.ofAdd (x₂ * (y₁ : v.adicCompletion F))) =
      L.n (Multiplicative.ofAdd (x₁ + x₂ * (y₁ : v.adicCompletion F))) := by
    simpa using (map_mul L.n (Multiplicative.ofAdd x₁)
      (Multiplicative.ofAdd (x₂ * (y₁ : v.adicCompletion F))))
  calc
    torusIndAux_borelElem L x₁ ζ₁ y₁ * torusIndAux_borelElem L x₂ ζ₂ y₂ =
        (L.n (Multiplicative.ofAdd x₁) * L.z ζ₁ * L.a y₁) *
          (L.n (Multiplicative.ofAdd x₂) * L.z ζ₂ * L.a y₂) := rfl
    _ = L.n (Multiplicative.ofAdd x₁) * L.z ζ₁ *
          (L.a y₁ * L.n (Multiplicative.ofAdd x₂)) * L.z ζ₂ * L.a y₂ := by group
    _ = L.n (Multiplicative.ofAdd x₁) * L.z ζ₁ *
          (L.n (Multiplicative.ofAdd (x₂ * (y₁ : v.adicCompletion F))) * L.a y₁) *
          L.z ζ₂ * L.a y₂ := by rw [hmove]
    _ = L.n (Multiplicative.ofAdd x₁) *
          (L.z ζ₁ * L.n (Multiplicative.ofAdd (x₂ * (y₁ : v.adicCompletion F)))) *
          L.a y₁ * L.z ζ₂ * L.a y₂ := by group
    _ = L.n (Multiplicative.ofAdd x₁) *
          (L.n (Multiplicative.ofAdd (x₂ * (y₁ : v.adicCompletion F))) * L.z ζ₁) *
          L.a y₁ * L.z ζ₂ * L.a y₂ := by rw [L.z_central ζ₁]
    _ = L.n (Multiplicative.ofAdd x₁) *
          L.n (Multiplicative.ofAdd (x₂ * (y₁ : v.adicCompletion F))) *
          L.z ζ₁ * L.a y₁ * L.z ζ₂ * L.a y₂ := by group
    _ = L.n (Multiplicative.ofAdd x₁) *
          L.n (Multiplicative.ofAdd (x₂ * (y₁ : v.adicCompletion F))) *
          L.z ζ₁ * (L.a y₁ * L.z ζ₂) * L.a y₂ := by group
    _ = L.n (Multiplicative.ofAdd x₁) *
          L.n (Multiplicative.ofAdd (x₂ * (y₁ : v.adicCompletion F))) *
          L.z ζ₁ * (L.z ζ₂ * L.a y₁) * L.a y₂ := by rw [← L.z_central ζ₂ (L.a y₁)]
    _ = L.n (Multiplicative.ofAdd x₁) *
          L.n (Multiplicative.ofAdd (x₂ * (y₁ : v.adicCompletion F))) *
          (L.z ζ₁ * L.z ζ₂) * (L.a y₁ * L.a y₂) := by group
    _ = L.n (Multiplicative.ofAdd (x₁ + x₂ * (y₁ : v.adicCompletion F))) *
          (L.z ζ₁ * L.z ζ₂) *
            (L.z (muThree D (H.hilb v y₁ y₂)) * L.a (y₁ * y₂)) := by
              rw [hn, L.a_mul]
    _ = L.n (Multiplicative.ofAdd (x₁ + x₂ * (y₁ : v.adicCompletion F))) *
          ((L.z ζ₁ * L.z ζ₂) * L.z (muThree D (H.hilb v y₁ y₂))) *
            L.a (y₁ * y₂) := by group
    _ = L.n (Multiplicative.ofAdd (x₁ + x₂ * (y₁ : v.adicCompletion F))) *
          L.z (ζ₁ * ζ₂ * muThree D (H.hilb v y₁ y₂)) * L.a (y₁ * y₂) := by
              rw [← map_mul, ← map_mul]
    _ = torusIndAux_borelElem L (x₁ + x₂ * (y₁ : v.adicCompletion F))
          (ζ₁ * ζ₂ * muThree D (H.hilb v y₁ y₂)) (y₁ * y₂) := rfl

def torusIndAux_sphericalBorelAction (T : TorusRep D H v) (s : ℂ)
    (x : v.adicCompletion F) (ζ : rootsOfUnity 3 ℂ) (y : (v.adicCompletion F)ˣ) :
    T.V →ₗ[ℂ] T.V :=
  ((ζ : ℂˣ) : ℂ) •
    (((absFin v (y : v.adicCompletion F) : ℂ) ^ ((1 : ℂ) / 2 + s)) • T.σa y)

theorem torusIndAux_sphericalBorelAction_mul (T : TorusRep D H v) (s : ℂ)
    (x₁ x₂ : v.adicCompletion F) (ζ₁ ζ₂ : rootsOfUnity 3 ℂ)
    (y₁ y₂ : (v.adicCompletion F)ˣ) :
    torusIndAux_sphericalBorelAction T s (x₁ + x₂ * (y₁ : v.adicCompletion F))
        (ζ₁ * ζ₂ * muThree D (H.hilb v y₁ y₂)) (y₁ * y₂) =
      (torusIndAux_sphericalBorelAction T s x₁ ζ₁ y₁).comp
        (torusIndAux_sphericalBorelAction T s x₂ ζ₂ y₂) := by
  have hpow :
      (absFin v ((y₁ * y₂ : (v.adicCompletion F)ˣ) : v.adicCompletion F) : ℂ) ^
          ((1 : ℂ) / 2 + s) =
        (absFin v (y₁ : v.adicCompletion F) : ℂ) ^ ((1 : ℂ) / 2 + s) *
          (absFin v (y₂ : v.adicCompletion F) : ℂ) ^ ((1 : ℂ) / 2 + s) := by
    rw [Units.val_mul, torusIndAux_absFin_mul_ind, Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg
      (by rw [torusIndAux_absFin_eq_norm_ind]; exact norm_nonneg _)
      (by rw [torusIndAux_absFin_eq_norm_ind]; exact norm_nonneg _) _
  ext z
  have hσ : T.σa y₁ (T.σa y₂ z) =
      ((muThree D (H.hilb v y₁ y₂) : ℂˣ) : ℂ) • T.σa (y₁ * y₂) z := by
    have h := congrArg (fun f : T.V →ₗ[ℂ] T.V => f z) (T.σa_mul y₁ y₂)
    simpa [LinearMap.comp_apply, LinearMap.smul_apply] using h
  simp only [torusIndAux_sphericalBorelAction, LinearMap.comp_apply, LinearMap.smul_apply,
    map_smul, smul_smul]
  rw [hσ, hpow]
  rw [smul_smul]
  congr 1
  have hroot :
      (((ζ₁ * ζ₂ * muThree D (H.hilb v y₁ y₂) : rootsOfUnity 3 ℂ) : ℂˣ) : ℂ) =
        ((ζ₁ : ℂˣ) : ℂ) * ((ζ₂ : ℂˣ) : ℂ) *
          ((muThree D (H.hilb v y₁ y₂) : ℂˣ) : ℂ) := by simp
  rw [hroot]
  ring

theorem torusIndAux_sphericalBorelAction_unit (T : TorusRep D H v) (B : TameTorusBasis T)
    (s : ℂ) (x : v.adicCompletion F)
    (ζ : rootsOfUnity 3 ℂ) (y : (v.adicCompletion F)ˣ)
    (hζ : ζ = 1) (hy : IsLocUnit v y) :
    torusIndAux_sphericalBorelAction T s x ζ y (B.e 0) = B.e 0 := by
  have hyσ : T.σa y (B.e 0) = B.e 0 := by
    simpa using B.act 0 y hy 0
  simp [torusIndAux_sphericalBorelAction, hζ, torusIndAux_absFin_one_of_locUnit y hy, hyσ]

theorem torusIndAux_hilb_one_left_ind (b : (v.adicCompletion F)ˣ) : H.hilb v 1 b = 1 := by
  exact H.sixth_power v 1 b ⟨1, by simp⟩

theorem torusIndAux_muThree_mul_ind (ζ ξ : rootsOfUnity 6 F) :
    muThree D (ζ * ξ) = muThree D ζ * muThree D ξ := by
  apply rootsOfUnity.coe_injective
  simp [muThree, map_mul, mul_pow]

theorem torusIndAux_muThree_one_ind : muThree D (1 : rootsOfUnity 6 F) = 1 := by
  apply rootsOfUnity.coe_injective
  simp [muThree]

theorem torusIndAux_muThree_hilb_mul_left_ind (a a' b : (v.adicCompletion F)ˣ) :
    muThree D (H.hilb v (a * a') b) =
      muThree D (H.hilb v a b) * muThree D (H.hilb v a' b) := by
  rw [H.mul_left, torusIndAux_muThree_mul_ind]

theorem torusIndAux_muThree_hilb_mul_right_ind (a b b' : (v.adicCompletion F)ˣ) :
    muThree D (H.hilb v a (b * b')) =
      muThree D (H.hilb v a b) * muThree D (H.hilb v a b') := by
  rw [H.mul_right, torusIndAux_muThree_mul_ind]

theorem torusIndAux_muThree_hilb_inv_left_ind (a b : (v.adicCompletion F)ˣ) :
    muThree D (H.hilb v a⁻¹ b) = (muThree D (H.hilb v a b))⁻¹ := by
  have h := H.mul_left v a a⁻¹ b
  rw [mul_inv_cancel, torusIndAux_hilb_one_left_ind] at h
  have hhilb : H.hilb v a b * H.hilb v a⁻¹ b = 1 := h.symm
  have hC : muThree D (H.hilb v a b) * muThree D (H.hilb v a⁻¹ b) = 1 := by
    calc
      _ = muThree D (H.hilb v a b * H.hilb v a⁻¹ b) := (torusIndAux_muThree_mul_ind _ _).symm
      _ = muThree D 1 := by rw [hhilb]
      _ = 1 := torusIndAux_muThree_one_ind
  exact eq_inv_of_mul_eq_one_right hC

theorem torusIndAux_centralCocycle_coboundary_ind (a b : (v.adicCompletion F)ˣ) :
    (muThree D (H.hilb v a a⁻¹))⁻¹ * muThree D (H.hilb v a⁻¹ b) *
      muThree D (H.hilb v a (a⁻¹ * b)) = 1 := by
  rw [torusIndAux_muThree_hilb_inv_left_ind, torusIndAux_muThree_hilb_mul_right_ind]
  calc
    (muThree D (H.hilb v a a⁻¹))⁻¹ * (muThree D (H.hilb v a b))⁻¹ *
        (muThree D (H.hilb v a a⁻¹) * muThree D (H.hilb v a b)) =
      (muThree D (H.hilb v a a⁻¹))⁻¹ * muThree D (H.hilb v a a⁻¹) *
        ((muThree D (H.hilb v a b))⁻¹ * muThree D (H.hilb v a b)) := by ac_rfl
    _ = 1 := by simp

theorem torusIndAux_borelElem_inv (L : FinLocalCover D H v) (x : v.adicCompletion F)
    (ζ : rootsOfUnity 3 ℂ) (y : (v.adicCompletion F)ˣ) :
    (torusIndAux_borelElem L x ζ y)⁻¹ =
      torusIndAux_borelElem L (-x * (y⁻¹ : v.adicCompletion F))
        (ζ⁻¹ * (muThree D (H.hilb v y y⁻¹))⁻¹) y⁻¹ := by
  have hx : x + (-x * (y⁻¹ : v.adicCompletion F)) * (y : v.adicCompletion F) = 0 := by
    simp [mul_assoc]
  have hζ : ζ * (ζ⁻¹ * (muThree D (H.hilb v y y⁻¹))⁻¹) *
      muThree D (H.hilb v y y⁻¹) = 1 := by group
  have hmul := torusIndAux_borelElem_mul L x (-x * (y⁻¹ : v.adicCompletion F)) ζ
    (ζ⁻¹ * (muThree D (H.hilb v y y⁻¹))⁻¹) y y⁻¹
  have hmul' : torusIndAux_borelElem L x ζ y *
      torusIndAux_borelElem L (-x * (y⁻¹ : v.adicCompletion F))
        (ζ⁻¹ * (muThree D (H.hilb v y y⁻¹))⁻¹) y⁻¹ = 1 := by
    rw [hmul]
    simp [torusIndAux_borelElem, hx, hζ, mul_assoc, L.a_one]
  exact (eq_inv_of_mul_eq_one_right hmul').symm

theorem torusIndAux_borelElem_inv_mul (L : FinLocalCover D H v)
    (x₁ x₂ : v.adicCompletion F) (ζ₁ ζ₂ : rootsOfUnity 3 ℂ)
    (y₁ y₂ : (v.adicCompletion F)ˣ) :
    (torusIndAux_borelElem L x₂ ζ₂ y₂)⁻¹ * torusIndAux_borelElem L x₁ ζ₁ y₁ =
      torusIndAux_borelElem L ((x₁ - x₂) * (y₂⁻¹ : v.adicCompletion F))
        ((ζ₂⁻¹ * (muThree D (H.hilb v y₂ y₂⁻¹))⁻¹) * ζ₁ *
          muThree D (H.hilb v y₂⁻¹ y₁)) (y₂⁻¹ * y₁) := by
  rw [torusIndAux_borelElem_inv, torusIndAux_borelElem_mul]
  congr 1
  simp only [Units.val_inv_eq_inv_val]
  ring

theorem torusIndAux_spherical_value_independent (L : FinLocalCover D H v) (τ : TameSplitting L)
    (T : TorusRep D H v) (B : TameTorusBasis T) (s : ℂ) (g : L.L)
    (x₁ x₂ : v.adicCompletion F) (ζ₁ ζ₂ : rootsOfUnity 3 ℂ)
    (y₁ y₂ : (v.adicCompletion F)ˣ) (k₁ k₂ : L.L)
    (hk₁ : k₁ ∈ τ.Kmax) (hg₁ : g = torusIndAux_borelElem L x₁ ζ₁ y₁ * k₁)
    (hk₂ : k₂ ∈ τ.Kmax) (hg₂ : g = torusIndAux_borelElem L x₂ ζ₂ y₂ * k₂) :
    torusIndAux_sphericalBorelAction T s x₁ ζ₁ y₁ (B.e 0) =
      torusIndAux_sphericalBorelAction T s x₂ ζ₂ y₂ (B.e 0) := by
  let xt : v.adicCompletion F := (x₁ - x₂) * (y₂⁻¹ : v.adicCompletion F)
  let u : (v.adicCompletion F)ˣ := y₂⁻¹ * y₁
  let C₀ := muThree D (H.hilb v y₂ y₂⁻¹)
  let C₁ := muThree D (H.hilb v y₂⁻¹ y₁)
  let C₂ := muThree D (H.hilb v y₂ u)
  let b₁ := torusIndAux_borelElem L x₁ ζ₁ y₁
  let b₂ := torusIndAux_borelElem L x₂ ζ₂ y₂
  have hrel : b₂⁻¹ * b₁ = k₂ * k₁⁻¹ := by
    calc
      b₂⁻¹ * b₁ = b₂⁻¹ * (b₁ * k₁) * k₁⁻¹ := by group
      _ = b₂⁻¹ * g * k₁⁻¹ := by rw [hg₁]
      _ = b₂⁻¹ * (b₂ * k₂) * k₁⁻¹ := by rw [hg₂]
      _ = k₂ * k₁⁻¹ := by group
  have hKrel : b₂⁻¹ * b₁ ∈ τ.Kmax := by
    rw [hrel]
    exact mul_mem hk₂ (inv_mem hk₁)
  have hrelCoords : b₂⁻¹ * b₁ = torusIndAux_borelElem L xt
      (ζ₂⁻¹ * C₀⁻¹ * ζ₁ * C₁) u := by
    simpa [b₁, b₂, xt, u, C₀, C₁, mul_assoc] using
      (torusIndAux_borelElem_inv_mul L x₁ x₂ ζ₁ ζ₂ y₁ y₂)
  have hKelem : torusIndAux_borelElem L xt (ζ₂⁻¹ * C₀⁻¹ * ζ₁ * C₁) u ∈ τ.Kmax := by
    rw [← hrelCoords]
    exact hKrel
  obtain ⟨hxt, hu, hξ⟩ :=
    torusIndAux_borel_inter_Kmax L τ xt (ζ₂⁻¹ * C₀⁻¹ * ζ₁ * C₁) u hKelem
  let ξ : rootsOfUnity 3 ℂ := ζ₂⁻¹ * C₀⁻¹ * ζ₁ * C₁
  have hX : x₂ + xt * (y₂ : v.adicCompletion F) = x₁ := by
    simp [xt, mul_assoc, sub_eq_add_neg]
  have hY : y₂ * u = y₁ := by
    dsimp [u]
    group
  have hcen : C₀⁻¹ * C₁ * C₂ = 1 := by
    simpa [C₀, C₁, C₂, u] using torusIndAux_centralCocycle_coboundary_ind y₂ y₁
  have hZ : ζ₂ * ξ * C₂ = ζ₁ := by
    calc
      ζ₂ * ξ * C₂ = (ζ₂ * ζ₂⁻¹) * (C₀⁻¹ * ζ₁ * C₁ * C₂) := by
        dsimp [ξ]
        group
      _ = C₀⁻¹ * ζ₁ * C₁ * C₂ := by simp
      _ = ζ₁ * (C₀⁻¹ * C₁ * C₂) := by
        rw [mul_comm C₀⁻¹ ζ₁]
        group
      _ = ζ₁ := by rw [hcen]; simp
  have hcombined : b₁ = torusIndAux_borelElem L (x₂ + xt * (y₂ : v.adicCompletion F))
      (ζ₂ * ξ * C₂) (y₂ * u) := by
    calc
      b₁ = b₂ * (b₂⁻¹ * b₁) := by dsimp [b₁, b₂]; group
      _ = b₂ * torusIndAux_borelElem L xt ξ u := by rw [hrelCoords]
      _ = torusIndAux_borelElem L (x₂ + xt * (y₂ : v.adicCompletion F)) (ζ₂ * ξ * C₂)
            (y₂ * u) := torusIndAux_borelElem_mul L x₂ xt ζ₂ ξ y₂ u
  have hcoords : b₁ = torusIndAux_borelElem L x₁ ζ₁ y₁ := by
    simpa only [hX, hZ, hY] using hcombined
  have hactCoords : torusIndAux_sphericalBorelAction T s x₁ ζ₁ y₁ (B.e 0) =
      torusIndAux_sphericalBorelAction T s (x₂ + xt * (y₂ : v.adicCompletion F))
        (ζ₂ * ξ * C₂) (y₂ * u) (B.e 0) := by
    rw [← hX, ← hZ, ← hY]
  have hmul := torusIndAux_sphericalBorelAction_mul T s x₂ xt ζ₂ ξ y₂ u
  have hmul0 := congrArg (fun f : T.V →ₗ[ℂ] T.V => f (B.e 0)) hmul
  calc
    torusIndAux_sphericalBorelAction T s x₁ ζ₁ y₁ (B.e 0) =
        torusIndAux_sphericalBorelAction T s (x₂ + xt * (y₂ : v.adicCompletion F))
          (ζ₂ * ξ * C₂) (y₂ * u) (B.e 0) := hactCoords
    _ = ((torusIndAux_sphericalBorelAction T s x₂ ζ₂ y₂).comp
          (torusIndAux_sphericalBorelAction T s xt ξ u)) (B.e 0) := hmul0
    _ = torusIndAux_sphericalBorelAction T s x₂ ζ₂ y₂
          (torusIndAux_sphericalBorelAction T s xt ξ u (B.e 0)) := rfl
    _ = torusIndAux_sphericalBorelAction T s x₂ ζ₂ y₂ (B.e 0) := by
          rw [torusIndAux_sphericalBorelAction_unit T B s xt ξ u hξ hu]

/-- **ind:spherical** (KP Lemma I.1.3 replaced): at a tame place there is a unique
`Kmax`-invariant section with `f°(1) = e_0`, and every `Kmax`-invariant section is a multiple. -/
theorem spherical_section (L : FinLocalCover D H v) (τ : TameSplitting L) (T : TorusRep D H v)
    (B : TameTorusBasis T) (hv : (6 : 𝓞 F) ∉ v.asIdeal) (s : ℂ) :
    ∃ f0 : L.L → T.V, IsSection L T s f0 ∧ f0 1 = B.e 0 ∧ (∀ g, ∀ k ∈ τ.Kmax, f0 (g * k) = f0 g) ∧
      ∀ f : L.L → T.V, IsSection L T s f → (∀ g, ∀ k ∈ τ.Kmax, f (g * k) = f g) →
        ∃ c : ℂ, f = c • f0 := by
  classical
  choose x y ζ k hk heq using (fun g : L.L => iwasawa_tame L τ g)
  let f0 : L.L → T.V := fun g => torusIndAux_sphericalBorelAction T s (x g) (ζ g) (y g) (B.e 0)
  have hf0_decomp (g : L.L) (x' : v.adicCompletion F) (ζ' : rootsOfUnity 3 ℂ)
      (y' : (v.adicCompletion F)ˣ) (k' : L.L) (hk' : k' ∈ τ.Kmax)
      (heq' : g = torusIndAux_borelElem L x' ζ' y' * k') :
      f0 g = torusIndAux_sphericalBorelAction T s x' ζ' y' (B.e 0) := by
    change torusIndAux_sphericalBorelAction T s (x g) (ζ g) (y g) (B.e 0) = _
    exact torusIndAux_spherical_value_independent L τ T B s g (x g) x' (ζ g) ζ' (y g) y' (k g) k'
      (hk g) (heq g) hk' heq'
  have hNcov : ∀ (x₀ : v.adicCompletion F) (y₀ : (v.adicCompletion F)ˣ) (g : L.L),
      f0 (L.n (Multiplicative.ofAdd x₀) * L.a y₀ * g) =
        ((absFin v (y₀ : v.adicCompletion F) : ℂ) ^ ((1 : ℂ) / 2 + s)) •
          T.σa y₀ (f0 g) := by
    intro x₀ y₀ g
    have hprod : L.n (Multiplicative.ofAdd x₀) * L.a y₀ *
        torusIndAux_borelElem L (x g) (ζ g) (y g) =
        torusIndAux_borelElem L (x₀ + x g * (y₀ : v.adicCompletion F))
          (ζ g * muThree D (H.hilb v y₀ (y g))) (y₀ * y g) := by
      simpa [torusIndAux_borelElem, L.a_one, mul_assoc] using
        (torusIndAux_borelElem_mul L x₀ (x g) 1 (ζ g) y₀ (y g))
    have hdecomp : L.n (Multiplicative.ofAdd x₀) * L.a y₀ * g =
        torusIndAux_borelElem L (x₀ + x g * (y₀ : v.adicCompletion F))
          (ζ g * muThree D (H.hilb v y₀ (y g))) (y₀ * y g) * k g := by
      calc
        L.n (Multiplicative.ofAdd x₀) * L.a y₀ * g =
            L.n (Multiplicative.ofAdd x₀) * L.a y₀ *
              (L.n (Multiplicative.ofAdd (x g)) * L.z (ζ g) * L.a (y g) * k g) :=
                congrArg (fun q : L.L => L.n (Multiplicative.ofAdd x₀) * L.a y₀ * q) (heq g)
        _ = (L.n (Multiplicative.ofAdd x₀) * L.a y₀ *
              torusIndAux_borelElem L (x g) (ζ g) (y g)) * k g := by
                dsimp [torusIndAux_borelElem]
                group
        _ = _ := by rw [hprod]
    have hval := hf0_decomp (L.n (Multiplicative.ofAdd x₀) * L.a y₀ * g)
      (x₀ + x g * (y₀ : v.adicCompletion F))
      (ζ g * muThree D (H.hilb v y₀ (y g))) (y₀ * y g) (k g) (hk g) hdecomp
    have hact := congrArg (fun f : T.V →ₗ[ℂ] T.V => f (B.e 0))
      (torusIndAux_sphericalBorelAction_mul T s x₀ (x g) 1 (ζ g) y₀ (y g))
    have hmu : muThree D (H.hilb v 1 (y g)) = 1 := by
      rw [torusIndAux_hilb_one_left_ind]
      exact torusIndAux_muThree_one_ind
    have hact' : torusIndAux_sphericalBorelAction T s (x₀ + x g * (y₀ : v.adicCompletion F))
        (ζ g * muThree D (H.hilb v y₀ (y g))) (y₀ * y g) (B.e 0) =
      (torusIndAux_sphericalBorelAction T s x₀ 1 y₀).comp
        (torusIndAux_sphericalBorelAction T s (x g) (ζ g) (y g)) (B.e 0) := by
      simpa [hmu, mul_assoc] using hact
    calc
      f0 (L.n (Multiplicative.ofAdd x₀) * L.a y₀ * g) =
          torusIndAux_sphericalBorelAction T s (x₀ + x g * (y₀ : v.adicCompletion F))
            (ζ g * muThree D (H.hilb v y₀ (y g))) (y₀ * y g) (B.e 0) := hval
      _ = (torusIndAux_sphericalBorelAction T s x₀ 1 y₀).comp
            (torusIndAux_sphericalBorelAction T s (x g) (ζ g) (y g)) (B.e 0) := hact'
      _ = ((absFin v (y₀ : v.adicCompletion F) : ℂ) ^ ((1 : ℂ) / 2 + s)) •
            T.σa y₀ (f0 g) := by
              simp [torusIndAux_sphericalBorelAction, f0, LinearMap.comp_apply,
                LinearMap.smul_apply, map_smul, smul_smul]
              congr 1
              ring
  have hZcov : ∀ (ζ₀ : rootsOfUnity 3 ℂ) (g : L.L),
      f0 (L.z ζ₀ * g) = ((ζ₀ : ℂˣ) : ℂ) • f0 g := by
    intro ζ₀ g
    have hprod : L.z ζ₀ * torusIndAux_borelElem L (x g) (ζ g) (y g) =
        torusIndAux_borelElem L (x g) (ζ₀ * ζ g) (y g) := by
      have hmu : muThree D (H.hilb v 1 (y g)) = 1 := by
        rw [torusIndAux_hilb_one_left_ind]
        exact torusIndAux_muThree_one_ind
      simpa [torusIndAux_borelElem, L.a_one, hmu, mul_assoc] using
        (torusIndAux_borelElem_mul L 0 (x g) ζ₀ (ζ g) 1 (y g))
    have hdecomp : L.z ζ₀ * g = torusIndAux_borelElem L (x g) (ζ₀ * ζ g) (y g) * k g := by
      calc
        L.z ζ₀ * g = L.z ζ₀ *
            (L.n (Multiplicative.ofAdd (x g)) * L.z (ζ g) * L.a (y g) * k g) :=
              congrArg (fun q : L.L => L.z ζ₀ * q) (heq g)
        _ = (L.z ζ₀ * torusIndAux_borelElem L (x g) (ζ g) (y g)) * k g := by
              dsimp [torusIndAux_borelElem]
              group
        _ = _ := by rw [hprod]
    have hval := hf0_decomp (L.z ζ₀ * g) (x g) (ζ₀ * ζ g) (y g) (k g) (hk g) hdecomp
    have hact := congrArg (fun f : T.V →ₗ[ℂ] T.V => f (B.e 0))
      (torusIndAux_sphericalBorelAction_mul T s 0 (x g) ζ₀ (ζ g) 1 (y g))
    have hmu : muThree D (H.hilb v 1 (y g)) = 1 := by
      rw [torusIndAux_hilb_one_left_ind]
      exact torusIndAux_muThree_one_ind
    have hact' : torusIndAux_sphericalBorelAction T s (x g) (ζ₀ * ζ g) (y g) (B.e 0) =
      (torusIndAux_sphericalBorelAction T s 0 ζ₀ 1).comp
        (torusIndAux_sphericalBorelAction T s (x g) (ζ g) (y g)) (B.e 0) := by
      simpa [hmu, mul_assoc] using hact
    calc
      f0 (L.z ζ₀ * g) = torusIndAux_sphericalBorelAction T s (x g) (ζ₀ * ζ g) (y g) (B.e 0) := hval
      _ = (torusIndAux_sphericalBorelAction T s 0 ζ₀ 1).comp
            (torusIndAux_sphericalBorelAction T s (x g) (ζ g) (y g)) (B.e 0) := hact'
      _ = ((ζ₀ : ℂˣ) : ℂ) • f0 g := by
              simp [torusIndAux_sphericalBorelAction, f0, LinearMap.comp_apply,
                LinearMap.smul_apply, map_smul, smul_smul, torusIndAux_absFin_eq_norm_ind, T.σa_one]
              congr 1
              ring
  have hKfix : ∀ (g : L.L) (k' : L.L), k' ∈ τ.Kmax → f0 (g * k') = f0 g := by
    intro g k' hk'
    have hdecomp : g * k' = torusIndAux_borelElem L (x g) (ζ g) (y g) * (k g * k') := by
      calc
        g * k' = (L.n (Multiplicative.ofAdd (x g)) * L.z (ζ g) * L.a (y g) * k g) * k' :=
          congrArg (fun q : L.L => q * k') (heq g)
        _ = torusIndAux_borelElem L (x g) (ζ g) (y g) * (k g * k') := by
          dsimp [torusIndAux_borelElem]
          group
    have hknew : k g * k' ∈ τ.Kmax := mul_mem (hk g) hk'
    calc
      f0 (g * k') = torusIndAux_sphericalBorelAction T s (x g) (ζ g) (y g) (B.e 0) :=
        hf0_decomp (g * k') (x g) (ζ g) (y g) (k g * k') hknew hdecomp
      _ = f0 g := rfl
  have hf0 : IsSection L T s f0 := by
    refine ⟨hNcov, hZcov, ?_⟩
    have hopen : (τ.Kmax : Set L.L) ∈ nhds (1 : L.L) := by
      apply τ.open_.mem_nhds
      simp
    obtain ⟨m, hm, hsub⟩ := L.Kc_nhds _ hopen
    refine ⟨m, hm, ?_⟩
    intro g k' hk'
    exact hKfix g k' (hsub hk')
  have hf01 : f0 1 = B.e 0 := by
    have hdecomp : (1 : L.L) = torusIndAux_borelElem L 0 1 1 * 1 := by simp [torusIndAux_borelElem, L.a_one]
    calc
      f0 1 = torusIndAux_sphericalBorelAction T s 0 1 1 (B.e 0) :=
        hf0_decomp 1 0 1 1 1 (τ.Kmax.one_mem) hdecomp
      _ = B.e 0 := by simp [torusIndAux_sphericalBorelAction, torusIndAux_absFin_eq_norm_ind, T.σa_one]
  refine ⟨f0, hf0, hf01, hKfix, ?_⟩
  intro f hf hKf
  have hfunit : ∀ u : (v.adicCompletion F)ˣ, IsLocUnit v u → T.σa u (f 1) = f 1 := by
    intro u hu
    have haK : L.a u ∈ τ.Kmax := τ.a_mem u hu.1 hu.2
    have hcov := hf.1 0 u 1
    have hleft : f (L.a u) =
        ((absFin v (u : v.adicCompletion F) : ℂ) ^ ((1 : ℂ) / 2 + s)) •
          T.σa u (f 1) := by simpa using hcov
    have hright : f (L.a u) = f 1 := by simpa using hKf 1 (L.a u) haK
    rw [torusIndAux_absFin_one_of_locUnit u hu] at hleft
    simp at hleft
    exact hleft.symm.trans hright
  obtain ⟨c, hc⟩ := tame_unitFixed T B hv (f 1) hfunit
  have hfvalue (g : L.L) : f g =
      torusIndAux_sphericalBorelAction T s (x g) (ζ g) (y g) (f 1) := by
    have horder : torusIndAux_borelElem L (x g) (ζ g) (y g) * k g =
        L.z (ζ g) * (L.n (Multiplicative.ofAdd (x g)) * L.a (y g) * k g) := by
      dsimp [torusIndAux_borelElem]
      calc
        (L.n (Multiplicative.ofAdd (x g)) * L.z (ζ g) * L.a (y g)) * k g =
            (L.n (Multiplicative.ofAdd (x g)) * L.z (ζ g)) * (L.a (y g) * k g) := by group
        _ = (L.z (ζ g) * L.n (Multiplicative.ofAdd (x g))) * (L.a (y g) * k g) := by
              rw [← L.z_central (ζ g)]
        _ = L.z (ζ g) * (L.n (Multiplicative.ofAdd (x g)) * L.a (y g) * k g) := by group
    calc
      f g = f (torusIndAux_borelElem L (x g) (ζ g) (y g) * k g) :=
        congrArg f (heq g)
      _ = f (L.z (ζ g) * (L.n (Multiplicative.ofAdd (x g)) * L.a (y g) * k g)) := by rw [horder]
      _ = ((ζ g : ℂˣ) : ℂ) • f (L.n (Multiplicative.ofAdd (x g)) * L.a (y g) * k g) :=
            hf.2.1 (ζ g) _
      _ = ((ζ g : ℂˣ) : ℂ) •
            (((absFin v (y g : v.adicCompletion F) : ℂ) ^ ((1 : ℂ) / 2 + s)) •
              T.σa (y g) (f (k g))) := by rw [hf.1 (x g) (y g) (k g)]
      _ = torusIndAux_sphericalBorelAction T s (x g) (ζ g) (y g) (f 1) := by
            have hfk : f (k g) = f 1 := by simpa using hKf 1 (k g) (hk g)
            rw [hfk]
            rfl
  refine ⟨c, funext ?_⟩
  intro g
  calc
    f g = torusIndAux_sphericalBorelAction T s (x g) (ζ g) (y g) (f 1) := hfvalue g
    _ = torusIndAux_sphericalBorelAction T s (x g) (ζ g) (y g) (c • B.e 0) := by rw [hc]
    _ = c • f0 g := by simp [f0, map_smul]

/-- **def:ind-bigcell**: the big-cell section `f(n(x) z(ζ) a(y) w n(t)) = ζ|y|^{1/2+s} σ(a(y)) φ(t)`
for a locally constant compactly supported `φ : K → V`, zero off the big cell. -/
def bigCell (L : FinLocalCover D H v) (T : TorusRep D H v) (s : ℂ)
    (φ : v.adicCompletion F → T.V) (g : L.L) : T.V :=
  if h : ∃ (x : v.adicCompletion F) (ζ : rootsOfUnity 3 ℂ) (y : (v.adicCompletion F)ˣ)
      (t : v.adicCompletion F),
      g = L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w * L.n (Multiplicative.ofAdd t)
  then ((h.choose_spec.choose : rootsOfUnity 3 ℂ) : ℂˣ) •
        ((absFin v h.choose_spec.choose_spec.choose : ℂ) ^ ((1 : ℂ) / 2 + s)) •
        T.σa h.choose_spec.choose_spec.choose (φ h.choose_spec.choose_spec.choose_spec.choose)
  else 0


end Torus

end ArtinPrimitiveRoots.A1.Theta
