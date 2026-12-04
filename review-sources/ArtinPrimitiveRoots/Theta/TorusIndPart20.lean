import ArtinPrimitiveRoots.Theta.TorusIndPart19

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

theorem torusIndAux_unit_val_one_of_near_one_ind (N : ℕ) (hN : 1 ≤ N)
    (u : (v.adicCompletion F)ˣ)
    (hu : ((u : v.adicCompletion F) - 1) ∈ ball v N) :
    Valued.v (u : v.adicCompletion F) = 1 := by
  have hu1 : ((u : v.adicCompletion F) - 1) ∈ ball v 1 :=
    torusIndAux_ball_mono_ind (by exact_mod_cast hN) hu
  have hsmall := torusIndAux_ball_one_valued_lt_one_ind hu1
  have hone := torusIndAux_valued_one_add_eq_one_ind ((u : v.adicCompletion F) - 1) hsmall
  calc
    Valued.v (u : v.adicCompletion F) =
        Valued.v (1 + ((u : v.adicCompletion F) - 1)) := by congr 1 <;> ring
    _ = 1 := hone

theorem torusIndAux_isLocUnit_of_valued_one_ind (u : (v.adicCompletion F)ˣ)
    (hu : Valued.v (u : v.adicCompletion F) = 1) : IsLocUnit v u := by
  have huInv : Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    simpa [hu]
  constructor
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hu]
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers, huInv]

theorem torusIndAux_bigCell_phi_mul_unit_invariant
    (T : TorusRep D H v) (φ : v.adicCompletion F → T.V) (R M k : ℕ)
    (hS : tsupport φ ⊆ ball v (-(R : ℤ)))
    (hadd : ∀ t u, u ∈ ball v (k : ℤ) → φ (t + u) = φ t)
    (hRM : R + k ≤ M) (u : (v.adicCompletion F)ˣ)
    (huVal : Valued.v (u : v.adicCompletion F) = 1)
    (hu : ((u : v.adicCompletion F) - 1) ∈ ball v (M : ℤ)) :
    ∀ t, φ (t * (u : v.adicCompletion F)) = φ t := by
  classical
  intro t
  let S : Set (v.adicCompletion F) := tsupport φ
  have huInvBall : ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈ ball v 0 := by
    change Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ≤ WithZero.exp 0
    have hInvVal : Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
      simpa [huVal]
    rw [hInvVal]
    simp
  have hshift (ht : t ∈ ball v (-(R : ℤ))) :
      t * (u : v.adicCompletion F) - t ∈ ball v (k : ℤ) := by
    have hprod : t * ((u : v.adicCompletion F) - 1) ∈ ball v ((-(R : ℤ)) + (M : ℤ)) :=
      torusIndAux_ball_mul_ind ht hu
    have hprod' : t * ((u : v.adicCompletion F) - 1) ∈ ball v (k : ℤ) :=
      torusIndAux_ball_mono_ind (by omega) hprod
    have heq : t * (u : v.adicCompletion F) - t =
        t * ((u : v.adicCompletion F) - 1) := by ring
    simpa [heq] using hprod'
  have htranslate (ht : t ∈ ball v (-(R : ℤ))) :
      φ (t * (u : v.adicCompletion F)) = φ t := by
    have h := hadd t (t * (u : v.adicCompletion F) - t) (hshift ht)
    simpa [add_sub_cancel] using h
  by_cases ht : t ∈ S
  · exact htranslate (hS ht)
  · by_cases htu : t * (u : v.adicCompletion F) ∈ S
    · have htBound : t ∈ ball v (-(R : ℤ)) := by
        have hmul := torusIndAux_ball_mul_ind (hS htu) huInvBall
        have heq : (t * (u : v.adicCompletion F)) *
            ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = t := by
          simp [mul_assoc]
        simpa [heq] using hmul
      exact htranslate htBound
    · have hzero : φ t = 0 := image_eq_zero_of_notMem_tsupport ht
      have hzero' : φ (t * (u : v.adicCompletion F)) = 0 :=
        image_eq_zero_of_notMem_tsupport htu
      simp [hzero, hzero']

theorem torusIndAux_bigCell_right_n_ind (L : FinLocalCover D H v) (T : TorusRep D H v)
    (s : ℂ) (φ : v.adicCompletion F → T.V) (k : ℕ)
    (hadd : ∀ t u, u ∈ ball v (k : ℤ) → φ (t + u) = φ t)
    (b : v.adicCompletion F) (hb : b ∈ ball v (k : ℤ)) (g : L.L) :
    bigCell L T s φ (g * L.n (Multiplicative.ofAdd b)) = bigCell L T s φ g := by
  classical
  rcases torusIndAux_bigCell_bruhat_cover L g with hsmall | hbig
  · obtain ⟨x, ζ, y, rfl⟩ := hsmall
    have hmove : L.a y * L.n (Multiplicative.ofAdd b) =
      L.n (Multiplicative.ofAdd ((b : v.adicCompletion F) * y)) * L.a y := by
      simpa [Units.val_inv_eq_inv_val] using
        (L.lift_na ((b : v.adicCompletion F) * y) y).symm
    have hnn : L.n (Multiplicative.ofAdd x) *
        L.n (Multiplicative.ofAdd ((b : v.adicCompletion F) * y)) =
        L.n (Multiplicative.ofAdd (x + (b : v.adicCompletion F) * y)) := by
      rw [← map_mul]
      simp
    have hprod : torusIndAux_borelElem L x ζ y * L.n (Multiplicative.ofAdd b) =
        torusIndAux_borelElem L (x + (b : v.adicCompletion F) * y) ζ y := by
      dsimp [torusIndAux_borelElem]
      calc
        _ = L.n (Multiplicative.ofAdd x) * L.z ζ *
            (L.a y * L.n (Multiplicative.ofAdd b)) := by group
        _ = L.n (Multiplicative.ofAdd x) * L.z ζ *
            (L.n (Multiplicative.ofAdd ((b : v.adicCompletion F) * y)) * L.a y) := by
              rw [hmove]
        _ = L.n (Multiplicative.ofAdd x) *
            (L.z ζ * L.n (Multiplicative.ofAdd ((b : v.adicCompletion F) * y))) * L.a y := by
              group
        _ = L.n (Multiplicative.ofAdd x) *
            (L.n (Multiplicative.ofAdd ((b : v.adicCompletion F) * y)) * L.z ζ) * L.a y := by
              rw [L.z_central ζ (L.n (Multiplicative.ofAdd ((b : v.adicCompletion F) * y)))]
        _ = (L.n (Multiplicative.ofAdd x) *
            L.n (Multiplicative.ofAdd ((b : v.adicCompletion F) * y))) * L.z ζ * L.a y := by
              group
        _ = _ := by
          have harg : Multiplicative.ofAdd x *
              Multiplicative.ofAdd ((b : v.adicCompletion F) * y) =
              Multiplicative.ofAdd (x + (b : v.adicCompletion F) * y) := by simp
          exact congrArg (fun q : L.L => q * L.z ζ * L.a y)
            (hnn.trans (congrArg L.n harg.symm))
    have hzeroB (x' : v.adicCompletion F) :
        bigCell L T s φ (torusIndAux_borelElem L x' ζ y) = 0 := by
      classical
      unfold bigCell
      split_ifs with h
      · let x₀ := h.choose
        let ζ₀ := h.choose_spec.choose
        let y₀ := h.choose_spec.choose_spec.choose
        let t₀ := h.choose_spec.choose_spec.choose_spec.choose
        have hdecomp := h.choose_spec.choose_spec.choose_spec.choose_spec
        exact (torusIndAux_bigcell_ne_borel L x₀ x' ζ₀ ζ y₀ y t₀ hdecomp.symm).elim
      · rfl
    have h0 := hzeroB x
    have h1 : bigCell L T s φ
        (torusIndAux_borelElem L (x + (b : v.adicCompletion F) * y) ζ y) = 0 := hzeroB _
    rw [hprod, h0, h1]
  · obtain ⟨x, ζ, y, t, rfl⟩ := hbig
    have htn : L.n (Multiplicative.ofAdd t) * L.n (Multiplicative.ofAdd b) =
        L.n (Multiplicative.ofAdd (t + b)) := by
      rw [← map_mul]
      simp
    have hprod :
        (L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
          L.n (Multiplicative.ofAdd t)) * L.n (Multiplicative.ofAdd b) =
        L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
          L.n (Multiplicative.ofAdd (t + b)) := by
      rw [show (L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
          L.n (Multiplicative.ofAdd t)) * L.n (Multiplicative.ofAdd b) =
          L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
            (L.n (Multiplicative.ofAdd t) * L.n (Multiplicative.ofAdd b)) by group]
      rw [htn]
    rw [hprod]
    rw [torusIndAux_bigCell_eval_decomp L T s φ _ x ζ y (t + b) rfl]
    rw [torusIndAux_bigCell_eval_decomp L T s φ _ x ζ y t rfl]
    rw [hadd t b hb]

theorem torusIndAux_torus_sigma_inv_square_of_id_ind
    (T : TorusRep D H v) [Nontrivial T.V] (u : (v.adicCompletion F)ˣ)
    (hu : T.σa u = LinearMap.id) :
    T.σa u⁻¹ = LinearMap.id ∧
      T.σa (u⁻¹ * u⁻¹) = LinearMap.id := by
  have hself := torusIndAux_muThree_hilb_self_one_ind (D := D) (H := H) (v := v) u
  have hmu : muThree D (H.hilb v u u⁻¹) = 1 := by
    rw [torusIndAux_muThree_hilb_inv_right_ind, hself]
    simp
  have hmul := T.σa_mul u u⁻¹
  have hinv : T.σa u⁻¹ = LinearMap.id := by
    simpa [hu, T.σa_one, hmu] using hmul
  have hselfInv := torusIndAux_muThree_hilb_self_one_ind (D := D) (H := H) (v := v) u⁻¹
  have hmul' := T.σa_mul u⁻¹ u⁻¹
  have hinvSq : T.σa (u⁻¹ * u⁻¹) = LinearMap.id := by
    simpa [hinv, T.σa_one, hselfInv] using hmul'.symm
  exact ⟨hinv, hinvSq⟩

theorem torusIndAux_unit_inv_sub_one_mem_ball_ind (N : ℕ)
    (u : (v.adicCompletion F)ˣ) (huVal : Valued.v (u : v.adicCompletion F) = 1)
    (hu : ((u : v.adicCompletion F) - 1) ∈ ball v (N : ℤ)) :
    ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) - 1 ∈ ball v (N : ℤ) := by
  have huInvVal : Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    simpa [huVal]
  have huInvBall : ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈ ball v 0 := by
    change Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ≤ WithZero.exp 0
    rw [huInvVal]
    simp
  have hprod : ((u : v.adicCompletion F) - 1) *
      ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈ ball v (N : ℤ) := by
    have h := torusIndAux_ball_mul_ind hu huInvBall
    simpa using h
  have hneg : -(((u : v.adicCompletion F) - 1) *
      ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) ∈ ball v (N : ℤ) :=
    torusIndAux_ball_neg_ind hprod
  have heq : ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) - 1 =
      -(((u : v.adicCompletion F) - 1) *
        ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) := by
    have hmul : ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
        (u : v.adicCompletion F) = 1 := by simp
    calc
      _ = ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) -
          ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
            (u : v.adicCompletion F) := by rw [hmul]
      _ = _ := by ring
  rw [heq]
  exact hneg

theorem torusIndAux_bigCell_right_a_ind (L : FinLocalCover D H v) (T : TorusRep D H v)
    [Nontrivial T.V] (s : ℂ) (φ : v.adicCompletion F → T.V) (R M k : ℕ)
    (hS : tsupport φ ⊆ ball v (-(R : ℤ)))
    (hadd : ∀ t z, z ∈ ball v (k : ℤ) → φ (t + z) = φ t)
    (hRM : R + k ≤ M) (hM1 : 1 ≤ M) (u : (v.adicCompletion F)ˣ)
    (hu : ((u : v.adicCompletion F) - 1) ∈ ball v (M : ℤ))
    (hσ : T.σa u = LinearMap.id) (hσinv : T.σa u⁻¹ = LinearMap.id)
    (huLoc : IsLocUnit v u) :
    ∀ g, bigCell L T s φ (g * L.a u) = bigCell L T s φ g := by
  classical
  have huVal := torusIndAux_unit_val_one_of_near_one_ind M hM1 u hu
  have hInvVal : Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    simpa [huVal]
  have hInvNear := torusIndAux_unit_inv_sub_one_mem_ball_ind M u huVal hu
  have huInvLoc : IsLocUnit v u⁻¹ := by
    constructor
    · exact huLoc.2
    · simpa using huLoc.1
  have hphiMul := torusIndAux_bigCell_phi_mul_unit_invariant T φ R M k hS hadd hRM u⁻¹
    hInvVal hInvNear
  have hphaseInv (y : (v.adicCompletion F)ˣ) :
      muThree D (H.hilb v y u⁻¹) = 1 :=
    torusIndAux_muThree_hilb_one_of_sigmaa_id T y u⁻¹ hσinv
  have hphaseU (y : (v.adicCompletion F)ˣ) :
      muThree D (H.hilb v y u) = 1 :=
    torusIndAux_muThree_hilb_one_of_sigmaa_id T y u hσ
  have hact (y : (v.adicCompletion F)ˣ) : T.σa (y * u⁻¹) = T.σa y := by
    have hmul := T.σa_mul y u⁻¹
    rw [hσinv] at hmul
    have hmul' : T.σa y =
        ((muThree D (H.hilb v y u⁻¹) : ℂˣ) : ℂ) • T.σa (y * u⁻¹) := by
      simpa [LinearMap.comp_id] using hmul
    simpa [hphaseInv] using hmul'.symm
  have habs (y : (v.adicCompletion F)ˣ) :
      absFin v (y * u⁻¹ : (v.adicCompletion F)ˣ) = absFin v y := by
    have h := torusIndAux_absFin_mul_ind v y u⁻¹
    have h' : absFin v (((y * u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) =
        absFin v (y : v.adicCompletion F) *
          absFin v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) := by
      simpa using h
    have hInvAbs : absFin v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 :=
      torusIndAux_absFin_one_of_locUnit u⁻¹ huInvLoc
    rw [h', hInvAbs]
    simp
  intro g
  rcases torusIndAux_bigCell_bruhat_cover L g with hsmall | hbig
  · obtain ⟨x, ζ, y, rfl⟩ := hsmall
    have hprodB : torusIndAux_borelElem L x ζ y * L.a u =
        torusIndAux_borelElem L x ζ (y * u) := by
      have h0 : torusIndAux_borelElem L 0 1 u = L.a u := by simp [torusIndAux_borelElem, L.a_one]
      calc
        _ = torusIndAux_borelElem L x ζ y * torusIndAux_borelElem L 0 1 u := by rw [h0]
        _ = torusIndAux_borelElem L (x + 0 * (y : v.adicCompletion F))
            (ζ * 1 * muThree D (H.hilb v y u)) (y * u) :=
          torusIndAux_borelElem_mul L x 0 ζ 1 y u
        _ = torusIndAux_borelElem L x ζ (y * u) := by simp [hphaseU]
    have hzeroB (x' : v.adicCompletion F) (ζ' : rootsOfUnity 3 ℂ)
        (y' : (v.adicCompletion F)ˣ) :
        bigCell L T s φ (torusIndAux_borelElem L x' ζ' y') = 0 := by
      unfold bigCell
      split_ifs with h
      · let x₀ := h.choose
        let ζ₀ := h.choose_spec.choose
        let y₀ := h.choose_spec.choose_spec.choose
        let t₀ := h.choose_spec.choose_spec.choose_spec.choose
        have hdecomp := h.choose_spec.choose_spec.choose_spec.choose_spec
        exact (torusIndAux_bigcell_ne_borel L x₀ x' ζ₀ ζ' y₀ y' t₀ hdecomp.symm).elim
      · rfl
    rw [hprodB, hzeroB x ζ (y * u), hzeroB x ζ y]
  · obtain ⟨x, ζ, y, t, rfl⟩ := hbig
    have hna : L.n (Multiplicative.ofAdd t) * L.a u =
        L.a u * L.n (Multiplicative.ofAdd (t / u)) := by
      simpa [div_eq_mul_inv] using L.lift_na t u
    have hwa : L.w * L.a u = L.a u⁻¹ * L.w := by
      calc
        L.w * L.a u = (L.w * L.a u * L.w⁻¹) * L.w := by group
        _ = L.a u⁻¹ * L.w := by rw [L.lift_wa]
    have hmulTor : L.a y * L.a u⁻¹ = L.a (y * u⁻¹) := by
      have h := L.a_mul y u⁻¹
      rw [hphaseInv y] at h
      simpa using h
    have hprod :
        (L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
          L.n (Multiplicative.ofAdd t)) * L.a u =
        L.n (Multiplicative.ofAdd x) * L.z ζ * L.a (y * u⁻¹) * L.w *
          L.n (Multiplicative.ofAdd (t / u)) := by
      calc
        _ = L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
              (L.n (Multiplicative.ofAdd t) * L.a u) := by group
        _ = L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
              (L.a u * L.n (Multiplicative.ofAdd (t / u))) := by rw [hna]
        _ = L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y *
              (L.w * L.a u) * L.n (Multiplicative.ofAdd (t / u)) := by group
        _ = L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y *
              (L.a u⁻¹ * L.w) * L.n (Multiplicative.ofAdd (t / u)) := by rw [hwa]
        _ = L.n (Multiplicative.ofAdd x) * L.z ζ *
              (L.a y * L.a u⁻¹) * L.w * L.n (Multiplicative.ofAdd (t / u)) := by group
        _ = _ := by rw [hmulTor]
    rw [hprod]
    rw [torusIndAux_bigCell_eval_decomp L T s φ _ x ζ (y * u⁻¹) (t / u) rfl]
    rw [torusIndAux_bigCell_eval_decomp L T s φ _ x ζ y t rfl]
    rw [habs y, hact y]
    have hphi : φ (t / u) = φ t := by simpa [div_eq_mul_inv] using hphiMul t
    rw [hphi]


end Torus

end ArtinPrimitiveRoots.A1.Theta
