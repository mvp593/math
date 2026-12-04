import ArtinPrimitiveRoots.Theta.TorusIndPart22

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

theorem torusIndAux_bigCell_right_nbar_small_ind (L : FinLocalCover D H v)
    (T : TorusRep D H v) (s : ℂ) (φ : v.adicCompletion F → T.V)
    (R M : ℕ) (hS : tsupport φ ⊆ ball v (-(R : ℤ)))
    (hR1 : R + 1 ≤ M) (c : v.adicCompletion F) (hc : c ∈ ball v (M : ℤ))
    (x : v.adicCompletion F) (ζ : rootsOfUnity 3 ℂ) (y : (v.adicCompletion F)ˣ) :
    bigCell L T s φ (torusIndAux_borelElem L x ζ y * L.nbar (Multiplicative.ofAdd c)) =
      bigCell L T s φ (torusIndAux_borelElem L x ζ y) := by
  classical
  have hbase : bigCell L T s φ (torusIndAux_borelElem L x ζ y) = 0 := by
    exact torusIndAux_bigCell_borel_zero_ind L T s φ x ζ y
  by_cases hc0 : c = 0
  · simpa [hc0, torusIndAux_borelElem] using hbase
  · let K := v.adicCompletion F
    let C : Kˣ := Units.mk0 c hc0
    have hC : (C : K) = c := rfl
    let t₀ : K := (C⁻¹ : Kˣ)
    have ht₀out : t₀ ∉ ball v (-(R : ℤ)) := by
      intro ht₀
      have hprod := torusIndAux_ball_mul_ind hc ht₀
      have hprod' : c * t₀ ∈ ball v ((M - R : ℕ) : ℤ) := by
        have hexp : (M : ℤ) + (-(R : ℤ)) = ((M - R : ℕ) : ℤ) := by omega
        simpa [hexp] using hprod
      have hprodEq : c * t₀ = 1 := by
        calc
          c * t₀ = (C : K) * ((C⁻¹ : Kˣ) : K) := by rw [hC]
          _ = 1 := by simp
      have h1ball : (1 : K) ∈ ball v ((M - R : ℕ) : ℤ) := by
        simpa [hprodEq] using hprod'
      have hR1' : (1 : ℤ) ≤ ((M - R : ℕ) : ℤ) := by
        have hR1Nat : 1 ≤ M - R := by omega
        exact_mod_cast hR1Nat
      have h1ball' : (1 : K) ∈ ball v 1 := torusIndAux_ball_mono_ind hR1' h1ball
      have hlt := torusIndAux_ball_one_valued_lt_one_ind h1ball'
      simp at hlt
    let G : GL (Fin 2) K := upperM K x * diagM K y * lowerM K c
    let g : L.L := torusIndAux_borelElem L x ζ y * L.nbar (Multiplicative.ofAdd c)
    have hz : ∀ η : rootsOfUnity 3 ℂ, L.pr (L.z η) = 1 := by
      intro η
      have hker : L.z η ∈ L.pr.ker := by
        rw [L.pr_ker]
        exact ⟨η, rfl⟩
      exact MonoidHom.mem_ker.mp hker
    have hprG : L.pr g = QuotientGroup.mk (G : GL (Fin 2) K) := by
      dsimp [g, G, torusIndAux_borelElem]
      simp [map_mul, L.pr_n, L.pr_a, L.pr_nbar, hz] <;> rfl
    have hG10 : (G : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 := by
      simpa [G, upperM, diagM, lowerM, Matrix.mul_apply, Fin.sum_univ_two] using hc0
    rcases torusIndAux_bigCell_bruhat_cover L g with hsmall | hbig
    · obtain ⟨x', ζ', y', hsmallEq⟩ := hsmall
      have hpsmall : L.pr g = QuotientGroup.mk
          (upperM K x' * diagM K y') := by
        rw [hsmallEq]
        simp [torusIndAux_borelElem, map_mul, L.pr_n, L.pr_a, hz] <;> rfl
      have hclass : (QuotientGroup.mk G : PGL2 K) =
          QuotientGroup.mk (upperM K x' * diagM K y') := hprG.symm.trans hpsmall
      exact (torusIndAux_gl2_class_not_borel_of_lowerleft_ne G hG10 x' y' hclass).elim
    · obtain ⟨x', ζ', y', t', hbigEq⟩ := hbig
      have hprBig : L.pr g = QuotientGroup.mk (torusIndAux_bigCellMatrix (F := F) x' y' t') := by
        have h := congrArg L.pr hbigEq
        simpa [torusIndAux_bigCellMatrix, map_mul, L.pr_n, L.pr_a, L.pr_w, hz, mul_assoc] using h
      have hclassBig : (QuotientGroup.mk G : PGL2 K) =
          QuotientGroup.mk (torusIndAux_bigCellMatrix (F := F) x' y' t') := hprG.symm.trans hprBig
      have hclassCoord := torusIndAux_borel_right_nbar_projective_ind x y c C hC
      let x₀ : K := x + (y : K) * (C⁻¹ : K)
      let y₀ : Kˣ := -(y * (C⁻¹ * C⁻¹))
      let cand : L.L := L.n (Multiplicative.ofAdd x₀) * L.a y₀ * L.w *
        L.n (Multiplicative.ofAdd t₀)
      have hprCand : L.pr cand = QuotientGroup.mk (torusIndAux_bigCellMatrix (F := F) x₀ y₀ t₀) := by
        simp [cand, torusIndAux_bigCellMatrix, map_mul, L.pr_n, L.pr_a, L.pr_w]
      have hpLift : L.pr g = L.pr cand := hprG.trans (hclassCoord.trans hprCand.symm)
      obtain ⟨η, hLift⟩ := torusIndAux_lift_pr_eq L g cand hpLift
      have hLiftCanon : g = L.n (Multiplicative.ofAdd x₀) * L.z η * L.a y₀ * L.w *
          L.n (Multiplicative.ofAdd t₀) := by
        calc
          g = L.z η * cand := hLift
          _ = L.n (Multiplicative.ofAdd x₀) * L.z η * L.a y₀ * L.w *
              L.n (Multiplicative.ofAdd t₀) := by
                dsimp [cand]
                calc
                  L.z η * (L.n (Multiplicative.ofAdd x₀) * L.a y₀ * L.w *
                      L.n (Multiplicative.ofAdd t₀)) =
                      (L.z η * L.n (Multiplicative.ofAdd x₀)) * L.a y₀ * L.w *
                        L.n (Multiplicative.ofAdd t₀) := by group
                  _ = (L.n (Multiplicative.ofAdd x₀) * L.z η) * L.a y₀ * L.w *
                        L.n (Multiplicative.ofAdd t₀) := by
                          rw [L.z_central η (L.n (Multiplicative.ofAdd x₀))]
                  _ = _ := by group
      have hcoords := torusIndAux_bigCell_coords_unique L x' x₀ ζ' η y' y₀ t' t₀
        (hbigEq.symm.trans hLiftCanon)
      rcases hcoords with ⟨_, _, htcoord, _⟩
      have hφt₀ : φ t₀ = 0 := image_eq_zero_of_notMem_tsupport (by
        intro ht
        exact ht₀out (hS ht))
      have hφt' : φ t' = 0 := by simpa [htcoord] using hφt₀
      have hleft : bigCell L T s φ g = 0 := by
        rw [torusIndAux_bigCell_eval_decomp L T s φ g x' ζ' y' t' hbigEq]
        simp [hφt']
      rw [hleft, hbase]

theorem torusIndAux_bigCell_right_nbar_all_ind (L : FinLocalCover D H v)
    (T : TorusRep D H v) [Nontrivial T.V] (s : ℂ)
    (φ : v.adicCompletion F → T.V) (R M k mT : ℕ)
    (hS : tsupport φ ⊆ ball v (-(R : ℤ)))
    (hadd : ∀ t z, z ∈ ball v (k : ℤ) → φ (t + z) = φ t)
    (hR2k : 2 * R + k ≤ M) (hRmT : R + mT ≤ M) (hR1 : R + 1 ≤ M)
    (hmT : 0 < mT)
    (hsm : ∀ u : (v.adicCompletion F)ˣ,
      ((u : v.adicCompletion F) - 1) ∈ ball v (mT : ℤ) → T.σa u = LinearMap.id)
    (c : v.adicCompletion F) (hc : c ∈ ball v (M : ℤ)) (g : L.L) :
    bigCell L T s φ (g * L.nbar (Multiplicative.ofAdd c)) = bigCell L T s φ g := by
  classical
  rcases torusIndAux_bigCell_bruhat_cover L g with hsmall | hbig
  · obtain ⟨x, ζ, y, rfl⟩ := hsmall
    exact torusIndAux_bigCell_right_nbar_small_ind L T s φ R M hS hR1 c hc x ζ y
  · obtain ⟨x, ζ, y, t, rfl⟩ := hbig
    exact torusIndAux_bigCell_right_nbar_ind L T s φ R M k mT hS hadd hR2k hRmT hR1 hmT hsm
      c hc x ζ y t

theorem torusIndAux_bigCell_rightKc_invariant (L : FinLocalCover D H v)
    (T : TorusRep D H v) [Nontrivial T.V] (s : ℂ)
    (φ : v.adicCompletion F → T.V) (hφ : IsLocallyConstant φ)
    (hc : HasCompactSupport φ) :
    ∃ m, L.m0 ≤ m ∧ ∀ g, ∀ k ∈ L.Kc m,
      bigCell L T s φ (g * k) = bigCell L T s φ g := by
    obtain ⟨R, hR⟩ := torusIndAux_compact_support_ball T φ hc
    obtain ⟨k, hadd⟩ := torusIndAux_bigCell_phi_add_invariant T φ hφ hc
    obtain ⟨mT, hmT, hsm⟩ := T.σa_smooth
    let N : ℕ := L.m0 + 1 + (2 * R + k) + (R + mT) + (R + 1)
    have hN : 1 ≤ N := by dsimp [N]; omega
    have hm0N : L.m0 ≤ N := by dsimp [N]; omega
    have hkN : k ≤ N := by dsimp [N]; omega
    have hR2k : 2 * R + k ≤ N := by dsimp [N]; omega
    have hRk : R + k ≤ N := by dsimp [N]; omega
    have hRmT : R + mT ≤ N := by dsimp [N]; omega
    have hR1 : R + 1 ≤ N := by dsimp [N]; omega
    let U : Set L.L := L.pr ⁻¹' (QuotientGroup.mk ''
      torusIndAux_nearIdMat (F := F) (v := v) N)
    have hchartOpen : IsOpen (QuotientGroup.mk ''
        torusIndAux_nearIdMat (F := F) (v := v) N : Set (PGL2 (v.adicCompletion F))) := by
      exact (QuotientGroup.isOpenQuotientMap_mk
        (N := Subgroup.center (GL (Fin 2) (v.adicCompletion F)))).isOpenMap _
          (torusIndAux_nearIdMat_isOpen N)
    have hUopen : IsOpen U := hchartOpen.preimage L.pr_cont
    have hUone : (1 : L.L) ∈ U := by
      change L.pr 1 ∈ QuotientGroup.mk '' torusIndAux_nearIdMat (F := F) (v := v) N
      rw [map_one]
      refine ⟨1, ?_, ?_⟩
      · simp [torusIndAux_nearIdMat, ball]
      · simp
    have hUnhds : U ∈ nhds (1 : L.L) := hUopen.mem_nhds hUone
    obtain ⟨m, hm, hsub⟩ := L.Kc_nhds U hUnhds
    let mFinal : ℕ := max m N
    have hmFinal : L.m0 ≤ mFinal := le_trans hm (le_max_left m N)
    have hmFinal_m : m ≤ mFinal := le_max_left m N
    have hNFinal : N ≤ mFinal := le_max_right m N
    refine ⟨mFinal, hmFinal, ?_⟩
    intro g k' hk'
    have hk_m : k' ∈ L.Kc m := L.Kc_anti m mFinal hm hmFinal_m hk'
    have hkU : k' ∈ U := hsub hk_m
    change L.pr k' ∈ QuotientGroup.mk '' torusIndAux_nearIdMat (F := F) (v := v) N at hkU
    obtain ⟨G, hG, hproj⟩ := hkU
    obtain ⟨b, c, u, hb, hc, hu, hclass⟩ := torusIndAux_nearIdMat_factor N hN G hG
    let q : L.L := L.n (Multiplicative.ofAdd b) * L.a u *
      L.nbar (Multiplicative.ofAdd c)
    have hnbK : L.n (Multiplicative.ofAdd b) ∈ L.Kc N := L.n_Kc N hm0N b hb
    have haK : L.a u ∈ L.Kc N := L.a_Kc N hm0N u hu
    have hbarK : L.nbar (Multiplicative.ofAdd c) ∈ L.Kc N := L.nbar_Kc N hm0N c hc
    have hqK : q ∈ L.Kc N := by
      dsimp [q]
      exact (L.Kc N).mul_mem ((L.Kc N).mul_mem hnbK haK) hbarK
    have hp : L.pr k' = L.pr q := by
      calc
        L.pr k' = QuotientGroup.mk G := hproj.symm
        _ = QuotientGroup.mk (upperM (v.adicCompletion F) b *
            diagM (v.adicCompletion F) u * lowerM (v.adicCompletion F) c) := hclass
        _ = L.pr q := by
          dsimp [q]
          simp [map_mul, L.pr_n, L.pr_a, L.pr_nbar]
    have hkN' : k' ∈ L.Kc N := L.Kc_anti N mFinal hm0N hNFinal hk'
    have hkEq : k' = q := (L.Kc_inj N hm0N) hkN' hqK hp
    have hbK : b ∈ ball v (k : ℤ) :=
      torusIndAux_ball_mono_ind (by exact_mod_cast hkN) hb
    have huVal : Valued.v (u : v.adicCompletion F) = 1 :=
      torusIndAux_unit_val_one_of_near_one_ind N hN u hu
    have huLoc : IsLocUnit v u := torusIndAux_isLocUnit_of_valued_one_ind u huVal
    have huMT : ((u : v.adicCompletion F) - 1) ∈ ball v (mT : ℤ) :=
      torusIndAux_ball_mono_ind (by exact_mod_cast (show mT ≤ N by dsimp [N]; omega)) hu
    have hσu : T.σa u = LinearMap.id := hsm u huMT
    have hσuinv : T.σa u⁻¹ = LinearMap.id :=
      (torusIndAux_torus_sigma_inv_square_of_id_ind T u hσu).1
    calc
      bigCell L T s φ (g * k') = bigCell L T s φ (g * q) := by rw [hkEq]
      _ = bigCell L T s φ
          ((g * L.n (Multiplicative.ofAdd b) * L.a u) *
            L.nbar (Multiplicative.ofAdd c)) := by dsimp [q]; group
      _ = bigCell L T s φ (g * L.n (Multiplicative.ofAdd b) * L.a u) :=
        torusIndAux_bigCell_right_nbar_all_ind L T s φ R N k mT hR hadd hR2k hRmT hR1 hmT hsm
          c hc (g * L.n (Multiplicative.ofAdd b) * L.a u)
      _ = bigCell L T s φ (g * L.n (Multiplicative.ofAdd b)) :=
        torusIndAux_bigCell_right_a_ind L T s φ R N k hR hadd hRk hN u hu hσu hσuinv huLoc
          (g * L.n (Multiplicative.ofAdd b))
      _ = bigCell L T s φ g := torusIndAux_bigCell_right_n_ind L T s φ k hadd b hbK g

/-- **ind:bigcell-section**: `bigCell φ` is a section when `φ` is locally constant with compact
support (the decomposition in the big cell is unique). -/
theorem bigCell_isSection (L : FinLocalCover D H v) (T : TorusRep D H v) (s : ℂ)
    (φ : v.adicCompletion F → T.V) (hφ : IsLocallyConstant φ) (hc : HasCompactSupport φ) :
    IsSection L T s (bigCell L T s φ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x y g
    have h := torusIndAux_bigCell_leftBorel L T s φ x 1 y g
    simpa [torusIndAux_borelElem, torusIndAux_sphericalBorelAction] using h
  · intro ζ g
    have hb : torusIndAux_borelElem L 0 ζ 1 = L.z ζ := by
      simp [torusIndAux_borelElem, L.a_one]
    calc
      bigCell L T s φ (L.z ζ * g) =
          bigCell L T s φ (torusIndAux_borelElem L 0 ζ 1 * g) := by rw [← hb]
      _ = torusIndAux_sphericalBorelAction T s 0 ζ 1 (bigCell L T s φ g) :=
        torusIndAux_bigCell_leftBorel L T s φ 0 ζ 1 g
      _ = ((ζ : ℂˣ) : ℂ) • bigCell L T s φ g := by
        simp [torusIndAux_sphericalBorelAction, T.σa_one, torusIndAux_absFin_eq_norm_ind]
  · by_cases hV : Nontrivial T.V
    · letI : Nontrivial T.V := hV
      exact torusIndAux_bigCell_rightKc_invariant L T s φ hφ hc
    · letI : Subsingleton T.V := not_nontrivial_iff_subsingleton.mp hV
      refine ⟨L.m0, le_rfl, ?_⟩
      intro g k hk
      exact Subsingleton.elim _ _

/-- **ind:bigcell-apply**: the value of a big-cell section on the big cell (uniqueness of the
decomposition `n(x) z(ζ) a(y) w n(t)`), and its vanishing on the small cell `B̃`. -/
theorem bigCell_apply (L : FinLocalCover D H v) (T : TorusRep D H v) (s : ℂ)
    (φ : v.adicCompletion F → T.V) (x : v.adicCompletion F) (ζ : rootsOfUnity 3 ℂ)
    (y : (v.adicCompletion F)ˣ) (t : v.adicCompletion F) :
    bigCell L T s φ (L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w * L.n (Multiplicative.ofAdd t)) =
      ((ζ : ℂˣ) : ℂ) • ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 + s)) • T.σa y (φ t) := by
  exact torusIndAux_bigCell_eval_decomp L T s φ _ x ζ y t rfl

theorem bigCell_borel (L : FinLocalCover D H v) (T : TorusRep D H v) (s : ℂ)
    (φ : v.adicCompletion F → T.V) (x : v.adicCompletion F) (ζ : rootsOfUnity 3 ℂ)
    (y : (v.adicCompletion F)ˣ) :
    bigCell L T s φ (L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y) = 0 := by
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

end Torus

end ArtinPrimitiveRoots.A1.Theta
