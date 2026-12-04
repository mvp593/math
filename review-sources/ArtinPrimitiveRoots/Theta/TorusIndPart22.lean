import ArtinPrimitiveRoots.Theta.TorusIndPart21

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

theorem torusIndAux_bigCell_right_nbar_ind (L : FinLocalCover D H v) (T : TorusRep D H v)
    [Nontrivial T.V] (s : ℂ) (φ : v.adicCompletion F → T.V) (R M k mT : ℕ)
    (hS : tsupport φ ⊆ ball v (-(R : ℤ)))
    (hadd : ∀ t z, z ∈ ball v (k : ℤ) → φ (t + z) = φ t)
    (hR2k : 2 * R + k ≤ M) (hRmT : R + mT ≤ M) (hR1 : R + 1 ≤ M)
    (hmT : 0 < mT)
    (hsm : ∀ u : (v.adicCompletion F)ˣ,
      ((u : v.adicCompletion F) - 1) ∈ ball v (mT : ℤ) → T.σa u = LinearMap.id)
    (c : v.adicCompletion F) (hc : c ∈ ball v (M : ℤ)) :
    ∀ x ζ y t,
      bigCell L T s φ
        ((L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
          L.n (Multiplicative.ofAdd t)) * L.nbar (Multiplicative.ofAdd c)) =
      bigCell L T s φ
        (L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
          L.n (Multiplicative.ofAdd t)) := by
  classical
  intro x ζ y t
  let g₀ : L.L := L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
    L.n (Multiplicative.ofAdd t)
  let g : L.L := g₀ * L.nbar (Multiplicative.ofAdd c)
  let a₀ : v.adicCompletion F := 1 + t * c
  change bigCell L T s φ g = bigCell L T s φ g₀
  by_cases ha₀ : a₀ = 0
  · have hφt : φ t = 0 := by
      by_contra hφt
      have htS : t ∈ tsupport φ := by
        by_contra htS
        exact hφt (image_eq_zero_of_notMem_tsupport htS)
      have htBound := hS htS
      have htc := torusIndAux_ball_mul_ind htBound hc
      have htcBound : t * c ∈ ball v ((M - R : ℕ) : ℤ) := by
        have hexp : -(R : ℤ) + (M : ℤ) = ((M - R : ℕ) : ℤ) := by omega
        simpa [hexp] using htc
      have hR1' : (1 : ℤ) ≤ ((M - R : ℕ) : ℤ) := by
        have hR1Nat : 1 ≤ M - R := by omega
        exact_mod_cast hR1Nat
      have htc1 : t * c ∈ ball v 1 := torusIndAux_ball_mono_ind hR1' htcBound
      have hsmall := torusIndAux_ball_one_valued_lt_one_ind htc1
      have hv := torusIndAux_valued_one_add_eq_one_ind (t * c) hsmall
      have ha : 1 + t * c = 0 := by simpa [a₀] using ha₀
      rw [ha] at hv
      simp at hv
    have htne : t ≠ 0 := by
      intro ht0
      simp [a₀, ht0] at ha₀
    let tu : (v.adicCompletion F)ˣ := Units.mk0 t htne
    let ti : v.adicCompletion F := ((tu⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)
    let u₀ : (v.adicCompletion F)ˣ := -(tu⁻¹ * tu⁻¹)
    have htc : t * c = -1 := by
      have ha : 1 + t * c = 0 := by simpa [a₀] using ha₀
      linear_combination ha
    have hcinv : c = -ti := by
      calc
        c = ti * t * c := by
          have hmul : ti * t = 1 := by
            dsimp [ti, tu]
            exact inv_mul_cancel₀ htne
          calc
            c = 1 * c := by simp
            _ = (ti * t) * c := by rw [hmul]
            _ = _ := by ring
        _ = ti * (-1) := by rw [show ti * t * c = ti * (t * c) by ring, htc]
        _ = -ti := by ring
    have hLift : L.w * L.n (Multiplicative.ofAdd t) =
        L.n (Multiplicative.ofAdd ti) * L.a u₀ * L.nbar (Multiplicative.ofAdd ti) := by
      simpa [tu, ti, u₀, Units.val_inv_eq_inv_val] using L.lift_wn tu
    have hsum : ti + c = 0 := by rw [hcinv]; simp [ti]
    have hbar : L.nbar (Multiplicative.ofAdd ti) *
        L.nbar (Multiplicative.ofAdd c) = 1 := by
      calc
        _ = L.nbar (Multiplicative.ofAdd ti * Multiplicative.ofAdd c) := by rw [← map_mul]
        _ = L.nbar (Multiplicative.ofAdd (ti + c)) := by simp
        _ = L.nbar (Multiplicative.ofAdd 0) := by rw [hsum]
        _ = 1 := by simp
    have htail : L.w * L.n (Multiplicative.ofAdd t) *
        L.nbar (Multiplicative.ofAdd c) =
        L.n (Multiplicative.ofAdd ti) * L.a u₀ := by
      calc
        _ = (L.w * L.n (Multiplicative.ofAdd t)) *
            L.nbar (Multiplicative.ofAdd c) := rfl
        _ = (L.n (Multiplicative.ofAdd ti) * L.a u₀ *
            L.nbar (Multiplicative.ofAdd ti)) * L.nbar (Multiplicative.ofAdd c) := by rw [hLift]
        _ = L.n (Multiplicative.ofAdd ti) * L.a u₀ *
            (L.nbar (Multiplicative.ofAdd ti) * L.nbar (Multiplicative.ofAdd c)) := by group
        _ = _ := by rw [hbar]; simp
    have htailB : L.n (Multiplicative.ofAdd ti) * L.a u₀ = torusIndAux_borelElem L ti 1 u₀ := by
      simp [torusIndAux_borelElem]
    have hprod : g = torusIndAux_borelElem L (x + ti * (y : v.adicCompletion F))
        (ζ * muThree D (H.hilb v y u₀)) (y * u₀) := by
      dsimp [g, g₀]
      calc
        _ = torusIndAux_borelElem L x ζ y * (L.w * L.n (Multiplicative.ofAdd t) *
            L.nbar (Multiplicative.ofAdd c)) := by dsimp [torusIndAux_borelElem]; group
        _ = torusIndAux_borelElem L x ζ y * torusIndAux_borelElem L ti 1 u₀ := by rw [← htailB, htail]
        _ = _ := by simpa using (torusIndAux_borelElem_mul L x ti ζ 1 y u₀)
    rw [hprod, torusIndAux_bigCell_borel_zero_ind]
    rw [torusIndAux_bigCell_eval_decomp L T s φ g₀ x ζ y t rfl]
    simp [hφt]
  · let A : (v.adicCompletion F)ˣ := Units.mk0 a₀ ha₀
    have hAval : (A : v.adicCompletion F) = a₀ := rfl
    let G : GL (Fin 2) (v.adicCompletion F) :=
      torusIndAux_bigCellMatrix (F := F) x y t * lowerM (v.adicCompletion F) c
    have hz : ∀ η : rootsOfUnity 3 ℂ, L.pr (L.z η) = 1 := by
      intro η
      have hker : L.z η ∈ L.pr.ker := by
        rw [L.pr_ker]
        exact ⟨η, rfl⟩
      exact MonoidHom.mem_ker.mp hker
    have hprG : L.pr g = QuotientGroup.mk (G : GL (Fin 2) (v.adicCompletion F)) := by
      dsimp [g, g₀, G]
      simp [torusIndAux_bigCellMatrix, map_mul, L.pr_n, L.pr_a, L.pr_w, L.pr_nbar, hz, mul_assoc]
    rcases torusIndAux_bigCell_bruhat_cover L g with hsmall | hbig
    · obtain ⟨x', ζ', y', hsmallEq⟩ := hsmall
      have hpsmall : L.pr g = QuotientGroup.mk
          (upperM (v.adicCompletion F) x' * diagM (v.adicCompletion F) y') := by
        rw [hsmallEq]
        simp [torusIndAux_borelElem, map_mul, L.pr_n, L.pr_a, hz]
      have hclass : (QuotientGroup.mk G : PGL2 (v.adicCompletion F)) =
          QuotientGroup.mk (upperM (v.adicCompletion F) x' * diagM (v.adicCompletion F) y') :=
        hprG.symm.trans hpsmall
      have hG10 : (G : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 1 0 ≠ 0 := by
        have hto : ((G : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 1 0).toCompletion =
            (A : v.adicCompletion F).toCompletion := by
          calc
            ((G : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 1 0).toCompletion =
                (1 + t * c).toCompletion := by
                  simp [G, torusIndAux_bigCellMatrix, upperM, diagM, weylM, lowerM, Matrix.mul_apply,
                    Fin.sum_univ_two, torusIndAux_adicCompletion_toCompletion_add_ind,
                    torusIndAux_adicCompletion_toCompletion_mul_ind]
            _ = (A : v.adicCompletion F).toCompletion :=
              congrArg (fun z : v.adicCompletion F => z.toCompletion) hAval.symm
        intro hzero
        have hzto : ((G : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 1 0).toCompletion = 0 := by
          rw [hzero]
          simp
        have hAt : (A : v.adicCompletion F).toCompletion = 0 := hto.symm.trans hzto
        have hA0 : (A : v.adicCompletion F) = 0 :=
          (HeightOneSpectrum.adicCompletion.equiv F v).injective hAt
        exact A.ne_zero hA0
      exact (torusIndAux_gl2_class_not_borel_of_lowerleft_ne G hG10 x' y' hclass).elim
    · obtain ⟨x', ζ', y', t', hbigEq⟩ := hbig
      have hprBig : L.pr g = QuotientGroup.mk (torusIndAux_bigCellMatrix (F := F) x' y' t') := by
        have h := congrArg L.pr hbigEq
        simpa [torusIndAux_bigCellMatrix, map_mul, L.pr_n, L.pr_a, L.pr_w, hz, mul_assoc] using h
      have hclassBig : (QuotientGroup.mk G : PGL2 (v.adicCompletion F)) =
          QuotientGroup.mk (torusIndAux_bigCellMatrix (F := F) x' y' t') := hprG.symm.trans hprBig
      have hclassCoord := torusIndAux_bigCell_right_nbar_projective_ind x y t c A hAval
      let x₀ := x + (y : v.adicCompletion F) * (c / (A : v.adicCompletion F))
      let y₀ := y * (A⁻¹ * A⁻¹)
      let t₀ := t / (A : v.adicCompletion F)
      let cand : L.L := L.n (Multiplicative.ofAdd x₀) * L.a y₀ * L.w *
        L.n (Multiplicative.ofAdd t₀)
      have hprCand : L.pr cand = QuotientGroup.mk (torusIndAux_bigCellMatrix (F := F) x₀ y₀ t₀) := by
        simp [cand, torusIndAux_bigCellMatrix, map_mul, L.pr_n, L.pr_a, L.pr_w]
      have hpLift : L.pr g = L.pr cand :=
        hprG.trans (hclassCoord.trans hprCand.symm)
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
      by_cases hφt : φ t ≠ 0
      · have htS : t ∈ tsupport φ := by
          by_contra htS
          exact hφt (image_eq_zero_of_notMem_tsupport htS)
        exact torusIndAux_bigCell_right_nbar_nonzero L T s φ R M k mT hS hadd hR2k hRmT hR1 hmT hsm
          c hc x ζ y t A hAval t₀ (by rfl) (Or.inl htS)
      · by_cases ht0 : φ t₀ ≠ 0
        · have ht0S : t₀ ∈ tsupport φ := by
            by_contra hnot
            exact ht0 (image_eq_zero_of_notMem_tsupport hnot)
          exact torusIndAux_bigCell_right_nbar_nonzero L T s φ R M k mT hS hadd hR2k hRmT hR1 hmT hsm
            c hc x ζ y t A hAval t₀ (by rfl) (Or.inr ht0S)
        · rw [torusIndAux_bigCell_eval_decomp L T s φ g x' ζ' y' t' hbigEq,
            torusIndAux_bigCell_eval_decomp L T s φ g₀ x ζ y t rfl]
          have hφt0 : φ t = 0 := not_ne_iff.mp hφt
          have hφt'0 : φ t₀ = 0 := not_ne_iff.mp ht0
          simpa [htcoord, hφt0, hφt'0]

theorem torusIndAux_borel_right_nbar_projective_ind
    (x : v.adicCompletion F) (y : (v.adicCompletion F)ˣ)
    (c : v.adicCompletion F) (C : (v.adicCompletion F)ˣ)
    (hC : (C : v.adicCompletion F) = c) :
    (QuotientGroup.mk (upperM (v.adicCompletion F) x * diagM (v.adicCompletion F) y *
      lowerM (v.adicCompletion F) c) : PGL2 (v.adicCompletion F)) =
    QuotientGroup.mk (torusIndAux_bigCellMatrix (F := F)
      (x + (y : v.adicCompletion F) * (C⁻¹ : v.adicCompletion F))
      (-(y * (C⁻¹ * C⁻¹))) (C⁻¹ : v.adicCompletion F)) := by
  let K := v.adicCompletion F
  let G : GL (Fin 2) K := upperM K x * diagM K y * lowerM K c
  let xp : K := x + (y : K) * (C⁻¹ : K)
  let yp : Kˣ := -(y * (C⁻¹ * C⁻¹))
  let tp : K := (C⁻¹ : K)
  have hCto : (C : K).toCompletion = c.toCompletion :=
    congrArg (fun z : K => z.toCompletion) hC
  have hCinvTo : ((C⁻¹ : Kˣ) : K).toCompletion = (c.toCompletion)⁻¹ := by
    rw [torusIndAux_adicCompletion_toCompletion_unitInv_ind, hCto]
  have hcne : c ≠ 0 := by rw [← hC]; exact C.ne_zero
  have hcneTo : c.toCompletion ≠ 0 :=
    (map_ne_zero (HeightOneSpectrum.adicCompletion.equiv F v)).2 hcne
  have hmat : G * Matrix.GeneralLinearGroup.scalar (Fin 2) C⁻¹ =
      torusIndAux_bigCellMatrix (F := F) xp yp tp := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [G, xp, yp, tp, torusIndAux_bigCellMatrix, upperM, diagM, weylM, lowerM,
        Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two,
        Units.val_inv_eq_inv_val, torusIndAux_adicCompletion_toCompletion_add_ind,
        torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind,
        torusIndAux_adicCompletion_toCompletion_unitInv_ind, torusIndAux_adicCompletion_toCompletion_unitMul_ind,
        hC, hCto, hCinvTo]
      rw [torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_add_ind,
        torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind]
      rw [torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind]
      field_simp [hcneTo]
      ring_nf
    · simp [G, xp, yp, tp, torusIndAux_bigCellMatrix, upperM, diagM, weylM, lowerM,
        Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two,
        Units.val_inv_eq_inv_val, torusIndAux_adicCompletion_toCompletion_add_ind,
        torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind,
        torusIndAux_adicCompletion_toCompletion_unitInv_ind, torusIndAux_adicCompletion_toCompletion_unitMul_ind,
        hC, hCto, hCinvTo]
      have hleft : (x * c⁻¹).toCompletion = x.toCompletion * c.toCompletion⁻¹ := by
        rw [torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind]
      have hyc : ((y : K) * c⁻¹).toCompletion = (y : K).toCompletion * c.toCompletion⁻¹ := by
        rw [torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind]
      have hcinv : c⁻¹.toCompletion = c.toCompletion⁻¹ :=
        torusIndAux_adicCompletion_toCompletion_inv_ind c
      have hneg : (-((y : K) * (c⁻¹ * c⁻¹))).toCompletion =
          -((y : K).toCompletion * (c.toCompletion⁻¹ * c.toCompletion⁻¹)) := by
        calc
          (-((y : K) * (c⁻¹ * c⁻¹))).toCompletion =
              -(((y : K) * (c⁻¹ * c⁻¹)).toCompletion) := by
                exact map_neg (HeightOneSpectrum.adicCompletion.equiv F v) _
          _ = -((y : K).toCompletion * (c⁻¹ * c⁻¹).toCompletion) := by
                rw [torusIndAux_adicCompletion_toCompletion_mul_ind]
          _ = -((y : K).toCompletion * (c.toCompletion⁻¹ * c.toCompletion⁻¹)) := by
                simp [torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind]
      rw [hleft, hyc, hcinv, hneg]
      field_simp [hcneTo]
      ring_nf
    · simp [G, xp, yp, tp, torusIndAux_bigCellMatrix, upperM, diagM, weylM, lowerM,
        Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two,
        Units.val_inv_eq_inv_val, torusIndAux_adicCompletion_toCompletion_add_ind,
        torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_unitInv_ind,
        torusIndAux_adicCompletion_toCompletion_unitMul_ind, hC, hCto, hCinvTo] <;>
        (try rw [torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind]) <;>
        field_simp [hcneTo] <;> ring_nf
    all_goals
      simp [G, xp, yp, tp, torusIndAux_bigCellMatrix, upperM, diagM, weylM, lowerM,
        Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two,
        Units.val_inv_eq_inv_val, torusIndAux_adicCompletion_toCompletion_add_ind,
        torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind,
        torusIndAux_adicCompletion_toCompletion_unitInv_ind, torusIndAux_adicCompletion_toCompletion_unitMul_ind,
        hC, hCto, hCinvTo] <;>
        (try simp only [torusIndAux_adicCompletion_toCompletion_mul_ind, torusIndAux_adicCompletion_toCompletion_inv_ind,
          map_neg]) <;>
        (try rw [torusIndAux_adicCompletion_toCompletion_inv_ind]) <;>
        field_simp [hcneTo] <;> ring_nf
  apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨C⁻¹, ?_⟩
  simpa [G, xp, yp, tp] using hmat


end Torus

end ArtinPrimitiveRoots.A1.Theta
