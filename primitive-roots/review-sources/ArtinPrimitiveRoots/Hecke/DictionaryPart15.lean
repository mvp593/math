import ArtinPrimitiveRoots.Hecke.DictionaryPart14

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]

/-! ## §3 Uniqueness and primitive characters -/

/-- **DICT-3.** Idelic characters agreeing (and unramified) at all primes outside a finite set are
equal (weak approximation and continuity).  Consumer: A2 `zf:row-conductor-family` (the `ω_u` are
pairwise distinct, transported from A1 `kummer_eq_iff`), `lem:conductor-sieve`. -/
theorem heckeChar_eq_of_primeValue (χ χ' : HeckeChar F) (T : Finset (FinPlace F))
    (h : ∀ v : FinPlace F, v ∉ T →
      χ.UnramifiedAt v ∧ χ'.UnramifiedAt v ∧ χ.primeValue v = χ'.primeValue v) :
    χ = χ' := by
  classical
  let δ : HeckeChar F := χ / χ'
  have hout (v : FinPlace F) (hv : v ∉ T) : δ.loc v = 1 := by
    apply MonoidHom.ext
    intro u
    change χ.loc v u * (χ'.loc v u)⁻¹ = 1
    have hloc := heckeDictionaryAux_heckeLoc_eq_of_primeValue χ χ' v (h v hv).1 (h v hv).2.1
      (h v hv).2.2 u
    rw [hloc]
    simp
  let W := (Finset.univ : Finset (InfinitePlace F))
  let U := (∀ P : T, (P.1.adicCompletion F)ˣ) × (∀ w : W, w.1.Completionˣ)
  let R := (∀ P : T, P.1.adicCompletion F) × (∀ w : W, w.1.Completion)
  let φ : U → ℂˣ := fun z =>
    (∏ P : T, δ.loc P.1 (z.1 P)) * ∏ w : W, δ.locInf w.1 (z.2 w)
  have hφ : Continuous φ := by
    apply Continuous.mul
    · apply continuous_finsetProd
      intro P _
      exact (δ.continuous.comp
        (IdeleClassGroup.continuous_ofAdicCompletion (𝓞 F) F P.1)).comp
          ((continuous_apply P).comp continuous_fst)
    · apply continuous_finsetProd
      intro w _
      exact (δ.continuous.comp
        (IdeleClassGroup.continuous_ofCompletion (𝓞 F) F w.1)).comp
          ((continuous_apply w).comp continuous_snd)
  let ρ : NumberField.IdeleGroup (𝓞 F) F → U := fun x =>
    (fun P => Dictionary.ideleFiniteCoord P.1 x,
      fun w => Dictionary.ideleInfiniteCoordUnit w.1 x)
  have hρ : Continuous ρ := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro P
      apply Units.continuous_iff.mpr
      exact ⟨((RestrictedProduct.continuous_eval P.1).comp continuous_snd).comp
          Units.continuous_val,
        ((RestrictedProduct.continuous_eval P.1).comp continuous_snd).comp
          Units.continuous_coe_inv⟩
    · apply continuous_pi
      intro w
      apply Units.continuous_iff.mpr
      exact ⟨((continuous_apply w.1).comp continuous_fst).comp Units.continuous_val,
        ((continuous_apply w.1).comp continuous_fst).comp Units.continuous_coe_inv⟩
  let g : ContinuousMonoidHom (NumberField.IdeleGroup (𝓞 F) F) ℂˣ :=
    ⟨MonoidHom.mk' (fun x => φ (ρ x)) (fun x y => by
      simp only [φ, ρ, map_mul, Finset.prod_mul_distrib]
      ac_rfl), hφ.comp hρ⟩
  let q : NumberField.IdeleGroup (𝓞 F) F →* IdeleClassGroup (𝓞 F) F := QuotientGroup.mk' _
  let f : ContinuousMonoidHom (NumberField.IdeleGroup (𝓞 F) F) ℂˣ :=
    ⟨δ.toMonoidHom.comp q, δ.continuous.comp QuotientGroup.continuous_mk⟩
  have hfg : f = g := by
    apply ArtinPrimitiveRoots.Proofs.a1_kummer_sol.idele_hom_ext
    · intro w x
      change δ.locInf w x = φ (ρ (NumberField.IdeleGroup.ofCompletion (𝓞 F) F w x))
      dsimp only [φ, ρ]
      simp only [Dictionary.ideleFiniteCoord_ofCompletion, map_one,
        Finset.prod_const_one, one_mul]
      symm
      rw [Finset.prod_eq_single (⟨w, Finset.mem_univ w⟩ : W)]
      · rw [Dictionary.ideleInfiniteCoordUnit_ofCompletion_self]
      · intro v _ hv
        have hvw : v.1 ≠ w := fun heq => hv (Subtype.ext heq)
        rw [Dictionary.ideleInfiniteCoordUnit_ofCompletion_of_ne v.1 w hvw, map_one]
      · simp
    · intro P x
      change δ.loc P x = φ (ρ (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F P x))
      dsimp only [φ, ρ]
      simp only [Dictionary.ideleInfiniteCoordUnit_ofAdicCompletion, map_one,
        Finset.prod_const_one, mul_one]
      by_cases hPT : P ∈ T
      · symm
        rw [Finset.prod_eq_single (⟨P, hPT⟩ : T)]
        · rw [Dictionary.ideleFiniteCoord_ofAdicCompletion]
        · intro Q _ hQ
          have hQP : Q.1 ≠ P := fun heq => hQ (Subtype.ext heq)
          rw [Dictionary.ideleFiniteCoord_ofAdicCompletion_of_ne Q.1 P hQP, map_one]
        · simp
      · rw [hout P hPT, MonoidHom.one_apply]
        symm
        apply Finset.prod_eq_one
        intro Q _
        have hQP : Q.1 ≠ P := fun heq => hPT (heq ▸ Q.2)
        rw [Dictionary.ideleFiniteCoord_ofAdicCompletion_of_ne Q.1 P hQP, map_one]
  let d : F → R := fun a =>
    (fun P => algebraMap F (P.1.adicCompletion F) a,
      fun w => algebraMap F w.1.Completion a)
  have hd : DenseRange d := Dictionary.weakApproximation_denseRange T W
  let du : Fˣ → U := fun a =>
    (fun P => Units.map (algebraMap F (P.1.adicCompletion F)).toMonoidHom a,
      fun w => Units.map (algebraMap F w.1.Completion).toMonoidHom a)
  let val : U → R := fun z =>
    (fun P => (z.1 P : P.1.adicCompletion F), fun w => (z.2 w : w.1.Completion))
  have hval : IsOpenEmbedding val :=
    (IsOpenEmbedding.piMap (fun P : T =>
      IsOpenUnits.isOpenEmbedding_unitsVal (M := P.1.adicCompletion F))).prodMap
      (IsOpenEmbedding.piMap (fun w : W =>
        IsOpenUnits.isOpenEmbedding_unitsVal (M := w.1.Completion)))
  have hdu : DenseRange du := by
    rw [DenseRange, dense_iff_inter_open]
    intro V hV hVne
    obtain ⟨a, ha⟩ := hd.exists_mem_open (hval.isOpenMap V hV)
      (hVne.image val)
    obtain ⟨z, hzV, hza⟩ := ha
    have ha0 : a ≠ 0 := by
      intro ha0
      let w : W := ⟨Classical.arbitrary (InfinitePlace F), Finset.mem_univ _⟩
      have heq := congrArg (fun t : R => t.2 w) hza
      change (z.2 w : w.1.Completion) = algebraMap F w.1.Completion a at heq
      rw [ha0, map_zero] at heq
      exact (z.2 w).ne_zero heq
    let au : Fˣ := Units.mk0 a ha0
    have heq : du au = z := by
      apply Prod.ext
      · funext P
        apply Units.ext
        exact (congrArg (fun t : R => t.1 P) hza).symm
      · funext w
        apply Units.ext
        exact (congrArg (fun t : R => t.2 w) hza).symm
    exact ⟨du au, heq ▸ hzV, au, rfl⟩
  have hprincipal (a : Fˣ) : φ (du a) = 1 := by
    have hr : ρ (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a) = du a := by
      apply Prod.ext
      · funext P
        apply Units.ext
        rfl
      · funext w
        apply Units.ext
        rfl
    rw [← hr]
    change g (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a) = 1
    rw [← hfg]
    change δ (q (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a)) = 1
    have hq : q (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
    rw [hq, map_one]
  have hφone : φ = fun _ => (1 : ℂˣ) :=
    hdu.equalizer hφ continuous_const (funext hprincipal)
  have hδ : δ = 1 := by
    apply ContinuousMonoidHom.ext
    intro y
    refine QuotientGroup.induction_on y (fun x => ?_)
    change f x = 1
    rw [hfg]
    exact congrFun hφone (ρ x)
  exact div_eq_one.mp hδ


end ArtinPrimitiveRoots.Dictionary
