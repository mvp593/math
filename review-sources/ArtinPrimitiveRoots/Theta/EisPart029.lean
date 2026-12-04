import ArtinPrimitiveRoots.Theta.EisPart028

set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinPrimitiveRoots.A1.Theta
open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-EIS -/

section Eis

open MeasureTheory

variable {D : FieldData F} {CE : ℕ} {condη : Ideal (𝓞 F)} {S : SData F CE condη}
  {H : HilbertData F} {A : AddCharData F}

/-- An absolutely summable weighted ideal quotient is the normalized Jacquet product. -/
theorem whit_ideal_quotient_integral
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 0 < s.re)
    (Fs : GlobalSection P G s) (r : P.RP)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC
        (h * ((P.q r)⁻¹ * nFin P ξ * P.q r)) = scalarOf P G Fs.f Fs.fC h)
    (hΦ : ∃ g : P.tc.G, scalarOf P G Fs.f Fs.fC g ≠ 0)
    (ν : Fˣ) (hν : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F),
      psiInf (ν : F) (infEmbA ξ) = 1) (δ : Fˣ)
    (habs : Summable (fun η : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup =>
      ∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL δ * weylGL) * nFin P (Quotient.out η) * nInf P x * P.q r)‖))
    (Pd : Set (InfinitePlace F → ℂ))
    (hPd : IsAddFundamentalDomain
      ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) Pd volume) :
    ((volume Pd).toReal)⁻¹ *
      (∑' η : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup,
        psiInf (ν : F) (infEmbA (Quotient.out η)) *
          (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
            (P.tc.rat (diagGL δ * weylGL) * nFin P (Quotient.out η) * nInf P x * P.q r) *
              psiInf (-(ν : F)) x)) =
      (κF F)⁻¹ *
        ((∏ᶠ v : FinPlace F, G.lam v ((G.T v).σa (toLoc v (δ * ν))
          (jacquet (P.loc v) A (μ v)
            (rtr ((P.loc v).a (toLoc v ν) * P.compF v r) (Fs.f v))))) *
          ∏ w : InfinitePlace F,
            jacquetC (rtr (aC (Units.map w.embedding.toMonoidHom ν) * P.compC w r) (Fs.fC w))) := by
  classical
  let Q := F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup
  let raw : Q → ℂ := fun η => ∏ᶠ v : FinPlace F,
    A.ψ v (-((toLoc v ν : v.adicCompletion F) *
      algebraMap F (v.adicCompletion F) (Quotient.out η))) *
      G.lam v (Fs.f v ((P.loc v).a (toLoc v δ) * (P.loc v).w *
        (P.loc v).n (Multiplicative.ofAdd
          (algebraMap F (v.adicCompletion F) (Quotient.out η))) * P.compF v r))
  let fc : InfinitePlace F → ℂ → ℂ := fun w z =>
    psiC (-(w.embedding (ν : F) * z)) * Fs.fC w
      (aC (Units.map w.embedding.toMonoidHom δ) * wC * nC z * P.compC w r)
  let C : ℂ := ∏ w : InfinitePlace F, ∫ z : ℂ, fc w z
  let Aabs : ℝ := ∏ w : InfinitePlace F, ∫ z : ℂ, ‖fc w z‖
  let I : Q → ℂ := fun η => psiInf (ν : F) (infEmbA (Quotient.out η)) *
    (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
      (P.tc.rat (diagGL δ * weylGL) * nFin P (Quotient.out η) * nInf P x * P.q r) *
        psiInf (-(ν : F)) x)
  let B : ℂ := ∏ᶠ v : FinPlace F, G.lam v ((G.T v).σa (toLoc v (δ * ν))
    (jacquet (P.loc v) A (μ v)
      (rtr ((P.loc v).a (toLoc v ν) * P.compF v r) (Fs.f v))))
  let J : ℂ := ∏ w : InfinitePlace F,
    jacquetC (rtr (aC (Units.map w.embedding.toMonoidHom ν) * P.compC w r) (Fs.fC w))
  have hI (η : Q) : I η = raw η * C := by
    simpa only [I, raw, C, fc] using
      (whit_bruhat_arch_integral P G Fs r ν δ (Quotient.out η)).1
  have hχnorm : ∀ x : InfinitePlace F → ℂ, ‖psiInf (-(ν : F)) x‖ = 1 :=
    (whit_psiInf_character (-(ν : F)) (neg_ne_zero.mpr ν.ne_zero)).2.1
  have hNorm (η : Q) :
      (∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL δ * weylGL) * nFin P (Quotient.out η) * nInf P x * P.q r)‖) =
        ‖raw η‖ * Aabs := by
    calc
      _ = ∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
          (P.tc.rat (diagGL δ * weylGL) * nFin P (Quotient.out η) * nInf P x * P.q r) *
            psiInf (-(ν : F)) x‖ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by
          simp only [norm_mul, hχnorm, mul_one])
      _ = _ := by
        simpa only [raw, Aabs, fc] using
          (whit_bruhat_arch_integral P G Fs r ν δ (Quotient.out η)).2
  have hscaled : Summable (fun η : Q => ‖raw η‖ * Aabs) := habs.congr hNorm
  change ((volume Pd).toReal)⁻¹ * (∑' η : Q, I η) = (κF F)⁻¹ * (B * J)
  by_cases hA : Aabs = 0
  · have hbound : ‖C‖ ≤ Aabs := by
      dsimp only [C, Aabs]
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun w _ => norm_nonneg _)
        (fun w _ => norm_integral_le_integral_norm _)
    have hC : C = 0 := by
      rw [hA] at hbound
      exact norm_eq_zero.mp (le_antisymm hbound (norm_nonneg C))
    have hIz (η : Q) : I η = 0 := by rw [hI, hC, mul_zero]
    have hJ : J = 0 := by
      have hh := whit_arch_jacquet_product P G Fs r ν δ
      change (∏ᶠ v : FinPlace F,
          (absFin v (toLoc v δ) : ℂ) ^ ((1 : ℂ) / 2 + s)) *
        (∏ᶠ v : FinPlace F,
          (absFin v (toLoc v ν) : ℂ) ^ (s - (1 : ℂ) / 2)) * C = J at hh
      rw [hC, mul_zero] at hh
      exact hh.symm
    simp only [hIz, tsum_zero, mul_zero, hJ]
  · have hrawNorm : Summable (fun η : Q => ‖raw η‖) :=
      (summable_mul_right_iff hA).mp hscaled
    have hp := whit_bruhat_local_quotient_hasProd P G μ hs Fs r
      𝔞 h𝔞 hfix hΦ ν hν δ hrawNorm
    have hsum : (∑' η : Q, I η) = (∑' η : Q, raw η) * C := by
      calc
        _ = ∑' η : Q, raw η * C := tsum_congr hI
        _ = _ := hrawNorm.of_norm.tsum_mul_right C
    rw [hsum]
    simpa only [C, fc, B, J] using
      whit_jacquet_product_normalization P G μ Fs r 𝔞 h𝔞 ν δ hp Pd hPd

/-- A single torus quotient unfolds to its shifted Whittaker summand. -/
theorem whit_bigCell_quotient
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re)
    (Fs : GlobalSection P G s) (r : P.RP)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC
        (h * ((P.q r)⁻¹ * nFin P ξ * P.q r)) = scalarOf P G Fs.f Fs.fC h)
    (hΦ : ∃ h : P.tc.G, scalarOf P G Fs.f Fs.fC h ≠ 0)
    (B : Set (InfinitePlace F → ℂ)) (hB : MeasurableSet B) (hBc : IsCompact (closure B))
    (hBd : IsAddFundamentalDomain
      ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) B volume)
    (ν : Fˣ) (hν : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), psiInf (ν : F) (infEmbA ξ) = 1)
    (p : Fˣ ⧸ G.Δ) :
    letI : G.Δ.Normal := Subgroup.normal_of_isMulCommutative G.Δ
    letI : CommGroup (Fˣ ⧸ G.Δ) := QuotientGroup.Quotient.commGroup G.Δ
    ((volume B).toReal)⁻¹ *
      (∑' ξ : F, ∫ x in B, scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out p) * weylGL * upperGL ξ) * nInf P x * P.q r) *
          psiInf (-(ν : F)) x) =
      (κF F)⁻¹ * whitLiftTerm P G μ Fs (P.ratRP (diagGL ν) * r)
        (p * QuotientGroup.mk ν) := by
  classical
  letI : G.Δ.Normal := Subgroup.normal_of_isMulCommutative G.Δ
  letI : CommGroup (Fˣ ⧸ G.Δ) := QuotientGroup.Quotient.commGroup G.Δ
  have hs0 : 0 < s.re := (by norm_num : (0 : ℝ) < 1 / 2).trans hs
  let J := F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup
  let e : Fˣ ⧸ G.Δ := p * QuotientGroup.mk ν
  let a : Fˣ := (Quotient.out e) * ν⁻¹
  have ha : (QuotientGroup.mk a : Fˣ ⧸ G.Δ) = p := by
    simp only [a, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.out_eq', e, mul_inv_cancel_right]
  have haν : a * ν = Quotient.out e := by dsimp only [a]; group
  let ε : Fˣ := (Quotient.out p) * a⁻¹
  have hε : ε ∈ G.Δ := by
    have heq : (QuotientGroup.mk (Quotient.out p) : Fˣ ⧸ G.Δ) =
        QuotientGroup.mk a := (QuotientGroup.out_eq' p).trans ha.symm
    simpa only [ε, div_eq_mul_inv] using QuotientGroup.eq_iff_div_mem.mp heq
  have hdiag (u t : Fˣ) : diagGL (u * t) = diagGL u * diagGL t := by
    apply Units.ext
    ext j l
    fin_cases j <;> fin_cases l <;>
      simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]
  have hBstar : diagGL ε ∈ Bstar G := by
    change (diagGL ε : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
      ∃ d ∈ G.Δ, (diagGL ε : Matrix (Fin 2) (Fin 2) F) 0 0 =
        (d : F) * (diagGL ε : Matrix (Fin 2) (Fin 2) F) 1 1
    exact ⟨by simp [diagGL], ε, hε, by simp [diagGL]⟩
  have hmat : diagGL (Quotient.out p) * weylGL =
      diagGL ε * (diagGL a * weylGL) := by
    have hd : Quotient.out p = ε * a := by dsimp only [ε]; group
    rw [hd, hdiag, mul_assoc]
  have hrep (h : P.tc.G) :
      scalarOf P G Fs.f Fs.fC (P.tc.rat (diagGL (Quotient.out p) * weylGL) * h) =
      scalarOf P G Fs.f Fs.fC (P.tc.rat (diagGL a * weylGL) * h) := by
    rw [hmat, map_mul, mul_assoc]
    exact (scalarOf_invariance P G Fs).1 (diagGL ε) hBstar _
  have hfinite (ξ : F) (x : InfinitePlace F → ℂ) :
      scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out p) * weylGL) * nFin P ξ * nInf P x * P.q r) =
      scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL a * weylGL) * nFin P ξ * nInf P x * P.q r) := by
    simpa only [mul_assoc] using hrep (nFin P ξ * nInf P x * P.q r)
  obtain ⟨hint, habs0, hunfold⟩ :=
    whit_bigCell_unfold_periods P G hs Fs (P.q r) 𝔞 hfix
      (closure B) hBc B hB subset_closure hBd ν hν p
  have hχnorm : ∀ x : InfinitePlace F → ℂ, ‖psiInf (-(ν : F)) x‖ = 1 :=
    (whit_psiInf_character (-(ν : F)) (neg_ne_zero.mpr ν.ne_zero)).2.1
  have hintRaw (η : J) : Integrable (fun x : InfinitePlace F → ℂ =>
      scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out p) * weylGL * upperGL (Quotient.out η)) *
          nInf P x * P.q r)) := by
    apply Integrable.mono (hint η)
      (scalarOf_unipotent_continuous P G Fs (P.q r)
        (diagGL (Quotient.out p) * weylGL * upperGL (Quotient.out η))).aestronglyMeasurable
    filter_upwards [] with x
    simp only [norm_mul, hχnorm, mul_one, le_refl]
  have hnorm (η : J) :
      (∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out p) * weylGL * upperGL (Quotient.out η)) *
          nInf P x * P.q r)‖) =
      ∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL a * weylGL) * nFin P (Quotient.out η) * nInf P x * P.q r)‖ := by
    rw [(scalarOf_finitePeriod_arch_integral P G Fs (P.q r)
      (diagGL (Quotient.out p) * weylGL) (Quotient.out η) (hintRaw η)).2.2]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => congrArg norm (hfinite (Quotient.out η) x))
  have habs : Summable (fun η : J =>
      ∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL a * weylGL) * nFin P (Quotient.out η) * nInf P x * P.q r)‖) :=
    habs0.congr hnorm
  have hcomplex (η : J) :
      (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out p) * weylGL * upperGL (Quotient.out η)) *
          nInf P x * P.q r) * psiInf (-(ν : F)) x) =
      psiInf (ν : F) (infEmbA (Quotient.out η)) *
        (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
          (P.tc.rat (diagGL a * weylGL) * nFin P (Quotient.out η) * nInf P x * P.q r) *
            psiInf (-(ν : F)) x) := by
    rw [(whit_finitePeriod_arch_integral P G Fs (P.q r)
      (diagGL (Quotient.out p) * weylGL) (Quotient.out η) ν (hint η)).2]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x =>
      congrArg (fun z : ℂ => z * psiInf (-(ν : F)) x) (hfinite (Quotient.out η) x))
  have hsum :
      (∑' ξ : F, ∫ x in B, scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out p) * weylGL * upperGL ξ) * nInf P x * P.q r) *
          psiInf (-(ν : F)) x) =
      ∑' η : J, psiInf (ν : F) (infEmbA (Quotient.out η)) *
        (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
          (P.tc.rat (diagGL a * weylGL) * nFin P (Quotient.out η) * nInf P x * P.q r) *
            psiInf (-(ν : F)) x) :=
    hunfold.trans (tsum_congr hcomplex)
  have hcompF (v : FinPlace F) :
      P.compF v (P.ratRP (diagGL ν) * r) =
        (P.loc v).a (toLoc v ν) * P.compF v r := by
    rw [map_mul, P.compF_ratRP, eisAux_scalar_glMap_diagGL, (P.loc v).sec_a]
    rfl
  have hcompC (w : InfinitePlace F) :
      P.compC w (P.ratRP (diagGL ν) * r) =
        aC (Units.map w.embedding.toMonoidHom ν) * P.compC w r := by
    rw [map_mul, P.compC_ratRP, eisAux_scalar_glMap_diagGL]
    rfl
  have hp := whit_ideal_quotient_integral P G μ hs0 Fs r
    𝔞 h𝔞 hfix hΦ ν hν a habs B hBd
  rw [hsum]
  simpa only [whitLiftTerm, haν, hcompF, hcompC, e] using hp


end Eis

end ArtinPrimitiveRoots.A1.Theta
