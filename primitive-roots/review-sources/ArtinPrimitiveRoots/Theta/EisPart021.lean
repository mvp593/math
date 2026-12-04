import ArtinPrimitiveRoots.Theta.EisPart020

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

set_option backward.isDefEq.respectTransparency false in
/-- Apply local Bruhat product normalization to an absolutely integrable ideal quotient. -/
theorem bruhat_ideal_quotient_integral_eq_scalarM
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 0 < s.re)
    (Fs : GlobalSection P G s) (r : P.RP)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC
        (h * ((P.q r)⁻¹ * nFin P ξ * P.q r)) = scalarOf P G Fs.f Fs.fC h)
    (hΦ : ∃ g : P.tc.G, scalarOf P G Fs.f Fs.fC g ≠ 0) (δ : Fˣ)
    (habs : Summable (fun η : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup =>
      ∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL δ * weylGL) * nFin P (Quotient.out η) * nInf P x * P.q r)‖))
    (Pd : Set (InfinitePlace F → ℂ))
    (hPd : IsAddFundamentalDomain
      ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) Pd volume) :
    ((volume Pd).toReal)⁻¹ •
      (∑' η : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup,
        ∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
          (P.tc.rat (diagGL δ * weylGL) * nFin P (Quotient.out η) * nInf P x * P.q r)) =
      scalarM P G μ Fs (P.tc.rat (diagGL δ⁻¹) * P.q r) := by
  classical
  let Q := F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup
  let raw : Q → ℂ := fun η => ∏ᶠ v : FinPlace F, G.lam v
    (Fs.f v ((P.loc v).a (toLoc v δ) * (P.loc v).w *
      (P.loc v).n (Multiplicative.ofAdd
        (algebraMap F (v.adicCompletion F) (Quotient.out η))) * P.compF v r))
  let fc : InfinitePlace F → ℂ → ℂ := fun w x => Fs.fC w
    (aC (Units.map w.embedding.toMonoidHom δ) * wC * nC x * P.compC w r)
  let C : ℂ := ∏ w : InfinitePlace F, ∫ x : ℂ, fc w x
  let Aabs : ℝ := ∏ w : InfinitePlace F, ∫ x : ℂ, ‖fc w x‖
  let I : Q → ℂ := fun η => ∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
    (P.tc.rat (diagGL δ * weylGL) * nFin P (Quotient.out η) * nInf P x * P.q r)
  have hI (η : Q) : I η = raw η * C := by
    simpa only [I, raw, C, fc] using
      (scalarOf_bruhat_arch_integral P G Fs r δ (Quotient.out η)).1
  have hNorm (η : Q) :
      (∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL δ * weylGL) * nFin P (Quotient.out η) * nInf P x * P.q r)‖) =
      ‖raw η‖ * Aabs := by
    simpa only [raw, Aabs, fc] using
      (scalarOf_bruhat_arch_integral P G Fs r δ (Quotient.out η)).2
  have hscaled : Summable (fun η : Q => ‖raw η‖ * Aabs) := habs.congr hNorm
  change ((volume Pd).toReal)⁻¹ • (∑' η : Q, I η) =
    scalarM P G μ Fs (P.tc.rat (diagGL δ⁻¹) * P.q r)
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
    let R : P.RP := P.ratRP (diagGL δ⁻¹) * r
    have hq : P.q R = P.tc.rat (diagGL δ⁻¹) * P.q r := by
      simp only [R, map_mul, P.q_ratRP]
    have hcompC (w : InfinitePlace F) : P.compC w R =
        aC (Units.map w.embedding.toMonoidHom δ)⁻¹ * P.compC w r := by
      dsimp only [R]
      rw [map_mul, P.compC_ratRP, eisAux_scalar_glMap_diagGL]
      change (QuotientGroup.mk (diagM ℂ (Units.map w.embedding.toMonoidHom δ⁻¹)) :
        PGL2 ℂ) * P.compC w r = _
      simp only [aC, map_inv]
    have hM : (∏ w : InfinitePlace F, intertwineC (Fs.fC w) (P.compC w R)) = 0 := by
      have hh := bruhat_arch_intertwine_product P G Fs r δ
      change (∏ᶠ v : FinPlace F, (absFin v (toLoc v δ) : ℂ)) * C =
        (∏ w : InfinitePlace F, intertwineC (Fs.fC w)
          (aC (Units.map w.embedding.toMonoidHom δ)⁻¹ * P.compC w r)) at hh
      rw [hC, mul_zero] at hh
      simpa only [hcompC] using hh.symm
    have hscalar : scalarM P G μ Fs (P.tc.rat (diagGL δ⁻¹) * P.q r) = 0 := by
      have hh := (scalarM_q P G μ hs Fs R).2
      simp only [hM, mul_zero, hq] at hh
      exact hh
    simp only [hIz, tsum_zero, smul_zero, hscalar]
  · have hrawNorm : Summable (fun η : Q => ‖raw η‖) :=
      (summable_mul_right_iff hA).mp hscaled
    have hp := bruhat_local_quotient_hasProd P G μ hs Fs r 𝔞 h𝔞 hfix hΦ δ hrawNorm
    have hsum : (∑' η : Q, I η) = (∑' η : Q, raw η) * C := by
      calc
        _ = ∑' η : Q, raw η * C := tsum_congr hI
        _ = _ := hrawNorm.of_norm.tsum_mul_right C
    rw [hsum]
    simpa only [C, fc] using
      bruhat_scalarM_product_normalization P G μ hs Fs r 𝔞 h𝔞 δ hp Pd hPd

set_option backward.isDefEq.respectTransparency false in
/-- The unfolded big cell equals the intertwined scalar at the inverse quotient class. -/
theorem eisenstein_bigCell_eq_scalarM_on_compact
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re)
    (Fs : GlobalSection P G s) (g : P.tc.G)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC (h * (g⁻¹ * nFin P ξ * g)) = scalarOf P G Fs.f Fs.fC h)
    (hΦ : ∃ h : P.tc.G, scalarOf P G Fs.f Fs.fC h ≠ 0)
    (K : Set (InfinitePlace F → ℂ)) (hK : IsCompact K)
    (B : Set (InfinitePlace F → ℂ)) (hB : MeasurableSet B) (hBK : B ⊆ K)
    (hBd : IsAddFundamentalDomain
      ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) B volume)
    (δ : Fˣ ⧸ G.Δ) :
    letI : G.Δ.Normal := Subgroup.normal_of_isMulCommutative G.Δ
    letI : CommGroup (Fˣ ⧸ G.Δ) := QuotientGroup.Quotient.commGroup G.Δ
    ((volume B).toReal)⁻¹ •
      (∑' ξ : F, ∫ x in B, scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out δ) * weylGL * upperGL ξ) * nInf P x * g)) =
      scalarM P G μ Fs (P.tc.rat (diagGL (Quotient.out (δ⁻¹))) * g) := by
  classical
  letI : G.Δ.Normal := Subgroup.normal_of_isMulCommutative G.Δ
  letI : CommGroup (Fˣ ⧸ G.Δ) := QuotientGroup.Quotient.commGroup G.Δ
  have hs0 : 0 < s.re := (by norm_num : (0 : ℝ) < 1 / 2).trans hs
  obtain ⟨r, hr⟩ := P.q_surj g
  let J := F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup
  let a : Fˣ := (Quotient.out (δ⁻¹))⁻¹
  have ha : (QuotientGroup.mk a : Fˣ ⧸ G.Δ) = δ := by
    simp only [a, QuotientGroup.mk_inv, QuotientGroup.out_eq', inv_inv]
  let ε : Fˣ := (Quotient.out δ) * a⁻¹
  have hε : ε ∈ G.Δ := by
    have heq : (QuotientGroup.mk (Quotient.out δ) : Fˣ ⧸ G.Δ) =
        QuotientGroup.mk a := (QuotientGroup.out_eq' δ).trans ha.symm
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
  have hmat : diagGL (Quotient.out δ) * weylGL =
      diagGL ε * (diagGL a * weylGL) := by
    have hd : Quotient.out δ = ε * a := by dsimp only [ε]; group
    rw [hd, hdiag, mul_assoc]
  have hrep (h : P.tc.G) :
      scalarOf P G Fs.f Fs.fC (P.tc.rat (diagGL (Quotient.out δ) * weylGL) * h) =
      scalarOf P G Fs.f Fs.fC (P.tc.rat (diagGL a * weylGL) * h) := by
    rw [hmat, map_mul, mul_assoc]
    exact (scalarOf_invariance P G Fs).1 (diagGL ε) hBstar _
  have hfinite (ξ : F) (x : InfinitePlace F → ℂ) :
      scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out δ) * weylGL) * nFin P ξ * nInf P x * g) =
      scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL a * weylGL) * nFin P ξ * nInf P x * g) := by
    simpa only [mul_assoc] using hrep (nFin P ξ * nInf P x * g)
  obtain ⟨hint, habs0, hunfold⟩ :=
    eisenstein_bigCell_unfold_periods P G hs Fs g 𝔞 hfix K hK B hB hBK hBd δ
  have hshift (η : J) := scalarOf_finitePeriod_arch_integral P G Fs g
    (diagGL (Quotient.out δ) * weylGL) (Quotient.out η) (hint η)
  have hnorm (η : J) :
      (∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out δ) * weylGL * upperGL (Quotient.out η)) *
          nInf P x * g)‖) =
      ∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL a * weylGL) * nFin P (Quotient.out η) * nInf P x * P.q r)‖ := by
    rw [(hshift η).2.2, hr]
    apply integral_congr_ae
    filter_upwards [] with x
    exact congrArg norm (hfinite (Quotient.out η) x)
  have habs : Summable (fun η : J =>
      ∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL a * weylGL) * nFin P (Quotient.out η) * nInf P x * P.q r)‖) :=
    habs0.congr hnorm
  have hcomplex (η : J) :
      (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out δ) * weylGL * upperGL (Quotient.out η)) *
          nInf P x * g)) =
      ∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL a * weylGL) * nFin P (Quotient.out η) * nInf P x * P.q r) := by
    rw [(hshift η).2.1, hr]
    apply integral_congr_ae
    filter_upwards [] with x
    exact hfinite (Quotient.out η) x
  have hsum :
      (∑' ξ : F, ∫ x in B, scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out δ) * weylGL * upperGL ξ) * nInf P x * g)) =
      ∑' η : J, ∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL a * weylGL) * nFin P (Quotient.out η) * nInf P x * P.q r) :=
    hunfold.trans (tsum_congr hcomplex)
  have hfixR : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC (h * ((P.q r)⁻¹ * nFin P ξ * P.q r)) =
        scalarOf P G Fs.f Fs.fC h := by
    simpa only [hr] using hfix
  have hp := bruhat_ideal_quotient_integral_eq_scalarM P G μ hs0 Fs r
    𝔞 h𝔞 hfixR hΦ a habs B hBd
  rw [hsum]
  simpa only [a, inv_inv, hr] using hp


end Eis

end ArtinPrimitiveRoots.A1.Theta
