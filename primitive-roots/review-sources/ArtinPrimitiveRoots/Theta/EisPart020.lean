import ArtinPrimitiveRoots.Theta.EisPart019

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
/-- Extract ideal and spherical corrections from the normalized local Bruhat product. -/
theorem bruhat_intertwine_product_normalization
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 0 < s.re)
    (Fs : GlobalSection P G s) (r : P.RP)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (δ : Fˣ) {z : ℂ}
    (hz : HasProd (fun v : FinPlace F =>
      ((((qv v) ^ (-FractionalIdeal.count F v 𝔞) : ℝ) : ℂ)⁻¹) *
        ((absFin v (toLoc v δ) : ℂ) * G.lam v
          (intertwine (P.loc v) (μ v) (Fs.f v)
            ((P.loc v).a (toLoc v δ)⁻¹ * P.compF v r)))) z) :
    let fM : ∀ v : FinPlace F, (P.loc v).L → (G.T v).V := fun v =>
      if hv : v ∈ Fs.T0 then intertwine (P.loc v) (μ v) (Fs.f v)
      else sphWeyl P G v (fun h => hv (Fs.sub h)) s
    z = ((FractionalIdeal.absNorm 𝔞 : ℝ) : ℂ) *
      (∏ᶠ v : FinPlace F, (absFin v (toLoc v δ) : ℂ)) * cprod Fs.T0 s *
        (∏ᶠ v : FinPlace F, G.lam v
          (fM v ((P.loc v).a (toLoc v δ)⁻¹ * P.compF v r))) := by
  classical
  let fM : ∀ v : FinPlace F, (P.loc v).L → (G.T v).V := fun v =>
    if hv : v ∈ Fs.T0 then intertwine (P.loc v) (μ v) (Fs.f v)
    else sphWeyl P G v (fun h => hv (Fs.sub h)) s
  let β : FinPlace F → ℂ := fun v => G.lam v
    (fM v ((P.loc v).a (toLoc v δ)⁻¹ * P.compF v r))
  let m : FinPlace F → ℂ := fun v =>
    (((qv v) ^ (FractionalIdeal.count F v 𝔞) : ℝ) : ℂ)
  let d : FinPlace F → ℂ := fun v => (absFin v (toLoc v δ) : ℂ)
  let b : FinPlace F → ℂ := fun v => if v ∈ Fs.T0 then 1 else cv v s
  let a : FinPlace F → ℂ := fun v => m v * (d v * β v)
  change z = ((FractionalIdeal.absNorm 𝔞 : ℝ) : ℂ) *
    (∏ᶠ v, d v) * cprod Fs.T0 s * (∏ᶠ v, β v)
  let R : P.RP := P.ratRP (diagGL δ⁻¹) * r
  have hcompF (v : FinPlace F) : P.compF v R =
      (P.loc v).a (toLoc v δ)⁻¹ * P.compF v r := by
    dsimp only [R]
    rw [map_mul, P.compF_ratRP, eisAux_scalar_glMap_diagGL, (P.loc v).sec_a]
    simp only [toLoc, map_inv]
  have hβ : Function.HasFiniteMulSupport β := by
    have hh := (scalarM_q P G μ hs Fs R).1
    simpa only [Function.HasFiniteMulSupport, β, fM, hcompF] using hh
  have hlocal (v : FinPlace F) :
      G.lam v (intertwine (P.loc v) (μ v) (Fs.f v)
        ((P.loc v).a (toLoc v δ)⁻¹ * P.compF v r)) = b v * β v := by
    by_cases hv : v ∈ Fs.T0
    · simp only [b, ite_eq_left hv, β, fM, dite_eq_left hv, one_mul]
    · have hvS : v ∉ S.Sf := fun h => hv (Fs.sub h)
      have hsph := (spherical_section (P.loc v) (P.tame v hvS) (G.T v).weyl
        (G.B v hvS).weyl (fun h => hvS (S.over6 v h)) (-s)).choose_spec
      have hM : intertwine (P.loc v) (μ v) (Fs.f v) =
          cv v s • sphWeyl P G v hvS s :=
        intertwine_spherical (P.loc v) (P.tame v hvS) (G.T v) (G.B v hvS)
          (μ v) (fun h => hvS (S.over6 v h)) s hs
          (Fs.f v) (Fs.f_sec v) (Fs.f_sph v hv).1 (Fs.f_sph v hv).2
          (sphWeyl P G v hvS s) hsph.1 hsph.2.1 hsph.2.2.1
      have heval := congrArg (fun f : (P.loc v).L → (G.T v).V =>
        G.lam v (f ((P.loc v).a (toLoc v δ)⁻¹ * P.compF v r))) hM
      simpa only [b, ite_eq_right hv, β, fM, dite_eq_right hv, Pi.smul_apply,
        map_smul, smul_eq_mul] using heval
  have hm (v : FinPlace F) :
      ((((qv v) ^ (-FractionalIdeal.count F v 𝔞) : ℝ) : ℂ)⁻¹) = m v := by
    simp only [m, zpow_neg, Complex.ofReal_inv, inv_inv]
  have hcounts : (Function.support (fun v : FinPlace F =>
      FractionalIdeal.count F v 𝔞)).Finite :=
    Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors 𝔞)
  have hmfinite : Function.HasFiniteMulSupport m := by
    apply hcounts.subset
    intro v hv
    change FractionalIdeal.count F v 𝔞 ≠ 0
    intro hc
    exact hv (by simp only [m, hc, zpow_zero, Complex.ofReal_one])
  have hreal : Function.HasFiniteMulSupport
      (fun v : FinPlace F => absFin v (toLoc v δ)) := by
    have hn : Function.HasFiniteMulSupport
        (fun v : FinPlace F => ‖FinitePlace.embedding v (δ : F)‖) := by
      simpa using finitePlace_mk_hasFiniteMulSupport (Units.ne_zero δ)
    have heq (v : FinPlace F) :
        absFin v (toLoc v δ) = ‖FinitePlace.embedding v (δ : F)‖ := by
      simpa [toLoc] using absFin_algebraMap v (δ : F)
    simpa only [heq] using hn
  have hd : Function.HasFiniteMulSupport d := by
    apply hreal.subset
    intro v hv
    change absFin v (toLoc v δ) ≠ 1
    intro heq
    exact hv (by simp only [d, heq, Complex.ofReal_one])
  have hafinite : Function.HasFiniteMulSupport a := hmfinite.mul (hd.mul hβ)
  have hz' : HasProd (fun v => a v * b v) z := by
    convert hz using 1
    funext v
    rw [hm, hlocal]
    dsimp only [a, d]
    ac_rfl
  have hb : (∏' v, b v) = cprod Fs.T0 s := by
    have hsub := tprod_subtype ({v : FinPlace F | v ∉ Fs.T0})
      (fun v : FinPlace F => cv v s)
    calc
      (∏' v, b v) = ∏' v, ({v : FinPlace F | v ∉ Fs.T0}).mulIndicator
          (fun v => cv v s) v := by
        apply tprod_congr
        intro v
        by_cases hv : v ∈ Fs.T0 <;> simp [b, hv, Set.mulIndicator]
      _ = cprod Fs.T0 s := hsub.symm
  have hmprod : (∏ᶠ v, m v) = ((FractionalIdeal.absNorm 𝔞 : ℝ) : ℂ) := by
    have hfinite : Function.HasFiniteMulSupport (fun v : FinPlace F =>
        ((qv v) ^ (FractionalIdeal.count F v 𝔞) : ℝ)) := by
      apply hcounts.subset
      intro v hv
      change FractionalIdeal.count F v 𝔞 ≠ 0
      intro hc
      exact hv (by simp only [hc, zpow_zero])
    calc
      (∏ᶠ v, m v) = Complex.ofRealHom.toMonoidHom
          (∏ᶠ v : FinPlace F, (qv v) ^ (FractionalIdeal.count F v 𝔞)) :=
        (Complex.ofRealHom.toMonoidHom.map_finprod hfinite).symm
      _ = ((FractionalIdeal.absNorm 𝔞 : ℝ) : ℂ) := by
        rw [← fractionalIdeal_absNorm_finprod 𝔞 h𝔞]
        rfl
  have haprod : (∏ᶠ v, a v) =
      ((FractionalIdeal.absNorm 𝔞 : ℝ) : ℂ) * ((∏ᶠ v, d v) * ∏ᶠ v, β v) := by
    dsimp only [a]
    rw [finprod_mul_distrib (f := m) (g := fun v => d v * β v)
      hmfinite (hd.mul hβ), finprod_mul_distrib (f := d) (g := β) hd hβ, hmprod]
  calc
    z = (∏ᶠ v, a v) * ∏' v, b v := hasProd_finite_factor_tprod a b hafinite hz'
    _ = _ := by rw [haprod, hb]; ac_rfl

/-- Cancel complex Bruhat dilation factors by the global product formula. -/
theorem bruhat_arch_intertwine_product
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) (r : P.RP) (δ : Fˣ) :
    (∏ᶠ v : FinPlace F, (absFin v (toLoc v δ) : ℂ)) *
      (∏ w : InfinitePlace F, ∫ z : ℂ, Fs.fC w
        (aC (Units.map w.embedding.toMonoidHom δ) * wC * nC z * P.compC w r)) =
      ∏ w : InfinitePlace F, intertwineC (Fs.fC w)
        (aC (Units.map w.embedding.toMonoidHom δ)⁻¹ * P.compC w r) := by
  classical
  let C : InfinitePlace F → ℂ := fun w =>
    ((‖w.embedding (δ : F)‖ ^ 2 : ℝ) : ℂ)
  let M : InfinitePlace F → ℂ := fun w => intertwineC (Fs.fC w)
    (aC (Units.map w.embedding.toMonoidHom δ)⁻¹ * P.compC w r)
  have hlocal (w : InfinitePlace F) :
      (∫ z : ℂ, Fs.fC w
        (aC (Units.map w.embedding.toMonoidHom δ) * wC * nC z * P.compC w r)) =
        C w * M w := by
    rw [(complex_bruhat_integral (Fs.fC w) (Units.map w.embedding.toMonoidHom δ)
      (P.compC w r)).1]
    simp only [C, M, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe, RCLike.real_smul_eq_coe_mul]
    rfl
  have hformula :
      (∏ᶠ v : FinPlace F, (absFin v (toLoc v δ) : ℂ)) *
        (∏ w : InfinitePlace F, C w) = 1 := by
    simpa only [C, Complex.cpow_one, Complex.normSq_eq_norm_sq] using
      eisAux_scalar_abs_cpow_product D δ (1 : ℂ)
  calc
    _ = (∏ᶠ v : FinPlace F, (absFin v (toLoc v δ) : ℂ)) *
        (∏ w : InfinitePlace F, C w * M w) := by simp_rw [hlocal]
    _ = ((∏ᶠ v : FinPlace F, (absFin v (toLoc v δ) : ℂ)) *
        (∏ w : InfinitePlace F, C w)) * (∏ w : InfinitePlace F, M w) := by
      rw [Finset.prod_mul_distrib]
      ac_rfl
    _ = _ := by rw [hformula, one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- Normalize the Bruhat product by the ideal-domain covolume to the intertwined scalar. -/
theorem bruhat_scalarM_product_normalization
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 0 < s.re)
    (Fs : GlobalSection P G s) (r : P.RP)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (δ : Fˣ) {z : ℂ}
    (hz : HasProd (fun v : FinPlace F =>
      ((((qv v) ^ (-FractionalIdeal.count F v 𝔞) : ℝ) : ℂ)⁻¹) *
        ((absFin v (toLoc v δ) : ℂ) * G.lam v
          (intertwine (P.loc v) (μ v) (Fs.f v)
            ((P.loc v).a (toLoc v δ)⁻¹ * P.compF v r)))) z)
    (Pd : Set (InfinitePlace F → ℂ))
    (hPd : IsAddFundamentalDomain
      ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) Pd volume) :
    ((volume Pd).toReal)⁻¹ •
      (z * ∏ w : InfinitePlace F, ∫ x : ℂ, Fs.fC w
        (aC (Units.map w.embedding.toMonoidHom δ) * wC * nC x * P.compC w r)) =
      scalarM P G μ Fs (P.tc.rat (diagGL δ⁻¹) * P.q r) := by
  classical
  let fM : ∀ v : FinPlace F, (P.loc v).L → (G.T v).V := fun v =>
    if hv : v ∈ Fs.T0 then intertwine (P.loc v) (μ v) (Fs.f v)
    else sphWeyl P G v (fun h => hv (Fs.sub h)) s
  let R : P.RP := P.ratRP (diagGL δ⁻¹) * r
  let N : ℂ := ((FractionalIdeal.absNorm 𝔞 : ℝ) : ℂ)
  let d : ℂ := ∏ᶠ v : FinPlace F, (absFin v (toLoc v δ) : ℂ)
  let β : FinPlace F → ℂ := fun v => G.lam v (fM v (P.compF v R))
  let B : ℂ := ∏ᶠ v : FinPlace F, β v
  let C : ℂ := ∏ w : InfinitePlace F, ∫ x : ℂ, Fs.fC w
    (aC (Units.map w.embedding.toMonoidHom δ) * wC * nC x * P.compC w r)
  let M : ℂ := ∏ w : InfinitePlace F, intertwineC (Fs.fC w) (P.compC w R)
  change ((volume Pd).toReal)⁻¹ • (z * C) =
    scalarM P G μ Fs (P.tc.rat (diagGL δ⁻¹) * P.q r)
  have hq : P.q R = P.tc.rat (diagGL δ⁻¹) * P.q r := by
    simp only [R, map_mul, P.q_ratRP]
  have hcompF (v : FinPlace F) : P.compF v R =
      (P.loc v).a (toLoc v δ)⁻¹ * P.compF v r := by
    dsimp only [R]
    rw [map_mul, P.compF_ratRP, eisAux_scalar_glMap_diagGL, (P.loc v).sec_a]
    simp only [toLoc, map_inv]
  have hcompC (w : InfinitePlace F) : P.compC w R =
      aC (Units.map w.embedding.toMonoidHom δ)⁻¹ * P.compC w r := by
    dsimp only [R]
    rw [map_mul, P.compC_ratRP, eisAux_scalar_glMap_diagGL]
    change (QuotientGroup.mk (diagM ℂ (Units.map w.embedding.toMonoidHom δ⁻¹)) :
      PGL2 ℂ) * P.compC w r = _
    simp only [aC, map_inv]
  have hnorm : z = N * d * cprod Fs.T0 s * B := by
    simpa only [N, d, B, β, fM, hcompF] using
      bruhat_intertwine_product_normalization P G μ hs Fs r 𝔞 h𝔞 δ hz
  have harch : d * C = M := by
    simpa only [d, C, M, hcompC] using bruhat_arch_intertwine_product P G Fs r δ
  have hscalar : scalarM P G μ Fs (P.tc.rat (diagGL δ⁻¹) * P.q r) =
      (κF F : ℂ)⁻¹ * cprod Fs.T0 s * (B * M) := by
    have hh := (scalarM_q P G μ hs Fs R).2
    change scalarM P G μ Fs (P.q R) =
      (κF F)⁻¹ * cprod Fs.T0 s * (B * M) at hh
    rw [hq] at hh
    simpa only [Complex.ofReal_inv] using hh
  have hN : N ≠ 0 := by
    have hn : FractionalIdeal.absNorm 𝔞 ≠ 0 :=
      FractionalIdeal.absNorm_eq_zero_iff.not.mpr h𝔞
    dsimp only [N]
    exact_mod_cast hn
  have hvol : ((volume Pd).toReal : ℂ) = (κF F : ℂ) * N := by
    rw [ideal_domain_covolume D 𝔞 h𝔞 Pd hPd, Complex.ofReal_mul]
  calc
    ((volume Pd).toReal)⁻¹ • (z * C) =
        (κF F : ℂ)⁻¹ * (N⁻¹ * N) * cprod Fs.T0 s * (B * (d * C)) := by
      rw [RCLike.real_smul_eq_coe_mul]
      simp only [RCLike.ofReal_inv]
      change ((volume Pd).toReal : ℂ)⁻¹ * (z * C) = _
      rw [hvol, hnorm, mul_inv_rev]
      ac_rfl
    _ = (κF F : ℂ)⁻¹ * cprod Fs.T0 s * (B * M) := by
      rw [inv_mul_cancel₀ hN, mul_one, harch]
    _ = _ := hscalar.symm


end Eis

end ArtinPrimitiveRoots.A1.Theta
