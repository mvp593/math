import ArtinPrimitiveRoots.Theta.EisPart027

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

/-- Cancel complex Fourier dilation factors against the rational absolute-value products. -/
theorem whit_arch_jacquet_product
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) (r : P.RP) (ν δ : Fˣ) :
    (∏ᶠ v : FinPlace F,
      (absFin v (toLoc v δ) : ℂ) ^ ((1 : ℂ) / 2 + s)) *
      (∏ᶠ v : FinPlace F,
        (absFin v (toLoc v ν) : ℂ) ^ (s - (1 : ℂ) / 2)) *
      (∏ w : InfinitePlace F, ∫ z : ℂ,
        psiC (-(w.embedding (ν : F) * z)) * Fs.fC w
          (aC (Units.map w.embedding.toMonoidHom δ) * wC * nC z * P.compC w r)) =
      ∏ w : InfinitePlace F,
        jacquetC (rtr (aC (Units.map w.embedding.toMonoidHom ν) * P.compC w r) (Fs.fC w)) := by
  classical
  let p : ℂ := (1 : ℂ) / 2 + s
  let q : ℂ := s - (1 : ℂ) / 2
  let C₁ : InfinitePlace F → ℂ := fun w =>
    (Complex.normSq (w.embedding (δ : F)) : ℂ) ^ p
  let C₂ : InfinitePlace F → ℂ := fun w =>
    (Complex.normSq (w.embedding (ν : F)) : ℂ) ^ q
  let J : InfinitePlace F → ℂ := fun w =>
    jacquetC (rtr (aC (Units.map w.embedding.toMonoidHom ν) * P.compC w r) (Fs.fC w))
  let d : ℂ := ∏ᶠ v : FinPlace F, (absFin v (toLoc v δ) : ℂ) ^ p
  let n : ℂ := ∏ᶠ v : FinPlace F, (absFin v (toLoc v ν) : ℂ) ^ q
  have hsection (w : InfinitePlace F) (h : PGL2 ℂ) :
      Fs.fC w (aC (Units.map w.embedding.toMonoidHom δ) * h) = C₁ w * Fs.fC w h := by
    have hs := (Fs.fC_sec w).1 0 (Units.map w.embedding.toMonoidHom δ) h
    change Fs.fC w (QuotientGroup.mk (upperM ℂ 0) *
      aC (Units.map w.embedding.toMonoidHom δ) * h) = _ at hs
    simpa only [eisAux_scalar_upperM_zero, QuotientGroup.mk_one, one_mul,
      C₁, p, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe] using hs
  have hlocal (w : InfinitePlace F) :
      (∫ z : ℂ, psiC (-(w.embedding (ν : F) * z)) * Fs.fC w
        (aC (Units.map w.embedding.toMonoidHom δ) * wC * nC z * P.compC w r)) =
        C₁ w * C₂ w * J w := by
    have hpoint (z : ℂ) :
        psiC (-(w.embedding (ν : F) * z)) * Fs.fC w
          (aC (Units.map w.embedding.toMonoidHom δ) * wC * nC z * P.compC w r) =
        C₁ w * (psiC (-(w.embedding (ν : F) * z)) * Fs.fC w
          (wC * nC z * P.compC w r)) := by
      rw [show aC (Units.map w.embedding.toMonoidHom δ) * wC * nC z * P.compC w r =
        aC (Units.map w.embedding.toMonoidHom δ) * (wC * nC z * P.compC w r) by group,
        hsection]
      ring
    have hfourier := whit_complex_fourier_dilation s (Fs.fC w) (Fs.fC_sec w).1
      (Units.map w.embedding.toMonoidHom ν) (P.compC w r)
    have hfourier' :
        (∫ z : ℂ, psiC (-(w.embedding (ν : F) * z)) * Fs.fC w
          (wC * nC z * P.compC w r)) = C₂ w * J w := by
      simpa only [C₂, q, J, Units.coe_map, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_coe] using hfourier
    calc
      _ = ∫ z : ℂ, C₁ w * (psiC (-(w.embedding (ν : F) * z)) * Fs.fC w
          (wC * nC z * P.compC w r)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hpoint
      _ = C₁ w * ∫ z : ℂ, psiC (-(w.embedding (ν : F) * z)) * Fs.fC w
          (wC * nC z * P.compC w r) := integral_const_mul _ _
      _ = _ := by rw [hfourier']; ring
  have hδ : d * (∏ w : InfinitePlace F, C₁ w) = 1 := by
    simpa only [d, C₁] using eisAux_scalar_abs_cpow_product D δ p
  have hν : n * (∏ w : InfinitePlace F, C₂ w) = 1 := by
    simpa only [n, C₂] using eisAux_scalar_abs_cpow_product D ν q
  change d * n *
      (∏ w : InfinitePlace F, ∫ z : ℂ,
        psiC (-(w.embedding (ν : F) * z)) * Fs.fC w
          (aC (Units.map w.embedding.toMonoidHom δ) * wC * nC z * P.compC w r)) =
    ∏ w : InfinitePlace F, J w
  calc
    _ = d * n * (∏ w : InfinitePlace F, C₁ w * C₂ w * J w) := by
      simp_rw [hlocal]
    _ = (d * ∏ w : InfinitePlace F, C₁ w) *
        (n * ∏ w : InfinitePlace F, C₂ w) * (∏ w : InfinitePlace F, J w) := by
      simp only [Finset.prod_mul_distrib]
      ac_rfl
    _ = _ := by rw [hδ, hν, one_mul, one_mul]

/-- Normalize the weighted Jacquet product by the ideal-domain covolume. -/
theorem whit_jacquet_product_normalization
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ}
    (Fs : GlobalSection P G s) (r : P.RP)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (ν δ : Fˣ) {z : ℂ}
    (hz : HasProd (fun v : FinPlace F =>
      ((((qv v) ^ (-FractionalIdeal.count F v 𝔞) : ℝ) : ℂ)⁻¹) *
        (((absFin v (toLoc v δ) : ℂ) ^ ((1 : ℂ) / 2 + s)) *
          ((absFin v (toLoc v ν) : ℂ) ^ (s - (1 : ℂ) / 2)) *
            G.lam v ((G.T v).σa (toLoc v δ) ((G.T v).σa (toLoc v ν)
              (jacquet (P.loc v) A (μ v)
                (rtr ((P.loc v).a (toLoc v ν) * P.compF v r) (Fs.f v))))))) z)
    (Pd : Set (InfinitePlace F → ℂ))
    (hPd : IsAddFundamentalDomain
      ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) Pd volume) :
    ((volume Pd).toReal)⁻¹ *
      (z * ∏ w : InfinitePlace F, ∫ u : ℂ,
        psiC (-(w.embedding (ν : F) * u)) * Fs.fC w
          (aC (Units.map w.embedding.toMonoidHom δ) * wC * nC u * P.compC w r)) =
      (κF F)⁻¹ *
        ((∏ᶠ v : FinPlace F, G.lam v ((G.T v).σa (toLoc v (δ * ν))
          (jacquet (P.loc v) A (μ v)
            (rtr ((P.loc v).a (toLoc v ν) * P.compF v r) (Fs.f v))))) *
          ∏ w : InfinitePlace F,
            jacquetC (rtr (aC (Units.map w.embedding.toMonoidHom ν) * P.compC w r) (Fs.fC w))) := by
  classical
  let N : ℂ := ((FractionalIdeal.absNorm 𝔞 : ℝ) : ℂ)
  let d : ℂ := ∏ᶠ v : FinPlace F,
    (absFin v (toLoc v δ) : ℂ) ^ ((1 : ℂ) / 2 + s)
  let n : ℂ := ∏ᶠ v : FinPlace F,
    (absFin v (toLoc v ν) : ℂ) ^ (s - (1 : ℂ) / 2)
  let B : ℂ := ∏ᶠ v : FinPlace F, G.lam v ((G.T v).σa (toLoc v (δ * ν))
    (jacquet (P.loc v) A (μ v)
      (rtr ((P.loc v).a (toLoc v ν) * P.compF v r) (Fs.f v))))
  let C : ℂ := ∏ w : InfinitePlace F, ∫ u : ℂ,
    psiC (-(w.embedding (ν : F) * u)) * Fs.fC w
      (aC (Units.map w.embedding.toMonoidHom δ) * wC * nC u * P.compC w r)
  let J : ℂ := ∏ w : InfinitePlace F,
    jacquetC (rtr (aC (Units.map w.embedding.toMonoidHom ν) * P.compC w r) (Fs.fC w))
  change ((volume Pd).toReal)⁻¹ * (z * C) = (κF F)⁻¹ * (B * J)
  have hnorm : z = N * d * n * B := by
    simpa only [N, d, n, B] using
      whit_bruhat_product_normalization P G μ Fs r 𝔞 h𝔞 ν δ hz
  have harch : d * n * C = J := by
    simpa only [d, n, C, J] using whit_arch_jacquet_product P G Fs r ν δ
  have hN : N ≠ 0 := by
    have hn : FractionalIdeal.absNorm 𝔞 ≠ 0 :=
      FractionalIdeal.absNorm_eq_zero_iff.not.mpr h𝔞
    dsimp only [N]
    exact_mod_cast hn
  have hvol : ((volume Pd).toReal : ℂ) = (κF F : ℂ) * N := by
    rw [ideal_domain_covolume D 𝔞 h𝔞 Pd hPd, Complex.ofReal_mul]
  calc
    ((volume Pd).toReal)⁻¹ * (z * C) =
        (κF F : ℂ)⁻¹ * (N⁻¹ * N) * (B * (d * n * C)) := by
      simp only [Complex.ofReal_inv]
      change ((volume Pd).toReal : ℂ)⁻¹ * (z * C) = _
      rw [hvol, hnorm, mul_inv_rev]
      ac_rfl
    _ = (κF F : ℂ)⁻¹ * (B * J) := by
      rw [inv_mul_cancel₀ hN, mul_one, harch]
    _ = _ := by simp only [Complex.ofReal_inv]

/-- The rational character phase turns weighted Bruhat integrals into local products. -/
theorem whit_bruhat_arch_integral
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) (r : P.RP) (ν δ : Fˣ) (ξ : F) :
    let Hfn : ∀ v : FinPlace F, v.adicCompletion F → ℂ := fun v y =>
      A.ψ v (-((toLoc v ν : v.adicCompletion F) * y)) *
        G.lam v (Fs.f v ((P.loc v).a (toLoc v δ) * (P.loc v).w *
          (P.loc v).n (Multiplicative.ofAdd y) * P.compF v r))
    let Cfn : InfinitePlace F → ℂ → ℂ := fun w z =>
      psiC (-(w.embedding (ν : F) * z)) * Fs.fC w
        (aC (Units.map w.embedding.toMonoidHom δ) * wC * nC z * P.compC w r)
    psiInf (ν : F) (infEmbA ξ) *
      (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL δ * weylGL) * nFin P ξ * nInf P x * P.q r) *
          psiInf (-(ν : F)) x) =
      (∏ᶠ v, Hfn v (algebraMap F (v.adicCompletion F) ξ)) *
        ∏ w, ∫ z : ℂ, Cfn w z ∧
    (∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
      (P.tc.rat (diagGL δ * weylGL) * nFin P ξ * nInf P x * P.q r) *
        psiInf (-(ν : F)) x‖) =
      ‖∏ᶠ v, Hfn v (algebraMap F (v.adicCompletion F) ξ)‖ *
        ∏ w, ∫ z : ℂ, ‖Cfn w z‖ := by
  classical
  dsimp only
  obtain ⟨u, hqu, hFu, hCu⟩ := nFin_components P ξ
  let t : P.RP := P.ratRP (diagGL δ) * P.ratRP weylGL * u
  have hq : P.q t = P.tc.rat (diagGL δ * weylGL) * nFin P ξ := by
    simp only [t, map_mul, P.q_ratRP, hqu]
  have hweyl {K : Type} [Field K] (φ : F →+* K) :
      Matrix.GeneralLinearGroup.map φ (weylGL (F := F)) = weylM K := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.map, weylGL, weylM]
  have haF (v : FinPlace F) : P.compF v (P.ratRP (diagGL δ)) =
      (P.loc v).a (toLoc v δ) := by
    rw [P.compF_ratRP, eisAux_scalar_glMap_diagGL, (P.loc v).sec_a]
    rfl
  have hwF (v : FinPlace F) : P.compF v (P.ratRP weylGL) = (P.loc v).w := by
    rw [P.compF_ratRP, hweyl, ← (P.loc v).sec_w]
  have haC (w : InfinitePlace F) : P.compC w (P.ratRP (diagGL δ)) =
      aC (Units.map w.embedding.toMonoidHom δ) := by
    rw [P.compC_ratRP, eisAux_scalar_glMap_diagGL]
    rfl
  have hwC (w : InfinitePlace F) : P.compC w (P.ratRP weylGL) = wC := by
    rw [P.compC_ratRP, hweyl]
    rfl
  have hcompF (v : FinPlace F) : P.compF v (t * r) =
      (P.loc v).a (toLoc v δ) * (P.loc v).w *
        (P.loc v).n (Multiplicative.ofAdd (algebraMap F (v.adicCompletion F) ξ)) *
          P.compF v r := by
    simp only [t, map_mul, haF, hwF, hFu]
  have hcompC (w : InfinitePlace F) : P.compC w t =
      aC (Units.map w.embedding.toMonoidHom δ) * wC := by
    simp only [t, map_mul, haC, hwC, hCu, mul_one]
  let α : FinPlace F → ℂ := fun v => G.lam v
    (Fs.f v ((P.loc v).a (toLoc v δ) * (P.loc v).w *
      (P.loc v).n (Multiplicative.ofAdd (algebraMap F (v.adicCompletion F) ξ)) *
        P.compF v r))
  let χ : FinPlace F → ℂ := fun v =>
    A.ψ v (-((toLoc v ν : v.adicCompletion F) * algebraMap F (v.adicCompletion F) ξ))
  let β : FinPlace F → ℂ := fun v => χ v * α v
  let c : ℂ := psiInf (ν : F) (infEmbA ξ)
  let fc : InfinitePlace F → ℂ → ℂ := fun w z =>
    psiC (-(w.embedding (ν : F) * z)) * Fs.fC w
      (aC (Units.map w.embedding.toMonoidHom δ) * wC * nC z * P.compC w r)
  have hα : Function.HasFiniteMulSupport α := by
    simpa only [Function.HasFiniteMulSupport, α, hcompF] using
      (scalarOf_q P G Fs (t * r)).1
  have hχeq (v : FinPlace F) :
      χ v = A.ψ v (-algebraMap F (v.adicCompletion F) ((ν : F) * ξ)) := by
    dsimp only [χ]
    change A.ψ v (-(algebraMap F (v.adicCompletion F) (ν : F) *
      algebraMap F (v.adicCompletion F) ξ)) = _
    rw [map_mul]
  obtain ⟨hχ0, hc0⟩ := whit_rational_character_product D A (ν : F) ξ
  have hχ : Function.HasFiniteMulSupport χ := by
    simpa only [Function.HasFiniteMulSupport,
      show χ = (fun v : FinPlace F => A.ψ v
        (-algebraMap F (v.adicCompletion F) ((ν : F) * ξ))) from funext hχeq] using hχ0
  have hc : c = ∏ᶠ v, χ v := by
    calc
      _ = ∏ᶠ v : FinPlace F, A.ψ v
          (-algebraMap F (v.adicCompletion F) ((ν : F) * ξ)) := hc0
      _ = _ := (finprod_congr hχeq).symm
  have hprod : (∏ᶠ v, β v) = c * ∏ᶠ v, α v := by
    dsimp only [β]
    rw [finprod_mul_distrib hχ hα, ← hc]
  have hcnorm : ‖c‖ = 1 :=
    (whit_psiInf_character (ν : F) ν.ne_zero).2.1 (infEmbA ξ)
  obtain ⟨hbase, hnorm⟩ := whit_arch_integral_product_lifts P G Fs t r (ν : F)
  have hI :
      (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL δ * weylGL) * nFin P ξ * nInf P x * P.q r) *
          psiInf (-(ν : F)) x) =
        (∏ᶠ v, α v) * ∏ w, ∫ z : ℂ, fc w z := by
    simpa only [hq, hcompF, hcompC, α, fc] using hbase
  have hNorm :
      (∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL δ * weylGL) * nFin P ξ * nInf P x * P.q r) *
          psiInf (-(ν : F)) x‖) =
        ‖∏ᶠ v, α v‖ * ∏ w, ∫ z : ℂ, ‖fc w z‖ := by
    simpa only [hq, hcompF, hcompC, α, fc] using hnorm
  constructor
  · change c *
      (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL δ * weylGL) * nFin P ξ * nInf P x * P.q r) *
          psiInf (-(ν : F)) x) =
        (∏ᶠ v, β v) * ∏ w, ∫ z : ℂ, fc w z
    rw [hI, hprod, mul_assoc]
  · change
      (∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL δ * weylGL) * nFin P ξ * nInf P x * P.q r) *
          psiInf (-(ν : F)) x‖) =
        ‖∏ᶠ v, β v‖ * ∏ w, ∫ z : ℂ, ‖fc w z‖
    rw [hprod, norm_mul, hcnorm, one_mul]
    exact hNorm


end Eis

end ArtinPrimitiveRoots.A1.Theta
