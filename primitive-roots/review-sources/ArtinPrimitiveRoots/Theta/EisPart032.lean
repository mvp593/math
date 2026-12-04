import ArtinPrimitiveRoots.Theta.EisPart031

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

/-- Smoothness at the finite places gives a nonzero integral ideal of periods. -/
theorem whit_finite_period (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) (g : P.tc.G) :
    ∃ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F, 𝔞 ≠ 0 ∧
      (∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∃ a : 𝓞 F, (a : F) = ξ) ∧
      ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
        scalarOf P G Fs.f Fs.fC (h * (g⁻¹ * nFin P ξ * g)) =
          scalarOf P G Fs.f Fs.fC h := by
  classical
  obtain ⟨x, hx⟩ := P.q_surj g
  let bad : Set (FinPlace F) :=
    {v | ∃ hv : v ∉ S.Sf, P.compF v x ∉ (P.tame v hv).Kmax}
  have hbad : bad.Finite := P.comp_restricted x
  let E : Finset (FinPlace F) := Fs.T0 ∪ hbad.toFinset
  have hsmooth (v : E) : ∃ m, (P.loc v.1).m0 ≤ m ∧
      ∀ h, ∀ k ∈ (P.loc v.1).Kc m,
        rtr (P.compF v.1 x) (Fs.f v.1) (h * k) =
          rtr (P.compF v.1 x) (Fs.f v.1) h :=
    ((Fs.f_sec v.1).rtr (P.compF v.1 x)).2.2
  choose m hm hfix using hsmooth
  obtain ⟨I, hI, hIval⟩ := whit_small_ideal E m
  refine ⟨(I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F),
    FractionalIdeal.coeIdeal_ne_zero.mpr hI, ?_, ?_⟩
  · intro ξ hξ
    obtain ⟨a, haI, haξ⟩ :=
      (FractionalIdeal.mem_coeIdeal (nonZeroDivisors (𝓞 F))).mp hξ
    exact ⟨a, haξ⟩
  · intro ξ hξ h
    obtain ⟨a, haI, rfl⟩ :=
      (FractionalIdeal.mem_coeIdeal (nonZeroDivisors (𝓞 F))).mp hξ
    have hloc (v : FinPlace F) (u : (P.loc v).L) :
        Fs.f v (u * ((P.compF v x)⁻¹ *
          (P.loc v).n (Multiplicative.ofAdd
            (algebraMap F (v.adicCompletion F) (a : F))) * P.compF v x)) = Fs.f v u := by
      by_cases hvE : v ∈ E
      · let vE : E := ⟨v, hvE⟩
        have hball : algebraMap F (v.adicCompletion F) (a : F) ∈ ball v (m vE) := by
          change Valued.v (algebraMap F (v.adicCompletion F) (a : F)) ≤
            WithZero.exp (-(m vE : ℤ))
          have hval := hIval a haI vE
          change Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) a) ≤
            WithZero.exp (-(m vE : ℤ)) at hval
          rw [IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F)] at hval
          exact hval
        have hlocal := hfix vE (u * (P.compF v x)⁻¹)
          ((P.loc v).n (Multiplicative.ofAdd
            (algebraMap F (v.adicCompletion F) (a : F))))
          ((P.loc v).n_Kc (m vE) (hm vE) _ hball)
        simpa only [vE, rtr, mul_assoc, inv_mul_cancel, mul_one] using hlocal
      · have hvT : v ∉ Fs.T0 := fun hv => hvE (Finset.mem_union.mpr (Or.inl hv))
        have hvS : v ∉ S.Sf := fun hv => hvT (Fs.sub hv)
        have hxK : P.compF v x ∈ (P.tame v hvS).Kmax := by
          by_contra hout
          apply hvE
          apply Finset.mem_union.mpr
          exact Or.inr (hbad.mem_toFinset.mpr ⟨hvS, hout⟩)
        have haint : algebraMap F (v.adicCompletion F) (a : F) ∈
            v.adicCompletionIntegers F := by
          change ((a : F) : v.adicCompletion F) ∈ v.adicCompletionIntegers F
          rw [HeightOneSpectrum.mem_adicCompletionIntegers,
            v.valuedAdicCompletion_eq_valuation']
          exact v.valuation_le_one a
        have hnK := (P.tame v hvS).n_mem _ haint
        exact (Fs.f_sph v hvT).2 u _
          ((P.tame v hvS).Kmax.mul_mem
            ((P.tame v hvS).Kmax.mul_mem ((P.tame v hvS).Kmax.inv_mem hxK) hnK) hxK)
    obtain ⟨y, hy, hyF, hyC⟩ := whit_nFin_lift P (a : F)
    obtain ⟨z, hz⟩ := P.q_surj h
    have hq : P.q (z * (x⁻¹ * y * x)) = h * (g⁻¹ * nFin P (a : F) * g) := by
      simp only [map_mul, map_inv, hx, hy, hz]
    rw [← hq, ← hz]
    apply eisAux_scalarOf_lift_components Fs (z * (x⁻¹ * y * x)) z
    · intro v
      simp only [map_mul, map_inv, hyF v]
      exact congrArg (G.lam v) (hloc v (P.compF v z))
    · intro w
      simp only [map_mul, map_inv, hyC w, mul_one, inv_mul_cancel, one_mul]

/-- Choose an adapted period ideal, a domain, and the dual character condition. -/
theorem whit_period_exists (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) (g : P.tc.G) :
    ∃ (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
      (Pd : Set (InfinitePlace F → ℂ)), 𝔞 ≠ 0 ∧
      (∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
        scalarOf P G Fs.f Fs.fC (h * (g⁻¹ * nFin P ξ * g)) =
          scalarOf P G Fs.f Fs.fC h) ∧
      IsAddFundamentalDomain
        ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) Pd volume ∧
      ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), psiInf (1 : F) (infEmbA ξ) = 1 := by
  obtain ⟨𝔞, h𝔞, hint, hfix⟩ := whit_finite_period P G Fs g
  obtain ⟨Pd, hPd⟩ := whit_fractional_lattice_domain D 𝔞 h𝔞
  refine ⟨𝔞, Pd, h𝔞, hfix, hPd, ?_⟩
  intro ξ hξ
  obtain ⟨a, rfl⟩ := hint ξ hξ
  simpa only [psiInf, infEmbA, map_one, one_mul, RingHom.pi_apply] using
    whit_integral_inf_character D S A a

theorem whit_rightInvariant (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re)
    (Fs : GlobalSection P G s) (k : P.tc.G)
    (hk : ∀ h, scalarOf P G Fs.f Fs.fC (h * k) = scalarOf P G Fs.f Fs.fC h)
    (g : P.tc.G) : whittakerE P G μ Fs (g * k) = whittakerE P G μ Fs g := by
  obtain ⟨𝔞, Pd, h𝔞, hfix, hPd, hν⟩ := whit_period_exists P G Fs g
  have hkInv (h : P.tc.G) :
      scalarOf P G Fs.f Fs.fC (h * k⁻¹) = scalarOf P G Fs.f Fs.fC h := by
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using (hk (h * k⁻¹)).symm
  have hfixk (ξ : F) (hξ : ξ ∈ (𝔞 : Submodule (𝓞 F) F)) (h : P.tc.G) :
      scalarOf P G Fs.f Fs.fC (h * ((g * k)⁻¹ * nFin P ξ * (g * k))) =
        scalarOf P G Fs.f Fs.fC h := by
    calc
      _ = scalarOf P G Fs.f Fs.fC
          (((h * k⁻¹) * (g⁻¹ * nFin P ξ * g)) * k) := by congr 1; group
      _ = scalarOf P G Fs.f Fs.fC ((h * k⁻¹) * (g⁻¹ * nFin P ξ * g)) := hk _
      _ = scalarOf P G Fs.f Fs.fC (h * k⁻¹) := hfix ξ hξ _
      _ = scalarOf P G Fs.f Fs.fC h := hkInv h
  have hdiag : diagGL (1 : Fˣ) = 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagGL, Matrix.one_apply]
  have hwg := eisenstein_whittaker P G μ hs Fs g 𝔞 h𝔞 hfix Pd hPd (1 : Fˣ) hν
  have hwgk := eisenstein_whittaker P G μ hs Fs (g * k) 𝔞 h𝔞 hfixk Pd hPd (1 : Fˣ) hν
  rw [hdiag, map_one, one_mul] at hwg hwgk
  have hE := (eisenstein_automorphic P G hs Fs).2.2 k hk
  have htorus : torusCoeff P (eisenstein P G Fs) (g * k) Pd (1 : F) =
      torusCoeff P (eisenstein P G Fs) g Pd (1 : F) := by
    unfold torusCoeff
    congr 1
    apply congrArg (fun f : (InfinitePlace F → ℂ) → ℂ => ∫ x in Pd, f x)
    funext x
    rw [show nInf P x * (g * k) = (nInf P x * g) * k by simp only [mul_assoc], hE]
  exact hwgk.symm.trans (htorus.trans hwg)

/-- **eis:whittaker-equiv**: `W_E` is genuine, `(N(F_S), e)`- and `(N(K_v), ψ_v)`-equivariant,
right-invariant like the sections, and vanishes at `a(ν)g` for `ν` outside the dual lattice. -/
theorem whittakerE_equiv (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re) (Fs : GlobalSection P G s) :
    (∀ ζ g, whittakerE P G μ Fs (P.tc.z ζ * g) = ((ζ : ℂˣ) : ℂ) * whittakerE P G μ Fs g) ∧
    (∀ x g, whittakerE P G μ Fs (P.tc.nS (Multiplicative.ofAdd x) * g) =
      S.e A x * whittakerE P G μ Fs g) ∧
    (∀ v, v ∉ S.Sf → ∀ x g, whittakerE P G μ Fs (P.tc.n v (Multiplicative.ofAdd x) * g) =
      A.ψ v x * whittakerE P G μ Fs g) ∧
    (∀ k : P.tc.G, (∀ h, scalarOf P G Fs.f Fs.fC (h * k) = scalarOf P G Fs.f Fs.fC h) →
      ∀ g, whittakerE P G μ Fs (g * k) = whittakerE P G μ Fs g) := by
  exact ⟨whit_center P G μ hs Fs, whit_unipotentS P G μ hs Fs,
    whit_unipotentExterior P G μ hs Fs, whit_rightInvariant P G μ hs Fs⟩

/-- The exterior Jacquet product, which stays fixed as the S-part varies. -/
def whitExteriorTerm (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (Fs : GlobalSection P G s)
    (x0 : P.RP) (δ : Fˣ ⧸ G.Δ) : ℂ :=
  ∏ᶠ v : {v : FinPlace F // v ∉ S.Sf}, G.lam v.1 ((G.T v.1).σa
    (toLoc v.1 (Quotient.out δ))
    (jacquet (P.loc v.1) A (μ v.1) (rtr (P.compF v.1 x0) (Fs.f v.1))))

def whitTensorTerm (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (Fs : GlobalSection P G s)
    (x0 : P.RP) (z : ∀ v : S.Sf, (G.T v.1).V) (δ : Fˣ ⧸ G.Δ) : ℂ :=
  whitExteriorTerm P G μ Fs x0 δ *
    ∏ v : S.Sf, G.lam v.1 ((G.T v.1).σa (toLoc v.1 (Quotient.out δ)) (z v))

/-- Summability on basis tensors extends to every tensor in the finite dimensional S-part. -/
theorem whitTensorTerm_summable (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re)
    (Fs : GlobalSection P G s) (x0 : P.RP) (z : ∀ v : S.Sf, (G.T v.1).V) :
    Summable (fun δ : Fˣ ⧸ G.Δ => ‖whitTensorTerm P G μ Fs x0 z δ‖) := by
  let E := Fs.T0 ∪ (P.comp_restricted x0).toFinset
  have hE : Fs.T0 ⊆ E := Finset.subset_union_left
  have hcomp (v : FinPlace F) (hv : v ∉ E) :
      P.compF v x0 ∈ (P.tame v (fun h => hv (hE (Fs.sub h)))).Kmax := by
    by_contra hk
    apply hv
    apply Finset.mem_union_right
    exact (P.comp_restricted x0).mem_toFinset.mpr
      ⟨(fun h => hv (hE (Fs.sub h))), hk⟩
  let w (v : FinPlace F) : (G.T v).V :=
    if hv : v ∈ S.Sf then z ⟨v, hv⟩
    else jacquet (P.loc v) A (μ v) (rtr (P.compF v x0) (Fs.f v))
  have hw (v : FinPlace F) (hv : v ∉ E) : w v =
      jacquet (P.loc v) A (μ v) (rtr (P.compF v x0) (Fs.f v)) := by
    have hvS : v ∉ S.Sf := fun h => hv (hE (Fs.sub h))
    simp only [w, dif_neg hvS]
  have hsum := whit_jacquet_family_summable P G μ hs Fs x0 E hE hcomp w hw
  let a (δ : Fˣ ⧸ G.Δ) (v : FinPlace F) : ℂ :=
    G.lam v ((G.T v).σa (toLoc v (Quotient.out δ)) (w v))
  have hfin (δ : Fˣ ⧸ G.Δ) : (Function.mulSupport (a δ)).Finite := by
    refine (S.Sf.finite_toSet.union
      (whit_finite_mulSupport P G μ Fs x0 (Quotient.out δ))).subset ?_
    intro v hv
    by_cases hvS : v ∈ S.Sf
    · exact Or.inl hvS
    · refine Or.inr ?_
      change G.lam v ((G.T v).σa (toLoc v (Quotient.out δ)) (w v)) ≠ 1 at hv
      change G.lam v ((G.T v).σa (toLoc v (Quotient.out δ))
        (jacquet (P.loc v) A (μ v) (rtr (P.compF v x0) (Fs.f v)))) ≠ 1
      simpa only [w, dif_neg hvS] using hv
  have heq (δ : Fˣ ⧸ G.Δ) : (∏ᶠ v, a δ v) = whitTensorTerm P G μ Fs x0 z δ := by
    have hsplit := finprod_mem_union' (f := a δ)
      (show Disjoint (S.Sf : Set (FinPlace F)) (S.Sf : Set (FinPlace F))ᶜ
        from disjoint_compl_right)
      ((hfin δ).subset (fun _ hv => hv.2))
      ((hfin δ).subset (fun _ hv => hv.2))
    simp only [Set.union_compl_self, finprod_mem_univ] at hsplit
    rw [← finprod_set_coe_eq_finprod_mem (S.Sf : Set (FinPlace F)),
      ← finprod_set_coe_eq_finprod_mem (S.Sf : Set (FinPlace F))ᶜ] at hsplit
    change (∏ᶠ v, a δ v) = (∏ᶠ v : S.Sf, a δ v.1) *
      (∏ᶠ v : {v : FinPlace F // v ∉ S.Sf}, a δ v.1) at hsplit
    rw [finprod_eq_prod_of_fintype (fun v : S.Sf => a δ v.1)] at hsplit
    have hS : (∏ v : S.Sf, a δ v.1) =
        ∏ v : S.Sf, G.lam v.1 ((G.T v.1).σa (toLoc v.1 (Quotient.out δ)) (z v)) := by
      apply Finset.prod_congr rfl
      intro v _
      simp only [a, w, dif_pos v.property]
    have hExt : (∏ᶠ v : {v : FinPlace F // v ∉ S.Sf}, a δ v.1) =
        whitExteriorTerm P G μ Fs x0 δ := by
      unfold whitExteriorTerm
      apply finprod_congr
      intro v
      simp only [a, w, dif_neg v.property]
    rw [hS, hExt] at hsplit
    simpa only [whitTensorTerm, mul_comm] using hsplit
  change Summable (fun δ : Fˣ ⧸ G.Δ => ‖∏ᶠ v, a δ v‖) at hsum
  exact hsum.congr (fun δ => congrArg norm (heq δ))


end Eis

end ArtinPrimitiveRoots.A1.Theta
