import ArtinPrimitiveRoots.Theta.EisPart032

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

/-- The summable delta-series defines a multilinear form by tsum_add and tsum_smul. -/
theorem whit_tensor_multilinear (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re)
    (Fs : GlobalSection P G s) (x0 : P.RP) :
    ∃ Λ : MultilinearMap ℂ (fun v : S.Sf => (G.T v.1).V) ℂ,
      ∀ z, Λ z = (κF F)⁻¹ * ∑' δ, whitTensorTerm P G μ Fs x0 z δ := by
  let term (δ : Fˣ ⧸ G.Δ) :
      MultilinearMap ℂ (fun v : S.Sf => (G.T v.1).V) ℂ :=
    whitExteriorTerm P G μ Fs x0 δ •
      (MultilinearMap.mkPiAlgebra ℂ S.Sf ℂ).compLinearMap
        (fun v => (G.lam v.1).comp
          ((G.T v.1).σa (toLoc v.1 (Quotient.out δ))))
  have hterm (δ : Fˣ ⧸ G.Δ) (z : ∀ v : S.Sf, (G.T v.1).V) :
      term δ z = whitTensorTerm P G μ Fs x0 z δ := by
    rfl
  have hsum (z : ∀ v : S.Sf, (G.T v.1).V) : Summable (fun δ => term δ z) := by
    simpa only [hterm] using (whitTensorTerm_summable P G μ hs Fs x0 z).of_norm
  let Λ0 : MultilinearMap ℂ (fun v : S.Sf => (G.T v.1).V) ℂ :=
    { toFun := fun z => ∑' δ, term δ z
      map_update_add' := by
        intro _ z v x y
        simp_rw [MultilinearMap.map_update_add]
        exact (hsum (Function.update z v x)).tsum_add (hsum (Function.update z v y))
      map_update_smul' := by
        intro _ z v c x
        simp_rw [MultilinearMap.map_update_smul]
        exact (hsum (Function.update z v x)).tsum_const_smul c }
  refine ⟨(κF F)⁻¹ • Λ0, ?_⟩
  intro z
  change (κF F)⁻¹ * (∑' δ, term δ z) =
    (κF F)⁻¹ * ∑' δ, whitTensorTerm P G μ Fs x0 z δ
  simp_rw [hterm]

/-- Separate the finite S-product and the fixed exterior product at a common lift. -/
theorem whit_tensor_formula (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re)
    (Fs : GlobalSection P G s) (x0 : P.RP) (Fs' : GlobalSection P G s) (x : P.RP)
    (hext : ∀ v, v ∉ S.Sf → Fs'.f v = Fs.f v) (hC : Fs'.fC = Fs.fC)
    (hx : ∀ v, v ∉ S.Sf → P.compF v x = P.compF v x0) :
    whittakerE P G μ Fs' (P.q x) =
      ((κF F)⁻¹ * ∑' δ, whitTensorTerm P G μ Fs x0
        (fun v => jacquet (P.loc v.1) A (μ v.1) (rtr (P.compF v.1 x) (Fs'.f v.1))) δ) *
      ∏ w, jacquetC (rtr (P.compC w x) (Fs'.fC w)) := by
  let z (v : S.Sf) : (G.T v.1).V :=
    jacquet (P.loc v.1) A (μ v.1) (rtr (P.compF v.1 x) (Fs'.f v.1))
  let a (δ : Fˣ ⧸ G.Δ) (v : FinPlace F) : ℂ :=
    G.lam v ((G.T v).σa (toLoc v (Quotient.out δ))
      (jacquet (P.loc v) A (μ v) (rtr (P.compF v x) (Fs'.f v))))
  let C := ∏ w, jacquetC (rtr (P.compC w x) (Fs'.fC w))
  have hprod (δ : Fˣ ⧸ G.Δ) : (∏ᶠ v, a δ v) = whitTensorTerm P G μ Fs x0 z δ := by
    have hfin : (Function.mulSupport (a δ)).Finite :=
      whit_finite_mulSupport P G μ Fs' x (Quotient.out δ)
    have hsplit := finprod_mem_union' (f := a δ)
      (show Disjoint (S.Sf : Set (FinPlace F)) (S.Sf : Set (FinPlace F))ᶜ
        from disjoint_compl_right)
      (hfin.subset (fun _ hv => hv.2)) (hfin.subset (fun _ hv => hv.2))
    simp only [Set.union_compl_self, finprod_mem_univ] at hsplit
    rw [← finprod_set_coe_eq_finprod_mem (S.Sf : Set (FinPlace F)),
      ← finprod_set_coe_eq_finprod_mem (S.Sf : Set (FinPlace F))ᶜ] at hsplit
    change (∏ᶠ v, a δ v) = (∏ᶠ v : S.Sf, a δ v.1) *
      (∏ᶠ v : {v : FinPlace F // v ∉ S.Sf}, a δ v.1) at hsplit
    rw [finprod_eq_prod_of_fintype (fun v : S.Sf => a δ v.1)] at hsplit
    have hExt : (∏ᶠ v : {v : FinPlace F // v ∉ S.Sf}, a δ v.1) =
        whitExteriorTerm P G μ Fs x0 δ := by
      unfold whitExteriorTerm
      apply finprod_congr
      intro v
      dsimp only [a]
      rw [hext v.1 v.property, hx v.1 v.property]
    rw [hExt] at hsplit
    simpa only [whitTensorTerm, a, z, mul_comm] using hsplit
  rw [whit_atLift P G μ hs Fs' x]
  change (κF F)⁻¹ * (∑' δ, (∏ᶠ v, a δ v) * C) =
    ((κF F)⁻¹ * ∑' δ, whitTensorTerm P G μ Fs x0 z δ) * C
  simp_rw [hprod]
  rw [((whitTensorTerm_summable P G μ hs Fs x0 z).of_norm).tsum_mul_right C]
  simp only [mul_assoc]

/-- **eis:multilinear** (linearity at the places of `S_f`): with the exterior and complex data fixed,
`W_E(g)` is a multilinear form in the local Jacquet vectors at `S_f`. The convergence half-plane
is required for the defining `tsum`. -/
theorem whittakerE_multilinear (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (Fs : GlobalSection P G s) (x0 : P.RP)
    (hs : (1 / 2 : ℝ) < s.re) :
    ∃ Λ : MultilinearMap ℂ (fun v : S.Sf => (G.T v.1).V) ℂ,
      ∀ (Fs' : GlobalSection P G s) (x : P.RP), (∀ v, v ∉ S.Sf → Fs'.f v = Fs.f v) →
        Fs'.fC = Fs.fC → (∀ v, v ∉ S.Sf → P.compF v x = P.compF v x0) →
        whittakerE P G μ Fs' (P.q x) =
          Λ (fun v => jacquet (P.loc v.1) A (μ v.1) (rtr (P.compF v.1 x) (Fs'.f v.1))) *
            ∏ w, jacquetC (rtr (P.compC w x) (Fs'.fC w)) := by
  obtain ⟨Λ, hΛ⟩ := whit_tensor_multilinear P G μ hs Fs x0
  refine ⟨Λ, ?_⟩
  intro Fs' x hext hC hx
  rw [hΛ]
  exact whit_tensor_formula P G μ hs Fs x0 Fs' x hext hC hx


end Eis

end ArtinPrimitiveRoots.A1.Theta
