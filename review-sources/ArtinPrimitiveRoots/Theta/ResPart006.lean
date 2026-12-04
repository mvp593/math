import ArtinPrimitiveRoots.Theta.ResPart005

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-RES -/

section Res

open MeasureTheory Filter Topology

variable {D : FieldData F} {CE : ℕ} {condη : Ideal (𝓞 F)} {S : SData F CE condη}
  {H : HilbertData F} {A : AddCharData F}

/-- **res:linear-translate**: `θ` is linear in the section at one place and right translation of
that section translates `θ`. -/
theorem theta_linear_translate {P : CoverPackage D S H A} {G : GlobalDatum P}
    {μ : ∀ v : FinPlace F, LocHaar v} (v0 : FinPlace F) (Fam Fam' Fam'' : AnalyticFamily P G μ)
    (C : ContinuedEis Fam) (C' : ContinuedEis Fam') (C'' : ContinuedEis Fam'') :
    ((∀ s, ∀ v, v ≠ v0 → (Fam'.sec s).f v = (Fam.sec s).f v ∧ (Fam''.sec s).f v = (Fam.sec s).f v) →
      ∀ c : ℂ, (∀ s, (Fam''.sec s).f v0 = (Fam.sec s).f v0 + c • (Fam'.sec s).f v0) →
        C''.theta = C.theta + c • C'.theta) ∧
    (∀ h : (P.loc v0).L, (∀ s, ∀ v, v ≠ v0 → (Fam'.sec s).f v = (Fam.sec s).f v) →
      (∀ s, (Fam'.sec s).f v0 = rtr h ((Fam.sec s).f v0)) →
        ∀ g, C'.theta g = C.theta (g * P.emb v0 h)) := by
  constructor
  · intro hext c hlocal
    exact residue_affine Fam Fam' Fam'' C C' C'' c
      ((family_series_linear_translate v0 Fam Fam' Fam'').1 hext c hlocal)
  · intro h hext hlocal g
    have hseries : Set.EqOn (fun s => C'.E s g)
        (fun s => C.E s (g * P.emb v0 h)) (Metric.ball (5 / 2 : ℂ) (1 / 2)) := by
      intro s hs
      change C'.E s g = C.E s (g * P.emb v0 h)
      rw [C'.E_series s hs, C.E_series s hs]
      exact (family_series_linear_translate v0 Fam Fam' Fam'').2 h hext hlocal s hs g
    exact (continuedEis_component_unique C'.ε C.ε C'.ε_pos C.ε_pos
      (fun s => C'.E s g) (fun s => C.E s (g * P.emb v0 h))
      (C'.theta g) (C.theta (g * P.emb v0 h))
      (C'.E_analytic g) (C.E_analytic _) hseries (C'.laurent g) (C.laurent _)).2

/-- Supply the package proof modules with the frozen residue interfaces. -/
def resAux_thetaResidueLaws {P : CoverPackage D S H A} {G : GlobalDatum P}
    {μ : ∀ v : FinPlace F, LocHaar v} : ThetaResidueLaws P G μ where
  continuation := exists_continuedEis
  fourierCoeff := theta_fourierCoeff
  equiv := thetaWhit_equiv
  dependsOnM := theta_depends_on_M
  linearTranslate := theta_linear_translate

/-- **res:exterior-whittaker**: at `v0 ∉ S`, `M(1/6) f ↦ W_θ(g)` (`g` commuting with the `v0`-part)
is a well-defined Whittaker functional on `Θ_{v0}`; P-LOCAL-WHIT then makes it unique. -/
theorem theta_exterior_whittaker {P : CoverPackage D S H A} {G : GlobalDatum P}
    {μ : ∀ v : FinPlace F, LocHaar v} (Fam : AnalyticFamily P G μ) (v0 : FinPlace F)
    (hv0 : v0 ∉ S.Sf) (g : P.tc.G) (hg : ∀ h : (P.loc v0).L, g * P.emb v0 h = P.emb v0 h * g) :
    ∃ Λ : ((P.loc v0).L → (G.T v0).V) →ₗ[ℂ] ℂ,
      IsWhittakerOn (P.loc v0) A (thetaSpace (P.loc v0) (G.T v0) (μ v0)) Λ ∧
      ∀ (Fam' : AnalyticFamily P G μ) (C' : ContinuedEis Fam'),
        Fam'.T0 = insert v0 Fam.T0 → (∀ s, ∀ v, v ≠ v0 → (Fam'.sec s).f v = (Fam.sec s).f v) →
          thetaWhit C' g = Λ (intertwine (P.loc v0) (μ v0) ((Fam'.sec (1 / 6)).f v0)) := by
  obtain ⟨Λ, hΛ⟩ := theta_lambda_descent Fam v0 hv0 g resAux_thetaResidueLaws
  refine ⟨Λ, theta_lambda_whittaker Fam v0 hv0 g hg resAux_thetaResidueLaws Λ hΛ, ?_⟩
  intro Fam' C' hT hext
  exact hΛ Fam' C' ⟨hT, hext⟩

/-- **res:root-generation**: at a tame place the root subgroups generate a nontrivial central element. -/
theorem center_mem_root_closure {D : FieldData F} {H : HilbertData F} {v : FinPlace F}
    (L : FinLocalCover D H v) (hv : (6 : 𝓞 F) ∉ v.asIdeal) :
    ∃ ζ : rootsOfUnity 3 ℂ, ζ ≠ 1 ∧ L.z ζ ∈ Subgroup.closure (Set.range L.n ∪ Set.range L.nbar) := by
  obtain ⟨t, u, hne⟩ := square_pairing_nontrivial D H v
  exact ⟨_, hne, root_square_commutator L t u
    (root_square_lift L t) (root_square_lift L u)⟩

/-- **res:nonzero**: a nonzero `θ` has a nonzero Whittaker coefficient. -/
theorem thetaWhit_ne_zero {P : CoverPackage D S H A} {G : GlobalDatum P}
    {μ : ∀ v : FinPlace F, LocHaar v} (Fam : AnalyticFamily P G μ) (C : ContinuedEis Fam)
    (hθ : ∃ g, C.theta g ≠ 0) : ∃ g, thetaWhit C g ≠ 0 := by
  classical
  by_contra h
  have hW : ∀ g, thetaWhit C g = 0 := by simpa only [not_exists, not_not] using h
  have hcoeff : ∀ (g : P.tc.G)
      (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
      (Pd : Set (InfinitePlace F → ℂ)) (ν : Fˣ),
      FourierAdaptedDomain Fam.sec g 𝔞 Pd (ν : F) →
        torusCoeff P C.theta g Pd (ν : F) = 0 := by
    intro g 𝔞 Pd ν hdom
    exact (theta_fourierCoeff Fam C g 𝔞 hdom.1 hdom.2.1 Pd hdom.2.2.1
      hdom.2.2.2.1 ν hdom.2.2.2.2).trans (hW _)
  have harch := residue_arch_invariant_of_nonzero_coeff_zero Fam C Fam.fourierHyp hcoeff
  obtain ⟨v, hv⟩ := exists_exterior_finPlace S
  have hn := residue_exterior_upper_invariant_of_arch_invariant Fam C harch v hv
  have hnbar := residue_exterior_lower_invariant_of_upper_invariant Fam C v hv hn
  obtain ⟨g, hg⟩ := hθ
  exact hg (root_invariant_genuine_zero (P := P) v hv C.theta (residue_genuine Fam C)
    (fun t g => hn (Multiplicative.toAdd t) g)
    (fun t g => hnbar (Multiplicative.toAdd t) g) g)

/-- Normalized exceptional sections give a nonzero constant torus coefficient. -/
theorem normalized_family_constantCoeff_ne_zero {P : CoverPackage D S H A}
    {G : GlobalDatum P} {μ : ∀ v : FinPlace F, LocHaar v}
    (Fam : AnalyticFamily P G μ) (C : ContinuedEis Fam)
    (hT : Fam.T0 = S.Sf)
    (h1 : ∀ v ∈ S.Sf,
      G.lam v (intertwine (P.loc v) (μ v) ((Fam.sec (1 / 6)).f v) 1) = 1)
    (hzero : ∀ v ∈ S.Sf, ∀ y : (v.adicCompletion F)ˣ, y ∉ G.Alag v →
      G.lam v ((G.T v).σa y
        (intertwine (P.loc v) (μ v) ((Fam.sec (1 / 6)).f v) 1)) = 0) :
    ∃ Pd : Set (InfinitePlace F → ℂ), torusCoeff P C.theta 1 Pd 0 ≠ 0 := by
  obtain ⟨𝔞, Pd, hdom, _⟩ := theta_adapted_domain_exists Fam.fourierHyp 1
  refine ⟨Pd, ?_⟩
  rw [theta_constantTerm Fam C 1 𝔞 hdom.1 hdom.2.1 Pd hdom.2.2.1 hdom.2.2.2.1]
  have hM : fourierRawM μ Fam.sec (1 / 6) =
      scalarOf P G (famM Fam) (fun _ => intertwineC (sphC (1 / 6))) := by
    funext h
    unfold fourierRawM
    congr 1
    · funext v
      unfold famM
      simp only [Fam.T0_eq]
    · funext w
      rw [Fam.fC_sph]
  have hsum := normalized_intertwined_torus_sum_ne_zero G μ Fam hT h1 hzero
  have hd : (NumberField.discr F : ℝ) ≠ 0 := by
    exact_mod_cast NumberField.discr_ne_zero F
  have hkpos : 0 < κF F := by
    exact mul_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)
      (Real.sqrt_pos.2 (abs_pos.2 hd))
  have hk : (((κF F)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (ne_of_gt hkpos)
  apply mul_ne_zero (mul_ne_zero hk (resCprod_ne_zero Fam.T0))
  simpa only [hM, mul_one] using hsum

/-- **res:theta-exists**: big-cell sections at `S_f` and spherical sections elsewhere give `θ ≠ 0`.
C6 of `sol-gate-theta` requires the cube-containing Lagrangian global datum. -/
theorem exists_theta_ne_zero (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) :
    ∃ (Fam : AnalyticFamily P G μ) (C : ContinuedEis Fam), Fam.T0 = S.Sf ∧
      (∀ v ∈ S.Sf, ∃ φ : v.adicCompletion F → (G.T v).V, IsLocallyConstant φ ∧ HasCompactSupport φ ∧
        ∀ s, (Fam.sec s).f v = bigCell (P.loc v) (G.T v) s φ) ∧ ∃ g, C.theta g ≠ 0 := by
  obtain ⟨Fam, hT, hcell, h1, hzero⟩ := normalized_bigCell_family P G μ
  obtain ⟨C⟩ := exists_continuedEis Fam
  obtain ⟨Pd, hcoeff⟩ := normalized_family_constantCoeff_ne_zero Fam C hT h1 hzero
  have htheta : ∃ g, C.theta g ≠ 0 := by
    by_contra h
    have hz : ∀ g, C.theta g = 0 := by simpa only [not_exists, not_not] using h
    apply hcoeff
    simp [torusCoeff, hz]
  exact ⟨Fam, C, hT, hcell, htheta⟩

/-- **res:theta-multilinear**: with the data outside `S_f` fixed, `W_θ(g)` is a multilinear form in
the local Jacquet vectors at `S_f` at `s0`, times the complex spherical Jacquet values. -/
theorem thetaWhit_multilinear {P : CoverPackage D S H A} {G : GlobalDatum P}
    {μ : ∀ v : FinPlace F, LocHaar v} (Fam : AnalyticFamily P G μ) (x0 : P.RP) :
    ∃ Λ : MultilinearMap ℂ (fun v : S.Sf => (G.T v.1).V) ℂ,
      ∀ (Fam' : AnalyticFamily P G μ) (C' : ContinuedEis Fam') (x : P.RP), Fam'.T0 = Fam.T0 →
        (∀ s, ∀ v, v ∉ S.Sf → (Fam'.sec s).f v = (Fam.sec s).f v) →
        (∀ v, v ∉ S.Sf → P.compF v x = P.compF v x0) →
          thetaWhit C' (P.q x) =
            Λ (fun v => jacquet (P.loc v.1) A (μ v.1) (rtr (P.compF v.1 x) ((Fam'.sec (1 / 6)).f v.1))) *
              ∏ w, jacquetC (rtr (P.compC w x) (sphC (1 / 6))) := by
  obtain ⟨W, hW, hmatch⟩ := thetaWhit_section_multilinear Fam x0 resAux_thetaResidueLaws
  obtain ⟨Λ, hfactor⟩ := thetaWhit_jacquet_factorization (μ := μ) W hW
  refine ⟨Λ, ?_⟩
  intro Fam' C' x hT hext hx
  simpa only [hfactor, familySectionCoords] using hmatch Fam' C' x hT hext hx


end Res

end ArtinPrimitiveRoots.A1.Theta
