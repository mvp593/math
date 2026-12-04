import ArtinPrimitiveRoots.Theta.EisPart021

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

/-- **eis:constant-term** (KP Prop. II.1.2 replaced): for `Re s > 1/2`, over a period lattice
`𝔞 ⊆ F` (a nonzero fractional ideal) whose finite translations fix all sections at `g`. -/
theorem eisenstein_constantTerm (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re) (Fs : GlobalSection P G s)
    (g : P.tc.G) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC (h * (g⁻¹ * nFin P ξ * g)) = scalarOf P G Fs.f Fs.fC h)
    (Pd : Set (InfinitePlace F → ℂ))
    (hPd : IsAddFundamentalDomain ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom)
      Pd volume) :
    torusCoeff P (eisenstein P G Fs) g Pd 0 =
      ∑' δ : Fˣ ⧸ G.Δ, (scalarOf P G Fs.f Fs.fC (P.tc.rat (diagGL (Quotient.out δ)) * g) +
        scalarM P G μ Fs (P.tc.rat (diagGL (Quotient.out δ)) * g)) := by
  classical
  letI : G.Δ.Normal := Subgroup.normal_of_isMulCommutative G.Δ
  letI : CommGroup (Fˣ ⧸ G.Δ) := QuotientGroup.Quotient.commGroup G.Δ
  have hs0 : 0 < s.re := (by norm_num : (0 : ℝ) < 1 / 2).trans hs
  by_cases hΦ : ∃ h : P.tc.G, scalarOf P G Fs.f Fs.fC h ≠ 0
  · obtain ⟨B, hB, hK, hBd, _, hvol, hcoef⟩ :=
      eisenstein_zeroCoeff_bounded_domain P G hs Fs g 𝔞 h𝔞 hfix Pd hPd
    obtain ⟨hsmall, hpair, hcoeff⟩ :=
      eisenstein_zeroCoeff_bruhat_on_compact P G hs Fs g
        (closure B) hK B hB subset_closure hvol
    let Q := Fˣ ⧸ G.Δ
    let small : Q → ℂ := fun δ => scalarOf P G Fs.f Fs.fC
      (P.tc.rat (diagGL (Quotient.out δ)) * g)
    let I : Q × F → ℂ := fun p => ∫ x in B, scalarOf P G Fs.f Fs.fC
      (P.tc.rat (diagGL (Quotient.out p.1) * weylGL * upperGL p.2) * nInf P x * g)
    let M : Q → ℂ := fun δ => scalarM P G μ Fs
      (P.tc.rat (diagGL (Quotient.out δ)) * g)
    let c : ℂ := ((volume B).toReal : ℂ)⁻¹
    let e : Q ≃ Q :=
      { toFun := fun δ => δ⁻¹
        invFun := fun δ => δ⁻¹
        left_inv := fun δ => inv_inv δ
        right_inv := fun δ => inv_inv δ }
    have hsmallS : Summable small := hsmall
    have hpairI : Summable I := hpair
    have houter : Summable (fun δ : Q => ∑' ξ : F, I (δ, ξ)) := hpairI.prod
    have hbig (δ : Q) : c * (∑' ξ : F, I (δ, ξ)) = M (δ⁻¹) := by
      have hh := eisenstein_bigCell_eq_scalarM_on_compact P G μ hs Fs g
        𝔞 h𝔞 hfix hΦ (closure B) hK B hB subset_closure hBd δ
      rw [RCLike.real_smul_eq_coe_mul] at hh
      simp only [RCLike.ofReal_inv] at hh
      change c * (∑' ξ : F, I (δ, ξ)) = M (δ⁻¹) at hh
      exact hh
    have hMI : Summable (fun δ : Q => M (δ⁻¹)) := (houter.mul_left c).congr hbig
    have hM : Summable M := by
      refine (hMI.comp_injective e.injective).congr ?_
      intro δ
      change M ((δ⁻¹)⁻¹) = M δ
      rw [inv_inv]
    have hbigSum : c * (∑' p : Q × F, I p) = ∑' δ : Q, M δ := by
      rw [hpairI.tsum_prod]
      calc
        _ = ∑' δ : Q, c * (∑' ξ : F, I (δ, ξ)) := (houter.tsum_mul_left c).symm
        _ = ∑' δ : Q, M (δ⁻¹) := tsum_congr hbig
        _ = _ := e.tsum_eq M
    calc
      torusCoeff P (eisenstein P G Fs) g Pd 0 =
          torusCoeff P (eisenstein P G Fs) g B 0 := hcoef
      _ = (∑' δ : Q, small δ) + c * (∑' p : Q × F, I p) := hcoeff
      _ = (∑' δ : Q, small δ) + (∑' δ : Q, M δ) := by rw [hbigSum]
      _ = _ := (hsmallS.tsum_add hM).symm
  · push_neg at hΦ
    exact eisenstein_constantTerm_of_zero P G μ hs0 Fs hΦ g Pd

/-- The local Whittaker factor is one outside the exceptional support. -/
theorem whit_good_factor (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (Fs : GlobalSection P G s)
    (x : P.RP) (δ : Fˣ) (v : FinPlace F) (hv : v ∉ Fs.T0)
    (hu : IsLocUnit v (toLoc v δ))
    (hk : P.compF v x ∈ (P.tame v (fun h => hv (Fs.sub h))).Kmax) :
    G.lam v ((G.T v).σa (toLoc v δ)
      (jacquet (P.loc v) A (μ v) (rtr (P.compF v x) (Fs.f v)))) = 1 := by
  have hvS : v ∉ S.Sf := fun h => hv (Fs.sub h)
  have hmem : toLoc v δ ∈ G.Alag v :=
    (G.alag_tame v hvS (toLoc v δ)).2 ⟨0, toLoc v δ, hu, by simp⟩
  have hfixed : ∀ z, G.lam v ((G.T v).σa (toLoc v δ) z) = G.lam v z := by
    intro z
    rw [G.lam_equiv v (toLoc v δ) hmem z, G.ω_tame v hvS (toLoc v δ) hmem, one_mul]
  exact whit_good_local_factor (P.loc v) (P.tame v hvS) (G.T v) (G.B v hvS) A (μ v)
    (fun h => hvS (S.over6 v h)) (fun h => hvS (S.different_mem v h)) s (Fs.f v)
    (Fs.f_sec v) (Fs.f_sph v hv).1 (Fs.f_sph v hv).2 (G.lam v) (G.lam_tame v hvS)
    (toLoc v δ) hfixed (P.compF v x) hk

/-- A fixed lift and rational torus element have only finitely many nonidentity factors. -/
theorem whit_finite_mulSupport (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (Fs : GlobalSection P G s)
    (x : P.RP) (δ : Fˣ) :
    (Function.mulSupport fun v => G.lam v ((G.T v).σa (toLoc v δ)
      (jacquet (P.loc v) A (μ v) (rtr (P.compF v x) (Fs.f v))))).Finite := by
  refine ((Fs.T0.finite_toSet.union (P.comp_restricted x)).union
    (whit_rational_nonunit_finite δ)).subset ?_
  intro v hv
  by_contra hvout
  have hvT : v ∉ Fs.T0 := by
    intro h
    exact hvout (Or.inl (Or.inl h))
  have hvS : v ∉ S.Sf := fun h => hvT (Fs.sub h)
  have hu : IsLocUnit v (toLoc v δ) := by
    by_contra h
    exact hvout (Or.inr h)
  have hk : P.compF v x ∈ (P.tame v hvS).Kmax := by
    by_contra h
    exact hvout (Or.inl (Or.inr ⟨hvS, h⟩))
  exact hv (whit_good_factor P G μ Fs x δ v hvT hu hk)

/-- The unfolded summand evaluated at a specified restricted-product lift. -/
def whitLiftTerm (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (Fs : GlobalSection P G s)
    (x : P.RP) (δ : Fˣ ⧸ G.Δ) : ℂ :=
  (∏ᶠ v, G.lam v ((G.T v).σa (toLoc v (Quotient.out δ))
    (jacquet (P.loc v) A (μ v) (rtr (P.compF v x) (Fs.f v))))) *
    ∏ w, jacquetC (rtr (P.compC w x) (Fs.fC w))

/-- Changing finitely many local Jacquet vectors preserves absolute convergence. -/
theorem whit_jacquet_family_summable (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re)
    (Fs : GlobalSection P G s) (x : P.RP)
    (E : Finset (FinPlace F)) (hE : Fs.T0 ⊆ E)
    (hcomp : ∀ v (hv : v ∉ E),
      P.compF v x ∈ (P.tame v (fun h => hv (hE (Fs.sub h)))).Kmax)
    (z : ∀ v : FinPlace F, (G.T v).V)
    (hz : ∀ v, v ∉ E → z v =
      jacquet (P.loc v) A (μ v) (rtr (P.compF v x) (Fs.f v))) :
    Summable (fun δ : Fˣ ⧸ G.Δ =>
      ‖∏ᶠ v, G.lam v ((G.T v).σa (toLoc v (Quotient.out δ)) (z v))‖) := by
  have hfin (v : FinPlace F) : Finite ((v.adicCompletion F)ˣ ⧸ G.Alag v) := by
    obtain ⟨w, hw⟩ : ∃ w : (G.T v).V, G.lam v w ≠ 0 := by
      by_contra h
      push Not at h
      apply G.lam_ne v
      ext w
      exact h w
    letI : Nontrivial (G.T v).V := ⟨⟨w, 0, by
      intro h
      apply hw
      rw [h, map_zero]⟩⟩
    exact whit_alag_quotient_finite (G.T v) (G.Alag v) (G.alag_cubes v)
  have hbounds (v : FinPlace F) : ∃ c : ℝ, 0 ≤ c ∧
      ∀ t : (v.adicCompletion F)ˣ, ‖G.lam v ((G.T v).σa t (z v))‖ ≤ c := by
    let R := (G.T v).σa_finite.toFinset
    refine ⟨∑ ρ ∈ R, ‖G.lam v (ρ (z v))‖,
      Finset.sum_nonneg (fun ρ _ => norm_nonneg _), ?_⟩
    intro t
    apply Finset.single_le_sum (f := fun ρ => ‖G.lam v (ρ (z v))‖)
      (a := (G.T v).σa t) (fun ρ _ => norm_nonneg _)
    exact (G.T v).σa_finite.mem_toFinset.mpr ⟨t, rfl⟩
  choose c hc hbound using hbounds
  let a (v : FinPlace F) (δ : Fˣ ⧸ G.Δ) : ℂ :=
    G.lam v ((G.T v).σa (toLoc v (Quotient.out δ)) (z v))
  refine whit_local_product_summable G.Alag E
    (fun v hv => G.alag_tame v (fun h => hv (hE (Fs.sub h))))
    (fun v _ => hfin v) a ?_ (2 * s.re) (by linarith) c
    (fun v _ => hc v) (fun δ v _ => hbound v (toLoc v (Quotient.out δ))) ?_
  · intro δ
    refine (E.finite_toSet.union
      (whit_finite_mulSupport P G μ Fs x (Quotient.out δ))).subset ?_
    intro v hv
    by_cases hvE : v ∈ E
    · exact Or.inl hvE
    · refine Or.inr ?_
      change G.lam v ((G.T v).σa (toLoc v (Quotient.out δ)) (z v)) ≠ 1 at hv
      change G.lam v ((G.T v).σa (toLoc v (Quotient.out δ))
        (jacquet (P.loc v) A (μ v) (rtr (P.compF v x) (Fs.f v)))) ≠ 1
      simpa only [hz v hvE] using hv
  · intro δ v hv
    have hvT : v ∉ Fs.T0 := fun h => hv (hE h)
    have hvS : v ∉ S.Sf := fun h => hvT (Fs.sub h)
    dsimp [a]
    rw [hz v hv]
    have hdec := (whit_ordv_geometry v).2.2.2.2 (toLoc v (Quotient.out δ))
    have hloc := whit_spherical_factor_norm_le (P.loc v) (P.tame v hvS)
      (G.T v) (G.B v hvS) A (μ v)
      (fun h => hvS (S.over6 v h)) (fun h => hvS (S.different_mem v h))
      s (Fs.f v) (Fs.f_sec v) (Fs.f_sph v hvT).1 (Fs.f_sph v hvT).2
      (G.lam v) (G.lam_tame v hvS)
      (ordv v (toLoc v (Quotient.out δ))) (unitPart v (toLoc v (Quotient.out δ)))
      hdec.1 (P.compF v x) (hcomp v hv)
    rw [← hdec.2] at hloc
    convert hloc using 1 <;> first | rfl | simp only [neg_mul]


end Eis

end ArtinPrimitiveRoots.A1.Theta
