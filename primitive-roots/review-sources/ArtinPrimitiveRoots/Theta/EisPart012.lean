import ArtinPrimitiveRoots.Theta.EisPart011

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

/-- Eisenstein summands admit a summable majorant uniform on compact archimedean sets. -/
theorem eisenstein_majorant_on_compact
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (hs : 1 / 2 < s.re) (Fs : GlobalSection P G s) (g : P.tc.G)
    (K : Set (InfinitePlace F → ℂ)) (hK : IsCompact K) :
    ∃ M : Quotient (QuotientGroup.rightRel (Bstar G)) → ℝ,
      Summable M ∧ (∀ β, 0 ≤ M β) ∧ ∀ x ∈ K, ∀ β,
        ‖scalarOf P G Fs.f Fs.fC
          (P.tc.rat (Quotient.out β) * nInf P x * g)‖ ≤ M β := by
  classical
  by_cases hKe : K = ∅
  · subst K
    refine ⟨fun _ => 0, summable_zero, fun _ => le_rfl, ?_⟩
    simp
  obtain ⟨x0, hx0⟩ := Set.nonempty_iff_ne_empty.mpr hKe
  let : IsTotallyComplex F := D.isTotallyComplex
  let Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (𝓞 F)) := ⊤
  let : Γ.FiniteIndex := by dsimp only [Γ]; infer_instance
  obtain ⟨ι, hι, σ, hσ⟩ := ArtinPrimitiveRoots.A1.Spec.exists_cusp_reps F Γ
  let : Fintype ι := hι
  obtain ⟨r, rfl⟩ := P.q_surj g
  obtain ⟨U, hU, hcover⟩ :=
    finite_supported_cusp_representatives_unipotent P G Fs Γ σ hσ.2 r
  let : Fintype U := hU.fintype
  let J := U × ι
  obtain ⟨Z, hZ, C0, hC0, hscalar⟩ := scalar_cusp_height_majorant_unipotent P G Fs
    (fun j : J => (σ j.2)⁻¹) (fun j : J => Quotient.out j.1.1) r
  choose m hm hmbound using fun i =>
    ArtinPrimitiveRoots.A1.Spec.eisSeries_majorant F Γ (σ i)
      (Z '' K) (hK.image hZ) s.re s.re hs
  have hm_bound (x : InfinitePlace F → ℂ) (hx : x ∈ K) (i : ι)
      (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ (σ i)) :
      ‖ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ (σ i) (s.re : ℂ) (Z x) q‖ ≤ m i q := by
    exact hmbound i (Z x) (Set.mem_image_of_mem Z hx) (s.re : ℂ) (by simp) (by simp) q
  have hm_nonneg (i : ι) (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ (σ i)) :
      0 ≤ m i q := (norm_nonneg _).trans (hm_bound x0 hx0 i q)
  let Ξ := Σ j : J, ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ (σ j.2)
  let weight : Ξ → ℝ := fun p => C0 * m p.1.2 p.2
  have hweight_nonneg (p : Ξ) : 0 ≤ weight p := mul_nonneg hC0 (hm_nonneg p.1.2 p.2)
  have hweight : Summable weight := by
    apply (summable_sigma_of_nonneg hweight_nonneg).2
    constructor
    · intro j
      exact (hm j.2).mul_left C0
    · exact (hasSum_fintype _).summable
  let Q := Quotient (QuotientGroup.rightRel (Bstar G))
  let V : Set Q := {β | ∃ x ∈ K,
    scalarOf P G Fs.f Fs.fC (P.tc.rat (Quotient.out β) * nInf P x * P.q r) ≠ 0}
  let a (p : Ξ) : GL (Fin 2) F :=
    diagGL (Quotient.out p.1.1.1) * Matrix.SpecialLinearGroup.toGL
      ((σ p.1.2)⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F
        ((p.2.out : Γ) : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F)))
  let ret : Ξ → Q := fun p => Quotient.mk (QuotientGroup.rightRel (Bstar G)) (a p)
  have hparam : ∀ β : V, ∃ p : Ξ, ret p = β.1 := by
    intro β
    obtain ⟨x, _, hn⟩ := β.property
    obtain ⟨i, q, δ, hδ, heq⟩ := hcover x β.1 hn
    exact ⟨⟨(⟨δ, hδ⟩, i), q⟩, heq.symm⟩
  choose φ hφ using hparam
  have hφinj : Function.Injective φ := by
    intro β η heq
    apply Subtype.ext
    calc
      β.1 = ret (φ β) := (hφ β).symm
      _ = ret (φ η) := congrArg ret heq
      _ = η.1 := hφ η
  let majorant : Q → ℝ := fun β => if h : β ∈ V then weight (φ ⟨β, h⟩) else 0
  have hmajorant_sub : (fun β : V => majorant β.1) = fun β : V => weight (φ β) := by
    funext β
    simp only [majorant, dite_eq_left β.property]
  have hsupp : Summable (fun β : V => majorant β.1) := by
    rw [hmajorant_sub]
    exact hweight.comp_injective hφinj
  have hsupport : Function.support majorant ⊆ V := by
    intro β hβ
    by_contra h
    exact hβ (by simp only [majorant, dite_eq_right h])
  have hmajorant : Summable majorant :=
    ((hasSum_subtype_iff_of_support_subset (s := V) hsupport).1 hsupp.hasSum).summable
  have hmajorant_nonneg (β : Q) : 0 ≤ majorant β := by
    dsimp only [majorant]
    split_ifs with h
    · exact hweight_nonneg _
    · exact le_rfl
  have hrep (b d : GL (Fin 2) F) (hbd : QuotientGroup.rightRel (Bstar G) b d)
      (x : InfinitePlace F → ℂ) :
      scalarOf P G Fs.f Fs.fC (P.tc.rat b * nInf P x * P.q r) =
        scalarOf P G Fs.f Fs.fC (P.tc.rat d * nInf P x * P.q r) := by
    have hd : d * b⁻¹ ∈ Bstar G := QuotientGroup.rightRel_apply.mp hbd
    simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using
      ((scalarOf_invariance P G Fs).1 (d * b⁻¹) hd
        (P.tc.rat b * nInf P x * P.q r)).symm
  have hterm (p : Ξ) (x : InfinitePlace F → ℂ) :
      ArtinPrimitiveRoots.A1.Spec.normHeight F
        (((σ p.1.2)⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F
          ((p.2.out : Γ) : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F))) • Z x) ^
          (1 + 2 * s.re) =
        ‖ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ (σ p.1.2) (s.re : ℂ) (Z x) p.2‖ := by
    let γ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F) := (p.2.out : Γ)
    let y := ((σ p.1.2)⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F γ) • Z x
    have hpos : 0 < ArtinPrimitiveRoots.A1.Spec.normHeight F y := by
      apply Finset.prod_pos
      intro w _
      rw [ArtinPrimitiveRoots.A1.Spec.height_eq_hyperbolicHeight]
      exact OAI.CubicEisenstein.hyperbolicHeight_pos (y w)
    have hact : (σ p.1.2)⁻¹ • (γ • Z x) = y := by
      change (σ p.1.2)⁻¹ • ((ArtinPrimitiveRoots.A1.Spec.toSLF F γ) • Z x) = y
      exact (mul_smul _ _ _).symm
    change ArtinPrimitiveRoots.A1.Spec.normHeight F y ^ (1 + 2 * s.re) = _
    unfold ArtinPrimitiveRoots.A1.Spec.eisTerm
    change _ = ‖(ArtinPrimitiveRoots.A1.Spec.normHeight F
      ((σ p.1.2)⁻¹ • (γ • Z x)) : ℂ) ^ (1 + 2 * (s.re : ℂ))‖
    rw [hact, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp
  have hbound_support (x : InfinitePlace F → ℂ) (hx : x ∈ K) (β : V) :
      ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (Quotient.out β.1) * nInf P x * P.q r)‖ ≤ weight (φ β) := by
    have hcoset : QuotientGroup.rightRel (Bstar G) (Quotient.out β.1) (a (φ β)) := by
      apply Quotient.exact
      exact (Quotient.out_eq β.1).trans (hφ β).symm
    calc
      _ = ‖scalarOf P G Fs.f Fs.fC (P.tc.rat (a (φ β)) * nInf P x * P.q r)‖ :=
        congrArg norm (hrep _ _ hcoset x)
      _ ≤ C0 * ArtinPrimitiveRoots.A1.Spec.normHeight F
          (((σ (φ β).1.2)⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F
            (((φ β).2.out : Γ) : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F))) • Z x) ^
            (1 + 2 * s.re) :=
        hscalar x (φ β).1 (((φ β).2.out : Γ) : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F))
      _ = C0 * ‖ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ (σ (φ β).1.2)
          (s.re : ℂ) (Z x) (φ β).2‖ := congrArg (C0 * ·) (hterm (φ β) x)
      _ ≤ weight (φ β) := mul_le_mul_of_nonneg_left (hm_bound x hx _ _) hC0
  refine ⟨majorant, hmajorant, hmajorant_nonneg, ?_⟩
  intro x hx β
  by_cases hβ : β ∈ V
  · simpa only [majorant, dite_eq_left hβ] using hbound_support x hx ⟨β, hβ⟩
  · have hzero : scalarOf P G Fs.f Fs.fC
        (P.tc.rat (Quotient.out β) * nInf P x * P.q r) = 0 := by
      by_contra hn
      exact hβ ⟨x, hx, hn⟩
    simp only [hzero, norm_zero, majorant, dite_eq_right hβ, le_refl]

/-- Each rational scalar summand is continuous along the archimedean unipotent orbit. -/
theorem scalarOf_unipotent_continuous
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) (g : P.tc.G)
    (γ : GL (Fin 2) F) :
    Continuous (fun x : InfinitePlace F → ℂ =>
      scalarOf P G Fs.f Fs.fC (P.tc.rat γ * nInf P x * g)) := by
  classical
  have hcancel (t : ℂ) : upperM ℂ t * upperM ℂ (-t) = 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upperM, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv (t : ℂ) : (upperM ℂ t)⁻¹ = upperM ℂ (-t) := by
    calc
      (upperM ℂ t)⁻¹ = (upperM ℂ t)⁻¹ * (upperM ℂ t * upperM ℂ (-t)) := by
        rw [hcancel, mul_one]
      _ = upperM ℂ (-t) := by group
  have hval : Continuous (fun t : ℂ => (upperM ℂ t : Matrix (Fin 2) (Fin 2) ℂ)) := by
    change Continuous (fun t : ℂ => (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ))
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first | exact continuous_const | exact continuous_id
  have hu : Continuous (upperM ℂ) := Units.continuous_iff.mpr ⟨hval, by
    simpa only [hinv, Function.comp_def] using
      hval.comp (continuous_neg : Continuous (fun t : ℂ => -t))⟩
  have hn : Continuous (nC : ℂ → PGL2 ℂ) := QuotientGroup.continuous_mk.comp hu
  obtain ⟨r, rfl⟩ := P.q_surj g
  choose rn hqn hfn hcn using fun x : InfinitePlace F → ℂ =>
    P.nS_components ((0 : ∀ v : S.Sf, v.1.adicCompletion F), x)
  have hfn1 (x : InfinitePlace F → ℂ) (v : FinPlace F) : P.compF v (rn x) = 1 := by
    simpa using hfn x v
  let R (x : InfinitePlace F → ℂ) : P.RP := P.ratRP γ * rn x * r
  let cf : ℂ := ∏ᶠ v, G.lam v (Fs.f v (P.compF v (P.ratRP γ * r)))
  have hq (x : InfinitePlace F → ℂ) :
      P.q (R x) = P.tc.rat γ * nInf P x * P.q r := by
    simp only [R, map_mul, P.q_ratRP, hqn, nInf]
  have hcompF (x : InfinitePlace F → ℂ) (v : FinPlace F) :
      P.compF v (R x) = P.compF v (P.ratRP γ * r) := by
    simp only [R, map_mul, hfn1, mul_one]
  have hcompC (x : InfinitePlace F → ℂ) (w : InfinitePlace F) :
      P.compC w (R x) = P.compC w (P.ratRP γ) * nC (x w) * P.compC w r := by
    simp only [R, map_mul, hcn, nC]
  have hformula (x : InfinitePlace F → ℂ) :
      scalarOf P G Fs.f Fs.fC (P.tc.rat γ * nInf P x * P.q r) =
        cf * ∏ w, Fs.fC w (P.compC w (P.ratRP γ) * nC (x w) * P.compC w r) := by
    rw [← hq, (scalarOf_q P G Fs (R x)).2]
    simp only [cf, hcompF, hcompC]
  have hprod : Continuous (fun x : InfinitePlace F → ℂ =>
      ∏ w, Fs.fC w (P.compC w (P.ratRP γ) * nC (x w) * P.compC w r)) := by
    apply continuous_finsetProd
    intro w _
    exact (Fs.fC_sec w).2.comp
      ((continuous_const.mul (hn.comp (continuous_apply w))).mul continuous_const)
  have hc : Continuous (fun x : InfinitePlace F → ℂ =>
      cf * ∏ w, Fs.fC w (P.compC w (P.ratRP γ) * nC (x w) * P.compC w r)) :=
    continuous_const.mul hprod
  exact hc.congr fun x => (hformula x).symm


end Eis

end ArtinPrimitiveRoots.A1.Theta
