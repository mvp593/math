import ArtinPrimitiveRoots.Theta.EisPart025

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

/-- An identically zero scalar section has zero Whittaker summands at every lift. -/
theorem whitLiftTerm_eq_zero_of_scalarOf_eq_zero
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re)
    (Fs : GlobalSection P G s)
    (hzero : ∀ g : P.tc.G, scalarOf P G Fs.f Fs.fC g = 0)
    (x : P.RP) (δ : Fˣ ⧸ G.Δ) : whitLiftTerm P G μ Fs x δ = 0 := by
  classical
  have hs0 : 0 < s.re := by linarith
  unfold whitLiftTerm
  rcases scalarOf_zero_has_zero_factor P G Fs hzero with ⟨v, hv, hlocal⟩ | ⟨w, harch⟩
  · let b : (v.adicCompletion F)ˣ := toLoc v (Quotient.out δ)
    let c : ℂ := (absFin v b : ℂ) ^ ((1 : ℂ) / 2 + s)
    have hb : (absFin v b : ℂ) ≠ 0 := by
      exact_mod_cast (absFin_pos b.ne_zero).ne'
    have hc : c ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hb)
    have htwisted (k : (P.loc v).L) :
        G.lam v ((G.T v).σa b (Fs.f v k)) = 0 := by
      have h := congrArg (G.lam v) ((Fs.f_sec v).1 0 b k)
      have hrel : c * G.lam v ((G.T v).σa b (Fs.f v k)) = 0 := by
        simpa [c, hlocal] using h.symm
      exact (mul_eq_zero.mp hrel).resolve_left hc
    let lam : (G.T v).V →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap ((G.lam v).comp ((G.T v).σa b))
    let f : (P.loc v).L → (G.T v).V := rtr (P.compF v x) (Fs.f v)
    have hJ := whit_local_jacquet_integral (P.loc v) (G.T v) A (μ v) hs0 f
      ((Fs.f_sec v).rtr (P.compF v x))
    have hfun : (fun u : v.adicCompletion F =>
        lam (A.ψ v (-u) • f ((P.loc v).w * (P.loc v).n (Multiplicative.ofAdd u)))) =
          fun _ => (0 : ℂ) := by
      funext u
      change G.lam v ((G.T v).σa b (A.ψ v (-u) • Fs.f v
        (((P.loc v).w * (P.loc v).n (Multiplicative.ofAdd u)) * P.compF v x))) = 0
      simp only [map_smul, htwisted, smul_zero]
    have hfactor : G.lam v ((G.T v).σa (toLoc v (Quotient.out δ))
        (jacquet (P.loc v) A (μ v) (rtr (P.compF v x) (Fs.f v)))) = 0 := by
      change lam (jacquet (P.loc v) A (μ v) f) = 0
      rw [hJ.2]
      calc
        _ = ∫ u, lam (A.ψ v (-u) •
            f ((P.loc v).w * (P.loc v).n (Multiplicative.ofAdd u))) ∂(μ v).μ :=
          (ContinuousLinearMap.integral_comp_comm lam hJ.1).symm
        _ = 0 := by rw [hfun, integral_zero]
    rw [finprod_eq_zero _ v hfactor
      (whit_finite_mulSupport P G μ Fs x (Quotient.out δ)), zero_mul]
  · have hfun : (fun u : ℂ => psiC (-u) *
        rtr (P.compC w x) (Fs.fC w) (wC * nC u)) = fun _ => (0 : ℂ) := by
      funext u
      simp only [rtr, harch, mul_zero]
    have hfactor : jacquetC (rtr (P.compC w x) (Fs.fC w)) = 0 := by
      rw [jacquetC, hfun, integral_zero]
    have hprod : (∏ w, jacquetC (rtr (P.compC w x) (Fs.fC w))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ w) hfactor
    rw [hprod, mul_zero]

/-- Weighted local ideal-coset sums give the Fourier integral at a rational frequency. -/
theorem whit_local_bruhat_coset_hasSum
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 0 < s.re)
    (Fs : GlobalSection P G s) (r : P.RP)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC
        (h * ((P.q r)⁻¹ * nFin P ξ * P.q r)) = scalarOf P G Fs.f Fs.fC h)
    (hΦ : ∃ g : P.tc.G, scalarOf P G Fs.f Fs.fC g ≠ 0)
    (ν : Fˣ) (hν : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F),
      psiInf (ν : F) (infEmbA ξ) = 1)
    (v : FinPlace F) (u : (v.adicCompletion F)ˣ) :
    let Hfn : v.adicCompletion F → ℂ := fun y =>
      A.ψ v (-((toLoc v ν : v.adicCompletion F) * y)) *
        G.lam v (Fs.f v ((P.loc v).a u * (P.loc v).w *
          (P.loc v).n (Multiplicative.ofAdd y) * P.compF v r))
    HasSum
      (fun η : (v.adicCompletion F) ⧸ idealLocalPeriods 𝔞 v =>
        ((qv v) ^ (-FractionalIdeal.count F v 𝔞) : ℝ) • Hfn (Quotient.out η))
      (((absFin v u : ℂ) ^ ((1 : ℂ) / 2 + s)) *
        ((absFin v (toLoc v ν) : ℂ) ^ (s - (1 : ℂ) / 2)) *
          G.lam v ((G.T v).σa u ((G.T v).σa (toLoc v ν)
            (jacquet (P.loc v) A (μ v)
              (rtr ((P.loc v).a (toLoc v ν) * P.compF v r) (Fs.f v)))))) ∧
    HasSum
      (fun η : (v.adicCompletion F) ⧸ idealLocalPeriods 𝔞 v =>
        (qv v) ^ (-FractionalIdeal.count F v 𝔞) * ‖Hfn (Quotient.out η)‖)
      (∫ y, ‖Hfn y‖ ∂(μ v).μ) := by
  classical
  let b : (v.adicCompletion F)ˣ := toLoc v ν
  let Hfn : v.adicCompletion F → ℂ := fun y =>
    A.ψ v (-((b : v.adicCompletion F) * y)) *
      G.lam v (Fs.f v ((P.loc v).a u * (P.loc v).w *
        (P.loc v).n (Multiplicative.ofAdd y) * P.compF v r))
  let F0 : v.adicCompletion F → (G.T v).V := fun y =>
    A.ψ v (-((b : v.adicCompletion F) * y)) •
      Fs.f v ((P.loc v).w * (P.loc v).n (Multiplicative.ofAdd y) * P.compF v r)
  let lamU : (G.T v).V →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((G.lam v).comp ((G.T v).σa u))
  let c : ℂ := (absFin v u : ℂ) ^ ((1 : ℂ) / 2 + s)
  let d : ℂ := (absFin v b : ℂ) ^ (s - (1 : ℂ) / 2)
  change HasSum
      (fun η : (v.adicCompletion F) ⧸ idealLocalPeriods 𝔞 v =>
        ((qv v) ^ (-FractionalIdeal.count F v 𝔞) : ℝ) • Hfn (Quotient.out η))
      (c * d * lamU ((G.T v).σa b (jacquet (P.loc v) A (μ v)
        (rtr ((P.loc v).a b * P.compF v r) (Fs.f v))))) ∧
    HasSum
      (fun η : (v.adicCompletion F) ⧸ idealLocalPeriods 𝔞 v =>
        (qv v) ^ (-FractionalIdeal.count F v 𝔞) * ‖Hfn (Quotient.out η)‖)
      (∫ y, ‖Hfn y‖ ∂(μ v).μ)
  have hFourier := whit_local_fourier_dilation (P.loc v) (G.T v) A (μ v) hs
    (Fs.f v) (Fs.f_sec v) b (P.compF v r)
  have hF0 : Integrable F0 (μ v).μ := hFourier.1
  have hpoint (y : v.adicCompletion F) : Hfn y = c * lamU (F0 y) := by
    have hvec := (Fs.f_sec v).1 0 u
      ((P.loc v).w * (P.loc v).n (Multiplicative.ofAdd y) * P.compF v r)
    have hscalar : G.lam v (Fs.f v ((P.loc v).a u * (P.loc v).w *
        (P.loc v).n (Multiplicative.ofAdd y) * P.compF v r)) =
          c * lamU (Fs.f v ((P.loc v).w *
            (P.loc v).n (Multiplicative.ofAdd y) * P.compF v r)) := by
      simpa [c, lamU, mul_assoc] using congrArg (G.lam v) hvec
    dsimp only [Hfn, F0]
    rw [hscalar, map_smul, smul_eq_mul]
    ring
  have hH : Hfn = fun y => c * lamU (F0 y) := funext hpoint
  have hint : Integrable Hfn (μ v).μ := by
    rw [hH]
    exact (lamU.integrable_comp hF0).const_mul c
  have hperiod (x y : v.adicCompletion F) (hy : y ∈ idealLocalPeriods 𝔞 v) :
      Hfn (x + y) = Hfn x := by
    have hψy : A.ψ v (-((b : v.adicCompletion F) * y)) = 1 :=
      whit_local_ideal_character D A 𝔞 h𝔞 ν hν v y hy
    have harg : -((b : v.adicCompletion F) * (x + y)) =
        -((b : v.adicCompletion F) * x) + -((b : v.adicCompletion F) * y) := by ring
    have hψ : A.ψ v (-((b : v.adicCompletion F) * (x + y))) =
        A.ψ v (-((b : v.adicCompletion F) * x)) := by
      rw [harg, (A.ψ v).map_add_eq_mul, hψy, mul_one]
    have hn : (P.loc v).n (Multiplicative.ofAdd (x + y)) =
        (P.loc v).n (Multiplicative.ofAdd x) * (P.loc v).n (Multiplicative.ofAdd y) := by
      rw [ofAdd_add, map_mul]
    have hp := local_scalar_ideal_periods_of_nonzero P G Fs r 𝔞 h𝔞 hfix hΦ v
      ((P.loc v).a u * (P.loc v).w * (P.loc v).n (Multiplicative.ofAdd x)) y hy
    have hscalar : G.lam v (Fs.f v ((P.loc v).a u * (P.loc v).w *
        (P.loc v).n (Multiplicative.ofAdd (x + y)) * P.compF v r)) =
          G.lam v (Fs.f v ((P.loc v).a u * (P.loc v).w *
            (P.loc v).n (Multiplicative.ofAdd x) * P.compF v r)) := by
      rw [hn]
      simpa only [mul_assoc] using hp
    dsimp only [Hfn]
    rw [hψ, hscalar]
  obtain ⟨hsum, hnorm⟩ := idealLocalPeriods_integral_cosets 𝔞 v (μ v) Hfn hint hperiod
  have hFint : (∫ y, F0 y ∂(μ v).μ) =
      d • (G.T v).σa b (jacquet (P.loc v) A (μ v)
        (rtr ((P.loc v).a b * P.compF v r) (Fs.f v))) := hFourier.2
  have hIntegral : (∫ y, Hfn y ∂(μ v).μ) =
      c * d * lamU ((G.T v).σa b (jacquet (P.loc v) A (μ v)
        (rtr ((P.loc v).a b * P.compF v r) (Fs.f v)))) := by
    rw [hH, integral_const_mul, ContinuousLinearMap.integral_comp_comm lamU hF0,
      hFint, map_smul, smul_eq_mul, mul_assoc]
  rw [hIntegral] at hsum
  exact ⟨hsum, hnorm⟩

/-- The weighted rational ideal quotient reindexes as the direct sum of local quotients. -/
theorem whit_bruhat_ideal_quotient_reindex
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) (r : P.RP)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC
        (h * ((P.q r)⁻¹ * nFin P ξ * P.q r)) = scalarOf P G Fs.f Fs.fC h)
    (hΦ : ∃ g : P.tc.G, scalarOf P G Fs.f Fs.fC g ≠ 0)
    (ν : Fˣ) (hν : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F),
      psiInf (ν : F) (infEmbA ξ) = 1) (δ : Fˣ) :
    let Hfn : ∀ v : FinPlace F, v.adicCompletion F → ℂ := fun v y =>
      A.ψ v (-((toLoc v ν : v.adicCompletion F) * y)) *
        G.lam v (Fs.f v ((P.loc v).a (toLoc v δ) * (P.loc v).w *
          (P.loc v).n (Multiplicative.ofAdd y) * P.compF v r))
    let Q := fun v : FinPlace F => (v.adicCompletion F) ⧸ idealLocalPeriods 𝔞 v
    let Lfn : ∀ v : FinPlace F, Q v → ℂ := fun v η => Hfn v (Quotient.out η)
    (∃ T : Finset (FinPlace F), ∀ v ∉ T, Lfn v 0 = 1) ∧
    (∑' η : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup,
      ∏ᶠ v, Hfn v (algebraMap F (v.adicCompletion F) (Quotient.out η))) =
      (∑' a : Π₀ v : FinPlace F, Q v, ∏ᶠ v, Lfn v (a v)) ∧
    (Summable (fun η : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup =>
      ‖∏ᶠ v, Hfn v (algebraMap F (v.adicCompletion F) (Quotient.out η))‖) ↔
      Summable (fun a : Π₀ v : FinPlace F, Q v => ‖∏ᶠ v, Lfn v (a v)‖)) := by
  classical
  let Hfn : ∀ v : FinPlace F, v.adicCompletion F → ℂ := fun v y =>
    A.ψ v (-((toLoc v ν : v.adicCompletion F) * y)) *
      G.lam v (Fs.f v ((P.loc v).a (toLoc v δ) * (P.loc v).w *
        (P.loc v).n (Multiplicative.ofAdd y) * P.compF v r))
  let Q := fun v : FinPlace F => (v.adicCompletion F) ⧸ idealLocalPeriods 𝔞 v
  let Lfn : ∀ v : FinPlace F, Q v → ℂ := fun v η => Hfn v (Quotient.out η)
  let J := F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup
  let M := Π₀ v : FinPlace F, Q v
  let f (η : J) : ℂ := ∏ᶠ v, Hfn v (algebraMap F (v.adicCompletion F) (Quotient.out η))
  let k (a : M) : ℂ := ∏ᶠ v, Lfn v (a v)
  change (∃ T : Finset (FinPlace F), ∀ v ∉ T, Lfn v 0 = 1) ∧
    (∑' η : J, f η) = (∑' a : M, k a) ∧
    (Summable (fun η : J => ‖f η‖) ↔ Summable (fun a : M => ‖k a‖))
  have hperiod (v : FinPlace F) (x y : v.adicCompletion F)
      (hy : y ∈ idealLocalPeriods 𝔞 v) : Hfn v (x + y) = Hfn v x := by
    have harg : -((toLoc v ν : v.adicCompletion F) * (x + y)) =
        -((toLoc v ν : v.adicCompletion F) * x) +
          -((toLoc v ν : v.adicCompletion F) * y) := by ring
    have hψ : A.ψ v (-((toLoc v ν : v.adicCompletion F) * (x + y))) =
        A.ψ v (-((toLoc v ν : v.adicCompletion F) * x)) := by
      rw [harg, (A.ψ v).map_add_eq_mul,
        whit_local_ideal_character D A 𝔞 h𝔞 ν hν v y hy, mul_one]
    have hscalar : G.lam v (Fs.f v ((P.loc v).a (toLoc v δ) * (P.loc v).w *
        (P.loc v).n (Multiplicative.ofAdd (x + y)) * P.compF v r)) =
          G.lam v (Fs.f v ((P.loc v).a (toLoc v δ) * (P.loc v).w *
            (P.loc v).n (Multiplicative.ofAdd x) * P.compF v r)) := by
      simpa only [ofAdd_add, map_mul, mul_assoc] using
        local_scalar_ideal_periods_of_nonzero P G Fs r 𝔞 h𝔞 hfix hΦ v
          ((P.loc v).a (toLoc v δ) * (P.loc v).w *
            (P.loc v).n (Multiplicative.ofAdd x)) y hy
    dsimp only [Hfn]
    rw [hψ, hscalar]
  have hout0 (v : FinPlace F) :
      Quotient.out (0 : Q v) ∈ idealLocalPeriods 𝔞 v := by
    have hc : (QuotientAddGroup.mk (Quotient.out (0 : Q v)) : Q v) =
        QuotientAddGroup.mk (0 : v.adicCompletion F) :=
      (QuotientAddGroup.out_eq' (0 : Q v)).trans (by simp)
    simpa only [sub_zero] using QuotientAddGroup.eq_iff_sub_mem.mp hc
  have hψzero (v : FinPlace F) :
      A.ψ v (-((toLoc v ν : v.adicCompletion F) * Quotient.out (0 : Q v))) = 1 :=
    whit_local_ideal_character D A 𝔞 h𝔞 ν hν v _ (hout0 v)
  obtain ⟨T, hbase⟩ := (bruhat_ideal_quotient_reindex P G Fs r 𝔞 h𝔞 hfix hΦ δ).1
  obtain ⟨E, hE⟩ := ideal_additive_quotient_equiv 𝔞 h𝔞
  have hclass (η : J) (v : FinPlace F) :
      (QuotientAddGroup.mk (algebraMap F (v.adicCompletion F) (Quotient.out η)) : Q v) =
        E η v := by
    calc
      _ = E (QuotientAddGroup.mk (Quotient.out η)) v := (hE (Quotient.out η) v).symm
      _ = E η v := by rw [QuotientAddGroup.out_eq']
  have hterm (η : J) (v : FinPlace F) :
      Hfn v (algebraMap F (v.adicCompletion F) (Quotient.out η)) = Lfn v (E η v) := by
    let x := algebraMap F (v.adicCompletion F) (Quotient.out η)
    let y := Quotient.out (E η v)
    have hm : x - y ∈ idealLocalPeriods 𝔞 v :=
      QuotientAddGroup.eq_iff_sub_mem.mp
        ((hclass η v).trans (QuotientAddGroup.out_eq' (E η v)).symm)
    change Hfn v x = Hfn v y
    have hxy : x = y + (x - y) := by abel
    rw [hxy]
    exact hperiod v y (x - y) hm
  have hprod (η : J) : f η = k (E η) := by
    dsimp only [f, k]
    exact finprod_congr (hterm η)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨T, ?_⟩
    intro v hv
    dsimp only [Lfn, Hfn]
    rw [hψzero, one_mul]
    exact hbase v hv
  · calc
      (∑' η : J, f η) = ∑' η : J, k (E η) := tsum_congr hprod
      _ = ∑' a : M, k a := E.toEquiv.tsum_eq k
  · constructor
    · intro hf
      have hh := hf.comp_injective E.symm.injective
      exact hh.congr fun a => by
        change ‖f (E.symm a)‖ = ‖k a‖
        rw [hprod, E.apply_symm_apply]
    · intro hk
      have hh := hk.comp_injective E.injective
      exact hh.congr fun η => by
        change ‖k (E η)‖ = ‖f η‖
        rw [hprod]


end Eis

end ArtinPrimitiveRoots.A1.Theta
