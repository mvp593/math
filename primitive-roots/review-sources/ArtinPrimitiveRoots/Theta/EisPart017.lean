import ArtinPrimitiveRoots.Theta.EisPart016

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

/-- An identically zero scalar tensor has a zero finite exceptional or complex factor. -/
theorem scalarOf_zero_has_zero_factor
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s)
    (hzero : ∀ g : P.tc.G, scalarOf P G Fs.f Fs.fC g = 0) :
    (∃ v : FinPlace F, v ∈ Fs.T0 ∧
      ∀ k : (P.loc v).L, G.lam v (Fs.f v k) = 0) ∨
    (∃ w : InfinitePlace F, ∀ k : PGL2 ℂ, Fs.fC w k = 0) := by
  classical
  by_contra hnone
  have hfin : ∀ v : Fs.T0, ∃ a : (P.loc v.1).L,
      G.lam v.1 (Fs.f v.1 a) ≠ 0 := by
    intro v
    by_contra hn
    push_neg at hn
    exact hnone (Or.inl ⟨v.1, v.property, hn⟩)
  have harch : ∀ w : InfinitePlace F, ∃ k : PGL2 ℂ, Fs.fC w k ≠ 0 := by
    intro w
    by_contra hn
    push_neg at hn
    exact hnone (Or.inr ⟨w, hn⟩)
  choose a ha using hfin
  choose k hk using harch
  let lf (v : FinPlace F) : (P.loc v).L :=
    if hv : v ∈ Fs.T0 then a ⟨v, hv⟩ else 1
  have hrestricted :
      Set.Finite {v : FinPlace F | ∃ hv : v ∉ S.Sf, lf v ∉ (P.tame v hv).Kmax} := by
    apply Fs.T0.finite_toSet.subset
    intro v hv
    by_contra hvT
    change v ∉ Fs.T0 at hvT
    obtain ⟨hvS, hnot⟩ := hv
    apply hnot
    simpa only [lf, dif_neg hvT] using (P.tame v hvS).Kmax.one_mem
  obtain ⟨r, hrF, hrC⟩ := P.comp_surj lf k hrestricted
  let f (v : FinPlace F) : ℂ := G.lam v (Fs.f v (P.compF v r))
  have hout (v : FinPlace F) (hv : v ∉ Fs.T0) : f v = 1 := by
    dsimp only [f]
    rw [hrF]
    simp only [lf, dif_neg hv]
    rw [(Fs.f_sph v hv).1]
    simpa using G.lam_tame v (fun h => hv (Fs.sub h)) 0
  have hprod : (∏ᶠ v, f v) = ∏ v ∈ Fs.T0, f v :=
    finprod_eq_prod_of_mulSupport_subset f (Function.mulSupport_subset_iff'.2 hout)
  have hlocalNe : (∏ v ∈ Fs.T0, f v) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    dsimp only [f]
    rw [hrF]
    simp only [lf, dif_pos hv]
    exact ha ⟨v, hv⟩
  have harchNe : (∏ w, Fs.fC w (P.compC w r)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro w hw
    rw [hrC]
    exact hk w
  have hne : scalarOf P G Fs.f Fs.fC (P.q r) ≠ 0 := by
    rw [(scalarOf_q P G Fs r).2]
    change (∏ᶠ v, f v) * (∏ w, Fs.fC w (P.compC w r)) ≠ 0
    rw [hprod]
    exact mul_ne_zero hlocalNe harchNe
  exact hne (hzero (P.q r))

set_option backward.isDefEq.respectTransparency false in
/-- The intertwined scalar has finite local support and the same formula at any RP lift. -/
theorem scalarM_q
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 0 < s.re)
    (Fs : GlobalSection P G s) (r : P.RP) :
    let fM : ∀ v : FinPlace F, (P.loc v).L → (G.T v).V := fun v =>
      if hv : v ∈ Fs.T0 then intertwine (P.loc v) (μ v) (Fs.f v)
      else sphWeyl P G v (fun h => hv (Fs.sub h)) s
    (Function.mulSupport fun v => G.lam v (fM v (P.compF v r))).Finite ∧
    scalarM P G μ Fs (P.q r) =
      (κF F)⁻¹ * cprod Fs.T0 s *
        ((∏ᶠ v, G.lam v (fM v (P.compF v r))) *
          ∏ w, intertwineC (Fs.fC w) (P.compC w r)) := by
  classical
  let fM : ∀ v : FinPlace F, (P.loc v).L → (G.T v).V := fun v =>
    if hv : v ∈ Fs.T0 then intertwine (P.loc v) (μ v) (Fs.f v)
    else sphWeyl P G v (fun h => hv (Fs.sub h)) s
  change (Function.mulSupport fun v => G.lam v (fM v (P.compF v r))).Finite ∧
    scalarM P G μ Fs (P.q r) =
      (κF F)⁻¹ * cprod Fs.T0 s *
        ((∏ᶠ v, G.lam v (fM v (P.compF v r))) *
          ∏ w, intertwineC (Fs.fC w) (P.compC w r))
  have hgen (v : FinPlace F) (ζ : rootsOfUnity 3 ℂ) (a : (P.loc v).L) :
      fM v ((P.loc v).z ζ * a) = ((ζ : ℂˣ) : ℂ) • fM v a := by
    dsimp only [fM]
    by_cases hv : v ∈ Fs.T0
    · simp only [dite_eq_left hv]
      simpa only [TorusRep.weyl] using
        (intertwine_isSection (P.loc v) (G.T v) (μ v) s hs (Fs.f v)
          (Fs.f_sec v)).2.2.1 ζ a
    · simp only [dite_eq_right hv]
      simpa only [sphWeyl, TorusRep.weyl] using
        ((spherical_section (P.loc v) (P.tame v (fun h => hv (Fs.sub h)))
          (G.T v).weyl (G.B v (fun h => hv (Fs.sub h))).weyl
          (fun h => hv (Fs.sub (S.over6 v h))) (-s)).choose_spec.1).2.1 ζ a
  have hfinite (a : P.RP) :
      (Function.mulSupport fun v => G.lam v (fM v (P.compF v a))).Finite := by
    apply Set.Finite.subset (Fs.T0.finite_toSet.union (P.comp_restricted a))
    intro v hv
    by_contra hvout
    have hvT : v ∉ Fs.T0 := fun h => hvout (Or.inl h)
    have hvS : v ∉ S.Sf := fun h => hvT (Fs.sub h)
    have hK : P.compF v a ∈ (P.tame v hvS).Kmax := by
      by_contra hK
      exact hvout (Or.inr ⟨hvS, hK⟩)
    have hf0 := (spherical_section (P.loc v) (P.tame v hvS) (G.T v).weyl
      (G.B v hvS).weyl (fun h => hvS (S.over6 v h)) (-s)).choose_spec
    have hf : fM v (P.compF v a) = (G.B v hvS).e 0 := by
      dsimp only [fM]
      rw [dite_eq_right hvT]
      calc
        sphWeyl P G v hvS s (P.compF v a) =
            sphWeyl P G v hvS s (1 * P.compF v a) := by rw [one_mul]
        _ = sphWeyl P G v hvS s 1 := hf0.2.2.1 1 (P.compF v a) hK
        _ = (G.B v hvS).e 0 := by
          simpa only [sphWeyl, TorusRep.weyl, TameTorusBasis.weyl, neg_zero] using hf0.2.1
    have hlam : G.lam v (fM v (P.compF v a)) = 1 := by
      rw [hf]
      simpa using G.lam_tame v hvS 0
    exact hv hlam
  let y : P.RP := Function.surjInv P.q_surj (P.q r)
  have hq : P.q r = P.q y :=
    (Function.rightInverse_surjInv P.q_surj (P.q r)).symm
  obtain ⟨ζ, hζfin, hζprod, hcomp, hcompC⟩ := (P.q_eq r y).mp hq
  let α : FinPlace F → ℂ := fun v => G.lam v (fM v (P.compF v r))
  let β : FinPlace F → ℂ := fun v => G.lam v (fM v (P.compF v y))
  have hrel : α = fun v => ((ζ v : ℂˣ) : ℂ) * β v := by
    funext v
    dsimp only [α, β]
    rw [hcomp v, hgen v]
    simp
  let eval : rootsOfUnity 3 ℂ →* ℂ :=
    { toFun := fun z => ((z : ℂˣ) : ℂ)
      map_one' := rfl
      map_mul' := by intros; rfl }
  have hζscalarfin : (Function.mulSupport fun v => ((ζ v : ℂˣ) : ℂ)).Finite := by
    apply hζfin.subset
    intro v hv
    change ζ v ≠ 1
    intro h1
    exact hv (by change ((ζ v : ℂˣ) : ℂ) = 1; rw [h1]; rfl)
  have hζscalarprod : (∏ᶠ v, ((ζ v : ℂˣ) : ℂ)) = 1 := by
    calc
      _ = eval (∏ᶠ v, ζ v) := (eval.map_finprod hζfin).symm
      _ = 1 := by rw [hζprod, map_one]
  have hαprod : (∏ᶠ v, α v) = ∏ᶠ v, β v := by
    rw [hrel, finprod_mul_distrib hζscalarfin (hfinite y), hζscalarprod, one_mul]
  refine ⟨hfinite r, ?_⟩
  change (κF F)⁻¹ * cprod Fs.T0 s *
      ((∏ᶠ v, β v) * ∏ w, intertwineC (Fs.fC w) (P.compC w y)) =
    (κF F)⁻¹ * cprod Fs.T0 s *
      ((∏ᶠ v, α v) * ∏ w, intertwineC (Fs.fC w) (P.compC w r))
  rw [hαprod]
  congr 2
  apply Finset.prod_congr rfl
  intro w hw
  exact (congrArg (intertwineC (Fs.fC w)) (hcompC w)).symm

/-- Intertwining preserves an identically zero global scalar section. -/
theorem scalarM_eq_zero_of_scalarOf_eq_zero
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 0 < s.re)
    (Fs : GlobalSection P G s)
    (hzero : ∀ g : P.tc.G, scalarOf P G Fs.f Fs.fC g = 0)
    (g : P.tc.G) : scalarM P G μ Fs g = 0 := by
  classical
  obtain ⟨r, hr⟩ := P.q_surj g
  let fM : ∀ v : FinPlace F, (P.loc v).L → (G.T v).V := fun v =>
    if hv : v ∈ Fs.T0 then intertwine (P.loc v) (μ v) (Fs.f v)
    else sphWeyl P G v (fun h => hv (Fs.sub h)) s
  have hfinite : (Function.mulSupport fun v => G.lam v (fM v (P.compF v r))).Finite :=
    (scalarM_q P G μ hs Fs r).1
  rw [← hr, (scalarM_q P G μ hs Fs r).2]
  change (κF F)⁻¹ * cprod Fs.T0 s *
    ((∏ᶠ v, G.lam v (fM v (P.compF v r))) *
      ∏ w, intertwineC (Fs.fC w) (P.compC w r)) = 0
  rcases scalarOf_zero_has_zero_factor P G Fs hzero with ⟨v, hv, hlocal⟩ | ⟨w, harch⟩
  · have hM : G.lam v (intertwine (P.loc v) (μ v) (Fs.f v) (P.compF v r)) = 0 := by
      let lam : (G.T v).V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (G.lam v)
      have hint := (intertwine_isSection (P.loc v) (G.T v) (μ v) s hs
        (Fs.f v) (Fs.f_sec v)).1 (P.compF v r)
      have hfun : (fun x : v.adicCompletion F =>
          lam (Fs.f v ((P.loc v).w * (P.loc v).n (Multiplicative.ofAdd x) * P.compF v r))) =
          fun _ => (0 : ℂ) := by
        funext x
        exact hlocal _
      calc
        G.lam v (intertwine (P.loc v) (μ v) (Fs.f v) (P.compF v r)) =
            lam (∫ x, Fs.f v ((P.loc v).w * (P.loc v).n (Multiplicative.ofAdd x) *
              P.compF v r) ∂(μ v).μ) := rfl
        _ = ∫ x, lam (Fs.f v ((P.loc v).w * (P.loc v).n (Multiplicative.ofAdd x) *
              P.compF v r)) ∂(μ v).μ :=
          (ContinuousLinearMap.integral_comp_comm lam hint).symm
        _ = 0 := by rw [hfun, integral_zero]
    have hfactor : G.lam v (fM v (P.compF v r)) = 0 := by
      simpa only [fM, dite_eq_left hv] using hM
    rw [finprod_eq_zero _ v hfactor hfinite, zero_mul, mul_zero]
  · have hM : intertwineC (Fs.fC w) (P.compC w r) = 0 := by
      have hfun : (fun x : ℂ => Fs.fC w (wC * nC x * P.compC w r)) =
          fun _ => (0 : ℂ) := by
        funext x
        exact harch _
      rw [intertwineC, hfun, integral_zero]
    have hprod : (∏ w, intertwineC (Fs.fC w) (P.compC w r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ w) hM
    rw [hprod, mul_zero, mul_zero]


end Eis

end ArtinPrimitiveRoots.A1.Theta
