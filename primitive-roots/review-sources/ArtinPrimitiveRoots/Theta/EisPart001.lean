import ArtinPrimitiveRoots.Spec.MainCore
import ArtinPrimitiveRoots.A1.ThetaInterface
import ArtinPrimitiveRoots.Spec.Interface
import ArtinPrimitiveRoots.Theta.Shared
import ArtinPrimitiveRoots.Theta.LocalWhit
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_CONVERGE.Cosets
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_CONVERGE.ComplexMajorant
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_CONVERGE.ComplexIntegral
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_CONVERGE.FiniteProduct
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_CONVERGE.CubeClasses
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_CONVERGE.LocalValuation
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_CONVERGE.FiniteMajorant
import ArtinPrimitiveRoots.Theta.Proofs.«TH-GLOBAL-DATUM».LocalModel
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_WHIT.GoodFactor
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_WHIT.GaussBound
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_WHIT.SphericalBound
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_WHIT.QuotientCoordinates
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_WHIT.ValuationGeometry
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_WHIT.OrdinaryClasses
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_WHIT.IdealEncoding
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_WHIT.RationalEncoding
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_WHIT.IdealMajorant
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_WHIT.LocalProduct
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_WHIT.PeriodLattice
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_WHIT.FullJacquet
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_WHIT.FourierDilation
import ArtinPrimitiveRoots.Theta.Proofs.TH_EIS_WHIT.ComplexFourier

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

/-- **def:global-datum** (10:46–58; KP §II.1 pp. 107–109 made explicit). At every finite place a
torus representation `T v` with the evaluation functional `lam v` of its induced model, equivariant
under the Lagrangian subgroup `Alag v` with character `ω v`; tame normalization outside `S`; and the
global-datum condition: `Π_{v∈S} ω_v(δ) = 1` for rational `δ` in every `Alag v`. C6 of
`sol-gate-theta` adds cube containment and the maximal-isotropic condition on each `Alag v`. -/
structure GlobalDatum (P : CoverPackage D S H A) where
  T : ∀ v : FinPlace F, TorusRep D H v
  B : ∀ v : FinPlace F, v ∉ S.Sf → TameTorusBasis (T v)
  Alag : ∀ v : FinPlace F, Subgroup (v.adicCompletion F)ˣ
  alag_cubes : ∀ v (t : (v.adicCompletion F)ˣ), t ^ 3 ∈ Alag v
  alag_lagrangian : ∀ v (x : (v.adicCompletion F)ˣ),
    x ∈ Alag v ↔ ∀ y ∈ Alag v, torusPairing D H v x y = 1
  lam : ∀ v : FinPlace F, (T v).V →ₗ[ℂ] ℂ
  ω : ∀ v : FinPlace F, (v.adicCompletion F)ˣ → ℂ
  lam_equiv : ∀ v, ∀ y ∈ Alag v, ∀ x, lam v ((T v).σa y x) = ω v y * lam v x
  lam_ne : ∀ v, lam v ≠ 0
  alag_tame : ∀ v, v ∉ S.Sf → ∀ y : (v.adicCompletion F)ˣ,
    y ∈ Alag v ↔ ∃ (k : ℤ) (u : (v.adicCompletion F)ˣ), IsLocUnit v u ∧ y = unifLoc v ^ (3 * k) * u
  ω_tame : ∀ v, v ∉ S.Sf → ∀ y ∈ Alag v, ω v y = 1
  lam_tame : ∀ v (hv : v ∉ S.Sf) (k : ZMod 3), lam v ((B v hv).e k) = if k = 0 then 1 else 0
  ω_rational : ∀ δ : Fˣ, (∀ v, toLoc v δ ∈ Alag v) → ∏ v ∈ S.Sf, ω v (toLoc v δ) = 1

/-- The rational subgroup `Δ = {δ ∈ F^× : δ ∈ Alag v for all v}`. -/
def GlobalDatum.Δ {P : CoverPackage D S H A} (G : GlobalDatum P) : Subgroup Fˣ :=
  ⨅ v : FinPlace F, (G.Alag v).comap (toLoc v)

/-- Choose the exceptional or tame local model at each finite place. -/
theorem globalLocal_models (hSt : ∀ v, SteinbergAt H v) :
    ∀ v : FinPlace F, Nonempty (GlobalLocalModel D H v (v ∉ S.Sf)) := by
  intro v
  by_cases hv : v ∈ S.Sf
  · obtain ⟨L, hc, hl⟩ := globalLocal_lagrangian D H v
    obtain ⟨M, _⟩ := globalLocal_wild_model D H v L hc hl
    simpa only [hv, not_true_eq_false] using
      (show Nonempty (GlobalLocalModel D H v False) from ⟨M⟩)
  · simpa only [hv, not_false_eq_true] using
      globalLocal_tame_model D H v (hSt v) (fun h => hv (S.over6 v h))

/-- **eis:global-datum** (existence). The strengthened datum is required by C6 of
`sol-gate-theta`. -/
theorem exists_globalDatum (P : CoverPackage D S H A) (hSt : ∀ v, SteinbergAt H v) :
    Nonempty (GlobalDatum P) := by
  classical
  let M : ∀ v, GlobalLocalModel D H v (v ∉ S.Sf) :=
    fun v => Classical.choice (globalLocal_models hSt v)
  exact ⟨{
    T := fun v => (M v).T
    B := fun v hv => (M v).B hv
    Alag := fun v => (M v).Alag
    alag_cubes := fun v => (M v).cubes
    alag_lagrangian := fun v => (M v).lagrangian
    lam := fun v => (M v).lam
    ω := fun _ _ => 1
    lam_equiv := by intro v y hy x; simpa using (M v).lam_fixed y hy x
    lam_ne := fun v => (M v).lam_ne
    alag_tame := fun v hv => (M v).alag_tame hv
    ω_tame := by intros; rfl
    lam_tame := fun v hv => (M v).lam_tame hv
    ω_rational := by intros; simp
  }⟩

/-- **def:global-section**: a factorizable section of `I(σ_𝔸, s)`, spherical outside `T0 ⊇ S_f`.
Corrected per rev-theta to include archimedean smoothness along the root subgroups; C11 of
`sol-gate-theta` adds joint smoothness in both root variables. -/
structure GlobalSection (P : CoverPackage D S H A) (G : GlobalDatum P) (s : ℂ) where
  T0 : Finset (FinPlace F)
  sub : S.Sf ⊆ T0
  f : ∀ v : FinPlace F, (P.loc v).L → (G.T v).V
  f_sec : ∀ v, IsSection (P.loc v) (G.T v) s (f v)
  f_sph : ∀ v (hv : v ∉ T0), f v 1 = (G.B v (fun h => hv (sub h))).e 0 ∧
    ∀ g, ∀ k ∈ (P.tame v (fun h => hv (sub h))).Kmax, f v (g * k) = f v g
  fC : InfinitePlace F → PGL2 ℂ → ℂ
  fC_sec : ∀ w, IsSectionC s (fC w) ∧ Continuous (fC w)
  fC_smooth : ∀ w (g : PGL2 ℂ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => fC w (g * nC z))
  fC_jointSmooth : ∀ w (g : PGL2 ℂ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℂ × ℂ => fC w (nC p.1 * g * nC p.2))

/-- **def:scalar-section**: `Φ(q x) = Π_v lam_v(f_v(x_v)) · Π_w f_w(x_w)` (independent of the lift `x`). -/
def scalarOf (P : CoverPackage D S H A) (G : GlobalDatum P)
    (fv : ∀ v : FinPlace F, (P.loc v).L → (G.T v).V) (fc : InfinitePlace F → PGL2 ℂ → ℂ)
    (g : P.tc.G) : ℂ :=
  (∏ᶠ v, G.lam v (fv v (P.compF v (Function.surjInv P.q_surj g)))) *
    ∏ w, fc w (P.compC w (Function.surjInv P.q_surj g))

/-- **eis:scalar-well-defined**: the formula at any lift, with finite support. -/
theorem scalarOf_q (P : CoverPackage D S H A) (G : GlobalDatum P) {s : ℂ}
    (Fs : GlobalSection P G s) (x : P.RP) :
    (Function.mulSupport fun v => G.lam v (Fs.f v (P.compF v x))).Finite ∧
    scalarOf P G Fs.f Fs.fC (P.q x) =
      (∏ᶠ v, G.lam v (Fs.f v (P.compF v x))) * ∏ w, Fs.fC w (P.compC w x) := by
  classical
  have hfinite (r : P.RP) :
      (Function.mulSupport fun v => G.lam v (Fs.f v (P.compF v r))).Finite := by
    let bad : Set (FinPlace F) :=
      {v | ∃ hv : v ∉ S.Sf, P.compF v r ∉ (P.tame v hv).Kmax}
    have hbad : bad.Finite := P.comp_restricted r
    apply Set.Finite.subset (Fs.T0.finite_toSet.union hbad)
    intro v hv
    by_contra hvout
    have hvT : v ∉ Fs.T0 := by
      intro h
      exact hvout (Or.inl h)
    have hvS : v ∉ S.Sf := fun h => hvT (Fs.sub h)
    have hK : P.compF v r ∈ (P.tame v hvS).Kmax := by
      by_contra hK
      exact hvout (Or.inr ⟨hvS, hK⟩)
    rcases Fs.f_sph v hvT with ⟨h1, hKinv⟩
    have hf : Fs.f v (P.compF v r) = (G.B v hvS).e 0 := by
      calc
        Fs.f v (P.compF v r) = Fs.f v (1 * P.compF v r) := by simp
        _ = Fs.f v 1 := hKinv 1 (P.compF v r) hK
        _ = (G.B v hvS).e 0 := h1
    have hlam : G.lam v (Fs.f v (P.compF v r)) = 1 := by
      rw [hf]
      simpa using G.lam_tame v hvS 0
    exact hv hlam
  let y : P.RP := Function.surjInv P.q_surj (P.q x)
  have hq : P.q x = P.q y := by
    exact (Function.rightInverse_surjInv P.q_surj (P.q x)).symm
  obtain ⟨ζ, hζfin, hζprod, hcomp, hcompC⟩ := (P.q_eq x y).mp hq
  let α : FinPlace F → ℂ := fun v => G.lam v (Fs.f v (P.compF v x))
  let β : FinPlace F → ℂ := fun v => G.lam v (Fs.f v (P.compF v y))
  have hrel : α = fun v => ((ζ v : ℂˣ) : ℂ) * β v := by
    funext v
    dsimp [α, β]
    have hf : Fs.f v (P.compF v x) =
        ((ζ v : ℂˣ) : ℂ) • Fs.f v (P.compF v y) := by
      rw [hcomp v]
      exact (Fs.f_sec v).2.1 (ζ v) (P.compF v y)
    rw [hf]
    simp
  let s : Finset (FinPlace F) :=
    hζfin.toFinset ∪ (hfinite x).toFinset ∪ (hfinite y).toFinset
  have hζone : ∀ v, v ∉ s → ζ v = 1 := by
    intro v hv
    apply (Function.notMem_mulSupport).mp
    intro hvζ
    have hvζ' : v ∈ hζfin.toFinset := (hζfin.mem_toFinset).mpr hvζ
    apply hv
    simp [s, hvζ']
  have hαone : ∀ v, v ∉ s → α v = 1 := by
    intro v hv
    apply (Function.notMem_mulSupport).mp
    intro hvα
    have hvα' : v ∈ (hfinite x).toFinset :=
      ((hfinite x).mem_toFinset).mpr (by simpa [α] using hvα)
    apply hv
    simp [s, hvα']
  have hβone : ∀ v, v ∉ s → β v = 1 := by
    intro v hv
    apply (Function.notMem_mulSupport).mp
    intro hvβ
    have hvβ' : v ∈ (hfinite y).toFinset :=
      ((hfinite y).mem_toFinset).mpr (by simpa [β] using hvβ)
    apply hv
    simp [s, hvβ']
  have hζfiniteProd : ∏ v ∈ s, ζ v = 1 := by
    calc
      ∏ v ∈ s, ζ v = ∏ᶠ v, ζ v := (finprod_eq_prod_of_mulSupport_subset ζ
        (Function.mulSupport_subset_iff'.2 hζone)).symm
      _ = 1 := hζprod
  have hζscalarProd : ∏ v ∈ s, ((ζ v : ℂˣ) : ℂ) = 1 := by
    let eval : rootsOfUnity 3 ℂ →* ℂ :=
      { toFun := fun z => ((z : ℂˣ) : ℂ)
        map_one' := rfl
        map_mul' := by intros; rfl }
    have hcoe := congrArg eval hζfiniteProd
    have hmap : eval (∏ v ∈ s, ζ v) = ∏ v ∈ s, ((ζ v : ℂˣ) : ℂ) := by
      simp [eval]
    calc
      ∏ v ∈ s, ((ζ v : ℂˣ) : ℂ) = eval (∏ v ∈ s, ζ v) := hmap.symm
      _ = eval 1 := hcoe
      _ = 1 := by simp [eval]
  have hαprod : (∏ᶠ v, α v) = ∏ᶠ v, β v := by
    rw [finprod_eq_prod_of_mulSupport_subset α (Function.mulSupport_subset_iff'.2 hαone),
      finprod_eq_prod_of_mulSupport_subset β (Function.mulSupport_subset_iff'.2 hβone)]
    rw [show (∏ v ∈ s, α v) = ∏ v ∈ s, (((ζ v : ℂˣ) : ℂ) * β v) by
      simp_rw [hrel]]
    rw [Finset.prod_mul_distrib, hζscalarProd, one_mul]
  refine ⟨hfinite x, ?_⟩
  change (∏ᶠ v, β v) * (∏ w, Fs.fC w (P.compC w y)) =
    (∏ᶠ v, α v) * (∏ w, Fs.fC w (P.compC w x))
  rw [hαprod]
  congr 1
  apply Finset.prod_congr rfl
  intro w hw
  exact (congrArg (Fs.fC w) (hcompC w)).symm


end Eis

end ArtinPrimitiveRoots.A1.Theta
