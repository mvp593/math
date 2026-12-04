import ArtinPrimitiveRoots.A2.Reflection.MissingPart060

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Filter Topology Asymptotics
open scoped Classical FourierTransform Pointwise
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section Reflection
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

attribute [local instance] rfResidueMaximal rfResidueField
variable {R}
variable (R)
theorem reflectionAux_rf_pairing_grouped_pointwise
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (y : S.FSˣ) :
    Summable (fun p : FrozenIndex R r.h × S.SqfExtIdeal × Gamma S =>
      reflectionAux_rf_pairing_grouped_fourier_term R r p y) ∧
      bCut (Bd := Bd) y * (Lvalue R (rowClass R r) y)⁻¹ *
        digitSum R r true false y =
      bCut (Bd := Bd) y * (Lvalue R (rowClass R r) y)⁻¹ *
        digitSum R r true true y +
          ∑' p : FrozenIndex R r.h × S.SqfExtIdeal × Gamma S,
            reflectionAux_rf_pairing_grouped_fourier_term R r p y := by
  classical
  let u := rowClass R r
  let α : ℂ := bCut (Bd := Bd) y * (Lvalue R u y)⁻¹
  let g : Fˣ → ℂ := fun ν => α *
    sCocycle (D := D) (H := H) (S.diagU ν) y⁻¹ * rotated R u (S.diagU ν / y)
  let Fterm : Fˣ → ℂ := fun ν =>
    ∑ᶠ d : Digits R r, digitAlpha R r d *
      R.T.W (R.chars.L u)
        (R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d)
  let AF := {f : S.ExtIdeal // activeFactor R r.h f}
  letI : Fintype AF := (reflectionAux_rf_pairing_activeFactor_finite R r.h).fintype
  let src : Fˣ → ℂ := fun ν =>
    (∑ᶠ f : AF, reflectionAux_rf_pairing_active_coefficient R r f.1 ν) * g ν
  let component : AF → Fˣ → ℂ := fun f ν =>
    reflectionAux_rf_pairing_active_coefficient R r f.1 ν * g ν
  let K : AF → Type := fun f =>
    {t : FrozenIndex R r.h // t.f = f.1} × S.SqfExtIdeal × Gamma S
  let fiberTerm (f : AF) (p : K f) : ℂ :=
    reflectionAux_rf_pairing_grouped_fourier_term R r (p.1.1, p.2.1, p.2.2) y
  let reindexTerm (f : AF) (p : K f) : ℂ :=
    if IsCoprime (p.2.1.1 * p.1.1.n.1) (r.d.1 * f.1.1) then
      groupedExterior R p.1.1 r.d (frozenFrequency R p.1.1 r.d p.2.1) *
        g ((p.2.2.1 : Fˣ) * frozenFrequency R p.1.1 r.d p.2.1) else 0
  have hFourier := reflectionAux_rf_pairing_minus_fourier R r y
  change Summable Fterm ∧
    digitSum R r true false y = digitSum R r true true y + ∑' ν, Fterm ν at hFourier
  have hSourcePoint (ν : Fˣ) : α * Fterm ν = src ν := by
    dsimp only [Fterm, src, u]
    rw [reflectionAux_rf_pairing_digit_active_partition R r ν y]
    dsimp only [g, u]
    ring
  have hSource : Summable src := (hFourier.1.mul_left α).congr hSourcePoint
  have hComponent (f : AF) : Summable (component f) :=
    reflectionAux_rf_pairing_active_component_summable R r f.1 f.property g hSource
  have hTermEq (f : AF) (p : K f) : reindexTerm f p = fiberTerm f p := by
    dsimp only [reindexTerm, fiberTerm, reflectionAux_rf_pairing_grouped_fourier_term, g, α, u]
    rw [p.1.property]
  have hReindex (f : AF) : Summable (fiberTerm f) ∧
      (∑' ν, component f ν) = ∑' p : K f, fiberTerm f p := by
    have h := reflectionAux_rf_pairing_frequency_reindex R r f.1 f.property g (hComponent f)
    change Summable (reindexTerm f) ∧
      (∑' ν, component f ν) = ∑' p : K f, reindexTerm f p at h
    exact ⟨h.1.congr (hTermEq f), h.2.trans (tsum_congr (hTermEq f))⟩
  let P := FrozenIndex R r.h × S.SqfExtIdeal × Gamma S
  let I := Σ f : AF, K f
  let termI (p : I) : ℂ := fiberTerm p.1 p.2
  let e : P ≃ I := {
    toFun := fun p =>
      ⟨⟨p.1.f, p.1.active⟩, (⟨p.1, rfl⟩, p.2.1, p.2.2)⟩
    invFun := fun p => (p.2.1.1, p.2.2.1, p.2.2.2)
    left_inv := by
      intro p
      rcases p with ⟨t, c, γ⟩
      rfl
    right_inv := by
      intro p
      rcases p with ⟨⟨f, hf⟩, ⟨⟨t, ht⟩, c, γ⟩⟩
      cases ht
      rfl }
  have hsINorm : Summable (fun p : I => ‖termI p‖) :=
    (summable_sigma_of_nonneg (fun p : I => norm_nonneg (termI p))).2
      ⟨fun f => (hReindex f).1.norm, Summable.of_finite⟩
  have hsI : Summable termI := Summable.of_norm hsINorm
  have hsP : Summable (fun p : P => reflectionAux_rf_pairing_grouped_fourier_term R r p y) :=
    (e.summable_iff).2 hsI
  have hFullSum : (∑' p : P, reflectionAux_rf_pairing_grouped_fourier_term R r p y) =
      ∑ f : AF, ∑' p : K f, fiberTerm f p := by
    calc
      _ = ∑' p : I, termI p := e.tsum_eq termI
      _ = ∑' f : AF, ∑' p : K f, fiberTerm f p := hsI.tsum_sigma
      _ = _ := tsum_fintype _
  have hSourceAt (ν : Fˣ) : src ν = ∑ f : AF, component f ν := by
    dsimp only [src, component]
    rw [finsum_eq_sum_of_fintype, Finset.sum_mul]
  have hSourceSum : (∑' ν, src ν) = ∑ f : AF, ∑' ν, component f ν := by
    calc
      _ = ∑' ν, ∑ f : AF, component f ν := tsum_congr hSourceAt
      _ = _ := Summable.tsum_finsetSum (fun f _ => hComponent f)
  have hSums : (∑' ν, src ν) = ∑' p : P, reflectionAux_rf_pairing_grouped_fourier_term R r p y := by
    rw [hSourceSum, hFullSum]
    apply Finset.sum_congr rfl
    intro f hf
    exact (hReindex f).2
  have hWeighted : α * (∑' ν, Fterm ν) = ∑' ν, src ν := by
    rw [← hFourier.1.tsum_mul_left α]
    exact tsum_congr hSourcePoint
  change Summable (fun p : P => reflectionAux_rf_pairing_grouped_fourier_term R r p y) ∧
    α * digitSum R r true false y =
      α * digitSum R r true true y + ∑' p : P, reflectionAux_rf_pairing_grouped_fourier_term R r p y
  refine ⟨hsP, ?_⟩
  rw [hFourier.2, mul_add, hWeighted, hSums]

theorem reflectionAux_rf_pairing_grouped_sheet_exchange
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (l : ℝ) (hl : 0 < l) :
    IntegrableOn (onUnits (fun y =>
      ∑' p : FrozenIndex R r.h × S.SqfExtIdeal × Gamma S,
        reflectionAux_rf_pairing_grouped_fourier_term R r p y))
      (omegaAt R l) (R.sheets.sheet l) ∧
      (∫ y in omegaAt R l, onUnits (fun y =>
        ∑' p : FrozenIndex R r.h × S.SqfExtIdeal × Gamma S,
          reflectionAux_rf_pairing_grouped_fourier_term R r p y) y ∂(R.sheets.sheet l)) =
        ∑' p : FrozenIndex R r.h × S.SqfExtIdeal × Gamma S,
          ∫ y in omegaAt R l,
            onUnits (reflectionAux_rf_pairing_grouped_fourier_term R r p) y ∂(R.sheets.sheet l) := by
  classical
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (𝓞 F) := inferInstance
  have hspan : Function.Surjective
      (fun s : Finset (𝓞 F) => Ideal.span (s : Set (𝓞 F))) := by
    intro I
    exact Ideal.fg_of_isNoetherianRing I
  letI : Countable (Ideal (𝓞 F)) := hspan.countable
  letI : Countable S.ExtIdeal :=
    inferInstanceAs (Countable {I : Ideal (𝓞 F) // S.IsExterior I})
  letI : Countable S.SqfExtIdeal :=
    inferInstanceAs (Countable {I : Ideal (𝓞 F) // S.IsExterior I ∧ Squarefree I})
  letI : Fintype (UnitSix S) := R.sheets.unitSixFinite
  let i : FrozenIndex R r.h → S.ExtIdeal × S.ExtIdeal × S.ExtIdeal × UnitSix S :=
    fun t => (t.f, t.a, t.n, t.u)
  have hi : Function.Injective i := by
    intro t s h
    have hf : t.f = s.f := congrArg (fun p => p.1) h
    have ha : t.a = s.a := congrArg (fun p => p.2.1) h
    have hn : t.n = s.n := congrArg (fun p => p.2.2.1) h
    have hu : t.u = s.u := congrArg (fun p => p.2.2.2) h
    rcases t with ⟨tf, ta, tn, tu, tactive, tnum, tcop⟩
    rcases s with ⟨sf, sa, sn, su, sactive, snum, scop⟩
    dsimp only at hf ha hn hu
    cases hf
    cases ha
    cases hn
    cases hu
    rfl
  letI : Countable (FrozenIndex R r.h) := hi.countable
  letI : Countable (Gamma S) :=
    (a2_bridge_SHEET (D := D) (S := S) (G := R.sheets) l hl).2.2
  let P := FrozenIndex R r.h × S.SqfExtIdeal × Gamma S
  let m := (R.sheets.sheet l).restrict (omegaAt R l)
  let term (p : P) : S.FS → ℂ := onUnits (reflectionAux_rf_pairing_grouped_fourier_term R r p)
  have hBase := reflectionAux_rf_pairing_grouped_integral_norm_summable R r l hl
  change (∀ p : P, Integrable (term p) m) ∧
    Summable (fun p : P => ∫ y, ‖term p y‖ ∂m) at hBase
  have hPoint : ∀ᵐ y ∂m, Summable (fun p : P => ‖term p y‖) := by
    apply Filter.Eventually.of_forall
    intro y
    by_cases hy : IsUnit y
    · simpa only [term, onUnits, dif_pos hy] using
        (reflectionAux_rf_pairing_grouped_pointwise R r hy.unit).1.norm
    · simp only [term, onUnits, dif_neg hy, norm_zero]
      exact summable_zero
  have hNorm := ArtinPrimitiveRoots.Proofs.a2_rffwd_sol.norm_series_integrable_of_integral_norm
    m term hBase.1 hPoint hBase.2
  have hExchange := ArtinPrimitiveRoots.Proofs.a2_rffwd_sol.integral_tsum_of_norm_sum
    m term (fun p => (hBase.1 p).1) hPoint hNorm
  have hEq : onUnits (fun y => ∑' p : P, reflectionAux_rf_pairing_grouped_fourier_term R r p y) =
      fun y => ∑' p : P, term p y := by
    funext y
    by_cases hy : IsUnit y
    · simp only [onUnits, dif_pos hy, term]
    · simp [onUnits, hy, term]
  change Integrable (onUnits (fun y =>
    ∑' p : P, reflectionAux_rf_pairing_grouped_fourier_term R r p y)) m ∧
      (∫ y, onUnits (fun y =>
        ∑' p : P, reflectionAux_rf_pairing_grouped_fourier_term R r p y) y ∂m) =
          ∑' p : P, ∫ y, term p y ∂m
  rw [hEq]
  exact hExchange


end Reflection

end ArtinPrimitiveRoots.A2
