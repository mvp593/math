import ArtinPrimitiveRoots.Theta.EisPart003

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

theorem eisAux_scalar_glMap_upperGL {K : Type} [Field K] (φ : F →+* K) (x : F) :
    Matrix.GeneralLinearGroup.map φ (upperGL x) = upperM K (φ x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperGL, upperM]

theorem eisAux_scalar_delta_mem_iff {P : CoverPackage D S H A} (G : GlobalDatum P)
    (δ : Fˣ) : δ ∈ G.Δ ↔ ∀ v, toLoc v δ ∈ G.Alag v := by
  simp [GlobalDatum.Δ]

theorem eisAux_scalarOf_diag_invariance (P : CoverPackage D S H A)
    (G : GlobalDatum P) {s : ℂ} (Fs : GlobalSection P G s)
    (δ : Fˣ) (hδ : δ ∈ G.Δ) (g : P.tc.G) :
    scalarOf P G Fs.f Fs.fC (P.tc.rat (diagGL δ) * g) =
      scalarOf P G Fs.f Fs.fC g := by
  classical
  letI : IsTotallyComplex F := D.isTotallyComplex
  let p : ℂ := (1 : ℂ) / 2 + s
  let A : FinPlace F → ℝ := fun v => absFin v (toLoc v δ)
  let amp : FinPlace F → ℂ := fun v => ((A v : ℝ) : ℂ) ^ p
  let omega : FinPlace F → ℂ := fun v => G.ω v (toLoc v δ)
  let weight : FinPlace F → ℂ := fun v => amp v * omega v
  let archAmp : InfinitePlace F → ℂ := fun w =>
    ((Complex.normSq (w.embedding (δ : F)) : ℝ) : ℂ) ^ p
  let α : FinPlace F → ℂ := fun v => G.lam v (Fs.f v (P.compF v (Function.surjInv P.q_surj g)))
  let r : P.RP := P.ratRP (diagGL δ) * Function.surjInv P.q_surj g
  let β : FinPlace F → ℂ := fun v => G.lam v (Fs.f v (P.compF v r))
  let γ : InfinitePlace F → ℂ := fun w => Fs.fC w
    (P.compC w (Function.surjInv P.q_surj g))
  let γ' : InfinitePlace F → ℂ := fun w => Fs.fC w (P.compC w r)
  have hxq : P.q (Function.surjInv P.q_surj g) = g := by
    exact Function.rightInverse_surjInv P.q_surj g
  have hrq : P.q r = P.tc.rat (diagGL δ) * g := by
    dsimp [r]
    rw [(P.q).map_mul, P.q_ratRP, hxq]
  have hδloc : ∀ v, toLoc v δ ∈ G.Alag v :=
    (eisAux_scalar_delta_mem_iff G δ).mp hδ
  have hcompF (v : FinPlace F) : P.compF v r =
      (P.loc v).a (toLoc v δ) * P.compF v (Function.surjInv P.q_surj g) := by
    dsimp [r]
    rw [(P.compF v).map_mul, P.compF_ratRP, eisAux_scalar_glMap_diagGL,
      (P.loc v).sec_a]
    simp [toLoc]
  have hcompC (w : InfinitePlace F) : P.compC w r =
      QuotientGroup.mk (diagM ℂ (Units.map w.embedding.toMonoidHom δ)) *
        P.compC w (Function.surjInv P.q_surj g) := by
    dsimp [r]
    rw [(P.compC w).map_mul, P.compC_ratRP, eisAux_scalar_glMap_diagGL]
    rfl
  have hβα : ∀ v, β v = weight v * α v := by
    intro v
    dsimp [β, α]
    rw [hcompF v]
    have hs := (Fs.f_sec v).1 0 (toLoc v δ)
      (P.compF v (Function.surjInv P.q_surj g))
    have hloc : Fs.f v ((P.loc v).a (toLoc v δ) *
        P.compF v (Function.surjInv P.q_surj g)) =
        ((absFin v (toLoc v δ) : ℂ) ^ p) •
          (G.T v).σa (toLoc v δ)
            (Fs.f v (P.compF v (Function.surjInv P.q_surj g))) := by
      simpa [p] using hs
    rw [hloc, map_smul, G.lam_equiv v (toLoc v δ) (hδloc v)]
    simp only [weight, amp, omega, A, p]
    ring
  have hγα : ∀ w, γ' w = archAmp w * γ w := by
    intro w
    dsimp [γ', γ]
    rw [hcompC w]
    have hs := (Fs.fC_sec w).1 0 (Units.map w.embedding.toMonoidHom δ)
      (P.compC w (Function.surjInv P.q_surj g))
    simpa [eisAux_scalar_upperM_zero, archAmp, p] using hs
  have hαfinite : Function.HasFiniteMulSupport α := by
    dsimp [α]
    exact (scalarOf_q P G Fs (Function.surjInv P.q_surj g)).1
  have hβfinite : Function.HasFiniteMulSupport β := by
    dsimp [β]
    exact (scalarOf_q P G Fs r).1
  have hAfinite : Function.HasFiniteMulSupport A := by
    have hn : Function.HasFiniteMulSupport
        (fun v : FinPlace F => ‖FinitePlace.embedding v (δ : F)‖) := by
      simpa using finitePlace_mk_hasFiniteMulSupport (Units.ne_zero δ)
    have hEq : A = fun v : FinPlace F => ‖FinitePlace.embedding v (δ : F)‖ := by
      funext v
      simpa [A, toLoc] using absFin_algebraMap v (δ : F)
    change (Function.mulSupport A).Finite
    rw [hEq]
    exact hn
  have hAmpfinite : Function.HasFiniteMulSupport amp := by
    have hsub : Function.mulSupport amp ⊆ Function.mulSupport A := by
      intro v hv
      by_contra hvA
      have hAone : A v = 1 := Function.notMem_mulSupport.mp hvA
      exact (Function.mem_mulSupport.mp hv) (by simp [amp, hAone])
    change (Function.mulSupport amp).Finite
    exact hAfinite.subset hsub
  have homegaOut : ∀ v, v ∉ S.Sf → omega v = 1 := by
    intro v hv
    exact G.ω_tame v hv (toLoc v δ) (hδloc v)
  have homegafinite : Function.HasFiniteMulSupport omega := by
    change (Function.mulSupport omega).Finite
    apply Set.Finite.subset S.Sf.finite_toSet
    intro v hv
    by_contra hvS
    exact (Function.mem_mulSupport.mp hv) (homegaOut v hvS)
  have hweightfinite : Function.HasFiniteMulSupport weight :=
    hAmpfinite.mul homegafinite
  have hweightprod : (∏ᶠ v, weight v) * ∏ w, archAmp w = 1 := by
    have homegaprod : (∏ᶠ v, omega v) = 1 := by
      rw [finprod_eq_prod_of_mulSupport_subset omega
        (Function.mulSupport_subset_iff'.2 homegaOut)]
      exact G.ω_rational δ hδloc
    have hlocalprod : (∏ᶠ v, weight v) =
        (∏ᶠ v, amp v) * ∏ᶠ v, omega v := by
      change (∏ᶠ v, amp v * omega v) = _
      exact finprod_mul_distrib hAmpfinite homegafinite
    calc
      (∏ᶠ v, weight v) * ∏ w, archAmp w =
          ((∏ᶠ v, amp v) * ∏ᶠ v, omega v) * ∏ w, archAmp w := by rw [hlocalprod]
      _ = (∏ᶠ v, amp v) * ∏ w, archAmp w := by rw [homegaprod]; ring
      _ = 1 := eisAux_scalar_abs_cpow_product D δ p
  have hβprod : (∏ᶠ v, β v) = (∏ᶠ v, weight v) * ∏ᶠ v, α v := by
    have hfun : β = fun v => weight v * α v := funext hβα
    rw [hfun]
    exact finprod_mul_distrib hweightfinite hαfinite
  have harchprod : (∏ w, γ' w) = (∏ w, archAmp w) * ∏ w, γ w := by
    calc
      ∏ w, γ' w = ∏ w, archAmp w * γ w := by
        apply Finset.prod_congr rfl
        intro w hw
        exact hγα w
      _ = (∏ w, archAmp w) * ∏ w, γ w := Finset.prod_mul_distrib
  rw [← hrq, ← hxq, (scalarOf_q P G Fs r).2,
    (scalarOf_q P G Fs (Function.surjInv P.q_surj g)).2]
  rw [hβprod, harchprod]
  calc
    ((∏ᶠ v, weight v) * ∏ᶠ v, α v) *
        ((∏ w, archAmp w) * ∏ w, γ w) =
      ((∏ᶠ v, weight v) * ∏ w, archAmp w) *
        ((∏ᶠ v, α v) * ∏ w, γ w) := by ring
    _ = 1 * ((∏ᶠ v, α v) * ∏ w, γ w) := by rw [hweightprod]
    _ = (∏ᶠ v, α v) * ∏ w, γ w := by ring

theorem eisAux_scalarOf_upper_rat_invariance (P : CoverPackage D S H A)
    (G : GlobalDatum P) {s : ℂ} (Fs : GlobalSection P G s)
    (x : F) (g : P.tc.G) :
    scalarOf P G Fs.f Fs.fC (P.tc.rat (upperGL x) * g) =
      scalarOf P G Fs.f Fs.fC g := by
  classical
  let r : P.RP := P.ratRP (upperGL x) * Function.surjInv P.q_surj g
  have hq : P.q (Function.surjInv P.q_surj g) = g :=
    Function.rightInverse_surjInv P.q_surj g
  have hrq : P.q r = P.tc.rat (upperGL x) * g := by
    dsimp [r]
    rw [(P.q).map_mul, P.q_ratRP, hq]
  have hcompF (v : FinPlace F) : P.compF v r =
      (P.loc v).n (Multiplicative.ofAdd (algebraMap F (v.adicCompletion F) x)) *
        P.compF v (Function.surjInv P.q_surj g) := by
    dsimp [r]
    rw [(P.compF v).map_mul, P.compF_ratRP, eisAux_scalar_glMap_upperGL,
      (P.loc v).sec_n]
  have hcompC (w : InfinitePlace F) : P.compC w r =
      QuotientGroup.mk (upperM ℂ (w.embedding x)) *
        P.compC w (Function.surjInv P.q_surj g) := by
    dsimp [r]
    rw [(P.compC w).map_mul, P.compC_ratRP, eisAux_scalar_glMap_upperGL]
  rw [← hrq, ← hq]
  apply eisAux_scalarOf_lift_components Fs r (Function.surjInv P.q_surj g)
  · intro v
    rw [hcompF v]
    have hs := (Fs.f_sec v).1 (algebraMap F (v.adicCompletion F) x) 1
      (P.compF v (Function.surjInv P.q_surj g))
    have hloc : Fs.f v ((P.loc v).n
        (Multiplicative.ofAdd (algebraMap F (v.adicCompletion F) x)) *
        P.compF v (Function.surjInv P.q_surj g)) =
        Fs.f v (P.compF v (Function.surjInv P.q_surj g)) := by
      simpa [(P.loc v).a_one, (G.T v).σa_one, absFin_eq_norm] using hs
    rw [hloc]
  · intro w
    rw [hcompC w]
    have hs := (Fs.fC_sec w).1 (w.embedding x) 1
      (P.compC w (Function.surjInv P.q_surj g))
    simpa [eisAux_scalar_upperM_zero, eisAux_scalar_diagM_one] using hs


end Eis

end ArtinPrimitiveRoots.A1.Theta
