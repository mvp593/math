import ArtinPrimitiveRoots.Theta.EisPart017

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

/-- The constant-term formula when the original scalar section vanishes everywhere. -/
theorem eisenstein_constantTerm_of_zero
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 0 < s.re)
    (Fs : GlobalSection P G s)
    (hzero : ∀ g : P.tc.G, scalarOf P G Fs.f Fs.fC g = 0)
    (g : P.tc.G) (Pd : Set (InfinitePlace F → ℂ)) :
    torusCoeff P (eisenstein P G Fs) g Pd 0 =
      ∑' δ : Fˣ ⧸ G.Δ, (scalarOf P G Fs.f Fs.fC (P.tc.rat (diagGL (Quotient.out δ)) * g) +
        scalarM P G μ Fs (P.tc.rat (diagGL (Quotient.out δ)) * g)) := by
  have hE (h : P.tc.G) : eisenstein P G Fs h = 0 := by
    simp only [eisenstein, hzero, tsum_zero]
  have hM (h : P.tc.G) : scalarM P G μ Fs h = 0 :=
    scalarM_eq_zero_of_scalarOf_eq_zero P G μ hs Fs hzero h
  simp only [torusCoeff, hE, zero_mul, integral_zero, mul_zero, hzero, hM, add_zero,
    tsum_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Local Bruhat ideal-coset sums give the intertwine at the inverted torus element. -/
theorem local_bruhat_coset_hasSum
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 0 < s.re)
    (Fs : GlobalSection P G s) (r : P.RP)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC
        (h * ((P.q r)⁻¹ * nFin P ξ * P.q r)) = scalarOf P G Fs.f Fs.fC h)
    (hΦ : ∃ g : P.tc.G, scalarOf P G Fs.f Fs.fC g ≠ 0)
    (v : FinPlace F) (u : (v.adicCompletion F)ˣ) :
    let H : v.adicCompletion F → ℂ := fun x =>
      G.lam v (Fs.f v ((P.loc v).a u * (P.loc v).w *
        (P.loc v).n (Multiplicative.ofAdd x) * P.compF v r))
    HasSum
      (fun η : (v.adicCompletion F) ⧸ idealLocalPeriods 𝔞 v =>
        ((qv v) ^ (-FractionalIdeal.count F v 𝔞) : ℝ) • H (Quotient.out η))
      ((absFin v u : ℂ) * G.lam v
        (intertwine (P.loc v) (μ v) (Fs.f v) ((P.loc v).a u⁻¹ * P.compF v r))) ∧
    HasSum
      (fun η : (v.adicCompletion F) ⧸ idealLocalPeriods 𝔞 v =>
        (qv v) ^ (-FractionalIdeal.count F v 𝔞) * ‖H (Quotient.out η)‖)
      (∫ x, ‖H x‖ ∂(μ v).μ) := by
  classical
  let Hfn : v.adicCompletion F → ℂ := fun x =>
    G.lam v (Fs.f v ((P.loc v).a u * (P.loc v).w *
      (P.loc v).n (Multiplicative.ofAdd x) * P.compF v r))
  change HasSum
      (fun η : (v.adicCompletion F) ⧸ idealLocalPeriods 𝔞 v =>
        ((qv v) ^ (-FractionalIdeal.count F v 𝔞) : ℝ) • Hfn (Quotient.out η))
      ((absFin v u : ℂ) * G.lam v
        (intertwine (P.loc v) (μ v) (Fs.f v) ((P.loc v).a u⁻¹ * P.compF v r))) ∧
    HasSum
      (fun η : (v.adicCompletion F) ⧸ idealLocalPeriods 𝔞 v =>
        (qv v) ^ (-FractionalIdeal.count F v 𝔞) * ‖Hfn (Quotient.out η)‖)
      (∫ x, ‖Hfn x‖ ∂(μ v).μ)
  let F0 : v.adicCompletion F → (G.T v).V := fun x =>
    Fs.f v ((P.loc v).w * (P.loc v).n (Multiplicative.ofAdd x) * P.compF v r)
  let lamU : (G.T v).V →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((G.lam v).comp ((G.T v).σa u))
  let c : ℂ := (absFin v u : ℂ) ^ ((1 : ℂ) / 2 + s)
  have hF0 : Integrable F0 (μ v).μ :=
    (intertwine_isSection (P.loc v) (G.T v) (μ v) s hs (Fs.f v) (Fs.f_sec v)).1
      (P.compF v r)
  have hpoint (x : v.adicCompletion F) : Hfn x = c * lamU (F0 x) := by
    have hvec := (Fs.f_sec v).1 0 u
      ((P.loc v).w * (P.loc v).n (Multiplicative.ofAdd x) * P.compF v r)
    have hscalar := congrArg (G.lam v) hvec
    simpa [Hfn, F0, c, lamU, mul_assoc] using hscalar
  have hH : Hfn = fun x => c * lamU (F0 x) := funext hpoint
  have hint : Integrable Hfn (μ v).μ := by
    rw [hH]
    exact (lamU.integrable_comp hF0).const_mul c
  have hperiod (x y : v.adicCompletion F) (hy : y ∈ idealLocalPeriods 𝔞 v) :
      Hfn (x + y) = Hfn x := by
    have hn : (P.loc v).n (Multiplicative.ofAdd (x + y)) =
        (P.loc v).n (Multiplicative.ofAdd x) * (P.loc v).n (Multiplicative.ofAdd y) := by
      rw [ofAdd_add, map_mul]
    have hp := local_scalar_ideal_periods_of_nonzero P G Fs r 𝔞 h𝔞 hfix hΦ v
      ((P.loc v).a u * (P.loc v).w * (P.loc v).n (Multiplicative.ofAdd x)) y hy
    dsimp only [Hfn]
    rw [hn]
    simpa only [mul_assoc] using hp
  obtain ⟨hsum, hnorm⟩ := idealLocalPeriods_integral_cosets 𝔞 v (μ v) Hfn hint hperiod
  have hIntegral : (∫ x, Hfn x ∂(μ v).μ) =
      c * lamU (intertwine (P.loc v) (μ v) (Fs.f v) (P.compF v r)) := by
    rw [hH, integral_const_mul]
    congr 1
    simpa only [F0, intertwine] using ContinuousLinearMap.integral_comp_comm lamU hF0
  let ci : ℂ := (absFin v (u⁻¹ : (v.adicCompletion F)ˣ) : ℂ) ^ ((1 : ℂ) / 2 - s)
  have hM : intertwine (P.loc v) (μ v) (Fs.f v) ((P.loc v).a u⁻¹ * P.compF v r) =
      ci • (G.T v).σa u (intertwine (P.loc v) (μ v) (Fs.f v) (P.compF v r)) := by
    have hm := (intertwine_isSection (P.loc v) (G.T v) (μ v) s hs
      (Fs.f v) (Fs.f_sec v)).2.1 0 u⁻¹ (P.compF v r)
    simpa [ci, TorusRep.weyl, sub_eq_add_neg] using hm
  have heval : G.lam v
        (intertwine (P.loc v) (μ v) (Fs.f v) ((P.loc v).a u⁻¹ * P.compF v r)) =
      ci * lamU (intertwine (P.loc v) (μ v) (Fs.f v) (P.compF v r)) := by
    rw [hM]
    simp [lamU]
  have hqpos : 0 < absFin v u := absFin_pos u.ne_zero
  have hqC : (absFin v u : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have hinv : absFin v (u⁻¹ : (v.adicCompletion F)ˣ) = (absFin v u)⁻¹ := by
    simp only [absFin_eq_norm, Units.val_inv_eq_inv_val, norm_inv]
  have hbase : (absFin v (u⁻¹ : (v.adicCompletion F)ˣ) : ℂ) = (absFin v u : ℂ)⁻¹ := by
    rw [hinv, Complex.ofReal_inv]
  have hci : ci = (absFin v u : ℂ) ^ (-((1 : ℂ) / 2 - s)) := by
    dsimp only [ci]
    rw [hbase, Complex.inv_cpow_ofReal_nonneg hqpos.le ((1 : ℂ) / 2 - s),
      ← Complex.cpow_neg]
  have hcoef : (absFin v u : ℂ) * ci = c := by
    calc
      (absFin v u : ℂ) * ci =
          (absFin v u : ℂ) ^ (1 : ℂ) * (absFin v u : ℂ) ^ (-((1 : ℂ) / 2 - s)) := by
        rw [Complex.cpow_one, hci]
      _ = (absFin v u : ℂ) ^ (1 + -((1 : ℂ) / 2 - s)) :=
        (Complex.cpow_add _ _ hqC).symm
      _ = c := by dsimp only [c]; congr 1; ring
  have hfinal : (∫ x, Hfn x ∂(μ v).μ) =
      (absFin v u : ℂ) * G.lam v
        (intertwine (P.loc v) (μ v) (Fs.f v) ((P.loc v).a u⁻¹ * P.compF v r)) := by
    rw [hIntegral, heval, ← hcoef, mul_assoc]
  rw [hfinal] at hsum
  exact ⟨hsum, hnorm⟩

/-- Integration between two restricted-product lifts separates the complex coordinates. -/
theorem scalarOf_arch_integral_product_lifts
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) (t r : P.RP) :
    (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
      (P.q t * nInf P x * P.q r)) =
      (∏ᶠ v, G.lam v (Fs.f v (P.compF v (t * r)))) *
        ∏ w, ∫ z : ℂ, Fs.fC w
          (P.compC w t * nC z * P.compC w r) ∧
    (∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
      (P.q t * nInf P x * P.q r)‖) =
      ‖∏ᶠ v, G.lam v (Fs.f v (P.compF v (t * r)))‖ *
        ∏ w, ∫ z : ℂ, ‖Fs.fC w
          (P.compC w t * nC z * P.compC w r)‖ := by
  classical
  choose rn hqn hfn hcn using fun x : InfinitePlace F → ℂ =>
    P.nS_components ((0 : ∀ v : S.Sf, v.1.adicCompletion F), x)
  have hfn1 (x : InfinitePlace F → ℂ) (v : FinPlace F) : P.compF v (rn x) = 1 := by
    simpa using hfn x v
  let R (x : InfinitePlace F → ℂ) : P.RP := t * rn x * r
  let cf : ℂ := ∏ᶠ v, G.lam v (Fs.f v (P.compF v (t * r)))
  let fc (w : InfinitePlace F) (z : ℂ) : ℂ :=
    Fs.fC w (P.compC w (t) * nC z * P.compC w r)
  have hq (x : InfinitePlace F → ℂ) :
      P.q (R x) = P.q t * nInf P x * P.q r := by
    simp only [R, map_mul, hqn, nInf]
  have hcompF (x : InfinitePlace F → ℂ) (v : FinPlace F) :
      P.compF v (R x) = P.compF v (t * r) := by
    simp only [R, map_mul, hfn1, mul_one]
  have hcompC (x : InfinitePlace F → ℂ) (w : InfinitePlace F) :
      P.compC w (R x) = P.compC w (t) * nC (x w) * P.compC w r := by
    simp only [R, map_mul, hcn, nC]
  have hformula (x : InfinitePlace F → ℂ) :
      scalarOf P G Fs.f Fs.fC (P.q t * nInf P x * P.q r) =
        cf * ∏ w, fc w (x w) := by
    rw [← hq, (scalarOf_q P G Fs (R x)).2]
    simp only [cf, fc, hcompF, hcompC]
  constructor
  · change (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
      (P.q t * nInf P x * P.q r)) = cf * ∏ w, ∫ z : ℂ, fc w z
    calc
      _ = ∫ x : InfinitePlace F → ℂ, cf * ∏ w, fc w (x w) := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact hformula x
      _ = cf * ∫ x : InfinitePlace F → ℂ, ∏ w, fc w (x w) := integral_const_mul _ _
      _ = _ := by rw [integral_fintype_prod_volume_eq_prod]
  · change (∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
      (P.q t * nInf P x * P.q r)‖) = ‖cf‖ * ∏ w, ∫ z : ℂ, ‖fc w z‖
    calc
      _ = ∫ x : InfinitePlace F → ℂ, ‖cf‖ * ∏ w, ‖fc w (x w)‖ := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [hformula, norm_mul, norm_prod]
      _ = ‖cf‖ * ∫ x : InfinitePlace F → ℂ, ∏ w, ‖fc w (x w)‖ := integral_const_mul _ _
      _ = _ := by
        rw [integral_fintype_prod_volume_eq_prod (fun w (z : ℂ) => ‖fc w z‖)]


end Eis

end ArtinPrimitiveRoots.A1.Theta
