import ArtinPrimitiveRoots.Theta.LocalIntFin12

open MeasureTheory Filter
open Topology

set_option autoImplicit false

open NumberField IsDedekindDomain
open ArtinPrimitiveRoots.Proofs.th_jacquet_p
open scoped Classical Valued

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-INT -/

open MeasureTheory Filter

section LocalInt

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem localIntAux_jacquetShell_cover (v : FinPlace F) {x : v.adicCompletion F} (hx : x ≠ 0) :
    ∃ k : ℤ, x ∈ localIntAux_jacquetShell v k := by
  have hvx : Valued.v x ≠ 0 := by
    intro h
    have hzero : absFin v x = 0 := by simp [absFin, h]
    have hpos := absFin_pos (v := v) hx
    linarith
  let n : ℤ := -WithZero.log (Valued.v x)
  have hxval : Valued.v x = WithZero.exp (-n) := by
    simpa [n] using (WithZero.exp_log hvx).symm
  let π : (v.adicCompletion F)ˣ := unifLoc v
  let u : v.adicCompletion F := ((π ^ (-n) : (v.adicCompletion F)ˣ) : v.adicCompletion F) * x
  have huval : Valued.v u = 1 := by
    dsimp [u]
    calc
      Valued.v (((π ^ (-n) : (v.adicCompletion F)ˣ) : v.adicCompletion F) * x) =
          Valued.v (π : v.adicCompletion F) ^ (-n) * Valued.v x := by simp
      _ = WithZero.exp (-1 : ℤ) ^ (-n) * WithZero.exp (-n) := by
        rw [localIntAux_jacquet_unifLoc_valuation, hxval]
      _ = 1 := by
        rw [← WithZero.exp_zsmul]
        rw [show (-n : ℤ) • (-1 : ℤ) = n by simp, ← WithZero.exp_add]
        simp
  have hu : absFin v u = 1 := by
    rw [absFin_eq_norm, FinitePlace.norm_def, huval]
    simp
  refine ⟨n, ⟨u, hu, ?_⟩⟩
  have hunit : π ^ n * π ^ (-n) = 1 := by group
  have hval : ((π ^ n : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
      ((π ^ (-n) : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_one] using
      congrArg (fun z : (v.adicCompletion F)ˣ => (z : v.adicCompletion F)) hunit
  change ((π ^ n : (v.adicCompletion F)ˣ) : v.adicCompletion F) * u = x
  dsimp [u]
  calc
    _ = (((π ^ n : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
        ((π ^ (-n) : (v.adicCompletion F)ˣ) : v.adicCompletion F)) * x := by ac_rfl
    _ = x := by rw [hval]; simp

theorem localIntAux_jacquet_integral_indicator_one (μ : LocHaar v) {U : Set (v.adicCompletion F)}
    (hU : MeasurableSet U) :
    ∫ x, U.indicator (fun _ : v.adicCompletion F => (1 : ℝ)) x ∂μ.μ = μ.μ.real U := by
  rw [integral_indicator hU]
  simp [Measure.real, setIntegral_const]

theorem localIntAux_jacquetShell_real_measure (μ : LocHaar v) (k : ℤ) :
    μ.μ.real (localIntAux_jacquetShell v k) =
      absFin v ((unifLoc v ^ k : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
        μ.μ.real (localIntAux_jacquetUnitShell v) := by
  let K := v.adicCompletion F
  let a : Kˣ := unifLoc v ^ k
  let U := localIntAux_jacquetUnitShell v
  have hU : MeasurableSet U := (localIntAux_jacquetUnitShell_compact v).measurableSet
  have hS : MeasurableSet (localIntAux_jacquetShell v k) := (localIntAux_jacquetShell_compact v k).measurableSet
  have hpre : (fun x : K => ((a⁻¹ : Kˣ) : K) * x) ⁻¹' U = localIntAux_jacquetShell v k := by
    ext x
    change ((a⁻¹ : Kˣ) : K) * x ∈ U ↔
      ∃ y ∈ U, ((a : Kˣ) : K) * y = x
    constructor
    · intro hx
      refine ⟨((a⁻¹ : Kˣ) : K) * x, hx, ?_⟩
      calc
        ((a : Kˣ) : K) * (((a⁻¹ : Kˣ) : K) * x) =
            (((a : Kˣ) : K) * ((a⁻¹ : Kˣ) : K)) * x := by ac_rfl
        _ = x := by
          have hcancel : a * a⁻¹ = (1 : Kˣ) := by group
          simpa using congrArg (fun z : Kˣ => (z : K)) hcancel
    · rintro ⟨y, hy, rfl⟩
      change ((a⁻¹ : Kˣ) : K) * (((a : Kˣ) : K) * y) ∈ U
      have hcancel : a⁻¹ * a = (1 : Kˣ) := by group
      have hval : ((a⁻¹ : Kˣ) : K) * ((a : Kˣ) : K) = 1 := by
        simpa using congrArg (fun z : Kˣ => (z : K)) hcancel
      rw [show ((a⁻¹ : Kˣ) : K) * (((a : Kˣ) : K) * y) = y by rw [← mul_assoc, hval, one_mul]]
      exact hy
  let f : K → ℝ := U.indicator (fun _ => 1)
  have hleft : (∫ x, f (((a⁻¹ : Kˣ) : K) * x) ∂μ.μ) = μ.μ.real (localIntAux_jacquetShell v k) := by
    have hfun : (fun x => f (((a⁻¹ : Kˣ) : K) * x)) =
        (localIntAux_jacquetShell v k).indicator (fun _ => 1) := by
      funext x
      change (if ((a⁻¹ : Kˣ) : K) * x ∈ U then (1 : ℝ) else 0) =
        (if x ∈ localIntAux_jacquetShell v k then (1 : ℝ) else 0)
      have hxmem : ((a⁻¹ : Kˣ) : K) * x ∈ U ↔ x ∈ localIntAux_jacquetShell v k := by
        have hx := congrArg (fun S : Set K => x ∈ S) hpre
        exact Iff.of_eq hx
      have hxmem' : ((a : Kˣ) : K)⁻¹ * x ∈ U ↔ x ∈ localIntAux_jacquetShell v k := by
        simpa only [Units.val_inv_eq_inv_val] using hxmem
      simp [hxmem']
    rw [hfun]
    exact localIntAux_jacquet_integral_indicator_one μ hS
  have hright : (∫ x, f x ∂μ.μ) = μ.μ.real U := by
    exact localIntAux_jacquet_integral_indicator_one μ hU
  have hinv : absFin v (a⁻¹ : Kˣ) = (absFin v a)⁻¹ := by
    have hprod : absFin v a * absFin v (a⁻¹ : Kˣ) = 1 := by
      simpa [absFin_eq_norm] using (absFin_mul v a a⁻¹).symm
    have hAB : absFin v a = (absFin v (a⁻¹ : Kˣ))⁻¹ :=
      eq_inv_of_mul_eq_one_left hprod
    calc
      absFin v (a⁻¹ : Kˣ) = ((absFin v (a⁻¹ : Kˣ))⁻¹)⁻¹ := by simp
      _ = (absFin v a)⁻¹ := by rw [← hAB]
  have hscale := LocHaar.integral_comp_mul μ (a⁻¹) f
  calc
    μ.μ.real (localIntAux_jacquetShell v k) =
        (absFin v (a⁻¹ : Kˣ))⁻¹ * μ.μ.real U := by
          rw [← hleft, hscale, smul_eq_mul, hright]
    _ = absFin v a * μ.μ.real U := by rw [hinv]; simp
    _ = absFin v ((unifLoc v ^ k : Kˣ) : K) * μ.μ.real (localIntAux_jacquetUnitShell v) := by
          rfl

set_option maxHeartbeats 5000000 in
theorem localIntAux_section_intertwine_integrable (L : FinLocalCover D H v) (T : TorusRep D H v)
    (μ : LocHaar v) (s : ℂ) (hs : 0 < s.re) (f : L.L → T.V)
    (hf : IsSection L T s f) (g : L.L) :
    Integrable (fun x => f (L.w * L.n (Multiplicative.ofAdd x) * g)) μ.μ := by
  classical
  let K := v.adicCompletion F
  let f' : L.L → T.V := rtr g f
  have hf' : IsSection L T s f' := hf.rtr g
  obtain ⟨m, hm, hK⟩ := hf'.2.2
  let hfun : K → T.V := fun x => f' (L.w * L.n (Multiplicative.ofAdd x))
  have hloc : IsLocallyConstant hfun := by
    apply (IsLocallyConstant.iff_exists_open hfun).mpr
    intro x
    let U := (fun x' : K => x' - x) ⁻¹' ball v (m : ℤ)
    have hBopen : IsOpen (ball v (m : ℤ)) :=
      v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero
    have hU : IsOpen U := hBopen.preimage (continuous_id.sub continuous_const)
    have hxU : x ∈ U := by
      dsimp [U]
      change Valued.v (x - x) ≤ WithZero.exp (-(m : ℤ))
      simp
    refine ⟨U, hU, hxU, ?_⟩
    intro x' hx'
    have hz : x' - x ∈ ball v (m : ℤ) := by simpa [U] using hx'
    let z := x' - x
    have hxEq : x' = x + z := by dsimp [z]; abel
    have hgroup : L.w * L.n (Multiplicative.ofAdd x') =
        (L.w * L.n (Multiplicative.ofAdd x)) * L.n (Multiplicative.ofAdd z) := by
      rw [hxEq]
      simp [ofAdd_add, mul_assoc]
    have hsmall : L.n (Multiplicative.ofAdd z) ∈ L.Kc m := L.n_Kc m hm z hz
    change f' (L.w * L.n (Multiplicative.ofAdd x')) =
      f' (L.w * L.n (Multiplicative.ofAdd x))
    rw [hgroup]
    exact hK (L.w * L.n (Multiplicative.ofAdd x)) _ hsmall
  have hcont : Continuous hfun := hloc.continuous
  let B : Set K := ball v (-(m : ℤ))
  have hBcompact : IsCompact B := by
    simpa [B] using localIntAux_ball_isCompact v (-(m : ℤ))
  have hBInt : IntegrableOn hfun B μ.μ := hcont.continuousOn.integrableOn_compact hBcompact
  let q : ℝ := Ideal.absNorm v.asIdeal
  have hq : 1 < q := by
    dsimp [q]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hqnonneg : 0 ≤ q := hqpos.le
  obtain ⟨Cσ, hCσ, hσ⟩ := localIntAux_torus_sigma_uniform_bound T
  let C₀ : ℝ := Cσ * ‖f' 1‖
  have hC₀ : 0 ≤ C₀ := mul_nonneg hCσ (norm_nonneg _)
  let shell : ℕ → Set K := fun n => localIntAux_jacquetShell v (-((m : ℤ) + n + 1))
  let kshell : ℕ → ℤ := fun n => -((m : ℤ) + n + 1)
  have hshellInt (n : ℕ) : IntegrableOn hfun (shell n) μ.μ :=
    hcont.continuousOn.integrableOn_compact (localIntAux_jacquetShell_compact v (kshell n))
  have hshellBound (n : ℕ) :
      (∫ x in shell n, ‖hfun x‖ ∂μ.μ) ≤ C₀ * q ^ (2 * (kshell n : ℝ) * s.re) := by
    let k := kshell n
    let S := localIntAux_jacquetShell v k
    have hk : k = -((m : ℤ) + n + 1) := rfl
    have hrad (x : K) (hx : x ∈ S) :
        absFin v x = q ^ (-k) := by
      simpa [q] using localIntAux_jacquetShell_mem_radius v k hx
    have hval (x : K) (hx : x ∈ S) : Valued.v x = WithZero.exp (-k) :=
      localIntAux_jacquetShell_valuation v k hx
    have hxnot (x : K) (hx : x ∈ S) : x ∉ B := by
      intro hxB
      have hle : Valued.v x ≤ WithZero.exp (m : ℤ) := by
        change Valued.v x ≤ WithZero.exp (-(-(m : ℤ))) at hxB
        simpa using hxB
      have hklt : (m : ℤ) < -k := by dsimp [k]; omega
      have hlt : WithZero.exp (m : ℤ) < Valued.v x := by
        rw [hval x hx]
        exact WithZero.exp_lt_exp.mpr hklt
      exact (not_lt_of_ge hle) hlt
    have hxinverse (x : K) (hx : x ∈ S) : x⁻¹ ∈ ball v (m : ℤ) :=
      localIntAux_jacquet_inv_mem_ball_of_not_mem (N := m) (hxnot x hx)
    have hzero (x : K) (hx : x ∈ S) : x ≠ 0 := by
      intro hx0
      subst x
      have hval0 := hval 0 hx
      have hv0 : Valued.v (0 : K) = 0 := by simp
      rw [hv0] at hval0
      exact WithZero.exp_ne_zero hval0.symm
    have hformula (x : K) (hx : x ∈ S) :
        hfun x = ((absFin v (-((Units.mk0 x (hzero x hx))⁻¹ *
            (Units.mk0 x (hzero x hx))⁻¹)) : ℂ) ^ ((1 : ℂ) / 2 + s)) •
          T.σa (-((Units.mk0 x (hzero x hx))⁻¹ *
            (Units.mk0 x (hzero x hx))⁻¹)) (f' 1) := by
      have h := localIntAux_jacquet_section_w_n_formula L T s f' hf' m hm hK x (hzero x hx)
        (hxinverse x hx)
      simpa [hfun] using h
    have hradY (x : K) (hx : x ∈ S) :
        absFin v (-((Units.mk0 x (hzero x hx))⁻¹ *
          (Units.mk0 x (hzero x hx))⁻¹) : K) = q ^ (2 * k) := by
      have hY : absFin v (-((Units.mk0 x (hzero x hx))⁻¹ *
          (Units.mk0 x (hzero x hx))⁻¹) : K) = (absFin v x) ^ (-2 : ℤ) := by
        rw [absFin_eq_norm, absFin_eq_norm]
        simp only [norm_neg, norm_mul, norm_inv, Units.val_inv_eq_inv_val,
          Units.val_mul, Units.val_neg, Units.val_mk0]
        have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (hzero x hx)
        field_simp [hxnorm]
      rw [hY, hrad x hx]
      rw [← zpow_mul]
      congr 1
      ring
    have hscalar (x : K) (hx : x ∈ S) :
        ‖(absFin v (-((Units.mk0 x (hzero x hx))⁻¹ *
            (Units.mk0 x (hzero x hx))⁻¹) : K) : ℂ) ^ ((1 : ℂ) / 2 + s)‖ =
          q ^ ((k : ℝ) * (1 + 2 * s.re)) := by
      have hpos : 0 < absFin v (-((Units.mk0 x (hzero x hx))⁻¹ *
          (Units.mk0 x (hzero x hx))⁻¹) : K) := by
        rw [hradY x hx]
        exact zpow_pos hqpos _
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, hradY x hx]
      have hre : (((1 : ℂ) / 2 + s).re) = (1 : ℝ) / 2 + s.re := by simp
      rw [hre]
      calc
        (q ^ (2 * k)) ^ ((1 : ℝ) / 2 + s.re) =
            (q ^ ((1 : ℝ) / 2 + s.re)) ^ (2 * k) :=
              (Real.rpow_zpow_comm hqnonneg ((1 : ℝ) / 2 + s.re) (2 * k)).symm
        _ = q ^ (((1 : ℝ) / 2 + s.re) * ((2 * k : ℤ) : ℝ)) := by
          rw [← Real.rpow_intCast]
          exact (Real.rpow_mul hqnonneg _ _).symm
        _ = q ^ ((k : ℝ) * (1 + 2 * s.re)) := by congr 1 <;> push_cast <;> ring
    have hpoint (x : K) (hx : x ∈ S) :
        ‖hfun x‖ ≤ C₀ * q ^ ((k : ℝ) * (1 + 2 * s.re)) := by
      rw [hformula x hx, norm_smul, hscalar x hx]
      calc
        q ^ ((k : ℝ) * (1 + 2 * s.re)) *
            ‖T.σa (-((Units.mk0 x (hzero x hx))⁻¹ *
              (Units.mk0 x (hzero x hx))⁻¹)) (f' 1)‖ ≤
          q ^ ((k : ℝ) * (1 + 2 * s.re)) * (Cσ * ‖f' 1‖) :=
            mul_le_mul_of_nonneg_left (hσ _ _) (Real.rpow_nonneg hqnonneg _)
        _ = C₀ * q ^ ((k : ℝ) * (1 + 2 * s.re)) := by dsimp [C₀]; ring
    have hconstInt : IntegrableOn
        (fun _ : K => C₀ * q ^ ((k : ℝ) * (1 + 2 * s.re))) S μ.μ :=
      integrableOn_const (localIntAux_jacquetShell_compact v k).measure_lt_top.ne
    have hmono := setIntegral_mono_on (hshellInt n).norm hconstInt
      (localIntAux_jacquetShell_compact v k).measurableSet hpoint
    have hmeasure : μ.μ.real S ≤ q ^ (-k) := by
      rw [localIntAux_jacquetShell_real_measure μ k]
      have hradius : absFin v ((unifLoc v ^ k : Kˣ) : K) = q ^ (-k) := by
        simpa [q] using localIntAux_jacquetShell_radius v k
      rw [hradius]
      exact mul_le_of_le_one_right (zpow_nonneg hqnonneg _)
        (localIntAux_jacquetUnitShell_real_measure_le_one v μ)
    have hpow : q ^ (-k : ℤ) * q ^ ((k : ℝ) * (1 + 2 * s.re)) =
        q ^ (2 * (k : ℝ) * s.re) := by
      rw [← Real.rpow_intCast q (-k), ← Real.rpow_add hqpos]
      congr 1 <;> push_cast <;> ring
    have hconst_nonneg : 0 ≤ C₀ * q ^ ((k : ℝ) * (1 + 2 * s.re)) :=
      mul_nonneg hC₀ (Real.rpow_nonneg hqnonneg _)
    calc
      (∫ x in S, ‖hfun x‖ ∂μ.μ) ≤
          μ.μ.real S * (C₀ * q ^ ((k : ℝ) * (1 + 2 * s.re))) := by
            simpa [setIntegral_const, smul_eq_mul, mul_comm] using hmono
      _ ≤ q ^ (-k) * (C₀ * q ^ ((k : ℝ) * (1 + 2 * s.re))) :=
            mul_le_mul_of_nonneg_right hmeasure hconst_nonneg
      _ = C₀ * q ^ (2 * (k : ℝ) * s.re) := by
            calc
              q ^ (-k) * (C₀ * q ^ ((k : ℝ) * (1 + 2 * s.re))) =
                  C₀ * (q ^ (-k) * q ^ ((k : ℝ) * (1 + 2 * s.re))) := by ring
              _ = C₀ * q ^ (2 * (k : ℝ) * s.re) := by rw [hpow]
  let ρ : ℝ := q ^ (-(2 * s.re))
  have hρnonneg : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρlt : ρ < 1 := by
    dsimp [ρ]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hgeom : Summable (fun n : ℕ => ρ ^ n) :=
    summable_geometric_of_lt_one hρnonneg hρlt
  let Bsum : ℕ → ℝ := fun n => C₀ * q ^ (-(2 * s.re) * ((m : ℝ) + 1)) * ρ ^ n
  have hBsum : Summable Bsum := by
    apply Summable.mul_left (C₀ * q ^ (-(2 * s.re) * ((m : ℝ) + 1))) hgeom
  have hpowtail (n : ℕ) :
      q ^ (2 * (kshell n : ℝ) * s.re) =
        q ^ (-(2 * s.re) * ((m : ℝ) + 1)) * ρ ^ n := by
    have hexp : 2 * (kshell n : ℝ) * s.re =
        (-(2 * s.re) * ((m : ℝ) + 1)) + (-(2 * s.re)) * (n : ℝ) := by
      dsimp [kshell]
      push_cast
      ring
    rw [hexp, Real.rpow_add hqpos]
    rw [Real.rpow_mul_natCast hqnonneg]
  have htailSummable : Summable (fun n : ℕ =>
      ∫ x in shell n, ‖hfun x‖ ∂μ.μ) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg (hfun x))
      (fun n => ?_) hBsum
    calc
      (∫ x in shell n, ‖hfun x‖ ∂μ.μ) ≤ C₀ * q ^ (2 * (kshell n : ℝ) * s.re) := hshellBound n
      _ = Bsum n := by rw [hpowtail n]; simp [Bsum]; ring
  have htail : IntegrableOn hfun (⋃ n : ℕ, shell n) μ.μ :=
    integrableOn_iUnion_of_summable_integral_norm hshellInt htailSummable
  have hcover : B ∪ (⋃ n : ℕ, shell n) = (Set.univ : Set K) := by
    ext x
    constructor
    · intro _
      simp
    · intro _
      by_cases hxB : x ∈ B
      · exact Set.mem_union_left _ hxB
      · have hx0 : x ≠ 0 := by
          intro hx
          subst x
          have hzeroB : (0 : K) ∈ B := by
            change (0 : K) ∈ ball v (-(m : ℤ))
            change Valued.v (0 : K) ≤ WithZero.exp (-(-(m : ℤ)))
            have hv0 : Valued.v (0 : K) = 0 := by simp
            rw [hv0, Int.neg_neg]
            have hpos : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (m : ℤ) :=
              WithZero.exp_pos
            exact hpos.le
          exact hxB hzeroB
        obtain ⟨k, hxk⟩ := localIntAux_jacquetShell_cover v hx0
        have hvalx := localIntAux_jacquetShell_valuation v k hxk
        have hklt : (m : ℤ) < -k := by
          by_contra h
          have hk' : -k ≤ (m : ℤ) := by omega
          have hBmem : x ∈ B := by
            change x ∈ ball v (-(m : ℤ))
            change Valued.v x ≤ WithZero.exp (-(-(m : ℤ)))
            rw [hvalx]
            exact WithZero.exp_le_exp.mpr (by omega)
          exact hxB hBmem
        let n : ℕ := Int.toNat (-(m : ℤ) - 1 - k)
        have hn0 : 0 ≤ -(m : ℤ) - 1 - k := by omega
        have hncast : (n : ℤ) = -(m : ℤ) - 1 - k := Int.toNat_of_nonneg hn0
        have hkEq : k = -((m : ℤ) + n + 1) := by omega
        right
        apply Set.mem_iUnion.mpr ⟨n, ?_⟩
        simpa [shell, kshell, hkEq] using hxk
  have hwhole : IntegrableOn hfun (B ∪ (⋃ n : ℕ, shell n)) μ.μ := by
    rw [integrableOn_union]
    exact ⟨hBInt, htail⟩
  have hwhole' : IntegrableOn hfun (Set.univ : Set K) μ.μ := by
    rw [← hcover]
    exact hwhole
  have hInt : Integrable hfun μ.μ := by
    simpa only [integrableOn_univ] using hwhole'
  simpa [hfun, f', rtr] using hInt


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
