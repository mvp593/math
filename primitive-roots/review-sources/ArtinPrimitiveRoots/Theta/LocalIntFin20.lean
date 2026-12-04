import ArtinPrimitiveRoots.Theta.LocalIntFin19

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

set_option maxHeartbeats 5000000

theorem localIntAux_valued_eq_one_of_ball_zero_not_ball_one (x : v.adicCompletion F)
    (hx0 : x ∈ ball v 0) (hx1 : x ∉ ball v 1) : Valued.v x = 1 := by
  have hxle : Valued.v x ≤ WithZero.exp (0 : ℤ) := by simpa [ball] using hx0
  have hxnot : ¬ Valued.v x ≤ WithZero.exp (-1 : ℤ) := by simpa [ball] using hx1
  by_cases hz : Valued.v x = 0
  · exfalso
    apply hxnot
    rw [hz]
    exact WithZero.exp_pos.le
  · lift Valued.v x to ℤ using hz with n hn
    have hnle : n ≤ 0 := by
      apply WithZero.exp_le_exp.mp
      simpa [hn, ← WithZero.exp_zero] using hxle
    have hngt : -1 < n := by
      by_contra h
      have h' : n ≤ -1 := by omega
      apply hxnot
      exact WithZero.exp_le_exp.mpr h'
    have hn0 : n = 0 := by omega
    rw [hn0]
    simp

theorem localIntAux_jacquetUnitShell_eq_ball_sdiff :
    localIntAux_jacquetUnitShell v = ball v 0 \ ball v 1 := by
  ext x
  rw [Set.mem_sdiff]
  constructor
  · intro hx
    have hx' : absFin v x = 1 := by simpa [localIntAux_jacquetUnitShell] using hx
    have hnorm : ‖x‖ = 1 := by simpa [absFin_eq_norm] using hx'
    have hval : Valued.v x = 1 := Valued.toNormedField.norm_eq_one_iff.mp hnorm
    constructor
    · change Valued.v x ≤ WithZero.exp (0 : ℤ)
      rw [hval]
      simp
    · intro hx1
      have hle : WithZero.exp (0 : ℤ) ≤ WithZero.exp (-1 : ℤ) := by
        change Valued.v x ≤ WithZero.exp (-1 : ℤ) at hx1
        rw [hval] at hx1
        exact hx1
      exact (not_le_of_gt (WithZero.exp_lt_exp.mpr (by norm_num : (-1 : ℤ) < 0))) hle
  · rintro ⟨hx0, hx1⟩
    have hval := localIntAux_valued_eq_one_of_ball_zero_not_ball_one x hx0 hx1
    have hnorm : ‖x‖ = 1 := Valued.toNormedField.norm_eq_one_iff.mpr hval
    change absFin v x = 1
    rw [absFin_eq_norm, hnorm]

theorem localIntAux_jacquetUnitShell_real_measure (μ : LocHaar v) :
    μ.μ.real (localIntAux_jacquetUnitShell v) = 1 - (qv v)⁻¹ := by
  let K := v.adicCompletion F
  let O := (v.adicCompletionIntegers F : Set K)
  have hball0 : ball v 0 = O := by
    ext x
    change Valued.v x ≤ WithZero.exp (0 : ℤ) ↔
      x ∈ v.adicCompletionIntegers F
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    simp
  have hsubset : ball v 1 ⊆ ball v 0 :=
    localIntAux_ball_mono_int (show (0 : ℤ) ≤ 1 by norm_num)
  have hball1meas : MeasurableSet (ball v 1) := (localIntAux_ball_isCompact v 1).measurableSet
  have hfinite : μ.μ (ball v 0) ≠ ⊤ := by rw [hball0, μ.norm_O]; simp
  have hreal0 : μ.μ.real (ball v 0) = 1 := by
    rw [hball0]
    change (μ.μ (v.adicCompletionIntegers F : Set K)).toReal = 1
    rw [μ.norm_O]
    norm_num
  have hreal1 : μ.μ.real (ball v 1) = (qv v)⁻¹ := by
    rw [Measure.real, localIntAux_locHaar_ball_one μ]
    simp [qv, HeightOneSpectrum.absNorm_ne_zero]
  rw [localIntAux_jacquetUnitShell_eq_ball_sdiff, MeasureTheory.measureReal_sdiff hsubset hball1meas hfinite,
    hreal0, hreal1]

theorem localIntAux_ball_zero_eq_integerRing :
    ball v 0 = (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
  ext x
  change Valued.v x ≤ WithZero.exp (0 : ℤ) ↔ x ∈ v.adicCompletionIntegers F
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  simp

theorem localIntAux_ball_zero_real_measure (μ : LocHaar v) :
    μ.μ.real (ball v 0) = 1 := by
  rw [localIntAux_ball_zero_eq_integerRing]
  change (μ.μ (v.adicCompletionIntegers F : Set (v.adicCompletion F))).toReal = 1
  rw [μ.norm_O]
  norm_num

theorem localIntAux_jacquetShell_ne_zero (k : ℤ) {x : v.adicCompletion F}
    (hx : x ∈ localIntAux_jacquetShell v k) : x ≠ 0 := by
  intro hzero
  subst x
  have hvx := localIntAux_jacquetShell_valuation v k hx
  have hv0 : Valued.v (0 : v.adicCompletion F) = 0 := by simp
  rw [hv0] at hvx
  exact WithZero.exp_ne_zero hvx.symm

theorem localIntAux_hilb_one_left_spherical (b : (v.adicCompletion F)ˣ) : H.hilb v 1 b = 1 := by
  let z := H.hilb v 1 b
  have hz : z * 1 = z * z := by simpa [z] using H.mul_left v 1 1 b
  exact (mul_left_cancel hz).symm

theorem localIntAux_hilb_inv_left_spherical (x y : (v.adicCompletion F)ˣ) :
    H.hilb v x⁻¹ y = (H.hilb v x y)⁻¹ := by
  have h := H.mul_left v x x⁻¹ y
  rw [mul_inv_cancel, localIntAux_hilb_one_left_spherical] at h
  have h' : H.hilb v x y * H.hilb v x⁻¹ y = 1 := by
    simpa [mul_comm] using h.symm
  exact eq_inv_of_mul_eq_one_right h'

theorem localIntAux_muThree_sq_one_spherical (ζ : rootsOfUnity 6 F) (hζ : ζ ^ 2 = 1) :
    muThree D ζ = 1 := by
  apply rootsOfUnity.coe_injective
  change D.σ0 ((((ζ ^ 2 : rootsOfUnity 6 F) : Fˣ) : F)) = 1
  rw [hζ]
  simp

theorem localIntAux_torusRep_sigma_inv_spherical (T : TorusRep D H v)
    (x : (v.adicCompletion F)ˣ) : (T.σa x⁻¹).comp (T.σa x) = LinearMap.id := by
  let z := H.hilb v x x
  have hz : z ^ 2 = 1 := by simpa [z, pow_two] using H.skew v x x
  have hzinv : z⁻¹ = z := by
    calc
      z⁻¹ = z⁻¹ * 1 := by simp
      _ = z⁻¹ * (z * z) := by rw [← pow_two, hz]
      _ = z := by group
  have hcoeff : muThree D (H.hilb v x⁻¹ x) = 1 := by
    rw [localIntAux_hilb_inv_left_spherical, hzinv]
    exact localIntAux_muThree_sq_one_spherical z hz
  have h := T.σa_mul x⁻¹ x
  rw [hcoeff] at h
  simpa [T.σa_one] using h

theorem localIntAux_spherical_shell_integral_unit_fixed (L : FinLocalCover D H v)
    (τ : TameSplitting L) (T : TorusRep D H v) (μ : LocHaar v) (s : ℂ)
    (hs : 0 < s.re) (f : L.L → T.V) (hf : IsSection L T s f)
    (hK : ∀ g, ∀ k ∈ τ.Kmax, f (g * k) = f g)
    (l : ℕ) (u : (v.adicCompletion F)ˣ)
    (huval : Valued.v (u : v.adicCompletion F) = 1) :
    T.σa u (∫ x in localIntAux_jacquetShell v (-(l : ℤ)),
      f (L.w * L.n (Multiplicative.ofAdd x)) ∂μ.μ) =
      ∫ x in localIntAux_jacquetShell v (-(l : ℤ)),
        f (L.w * L.n (Multiplicative.ofAdd x)) ∂μ.μ := by
  classical
  let K := v.adicCompletion F
  let S : Set K := localIntAux_jacquetShell v (-(l : ℤ))
  let G : K → T.V := fun x => f (L.w * L.n (Multiplicative.ofAdd x))
  let Fshell : K → T.V := S.indicator G
  let σ : T.V →L[ℂ] T.V := (T.σa u).toContinuousLinearMap
  let σinv : T.V →L[ℂ] T.V := (T.σa u⁻¹).toContinuousLinearMap
  have hGint : Integrable G μ.μ := by
    simpa [G] using localIntAux_section_intertwine_integrable L T μ s hs f hf 1
  have hSmeas : MeasurableSet S := (localIntAux_jacquetShell_compact v (-(l : ℤ))).measurableSet
  have hFint : Integrable Fshell μ.μ := hGint.indicator hSmeas
  have hSrad (x : K) (hx : x ∈ S) : absFin v x = (qv v) ^ (l : ℤ) := by
    simpa [S, qv] using localIntAux_jacquetShell_mem_radius v (-(l : ℤ)) hx
  have huabs : absFin v (u : K) = 1 := localIntAux_absFin_one_of_valuation_one u huval
  have hmulrad (x : K) : absFin v ((u : K) * x) =
      absFin v (u : K) * absFin v x := by
    rw [absFin_eq_norm, absFin_eq_norm, absFin_eq_norm]
    exact norm_mul _ _
  have hpreS : ∀ x : K, (u : K) * x ∈ S ↔ x ∈ S := by
    intro x
    constructor
    · intro hx
      have hux0 : (u : K) * x ≠ 0 := localIntAux_jacquetShell_ne_zero (-(l : ℤ)) hx
      have hx0 : x ≠ 0 := by
        intro hzero
        apply hux0
        rw [hzero]
        simp
      have hr := hSrad ((u : K) * x) hx
      have hrx : absFin v x = (qv v) ^ (l : ℤ) := by
        calc
          absFin v x = absFin v ((u : K) * x) := by rw [hmulrad, huabs]; simp
          _ = (qv v) ^ (l : ℤ) := hr
      exact localIntAux_jacquetShell_of_absFin v (-(l : ℤ)) hx0 (by simpa [qv] using hrx)
    · intro hx
      have hx0 : x ≠ 0 := localIntAux_jacquetShell_ne_zero (-(l : ℤ)) hx
      have hu0 : (u : K) ≠ 0 := Units.ne_zero u
      apply localIntAux_jacquetShell_of_absFin v (-(l : ℤ)) (mul_ne_zero hu0 hx0)
      have hr : absFin v ((u : K) * x) = (qv v) ^ (l : ℤ) := by
        calc
          absFin v ((u : K) * x) = absFin v (u : K) * absFin v x := hmulrad x
          _ = (qv v) ^ (l : ℤ) := by simpa [huabs] using hSrad x hx
      exact (by simpa [qv] using hr)
  have huInvVal : Valued.v ((u⁻¹ : Kˣ) : K) = 1 := by
    rw [show Valued.v ((u⁻¹ : Kˣ) : K) = (Valued.v (u : K))⁻¹ by simp, huval]
    simp
  have huInvLoc : IsLocUnit v u⁻¹ := localIntAux_locUnit_of_valuation_one u⁻¹ huInvVal
  have hKinv : L.a u⁻¹ ∈ τ.Kmax := τ.a_mem u⁻¹ huInvLoc.1 huInvLoc.2
  have hwa : L.w * L.a u⁻¹ = L.a u * L.w := by
    have hwInv : L.w⁻¹ = L.w := (eq_inv_of_mul_eq_one_left L.w_sq).symm
    calc
      L.w * L.a u⁻¹ = (L.w * L.a u⁻¹ * L.w⁻¹) * L.w := by group
      _ = L.a (u⁻¹)⁻¹ * L.w := by rw [L.lift_wa]
      _ = L.a u * L.w := by simp
  have htor (x : K) :
      L.w * L.n (Multiplicative.ofAdd x) * L.a u⁻¹ =
        L.a u * L.w * L.n (Multiplicative.ofAdd ((u : K) * x)) := by
    calc
      L.w * L.n (Multiplicative.ofAdd x) * L.a u⁻¹ =
          L.w * (L.n (Multiplicative.ofAdd x) * L.a u⁻¹) := by simp [mul_assoc]
      _ = L.w * (L.a u⁻¹ * L.n (Multiplicative.ofAdd (x * (u : K)))) := by
        rw [L.lift_na]
        simp
      _ = (L.w * L.a u⁻¹) * L.n (Multiplicative.ofAdd (x * (u : K))) := by
        rw [← mul_assoc]
      _ = (L.w * L.a u⁻¹) * L.n (Multiplicative.ofAdd ((u : K) * x)) := by
        rw [show x * (u : K) = (u : K) * x by ring]
      _ = L.a u * L.w * L.n (Multiplicative.ofAdd ((u : K) * x)) := by rw [hwa]
  have hGcov (x : K) : G x = (T.σa u) (G ((u : K) * x)) := by
    have hright := hK (L.w * L.n (Multiplicative.ofAdd x)) (L.a u⁻¹) hKinv
    have hsec := hf.1 0 u (L.w * L.n (Multiplicative.ofAdd ((u : K) * x)))
    have hunitAbs := localIntAux_absFin_one_of_valuation_one u huval
    calc
      G x = f (L.w * L.n (Multiplicative.ofAdd x) * L.a u⁻¹) := by
        dsimp [G]
        exact hright.symm
      _ = f (L.a u * L.w * L.n (Multiplicative.ofAdd ((u : K) * x))) := by rw [htor]
      _ = (T.σa u) (G ((u : K) * x)) := by
        dsimp [G]
        simpa [mul_assoc, hunitAbs] using hsec
  have hFcov (x : K) : Fshell ((u : K) * x) = σinv (Fshell x) := by
    by_cases hx : x ∈ S
    · have hux : (u : K) * x ∈ S := (hpreS x).2 hx
      have hsig := localIntAux_torusRep_sigma_inv_spherical T u
      have hGinv : G ((u : K) * x) = σinv (G x) := by
        calc
          G ((u : K) * x) = σinv ((T.σa u) (G ((u : K) * x))) := by
            have hid := congrArg (fun A : T.V →ₗ[ℂ] T.V => A (G ((u : K) * x))) hsig
            simpa [σinv, LinearMap.comp_apply] using hid.symm
          _ = σinv (G x) := by exact congrArg σinv (hGcov x).symm
      simp [Fshell, hx, hux, σinv, hGinv]
    · have hux : (u : K) * x ∉ S := by
        intro hux
        exact hx ((hpreS x).1 hux)
      simp [Fshell, hx, hux]
  have hcompInt : Integrable (fun x : K => Fshell ((u : K) * x)) μ.μ := by
    have heq : (fun x : K => Fshell ((u : K) * x)) = fun x => σinv (Fshell x) :=
      funext hFcov
    rw [heq]
    exact σinv.integrable_comp hFint
  have hscale : (∫ x, Fshell ((u : K) * x) ∂μ.μ) = ∫ x, Fshell x ∂μ.μ := by
    simpa [huabs] using (LocHaar.integral_comp_mul μ u Fshell)
  have hinvI : σinv (∫ x, Fshell x ∂μ.μ) = ∫ x, Fshell x ∂μ.μ := by
    calc
      σinv (∫ x, Fshell x ∂μ.μ) = ∫ x, σinv (Fshell x) ∂μ.μ :=
        (ContinuousLinearMap.integral_comp_comm σinv hFint).symm
      _ = ∫ x, Fshell ((u : K) * x) ∂μ.μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact (hFcov x).symm
      _ = ∫ x, Fshell x ∂μ.μ := hscale
  have hsigcomp : σ.comp σinv = ContinuousLinearMap.id ℂ T.V := by
    have h := localIntAux_torusRep_sigma_inv_spherical T u⁻¹
    ext z
    have hz := congrArg (fun A : T.V →ₗ[ℂ] T.V => A z) h
    simpa [σ, σinv, LinearMap.comp_apply] using hz
  have hfix : σ (∫ x, Fshell x ∂μ.μ) = ∫ x, Fshell x ∂μ.μ := by
    calc
      σ (∫ x, Fshell x ∂μ.μ) = σ (σinv (∫ x, Fshell x ∂μ.μ)) := by rw [hinvI]
      _ = ∫ x, Fshell x ∂μ.μ := by
        have h := congrArg (fun A : T.V →L[ℂ] T.V => A (∫ x, Fshell x ∂μ.μ)) hsigcomp
        simpa using h
  have hset : (∫ x, Fshell x ∂μ.μ) =
      ∫ x in S, G x ∂μ.μ := by
    rw [integral_indicator hSmeas]
  calc
    T.σa u (∫ x in S, G x ∂μ.μ) =
        T.σa u (∫ x, Fshell x ∂μ.μ) := by rw [← hset]
    _ = ∫ x, Fshell x ∂μ.μ := by simpa [σ] using hfix
    _ = ∫ x in S, G x ∂μ.μ := hset


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
