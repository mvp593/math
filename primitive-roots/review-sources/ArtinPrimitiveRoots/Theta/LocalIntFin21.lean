import ArtinPrimitiveRoots.Theta.LocalIntFin20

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

theorem localIntAux_valuation_one_of_isLocUnit (u : (v.adicCompletion F)ˣ)
    (hu : IsLocUnit v u) : Valued.v (u : v.adicCompletion F) = 1 := by
  have hle : Valued.v (u : v.adicCompletion F) ≤ 1 := by
    have h := hu.1
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at h
    exact h
  have hinvle : (Valued.v (u : v.adicCompletion F))⁻¹ ≤ 1 := by
    have h := hu.2
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at h
    have hval : Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
        (Valued.v (u : v.adicCompletion F))⁻¹ := by simp
    rw [hval] at h
    exact h
  have hne : Valued.v (u : v.adicCompletion F) ≠ 0 := by simp
  have hpos : 0 < Valued.v (u : v.adicCompletion F) := pos_iff_ne_zero.mpr hne
  have hge : 1 ≤ Valued.v (u : v.adicCompletion F) := by
    rcases (inv_le_one_iff₀).mp hinvle with hbad | hge
    · exact (False.elim ((not_le_of_gt hpos) hbad))
    · exact hge
  exact le_antisymm hle hge

theorem localIntAux_spherical_nondivisible_shell_integral_zero
    (L : FinLocalCover D H v) (τ : TameSplitting L) (T : TorusRep D H v)
    (B : TameTorusBasis T) (μ : LocHaar v) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (s : ℂ) (hs : 0 < s.re) (f : L.L → T.V) (hf : IsSection L T s f)
    (h1 : f 1 = B.e 0) (hK : ∀ g, ∀ k ∈ τ.Kmax, f (g * k) = f g)
    (l : ℕ) (hl : 0 < l) (hndiv : ¬ 3 ∣ l) :
    ∫ x in localIntAux_jacquetShell v (-(l : ℤ)),
      f (L.w * L.n (Multiplicative.ofAdd x)) ∂μ.μ = 0 := by
  classical
  let K := v.adicCompletion F
  let S : Set K := localIntAux_jacquetShell v (-(l : ℤ))
  let G : K → T.V := fun x => f (L.w * L.n (Multiplicative.ofAdd x))
  let Fshell : K → T.V := S.indicator G
  let I : T.V := ∫ x, Fshell x ∂μ.μ
  let b : Module.Basis (ZMod 3) ℂ T.V := Module.Basis.mk B.linIndep B.spans.ge
  let c0 : T.V →ₗ[ℂ] ℂ := b.coord 0
  let c0c : T.V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap c0
  have hSmeas : MeasurableSet S := (localIntAux_jacquetShell_compact v (-(l : ℤ))).measurableSet
  have hGint : Integrable G μ.μ := by
    simpa [G] using localIntAux_section_intertwine_integrable L T μ s hs f hf 1
  have hFint : Integrable Fshell μ.μ := hGint.indicator hSmeas
  have hset : I = ∫ x in S, G x ∂μ.μ := by
    dsimp [I, Fshell]
    exact integral_indicator hSmeas
  have hinvariant : ∀ u, IsLocUnit v u → T.σa u I = I := by
    intro u hu
    have huval := localIntAux_valuation_one_of_isLocUnit u hu
    have hfix := localIntAux_spherical_shell_integral_unit_fixed L τ T μ s hs f hf hK l u huval
    calc
      T.σa u I = T.σa u (∫ x in S, G x ∂μ.μ) := by rw [hset]
      _ = ∫ x in S, G x ∂μ.μ := by simpa [S, G] using hfix
      _ = I := hset.symm
  obtain ⟨c, hc⟩ := tame_unitFixed T B hv I hinvariant
  have hidx : (2 : ZMod 3) * (l : ZMod 3) ≠ 0 := by
    intro hzero
    rcases mul_eq_zero.mp hzero with h2 | hlzero
    · exact (by decide : (2 : ZMod 3) ≠ 0) h2
    · exact hndiv ((ZMod.natCast_eq_zero_iff l 3).mp hlzero)
  have hcoord0 : c0 (B.e 0) = 1 := by
    simpa [b, c0] using
      (Module.Basis.mk_coord_apply_eq (hli := B.linIndep) (hsp := B.spans.ge) (0 : ZMod 3))
  have hcoordk : c0 (B.e ((2 : ZMod 3) * (l : ZMod 3))) = 0 := by
    simpa [b, c0] using
      (Module.Basis.mk_coord_apply_ne (hli := B.linIndep) (hsp := B.spans.ge) hidx)
  have hpointcoord (x : K) (hx : x ∈ S) : c0 (G x) = 0 := by
    have hpt := (localIntAux_spherical_shell_pointwise L τ T B hv s f hf h1 hK l hl x
      (localIntAux_jacquetShell_ne_zero (-(l : ℤ)) hx) hx).2 hndiv
    obtain ⟨a, ha⟩ := hpt
    change c0 (f (L.w * L.n (Multiplicative.ofAdd x))) = 0
    rw [ha]
    simp [hcoordk]
  have hcoordF (x : K) : c0 (Fshell x) = 0 := by
    by_cases hx : x ∈ S
    · simp [Fshell, hx, hpointcoord x hx]
    · simp [Fshell, hx]
  have hcoordInt : (∫ x, c0c (Fshell x) ∂μ.μ) = c0c I :=
    ContinuousLinearMap.integral_comp_comm c0c hFint
  have hcoordI : c0 I = 0 := by
    calc
      c0 I = c0c I := rfl
      _ = ∫ x, c0c (Fshell x) ∂μ.μ := hcoordInt.symm
      _ = 0 := by
        calc
          (∫ x, c0c (Fshell x) ∂μ.μ) = ∫ x, (0 : ℂ) ∂μ.μ := by
            apply integral_congr_ae
            filter_upwards [] with x
            simpa [c0c] using hcoordF x
          _ = 0 := integral_zero K ℂ
  have hc0 : c = 0 := by
    have hcoord : c0 I = c := by
      calc
        c0 I = c0 (c • B.e 0) := congrArg c0 hc
        _ = c * c0 (B.e 0) := by simp [c0]
        _ = c := by rw [hcoord0]; simp
    calc
      c = c0 I := hcoord.symm
      _ = 0 := hcoordI
  have hIzero : I = 0 := by rw [hc, hc0]; simp
  rw [← hset]
  exact hIzero

theorem localIntAux_jacquetShell_real_measure_exact (μ : LocHaar v) (l : ℕ) :
    μ.μ.real (localIntAux_jacquetShell v (-(l : ℤ))) =
      (qv v) ^ (l : ℤ) * (1 - (qv v)⁻¹) := by
  rw [localIntAux_jacquetShell_real_measure μ, localIntAux_jacquetShell_radius, localIntAux_jacquetUnitShell_real_measure]
  simp [qv, mul_comm]

theorem localIntAux_spherical_shell_cpow (l : ℕ) (s : ℂ) :
    (((qv v) ^ (-(2 * (l : ℤ))) : ℝ) : ℂ) ^ ((1 : ℂ) / 2 + s) =
      (qv v : ℂ) ^ (-((l : ℂ) * (1 + 2 * s))) := by
  let q : ℝ := qv v
  let e : ℤ := -(2 * (l : ℤ))
  have hq : 0 < q := by dsimp [q]; exact lt_trans zero_lt_one (qv_gt_one v)
  have he : (e : ℂ) * ((1 : ℂ) / 2 + s) = -((l : ℂ) * (1 + 2 * s)) := by
    dsimp [e]
    push_cast
    ring
  have him : (Complex.log (q : ℂ) * (e : ℂ)).im = 0 := by
    rw [← Complex.ofReal_log hq.le]
    simp
  have hlow : -Real.pi < (Complex.log (q : ℂ) * (e : ℂ)).im := by
    rw [him]
    linarith [Real.pi_pos]
  have hupp : (Complex.log (q : ℂ) * (e : ℂ)).im ≤ Real.pi := by
    rw [him]
    linarith [Real.pi_pos]
  have hbase : (((q ^ e : ℝ) : ℂ)) = (q : ℂ) ^ e := by
    exact Complex.ofReal_zpow q e
  rw [show qv v = q by rfl, show -(2 * (l : ℤ)) = e by rfl, hbase,
    ← Complex.cpow_intCast]
  rw [← Complex.cpow_mul _ hlow hupp, he]

theorem localIntAux_spherical_divisible_shell_integral
    (L : FinLocalCover D H v) (τ : TameSplitting L) (T : TorusRep D H v)
    (B : TameTorusBasis T) (μ : LocHaar v) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (s : ℂ) (hs : 0 < s.re) (f : L.L → T.V) (hf : IsSection L T s f)
    (h1 : f 1 = B.e 0) (hK : ∀ g, ∀ k ∈ τ.Kmax, f (g * k) = f g)
    (l : ℕ) (hl : 0 < l) (hdiv : 3 ∣ l) :
    ∫ x in localIntAux_jacquetShell v (-(l : ℤ)),
      f (L.w * L.n (Multiplicative.ofAdd x)) ∂μ.μ =
      ((1 - (qv v : ℂ)⁻¹) * (qv v : ℂ) ^ (-2 * (l : ℂ) * s)) • B.e 0 := by
  classical
  let K := v.adicCompletion F
  let S : Set K := localIntAux_jacquetShell v (-(l : ℤ))
  let G : K → T.V := fun x => f (L.w * L.n (Multiplicative.ofAdd x))
  let C : ℂ := (qv v : ℂ) ^ (-((l : ℂ) * (1 + 2 * s)))
  have hSmeas : MeasurableSet S := (localIntAux_jacquetShell_compact v (-(l : ℤ))).measurableSet
  have hpoint (x : K) (hxS : x ∈ S) : G x = C • B.e 0 := by
    have hx : x ≠ 0 := localIntAux_jacquetShell_ne_zero (-(l : ℤ)) hxS
    obtain ⟨u, hu, huval, hsplit⟩ := localIntAux_spherical_shell_torus_decomp l hl x hx hxS
    have hπrad : absFin v ((unifLoc v ^ (2 * (l : ℤ)) : Kˣ) : K) =
        (qv v) ^ (-(2 * (l : ℤ))) := by
      simpa [qv] using localIntAux_jacquetShell_radius v (2 * (l : ℤ))
    have hradY : absFin v (-((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹) : K) =
        (qv v) ^ (-(2 * (l : ℤ))) := by
      calc
        absFin v (-((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹) : K) =
            absFin v ((unifLoc v ^ (2 * (l : ℤ)) * u : Kˣ) : K) := by
              have hsplitVal := congrArg (fun y : Kˣ => (y : K)) hsplit
              exact congrArg (absFin v) hsplitVal
        _ = absFin v ((unifLoc v ^ (2 * (l : ℤ)) : Kˣ) : K) * absFin v (u : K) := by
              simpa only [Units.val_mul] using
                (absFin_mul v (unifLoc v ^ (2 * (l : ℤ))) u)
        _ = (qv v) ^ (-(2 * (l : ℤ))) := by rw [hπrad, localIntAux_absFin_one_of_valuation_one u huval]; simp
    have hpt := (localIntAux_spherical_shell_pointwise L τ T B hv s f hf h1 hK
      l hl x hx hxS).1 hdiv
    rw [hradY, localIntAux_spherical_shell_cpow] at hpt
    simpa [G, C] using hpt
  have hvol : μ.μ.real S = (qv v) ^ (l : ℤ) * (1 - (qv v)⁻¹) := by
    simpa [S] using localIntAux_jacquetShell_real_measure_exact μ l
  have hcoeVol : ((((qv v) ^ (l : ℤ) * (1 - (qv v)⁻¹) : ℝ) : ℂ)) =
      (qv v : ℂ) ^ (l : ℂ) * (1 - (qv v : ℂ)⁻¹) := by
    rw [Complex.ofReal_mul, Complex.ofReal_zpow, ← Complex.cpow_intCast]
    simp [Complex.ofReal_inv, Complex.ofReal_sub]
  calc
    (∫ x in S, G x ∂μ.μ) = ∫ x in S, (fun _ : K => C • B.e 0) x ∂μ.μ := by
      apply setIntegral_congr_fun hSmeas
      intro x hx
      exact hpoint x hx
    _ = μ.μ.real S • (C • B.e 0) := setIntegral_const _
    _ = ((qv v : ℂ) ^ (l : ℂ) * (1 - (qv v : ℂ)⁻¹) * C) • B.e 0 := by
      rw [hvol, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rw [smul_smul]
      apply congrArg (fun z : ℂ => z • B.e 0)
      exact congrArg (fun z : ℂ => z * C) hcoeVol
    _ = ((1 - (qv v : ℂ)⁻¹) * (qv v : ℂ) ^ (-2 * (l : ℂ) * s)) • B.e 0 := by
      congr 1
      have hq : (qv v : ℂ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (lt_trans zero_lt_one (qv_gt_one v)))
      calc
        (qv v : ℂ) ^ (l : ℂ) * (1 - (qv v : ℂ)⁻¹) * C =
            (1 - (qv v : ℂ)⁻¹) * ((qv v : ℂ) ^ (l : ℂ) * C) := by ring
        _ = (1 - (qv v : ℂ)⁻¹) *
            (qv v : ℂ) ^ ((l : ℂ) + -((l : ℂ) * (1 + 2 * s))) := by
              rw [← Complex.cpow_add _ _ hq]
        _ = (1 - (qv v : ℂ)⁻¹) * (qv v : ℂ) ^ (-2 * (l : ℂ) * s) := by
              congr 2
              ring


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
