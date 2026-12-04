import ArtinPrimitiveRoots.Theta.LocalIntFin38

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

attribute [local instance] localResidueMaximal localResidueField

theorem localIntAux_jacquetTrunc_scale (L : FinLocalCover D H v) (A : AddCharData F)
    (μ : LocHaar v) (e M : ℕ) (f : L.L → V) :
    jacquetTrunc L A μ M (rtr (L.a (unifLoc v ^ (e : ℤ))) f) =
      absFin v (unifLoc v ^ (e : ℤ)) •
        ∫ Hh in ball v (-((e + M : ℕ) : ℤ)),
          A.ψ v (-(((unifLoc v ^ (e : ℤ) : (v.adicCompletion F)ˣ) :
            v.adicCompletion F) * Hh)) •
            f (L.w * L.n (Multiplicative.ofAdd
              (((unifLoc v ^ (e : ℤ) : (v.adicCompletion F)ˣ) : v.adicCompletion F) * Hh)) *
                L.a (unifLoc v ^ (e : ℤ))) ∂μ.μ := by
  classical
  let a : (v.adicCompletion F)ˣ := unifLoc v ^ (e : ℤ)
  let g : v.adicCompletion F → V := fun x =>
    A.ψ v (-x) • f (L.w * L.n (Multiplicative.ofAdd x) * L.a a)
  let Fset : Set (v.adicCompletion F) := ball v (-(M : ℤ))
  let gset : v.adicCompletion F → V := Fset.indicator g
  let Hset : Set (v.adicCompletion F) := (fun x => (a : v.adicCompletion F) * x) ⁻¹' Fset
  have hvalA : Valued.v (a : v.adicCompletion F) = WithZero.exp (-(e : ℤ)) := by
    simpa [a] using localIntAux_unifLoc_zpow_valuation (v := v) (e : ℤ)
  have hballMap (x : v.adicCompletion F) :
      (a : v.adicCompletion F) * x ∈ Fset ↔ x ∈ ball v (-((e + M : ℕ) : ℤ)) := by
    simp only [Fset, ball, Set.mem_setOf_eq]
    by_cases hx0 : Valued.v x = 0
    · simp [hx0]
    · lift Valued.v x to ℤ using hx0 with n hn
      rw [map_mul, hvalA, ← hn, ← WithZero.exp_add]
      simp only [WithZero.exp_le_exp]
      push_cast
      omega
  have hHsetEq : Hset = ball v (-((e + M : ℕ) : ℤ)) := by
    ext x
    exact hballMap x
  have hpoint (x : v.adicCompletion F) :
      gset ((a : v.adicCompletion F) * x) =
        Hset.indicator (fun y => g ((a : v.adicCompletion F) * y)) x := by
    by_cases hx : x ∈ Hset
    · have hax : (a : v.adicCompletion F) * x ∈ Fset := hx
      simp [gset, Hset, hax, hx]
    · have hax : (a : v.adicCompletion F) * x ∉ Fset := by
        intro h
        exact hx h
      simp [gset, Hset, hax, hx]
  have hballMeas (N : ℕ) : MeasurableSet (ball v (-(N : ℤ))) := by
    exact (v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero).measurableSet
  have hHsetMeas : MeasurableSet Hset := by rw [hHsetEq]; exact hballMeas (e + M)
  have hFsetMeas : MeasurableSet Fset := hballMeas M
  have hJac : jacquetTrunc L A μ M (rtr (L.a a) f) = ∫ x, gset x ∂μ.μ := by
    calc
      _ = ∫ x in Fset, g x ∂μ.μ := rfl
      _ = ∫ x, gset x ∂μ.μ := by
        symm
        simpa [gset] using (MeasureTheory.integral_indicator hFsetMeas
          (f := g) (μ := μ.μ))
  have htrans :
      ∫ x, gset ((a : v.adicCompletion F) * x) ∂μ.μ =
        ∫ x in Hset, g ((a : v.adicCompletion F) * x) ∂μ.μ := by
    calc
      _ = ∫ x, Hset.indicator
            (fun y => g ((a : v.adicCompletion F) * y)) x ∂μ.μ := by
          apply integral_congr_ae
          filter_upwards with x
          exact hpoint x
      _ = _ := MeasureTheory.integral_indicator hHsetMeas
  have hscale := LocHaar.integral_comp_mul μ a gset
  have hscaleEq :
      ∫ x in Hset, g ((a : v.adicCompletion F) * x) ∂μ.μ =
        (absFin v a)⁻¹ • ∫ x, gset x ∂μ.μ := by
    calc
      _ = ∫ x, gset ((a : v.adicCompletion F) * x) ∂μ.μ := htrans.symm
      _ = _ := hscale
  have ha0 : absFin v (a : v.adicCompletion F) ≠ 0 :=
    ne_of_gt (absFin_pos (Units.ne_zero a))
  have hsolve : ∫ x, gset x ∂μ.μ =
      absFin v a • ∫ x in Hset, g ((a : v.adicCompletion F) * x) ∂μ.μ := by
    calc
      _ = absFin v a • ((absFin v a)⁻¹ • ∫ x, gset x ∂μ.μ) := by
        rw [smul_smul, mul_inv_cancel₀ ha0, one_smul]
      _ = _ := by rw [← hscaleEq]
  rw [hJac, hsolve]
  rw [hHsetEq]
  simp [a, g, mul_assoc]

theorem localIntAux_spherical_left_unipotent_scale (L : FinLocalCover D H v)
    (T : TorusRep D H v) (s : ℂ) (f0 : L.L → T.V) (hf0 : IsSection L T s f0)
    (a : (v.adicCompletion F)ˣ) (Hh : v.adicCompletion F) :
    f0 (L.w * L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * Hh)) * L.a a) =
      ((absFin v a⁻¹ : ℂ) ^ ((1 : ℂ) / 2 + s)) •
        T.σa a⁻¹ (f0 (L.w * L.n (Multiplicative.ofAdd Hh))) := by
  have harg : (a : v.adicCompletion F) * Hh * (a⁻¹ : v.adicCompletion F) = Hh := by
    calc
      _ = ((a : v.adicCompletion F) * (a⁻¹ : v.adicCompletion F)) * Hh := by ring
      _ = Hh := by simp
  have hna : L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * Hh)) * L.a a =
      L.a a * L.n (Multiplicative.ofAdd Hh) := by
    simpa [harg] using L.lift_na ((a : v.adicCompletion F) * Hh) a
  have hwInv : L.w⁻¹ = L.w := (eq_inv_of_mul_eq_one_left L.w_sq).symm
  have hwa0 := L.lift_wa a
  rw [hwInv] at hwa0
  have hwa : L.w * L.a a = L.a a⁻¹ * L.w := by
    calc
      L.w * L.a a = L.w * L.a a * (L.w * L.w) := by rw [L.w_sq]; simp
      _ = (L.w * L.a a * L.w) * L.w := by group
      _ = L.a a⁻¹ * L.w := by rw [hwa0]
  have hgroup : L.w * L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * Hh)) * L.a a =
      L.a a⁻¹ * L.w * L.n (Multiplicative.ofAdd Hh) := by
    calc
      _ = L.w * (L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * Hh)) * L.a a) := by group
      _ = L.w * (L.a a * L.n (Multiplicative.ofAdd Hh)) := by rw [hna]
      _ = (L.w * L.a a) * L.n (Multiplicative.ofAdd Hh) := by group
      _ = (L.a a⁻¹ * L.w) * L.n (Multiplicative.ofAdd Hh) := by rw [hwa]
      _ = L.a a⁻¹ * L.w * L.n (Multiplicative.ofAdd Hh) := by group
  have hcov := hf0.1 0 a⁻¹ (L.w * L.n (Multiplicative.ofAdd Hh))
  have hn0 : L.n (Multiplicative.ofAdd (0 : v.adicCompletion F)) = 1 := by simp
  rw [hn0, one_mul] at hcov
  calc
    f0 (L.w * L.n (Multiplicative.ofAdd ((a : v.adicCompletion F) * Hh)) * L.a a) =
        f0 (L.a a⁻¹ * L.w * L.n (Multiplicative.ofAdd Hh)) := congrArg f0 hgroup
    _ = _ := by simpa [mul_assoc] using hcov

theorem localIntAux_tameBasis_unif_action (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (T : TorusRep D H v) (B : TameTorusBasis T) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (j : ℤ) (k : ZMod 3) :
    T.σa (unifLoc v ^ j) (B.e k) = B.e (k + (j : ZMod 3)) := by
  have h1loc : IsLocUnit v (1 : (v.adicCompletion F)ˣ) :=
    localIntAux_localIsLocUnit_of_valued_one (v := v) 1 (by simp)
  have hact := B.act j 1 h1loc k
  have hchi := (localChi_basic (D := D) (v := v) hv).1
  simpa [hchi] using hact

theorem localIntAux_qv_cpow_int_mul (n : ℤ) (z : ℂ) :
    ((qv v : ℂ) ^ (n : ℂ)) ^ z = (qv v : ℂ) ^ ((n : ℂ) * z) := by
  have hqpos : 0 < qv v := lt_trans zero_lt_one (qv_gt_one v)
  have hlog : Complex.log (qv v : ℂ) = (Real.log (qv v) : ℂ) :=
    (Complex.ofReal_log hqpos.le).symm
  let a : ℂ := (n : ℂ)
  have him : (Complex.log (qv v : ℂ) * a).im = 0 := by simp [a, hlog]
  have h1 : -Real.pi < (Complex.log (qv v : ℂ) * a).im := by
    rw [him]
    exact neg_lt_zero.mpr Real.pi_pos
  have h2 : (Complex.log (qv v : ℂ) * a).im ≤ Real.pi := by
    rw [him]
    exact le_of_lt Real.pi_pos
  change ((qv v : ℂ) ^ a) ^ z = (qv v : ℂ) ^ (a * z)
  exact (Complex.cpow_mul z h1 h2).symm

theorem localIntAux_spherical_scaled_annulus_value (L : FinLocalCover D H v)
    (τ : TameSplitting L) (T : TorusRep D H v) (B : TameTorusBasis T)
    (A : AddCharData F) (hv : (6 : 𝓞 F) ∉ v.asIdeal) (s : ℂ)
    (f0 : L.L → T.V) (hf0 : IsSection L T s f0) (h1 : f0 1 = B.e 0)
    (hK : ∀ g, ∀ k ∈ τ.Kmax, f0 (g * k) = f0 g)
    (e l : ℕ) (hl : 0 < l) (u : (v.adicCompletion F)ˣ)
    (huval : Valued.v (u : v.adicCompletion F) = 1) :
    A.ψ v (-(((unifLoc v ^ (e : ℤ) : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
      ((unifLoc v ^ (-(l : ℤ)) * u : (v.adicCompletion F)ˣ) : v.adicCompletion F))) •
      f0 (L.w * L.n (Multiplicative.ofAdd
        (((unifLoc v ^ (e : ℤ) : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
          ((unifLoc v ^ (-(l : ℤ)) * u : (v.adicCompletion F)ˣ) : v.adicCompletion F))) *
          L.a (unifLoc v ^ (e : ℤ))) =
      ((qv v : ℂ) ^ ((e : ℂ) * ((1 : ℂ) / 2 + s)) *
        (qv v : ℂ) ^ (-((l : ℂ) * (1 + 2 * s))) *
        localChi D v u ^ (-2 * (l : ℤ)) *
        A.ψ v (-(((localIntAux_localShellScale (v := v) e l : (v.adicCompletion F)ˣ) :
          v.adicCompletion F) * (u : v.adicCompletion F)))) •
        B.e (2 * (l : ZMod 3) - (e : ZMod 3)) := by
  let a : (v.adicCompletion F)ˣ := unifLoc v ^ (e : ℤ)
  let Hunit : (v.adicCompletion F)ˣ := unifLoc v ^ (-(l : ℤ)) * u
  let Hh : v.adicCompletion F := Hunit
  let b : ℂ := (1 : ℂ) / 2 + s
  have hparamU : a * Hunit = localIntAux_localShellScale (v := v) e l * u := by
    dsimp [a, Hunit, localIntAux_localShellScale]
    calc
      _ = (unifLoc v ^ (e : ℤ) * unifLoc v ^ (-(l : ℤ))) * u := by ac_rfl
      _ = unifLoc v ^ ((e : ℤ) + (-(l : ℤ))) * u := by rw [← zpow_add]
      _ = unifLoc v ^ ((e : ℤ) - (l : ℤ)) * u := by rw [sub_eq_add_neg]
  have hparam : (a : v.adicCompletion F) * Hh =
      (localIntAux_localShellScale (v := v) e l : v.adicCompletion F) * (u : v.adicCompletion F) :=
    congrArg (fun z : (v.adicCompletion F)ˣ => (z : v.adicCompletion F)) hparamU
  have hscaled := localIntAux_spherical_left_unipotent_scale L T s f0 hf0 a Hh
  have hshell := localIntAux_localSpherical_shell_value L τ T B hv s f0 hf0 h1 hK l hl u huval
  have houterUnit : a⁻¹ = unifLoc v ^ (-(e : ℤ)) := by
    dsimp [a]
    group
  have houterBasis : T.σa a⁻¹ (B.e (2 * (l : ZMod 3))) =
      B.e (2 * (l : ZMod 3) - (e : ZMod 3)) := by
    have hAct := localIntAux_tameBasis_unif_action D H v T B hv (-(e : ℤ)) (2 * (l : ZMod 3))
    simpa [a, sub_eq_add_neg] using hAct
  have hqpos : 0 < qv v := lt_trans zero_lt_one (qv_gt_one v)
  have hOuterAbs : absFin v ((a⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      (qv v) ^ (e : ℤ) := by
    rw [houterUnit, localIntAux_absFin_zpow, localIntAux_absFin_unifLoc, inv_zpow']
    simp
  have hOuterReal : absFin v ((a⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      (qv v) ^ ((e : ℤ) : ℝ) := by
    rw [hOuterAbs]
    exact (Real.rpow_intCast (qv v) (e : ℤ)).symm
  have hOuterComplex : (absFin v ((a⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) : ℂ) =
      (qv v : ℂ) ^ (e : ℂ) := by
    rw [hOuterReal, Complex.ofReal_cpow hqpos.le]
    congr 1 <;> norm_cast
  have hOuterPow :
      ((absFin v ((a⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) : ℝ) : ℂ) ^ b =
        (qv v : ℂ) ^ ((e : ℂ) * b) := by
    rw [hOuterComplex]
    exact localIntAux_qv_cpow_int_mul (v := v) (e : ℤ) b
  have hOuterPow' :
      ((absFin v (((a : (v.adicCompletion F)ˣ) : v.adicCompletion F)⁻¹) : ℝ) : ℂ) ^ b =
        (qv v : ℂ) ^ ((e : ℂ) * b) := by
    simpa using hOuterPow
  have hphase : A.ψ v (-((a : v.adicCompletion F) * Hh)) =
      A.ψ v (-((localIntAux_localShellScale (v := v) e l : v.adicCompletion F) *
        (u : v.adicCompletion F))) := by rw [hparam]
  calc
    _ = A.ψ v (-((a : v.adicCompletion F) * Hh)) •
          (((absFin v (a⁻¹ : v.adicCompletion F) : ℝ) : ℂ) ^ b) •
            T.σa a⁻¹ (f0 (L.w * L.n (Multiplicative.ofAdd Hh))) := by rw [hscaled]
    _ = A.ψ v (-((localIntAux_localShellScale (v := v) e l : v.adicCompletion F) *
          (u : v.adicCompletion F))) •
          (((absFin v (a⁻¹ : v.adicCompletion F) : ℝ) : ℂ) ^ b) •
            T.σa a⁻¹
              ((((qv v : ℂ) ^ (-(l : ℂ) * (1 + 2 * s))) *
                (localChi D v u ^ (-2 * (l : ℤ)))) • B.e (2 * (l : ZMod 3))) := by
        rw [hphase, hshell]
    _ = _ := by
      rw [map_smul, houterBasis]
      simp only [smul_smul]
      rw [hOuterPow']
      congr 1
      rw [show (qv v : ℂ) ^ ((e : ℂ) * b) =
          (qv v : ℂ) ^ ((e : ℂ) * (1 / 2) + (e : ℂ) * s) by
            congr 1
            dsimp [b]
            ring]
      ring


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
