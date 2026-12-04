import ArtinPrimitiveRoots.Theta.LocalIntFin40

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

theorem localIntAux_sphericalScaledIntegrand_annulus_integral
    (L : FinLocalCover D H v) (τ : TameSplitting L) (T : TorusRep D H v)
    (B : TameTorusBasis T) (A : AddCharData F) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (μ : LocHaar v) (s : ℂ) (f0 : L.L → T.V) (hf0 : IsSection L T s f0)
    (h1 : f0 1 = B.e 0) (hK : ∀ g, ∀ k ∈ τ.Kmax, f0 (g * k) = f0 g)
    (e l : ℕ) (hl : 0 < l) :
    ∫ x in localIntAux_localShellAnnulus (v := v) l, localIntAux_sphericalScaledIntegrand L T A e f0 x ∂μ.μ =
      (((absFin v ((unifLoc v ^ (-(l : ℤ)) : (v.adicCompletion F)ˣ) :
          v.adicCompletion F) : ℝ) : ℂ) *
        (qv v : ℂ) ^ ((e : ℂ) * ((1 : ℂ) / 2 + s)) *
        (qv v : ℂ) ^ (-(l : ℂ) * (1 + 2 * s)) *
        (∫ x in localIntAux_localUnitShell v, localIntAux_localShellScalar D A e l x ∂μ.μ)) •
          B.e (2 * (l : ZMod 3) - (e : ZMod 3)) := by
  let a : (v.adicCompletion F)ˣ := unifLoc v ^ (e : ℤ)
  let y : (v.adicCompletion F)ˣ := unifLoc v ^ (-(l : ℤ))
  let C : ℂ := (qv v : ℂ) ^ ((e : ℂ) * ((1 : ℂ) / 2 + s)) *
    (qv v : ℂ) ^ (-(l : ℂ) * (1 + 2 * s))
  let f : v.adicCompletion F → T.V := localIntAux_sphericalScaledIntegrand L T A e f0
  have hUnit :
      ∫ x in localIntAux_localUnitShell v, f ((y : v.adicCompletion F) * x) ∂μ.μ =
        (C * ∫ x in localIntAux_localUnitShell v, localIntAux_localShellScalar D A e l x ∂μ.μ) •
          B.e (2 * (l : ZMod 3) - (e : ZMod 3)) := by
    have hmeas : MeasurableSet (localIntAux_localUnitShell v) :=
      (localIntAux_localUnitShell_compact (v := v)).measurableSet
    have hpoint (x : v.adicCompletion F) (hx : x ∈ localIntAux_localUnitShell v) :
        f ((y : v.adicCompletion F) * x) =
          (C * localIntAux_localShellScalar D A e l x) •
            B.e (2 * (l : ZMod 3) - (e : ZMod 3)) := by
      let xU : localIntAux_localUnitShell v := ⟨x, hx⟩
      let u : (v.adicCompletion F)ˣ := localIntAux_localUnitShell.unit xU
      have huval : Valued.v (u : v.adicCompletion F) = 1 := xU.property
      have hunitval : (u : v.adicCompletion F) = x := rfl
      have hpt := localIntAux_spherical_scaled_annulus_value L τ T B A hv s f0 hf0 h1 hK e l hl u huval
      have hscalar : localIntAux_localShellScalar D A e l x =
          localChi D v u ^ (-2 * (l : ℤ)) *
            A.ψ v (-(((localIntAux_localShellScale (v := v) e l : (v.adicCompletion F)ˣ) :
              v.adicCompletion F) * x)) := by
        simp [localIntAux_localShellScalar, localIntAux_localChiPowerField, localIntAux_localUnitShell.charPower,
          localIntAux_localUnitShell.unit, u, xU, hunitval, localIntAux_localUnitShell_ne_zero xU, hx]
      have hpt1 : f ((y : v.adicCompletion F) * x) =
          ((qv v : ℂ) ^ ((e : ℂ) * ((1 : ℂ) / 2 + s)) *
            (qv v : ℂ) ^ (-(l : ℂ) * (1 + 2 * s)) *
            localChi D v u ^ (-2 * (l : ℤ)) *
            A.ψ v (-(((localIntAux_localShellScale (v := v) e l : (v.adicCompletion F)ˣ) :
              v.adicCompletion F) * x))) •
            B.e (2 * (l : ZMod 3) - (e : ZMod 3)) := by
        simpa [f, localIntAux_sphericalScaledIntegrand, a, y, hunitval, localIntAux_localShellScale] using hpt
      have hcoeff :
          ((qv v : ℂ) ^ ((e : ℂ) * ((1 : ℂ) / 2 + s)) *
            (qv v : ℂ) ^ (-(l : ℂ) * (1 + 2 * s)) *
            localChi D v u ^ (-2 * (l : ℤ)) *
            A.ψ v (-(((localIntAux_localShellScale (v := v) e l : (v.adicCompletion F)ˣ) :
              v.adicCompletion F) * x))) = C * localIntAux_localShellScalar D A e l x := by
        rw [hscalar]
        dsimp [C]
        ring
      exact hpt1.trans (congrArg (fun c : ℂ => c •
        B.e (2 * (l : ZMod 3) - (e : ZMod 3))) hcoeff)
    calc
      _ = ∫ x in localIntAux_localUnitShell v,
          (C * localIntAux_localShellScalar D A e l x) •
            B.e (2 * (l : ZMod 3) - (e : ZMod 3)) ∂μ.μ := by
          apply MeasureTheory.setIntegral_congr_fun hmeas
          intro x hx
          exact hpoint x hx
      _ = (∫ x in localIntAux_localUnitShell v,
            C * localIntAux_localShellScalar D A e l x ∂μ.μ) •
              B.e (2 * (l : ZMod 3) - (e : ZMod 3)) := by
          rw [integral_smul_const]
      _ = _ := by rw [MeasureTheory.integral_const_mul]
  have hchange := localIntAux_integral_localShellAnnulus (E := T.V) μ l f
  calc
    _ = absFin v (y : v.adicCompletion F) •
          ∫ x in localIntAux_localUnitShell v, f ((y : v.adicCompletion F) * x) ∂μ.μ := by
            simpa only [f, y, Units.val_zpow_eq_zpow_val] using hchange
    _ = absFin v (y : v.adicCompletion F) •
          ((C * ∫ x in localIntAux_localUnitShell v, localIntAux_localShellScalar D A e l x ∂μ.μ) •
            B.e (2 * (l : ZMod 3) - (e : ZMod 3))) := by rw [hUnit]
    _ = (((absFin v (y : v.adicCompletion F) : ℝ) : ℂ) *
          (C * ∫ x in localIntAux_localUnitShell v, localIntAux_localShellScalar D A e l x ∂μ.μ)) •
          B.e (2 * (l : ZMod 3) - (e : ZMod 3)) := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      rfl
    _ = _ := by
      apply congrArg (fun c : ℂ => c • B.e (2 * (l : ZMod 3) - (e : ZMod 3)))
      dsimp [C, y]
      ring

theorem localIntAux_sphericalAnnulusAbs_complex (l : ℕ) :
    ((absFin v ((unifLoc v ^ (-(l : ℤ)) : (v.adicCompletion F)ˣ) :
      v.adicCompletion F) : ℝ) : ℂ) = (qv v : ℂ) ^ (l : ℂ) := by
  have hAbsInt :
      absFin v ((unifLoc v ^ (-(l : ℤ)) : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
        (qv v) ^ (l : ℤ) := by
    rw [localIntAux_absFin_zpow, localIntAux_absFin_unifLoc, inv_zpow']
    simp
  have hqpos : 0 < qv v := lt_trans zero_lt_one (qv_gt_one v)
  have hAbsReal :
      absFin v ((unifLoc v ^ (-(l : ℤ)) : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
        (qv v) ^ ((l : ℤ) : ℝ) := by
    rw [hAbsInt]
    exact (Real.rpow_intCast (qv v) (l : ℤ)).symm
  rw [hAbsReal, Complex.ofReal_cpow hqpos.le]
  congr 1 <;> norm_cast

theorem localIntAux_sphericalScaledAnnulus_factor (e l : ℕ) (s : ℂ) :
    ((absFin v ((unifLoc v ^ (-(l : ℤ)) : (v.adicCompletion F)ˣ) :
      v.adicCompletion F) : ℝ) : ℂ) *
        (qv v : ℂ) ^ ((e : ℂ) * ((1 : ℂ) / 2 + s)) *
        (qv v : ℂ) ^ (-(l : ℂ) * (1 + 2 * s)) =
      (qv v : ℂ) ^ ((e : ℂ) * ((1 : ℂ) / 2 + s)) *
        (qv v : ℂ) ^ (-2 * (l : ℂ) * s) := by
  rw [localIntAux_sphericalAnnulusAbs_complex (v := v) l]
  have hqpos : 0 < qv v := lt_trans zero_lt_one (qv_gt_one v)
  have hqne : (qv v : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hqpos)
  calc
    _ = (qv v : ℂ) ^ ((l : ℂ) + (e : ℂ) * ((1 : ℂ) / 2 + s) +
          (-(l : ℂ) * (1 + 2 * s))) := by
      calc
        _ = ((qv v : ℂ) ^ (l : ℂ) *
              (qv v : ℂ) ^ ((e : ℂ) * ((1 : ℂ) / 2 + s))) *
              (qv v : ℂ) ^ (-(l : ℂ) * (1 + 2 * s)) := by ring
        _ = (qv v : ℂ) ^ ((l : ℂ) + (e : ℂ) * ((1 : ℂ) / 2 + s)) *
              (qv v : ℂ) ^ (-(l : ℂ) * (1 + 2 * s)) := by
                rw [← Complex.cpow_add _ _ hqne]
        _ = _ := by rw [← Complex.cpow_add _ _ hqne]
    _ = (qv v : ℂ) ^ ((e : ℂ) * ((1 : ℂ) / 2 + s)) *
          (qv v : ℂ) ^ (-2 * (l : ℂ) * s) := by
      rw [show (l : ℂ) + (e : ℂ) * ((1 : ℂ) / 2 + s) +
        (-(l : ℂ) * (1 + 2 * s)) =
          ((e : ℂ) * ((1 : ℂ) / 2 + s)) + (-2 * (l : ℂ) * s) by ring,
        Complex.cpow_add _ _ hqne]

theorem localIntAux_sphericalOuterAbs_complex (e : ℕ) :
    ((absFin v ((unifLoc v ^ (e : ℤ) : (v.adicCompletion F)ˣ) :
      v.adicCompletion F) : ℝ) : ℂ) = (qv v : ℂ) ^ (-(e : ℂ)) := by
  have hAbsInt :
      absFin v ((unifLoc v ^ (e : ℤ) : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
        (qv v) ^ (-(e : ℤ)) := by
    rw [localIntAux_absFin_zpow, localIntAux_absFin_unifLoc]
    simp
  have hqpos : 0 < qv v := lt_trans zero_lt_one (qv_gt_one v)
  have hAbsReal :
      absFin v ((unifLoc v ^ (e : ℤ) : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
        (qv v) ^ ((-(e : ℤ)) : ℝ) := by
    rw [hAbsInt]
    simpa using (Real.rpow_intCast (qv v) (-(e : ℤ))).symm
  rw [hAbsReal, Complex.ofReal_cpow hqpos.le]
  congr 1 <;> norm_cast

theorem localIntAux_sphericalOuter_factor (e : ℕ) (s : ℂ) :
    ((absFin v ((unifLoc v ^ (e : ℤ) : (v.adicCompletion F)ˣ) :
      v.adicCompletion F) : ℝ) : ℂ) *
        (qv v : ℂ) ^ ((e : ℂ) * ((1 : ℂ) / 2 + s)) =
      (qv v : ℂ) ^ (-(e : ℂ) * ((1 : ℂ) / 2 - s)) := by
  rw [localIntAux_sphericalOuterAbs_complex (v := v) e]
  have hqpos : 0 < qv v := lt_trans zero_lt_one (qv_gt_one v)
  have hqne : (qv v : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hqpos)
  calc
    _ = (qv v : ℂ) ^ (-(e : ℂ) + (e : ℂ) * ((1 : ℂ) / 2 + s)) := by
      rw [← Complex.cpow_add _ _ hqne]
    _ = _ := by
      congr 1
      ring


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
