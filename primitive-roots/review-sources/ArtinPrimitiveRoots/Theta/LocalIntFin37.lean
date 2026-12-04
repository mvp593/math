import ArtinPrimitiveRoots.Theta.LocalIntFin36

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

theorem localIntAux_absFin_unifLoc : absFin v (unifLoc v : v.adicCompletion F) = (qv v)⁻¹ := by
  let K := v.adicCompletion F
  let q : NNReal := (Ideal.absNorm v.asIdeal : NNReal)
  have hunif : v.valuation F (unif v) = WithZero.exp (-1 : ℤ) := by
    simpa [unif] using (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec
  have hπval : Valued.v (unifLoc v : K) = WithZero.exp (-1 : ℤ) := by
    have hπcoerce : (unifLoc v : K) = algebraMap F K (unif v) := by
      simp [K, unifLoc, toLoc]
    rw [hπcoerce]
    change Valued.v ((unif v : F) : K) = WithZero.exp (-1 : ℤ)
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hunif
  have hπnorm : ‖(unifLoc v : K)‖₊ = q⁻¹ := by
    apply NNReal.coe_injective
    rw [coe_nnnorm, ← absFin_eq_norm]
    unfold absFin
    rw [dif_pos (HeightOneSpectrum.absNorm_ne_zero v), hπval]
    have hqexp : WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
        (WithZero.exp (-1 : ℤ)) = q⁻¹ := by
      rw [WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero v) (by simp)]
      rw [WithZero.toAdd_unzero_eq_log (by simp)]
      simp [q]
    rw [hqexp]
  calc
    absFin v (unifLoc v : K) = ‖(unifLoc v : K)‖ := absFin_eq_norm v _
    _ = ((‖(unifLoc v : K)‖₊ : NNReal) : ℝ) := by simp
    _ = ((q⁻¹ : NNReal) : ℝ) := by rw [hπnorm]
    _ = (qv v)⁻¹ := by simp [q, qv]

theorem localIntAux_absFin_zpow (u : (v.adicCompletion F)ˣ) (j : ℤ) :
    absFin v ((u ^ j : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      absFin v (u : v.adicCompletion F) ^ j := by
  rw [absFin_eq_norm, absFin_eq_norm]
  simp [norm_zpow]

theorem localIntAux_absFin_locUnit_eq_one (u : (v.adicCompletion F)ˣ)
    (hu : Valued.v (u : v.adicCompletion F) = 1) : absFin v (u : v.adicCompletion F) = 1 := by
  unfold absFin
  rw [dif_pos (HeightOneSpectrum.absNorm_ne_zero v), hu]
  simp

theorem localIntAux_localIsLocUnit_of_valued_one (u : (v.adicCompletion F)ˣ)
    (hu : Valued.v (u : v.adicCompletion F) = 1) : IsLocUnit v u := by
  let U : localIntAux_localUnitShell v := ⟨(u : v.adicCompletion F), hu⟩
  have hU : localIntAux_localUnitShell.unit U = u := by
    apply Units.ext
    rfl
  rw [← hU]
  exact localIntAux_localUnitShell_isLocUnit U

theorem localIntAux_unifLoc_zpow_valuation (j : ℤ) :
    Valued.v ((unifLoc v ^ j : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      WithZero.exp (-j) := by
  have hπval : Valued.v (unifLoc v : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    have hunif : HeightOneSpectrum.valuation F v (unif v) = WithZero.exp (-1 : ℤ) := by
      dsimp [unif]
      exact (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec
    change Valued.v (algebraMap F (v.adicCompletion F) (unif v)) = WithZero.exp (-1 : ℤ)
    change Valued.v ((unif v : F) : v.adicCompletion F) = WithZero.exp (-1 : ℤ)
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hunif
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hπval, ← WithZero.exp_zsmul]
  congr 1
  simp

theorem localIntAux_localSpherical_shell_value (L : FinLocalCover D H v) (τ : TameSplitting L)
    (T : TorusRep D H v) (B : TameTorusBasis T) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (s : ℂ) (f0 : L.L → T.V) (hf0 : IsSection L T s f0) (h1 : f0 1 = B.e 0)
    (hK : ∀ g, ∀ k ∈ τ.Kmax, f0 (g * k) = f0 g) (l : ℕ) (hl : 0 < l)
    (u : (v.adicCompletion F)ˣ) (huval : Valued.v (u : v.adicCompletion F) = 1) :
    f0 (L.w * L.n (Multiplicative.ofAdd
      (((unifLoc v ^ (-(l : ℤ)) * u : (v.adicCompletion F)ˣ) : v.adicCompletion F)))) =
      ((qv v : ℂ) ^ (-(l : ℂ) * (1 + 2 * s)) *
        localChi D v u ^ (-2 * (l : ℤ))) • B.e (2 * (l : ZMod 3)) := by
  let π : (v.adicCompletion F)ˣ := unifLoc v
  let Hunit : (v.adicCompletion F)ˣ := π ^ (-(l : ℤ)) * u
  let X : (v.adicCompletion F)ˣ := Hunit⁻¹
  let Y : (v.adicCompletion F)ˣ := -(X * X)
  let u0 : (v.adicCompletion F)ˣ := (-1) * u ^ (-2 : ℤ)
  have hπval : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    simpa [π] using localIntAux_unifLoc_zpow_valuation (v := v) (1 : ℤ)
  have hHval : Valued.v (Hunit : v.adicCompletion F) = WithZero.exp (l : ℤ) := by
    calc
      Valued.v (Hunit : v.adicCompletion F) =
          Valued.v ((π ^ (-(l : ℤ)) : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
            Valued.v (u : v.adicCompletion F) := by simp [Hunit]
      _ = WithZero.exp (l : ℤ) * 1 := by
        rw [localIntAux_unifLoc_zpow_valuation (v := v) (-(l : ℤ)), huval]
        simp
      _ = WithZero.exp (l : ℤ) := by simp
  have hXval : Valued.v (X : v.adicCompletion F) = WithZero.exp (-(l : ℤ)) := by
    calc
      _ = (Valued.v (Hunit : v.adicCompletion F))⁻¹ := by simp [X]
      _ = (WithZero.exp (l : ℤ))⁻¹ := by rw [hHval]
      _ = WithZero.exp (-(l : ℤ)) := by rw [← WithZero.exp_neg]
  have hXlt : Valued.v (X : v.adicCompletion F) < 1 := by
    rw [hXval, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hu0val : Valued.v (u0 : v.adicCompletion F) = 1 := by
    simp [u0, huval]
  have hu0Loc : IsLocUnit v u0 := localIntAux_localIsLocUnit_of_valued_one (v := v) u0 hu0val
  have hXinv : X = π ^ (l : ℤ) * u⁻¹ := by
    dsimp [X, Hunit]
    group
    exact mul_comm _ _
  have hXcoe : (X : v.adicCompletion F) =
      (π ^ (l : ℤ) : v.adicCompletion F) * (u⁻¹ : v.adicCompletion F) := by
    have h := congrArg (fun z : (v.adicCompletion F)ˣ => (z : v.adicCompletion F)) hXinv
    simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val] using h
  have hπsqU : (π ^ (l : ℤ) : (v.adicCompletion F)ˣ) ^ 2 =
      π ^ (2 * (l : ℤ)) := by
    calc
      (π ^ (l : ℤ) : (v.adicCompletion F)ˣ) ^ 2 =
          (π ^ (l : ℤ) : (v.adicCompletion F)ˣ) ^ (2 : ℤ) :=
        (zpow_natCast (π ^ (l : ℤ)) 2).symm
      _ = π ^ ((l : ℤ) * 2) := (zpow_mul π (l : ℤ) 2).symm
      _ = π ^ (2 * (l : ℤ)) := congrArg (fun n : ℤ => π ^ n) (by ring)
  have huInvSqU : (u⁻¹ : (v.adicCompletion F)ˣ) ^ 2 = u ^ (-2 : ℤ) := by
    rw [pow_two]
    group
  have hπsqK : ((π ^ (l : ℤ) : (v.adicCompletion F)ˣ) : v.adicCompletion F) ^ 2 =
      ((π ^ (2 * (l : ℤ)) : (v.adicCompletion F)ˣ) : v.adicCompletion F) := by
    have h := congrArg (fun z : (v.adicCompletion F)ˣ => (z : v.adicCompletion F)) hπsqU
    simpa only [Units.val_pow_eq_pow_val] using h
  have huInvSqK : ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ^ 2 =
      ((u ^ (-2 : ℤ) : (v.adicCompletion F)ˣ) : v.adicCompletion F) := by
    have h := congrArg (fun z : (v.adicCompletion F)ˣ => (z : v.adicCompletion F)) huInvSqU
    simpa only [Units.val_pow_eq_pow_val] using h
  have hY : Y = π ^ (2 * (l : ℤ)) * u0 := by
    dsimp [Y, u0]
    rw [hXinv]
    rw [neg_eq_neg_one_mul]
    calc
      _ = (-1 : (v.adicCompletion F)ˣ) *
            (π ^ (l : ℤ) * π ^ (l : ℤ)) * (u⁻¹ * u⁻¹) := by
        ac_rfl
      _ = (-1 : (v.adicCompletion F)ˣ) * (π ^ (2 * (l : ℤ))) *
            (u ^ (-2 : ℤ)) := by
        rw [← pow_two, hπsqU]
        rw [← pow_two, huInvSqU]
      _ = π ^ (2 * (l : ℤ)) * ((-1 : (v.adicCompletion F)ˣ) * u ^ (-2 : ℤ)) := by
        rw [mul_comm (-1 : (v.adicCompletion F)ˣ) (π ^ (2 * (l : ℤ)))]
        rw [mul_assoc]
  have hAbsY : absFin v (Y : v.adicCompletion F) =
      (qv v) ^ (-2 * (l : ℤ)) := by
    rw [hY]
    change absFin v (((π ^ (2 * (l : ℤ)) : (v.adicCompletion F)ˣ) * u0 :
      (v.adicCompletion F)ˣ) : v.adicCompletion F) = _
    calc
      _ = absFin v ((π ^ (2 * (l : ℤ)) : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
            absFin v (u0 : v.adicCompletion F) := absFin_mul v _ _
      _ = (qv v)⁻¹ ^ (2 * (l : ℤ)) * 1 := by
        rw [localIntAux_absFin_zpow, localIntAux_absFin_unifLoc, localIntAux_absFin_locUnit_eq_one (v := v) u0 hu0val]
      _ = (qv v) ^ (-2 * (l : ℤ)) := by
        rw [inv_zpow']
        have hexp : -(2 * (l : ℤ)) = -2 * (l : ℤ) := by ring
        rw [hexp]
        simp
  have hqpos : 0 < qv v := lt_trans zero_lt_one (qv_gt_one v)
  have hAbsYReal : absFin v (Y : v.adicCompletion F) =
      (qv v) ^ (((-2 * (l : ℤ)) : ℤ) : ℝ) := by
    rw [hAbsY]
    exact (Real.rpow_intCast (qv v) (-2 * (l : ℤ))).symm
  have hAbsYComplex : (absFin v (Y : v.adicCompletion F) : ℂ) =
      (qv v : ℂ) ^ ((-2 * (l : ℤ)) : ℂ) := by
    rw [hAbsYReal, Complex.ofReal_cpow hqpos.le]
    congr 1
    push_cast <;> rfl
  have ha : (qv v : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hqpos)
  have hlog : Complex.log (qv v : ℂ) = (Real.log (qv v) : ℂ) :=
    (Complex.ofReal_log hqpos.le).symm
  let a : ℂ := (-2 * (l : ℤ) : ℂ)
  let b : ℂ := (1 : ℂ) / 2 + s
  have him : (Complex.log (qv v : ℂ) * a).im = 0 := by
    simp [a, hlog]
  have hcpow1 : -Real.pi < (Complex.log (qv v : ℂ) * a).im := by
    rw [him]
    exact neg_lt_zero.mpr Real.pi_pos
  have hcpow2 : (Complex.log (qv v : ℂ) * a).im ≤ Real.pi := by
    rw [him]
    exact le_of_lt Real.pi_pos
  have hnormPow :
      ((absFin v (Y : v.adicCompletion F) : ℝ) : ℂ) ^ b =
        (qv v : ℂ) ^ (-(l : ℂ) * (1 + 2 * s)) := by
    rw [hAbsYComplex]
    have hmul : ((qv v : ℂ) ^ a) ^ b = (qv v : ℂ) ^ (a * b) :=
      (Complex.cpow_mul b hcpow1 hcpow2).symm
    rw [hmul]
    have hexp : a * b = -(l : ℂ) * (1 + 2 * s) := by
      have hcast : ((l : ℤ) : ℂ) = (l : ℂ) := by norm_cast
      dsimp [a, b]
      rw [hcast]
      ring_nf
    rw [hexp]
  have huInvLoc : IsLocUnit v (u⁻¹) := by
    have hval : Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
      simp [huval]
    exact localIntAux_localIsLocUnit_of_valued_one (v := v) (u⁻¹) hval
  let m : (v.adicCompletion F)ˣ := -1
  have hmval : Valued.v (m : v.adicCompletion F) = 1 := by simp [m]
  have hmLoc : IsLocUnit v m := localIntAux_localIsLocUnit_of_valued_one (v := v) m hmval
  have huInvSqLoc : IsLocUnit v (u ^ (-2 : ℤ)) := by
    have hval : Valued.v ((u ^ (-2 : ℤ) : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
      simp [huval]
    exact localIntAux_localIsLocUnit_of_valued_one (v := v) (u ^ (-2 : ℤ)) hval
  have hBasic := localChi_basic (D := D) (v := v) hv
  let χu : ℂ := localChi D v u
  have hχne : χu ≠ 0 := by
    have h6 := hBasic.2.2.2.1 u (localIntAux_localIsLocUnit_of_valued_one (v := v) u huval)
    intro hz
    have hz' : localChi D v u = 0 := by simpa [χu] using hz
    rw [hz'] at h6
    norm_num at h6
  have hχ6 : χu ^ (6 : ℤ) = 1 := by
    have h6 := hBasic.2.2.2.1 u (localIntAux_localIsLocUnit_of_valued_one (v := v) u huval)
    simpa [χu] using h6
  have hminusχ : localChi D v m = 1 := by
    have hminus := hBasic.2.1
    simpa [m] using hminus
  have hmulUInv := hBasic.2.2.1 u u⁻¹
    (localIntAux_localIsLocUnit_of_valued_one (v := v) u huval) huInvLoc
  have hmulUInv' : χu * localChi D v (u⁻¹) = 1 := by
    calc
      _ = localChi D v (u * u⁻¹) := hmulUInv.symm
      _ = localChi D v 1 := by rw [mul_inv_cancel]
      _ = 1 := hBasic.1
  have hInvχ : localChi D v (u⁻¹) = χu⁻¹ := by
    have hcomm : localChi D v (u⁻¹) * χu = 1 := by simpa [mul_comm] using hmulUInv'
    exact eq_inv_of_mul_eq_one_left hcomm
  have hmulInvSq := hBasic.2.2.1 (u⁻¹) (u⁻¹) huInvLoc huInvLoc
  have huInvSq : u⁻¹ * u⁻¹ = u ^ (-2 : ℤ) := by group
  have hchiInvSq : localChi D v (u ^ (-2 : ℤ)) = localChi D v (u⁻¹) * localChi D v (u⁻¹) := by
    rw [← huInvSq]
    exact hmulInvSq
  have hInvSqχ : χu⁻¹ * χu⁻¹ = χu ^ (-2 : ℤ) := by group
  have hmul0 := hBasic.2.2.1 m (u ^ (-2 : ℤ)) hmLoc huInvSqLoc
  have hu0χ : localChi D v u0 = χu ^ (-2 : ℤ) := by
    calc
      localChi D v u0 = localChi D v (m * (u ^ (-2 : ℤ))) := by simp [u0, m]
      _ = localChi D v m * localChi D v (u ^ (-2 : ℤ)) := hmul0
      _ = 1 * (localChi D v (u⁻¹) * localChi D v (u⁻¹)) := by rw [hminusχ, hchiInvSq]
      _ = χu ^ (-2 : ℤ) := by rw [hInvχ]; simpa using hInvSqχ
  have hchiPower : localChi D v u0 ^ (4 * (l : ℤ)) = χu ^ (-2 * (l : ℤ)) := by
    rw [hu0χ]
    calc
      (χu ^ (-2 : ℤ)) ^ (4 * (l : ℤ)) = χu ^ ((-2 : ℤ) * (4 * (l : ℤ))) :=
        (zpow_mul χu (-2 : ℤ) (4 * (l : ℤ))).symm
      _ = χu ^ ((-2 : ℤ) * (l : ℤ) + 6 * (-(l : ℤ))) :=
        congrArg (fun n : ℤ => χu ^ n) (by ring)
      _ = χu ^ ((-2 : ℤ) * (l : ℤ)) * χu ^ (6 * (-(l : ℤ))) := by
        rw [zpow_add₀ hχne]
      _ = χu ^ ((-2 : ℤ) * (l : ℤ)) := by
        have hsix : χu ^ (6 * (-(l : ℤ))) = 1 := by
          calc
            χu ^ (6 * (-(l : ℤ))) = (χu ^ (6 : ℤ)) ^ (-(l : ℤ)) := zpow_mul χu 6 (-(l : ℤ))
            _ = 1 := by rw [hχ6]; simp
        rw [hsix]
        simp
  have hAction : T.σa Y (B.e 0) =
      localChi D v u0 ^ (4 * (l : ℤ)) • B.e (2 * (l : ZMod 3)) := by
    rw [hY]
    have hAct := B.act (2 * (l : ℤ)) u0 hu0Loc 0
    simp at hAct
    have hExp : (2 : ℤ) * (2 * (l : ℤ)) = 4 * (l : ℤ) := by ring
    rw [hExp] at hAct
    simpa [π, mul_assoc] using hAct
  have hcov := hf0.1 (X : v.adicCompletion F) Y 1
  simp only [mul_one] at hcov
  rw [h1] at hcov
  have hremove : f0 (L.n (Multiplicative.ofAdd (X : v.adicCompletion F)) *
      L.a Y * L.nbar (Multiplicative.ofAdd (X : v.adicCompletion F))) =
      f0 (L.n (Multiplicative.ofAdd (X : v.adicCompletion F)) * L.a Y) := by
    apply hK
    exact τ.nbar_mem _ hXlt
  have hvalue : f0 (L.w * L.n (Multiplicative.ofAdd (Hunit : v.adicCompletion F))) =
      ((absFin v Y : ℝ) : ℂ) ^ ((1 : ℂ) / 2 + s) • T.σa Y (B.e 0) := by
    calc
      _ = f0 (L.n (Multiplicative.ofAdd (X : v.adicCompletion F)) * L.a Y *
            L.nbar (Multiplicative.ofAdd (X : v.adicCompletion F))) := by
        rw [L.lift_wn Hunit]
      _ = f0 (L.n (Multiplicative.ofAdd (X : v.adicCompletion F)) * L.a Y) := hremove
      _ = ((absFin v Y : ℝ) : ℂ) ^ ((1 : ℂ) / 2 + s) • T.σa Y (B.e 0) := hcov
  calc
    _ = ((absFin v Y : ℝ) : ℂ) ^ ((1 : ℂ) / 2 + s) •
          (localChi D v u0 ^ (4 * (l : ℤ)) • B.e (2 * (l : ZMod 3))) := by rw [hvalue, hAction]
    _ = ((qv v : ℂ) ^ (-(l : ℂ) * (1 + 2 * s)) *
          localChi D v u ^ (-2 * (l : ℤ))) • B.e (2 * (l : ZMod 3)) := by
      rw [smul_smul, hnormPow, hchiPower]


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
