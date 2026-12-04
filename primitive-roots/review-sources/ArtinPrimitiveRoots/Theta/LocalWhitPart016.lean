import ArtinPrimitiveRoots.Theta.LocalWhitPart015

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1
open ArtinPrimitiveRoots.Proofs.TH_WHITTAKER

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-WHIT -/

section LocalWhit

open MeasureTheory Filter MonoidWithZeroHom

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

theorem localWhitAux_localCoeff_innerFourier (L : FinLocalCover D H v)
    (T : TorusRep D H v) (A : AddCharData F) (μ : LocHaar v) (s : ℂ)
    (φ : v.adicCompletion F → T.V) (hφ : IsLocallyConstant φ) (hφc : HasCompactSupport φ)
    (z : T.V) (hhat : ∀ y,
      ∫ t, A.ψ v (-((y : v.adicCompletion F) * t)) • φ t ∂μ.μ =
        (v.adicCompletionIntegers F : Set (v.adicCompletion F)).indicator (fun _ => z) y)
    (N : ℕ) (hSupport : tsupport φ ⊆ ball v (-(N : ℤ))) (x : v.adicCompletion F) :
    ∫ y in ball v (-(N : ℤ)), A.ψ v (-y) •
        bigCell L T s φ (L.nbar (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd y)) ∂μ.μ =
      if hx : x ≠ 0 then
        if hu : (((Units.mk0 x hx)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈
            ball v (-(N : ℤ)) then
          ((absFin v (Units.mk0 x hx) : ℂ) ^ (-1 - 2 * s)) •
            T.σa (-((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹))
              (A.ψ v (((Units.mk0 x hx)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) • z)
        else 0
      else 0 := by
  classical
  let K := v.adicCompletion F
  let B : Set K := ball v (-(N : ℤ))
  letI : CompleteSpace T.V := inferInstance
  have hBmeas : MeasurableSet B :=
    (localWhitAux_localCoeff_adicCompletion_ball_compact v N).isClosed.measurableSet
  by_cases hx : x ≠ 0
  · let u : Kˣ := Units.mk0 x hx
    let ui : K := ↑u⁻¹
    let ua : Kˣ := -(u⁻¹ * u⁻¹)
    let w : ℂ := (absFin v u : ℂ) ^ (-1 - 2 * s)
    have hshiftInt : Integrable (fun y : K => A.ψ v (-y) • φ (ui + y)) μ.μ :=
      localWhitAux_localCoeff_shiftedKernel_integrable T A μ φ hφ hφc ui
    have hshiftIntB : Integrable (fun y : K => A.ψ v (-y) • φ (ui + y))
        (μ.μ.restrict B) := hshiftInt.mono_measure Measure.restrict_le_self
    have hMap :
        ∫ y in B, A.ψ v (-y) • T.σa ua (φ (ui + y)) ∂μ.μ =
          T.σa ua (∫ y in B, A.ψ v (-y) • φ (ui + y) ∂μ.μ) := by
      calc
        _ = ∫ y in B, (T.σa ua).toContinuousLinearMap
            (A.ψ v (-y) • φ (ui + y)) ∂μ.μ := by
          apply MeasureTheory.setIntegral_congr_fun hBmeas
          intro y hy
          change A.ψ v (-y) • T.σa ua (φ (ui + y)) =
            T.σa ua (A.ψ v (-y) • φ (ui + y))
          rw [map_smul]
        _ = (T.σa ua).toContinuousLinearMap
            (∫ y in B, A.ψ v (-y) • φ (ui + y) ∂μ.μ) :=
          (T.σa ua).toContinuousLinearMap.integral_comp_comm hshiftIntB
        _ = _ := rfl
    have hshifted := localWhitAux_localCoeff_shiftedFourierIntegral T A μ φ z hhat N hSupport ui
    have hformula :
        ∫ y in B, A.ψ v (-y) • bigCell L T s φ
          (L.nbar (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd y)) ∂μ.μ =
          if ui ∈ B then w • T.σa ua (A.ψ v ui • z) else 0 := by
      calc
        _ = ∫ y in B, A.ψ v (-y) •
            (w • T.σa ua (φ (ui + y))) ∂μ.μ := by
          apply MeasureTheory.setIntegral_congr_fun hBmeas
          intro y hy
          change A.ψ v (-y) • bigCell L T s φ
              (L.nbar (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd y)) =
            A.ψ v (-y) • (w • T.σa ua (φ (ui + y)))
          rw [localWhitAux_localCoeff_bigCell_nbar_mul_n L T s φ x y hx]
        _ = w • ∫ y in B, A.ψ v (-y) • T.σa ua (φ (ui + y)) ∂μ.μ := by
          calc
            _ = ∫ y in B, w • (A.ψ v (-y) • T.σa ua (φ (ui + y))) ∂μ.μ := by
              apply MeasureTheory.setIntegral_congr_fun hBmeas
              intro y hy
              change A.ψ v (-y) • (w • T.σa ua (φ (ui + y))) =
                w • (A.ψ v (-y) • T.σa ua (φ (ui + y)))
              calc
                _ = (A.ψ v (-y) * w) • T.σa ua (φ (ui + y)) := smul_smul _ _ _
                _ = (w * A.ψ v (-y)) • T.σa ua (φ (ui + y)) := by rw [mul_comm]
                _ = _ := (smul_smul _ _ _).symm
            _ = _ := by rw [integral_smul]
        _ = w • T.σa ua (∫ y in B, A.ψ v (-y) • φ (ui + y) ∂μ.μ) := by rw [hMap]
        _ = if ui ∈ B then w • T.σa ua (A.ψ v ui • z) else 0 := by
          rw [hshifted]
          by_cases hu : ui ∈ B
          · have hu' : ui ∈ ball v (-(N : ℤ)) := by simpa [B] using hu
            rw [if_pos hu', map_smul, smul_smul]
            rw [if_pos hu]
          · have hu' : ui ∉ ball v (-(N : ℤ)) := by simpa [B] using hu
            rw [if_neg hu', if_neg hu]
            simp only [map_zero, smul_zero]
    rw [dif_pos hx]
    simpa [B, u, ui, ua, w] using hformula
  · have hx0 : x = 0 := by simpa using hx
    subst x
    have hgrp (y : K) :
        L.nbar (Multiplicative.ofAdd (0 : K)) * L.n (Multiplicative.ofAdd y) =
          L.n (Multiplicative.ofAdd y) := by simp
    have hBorel (y : K) : bigCell L T s φ (L.n (Multiplicative.ofAdd y)) = 0 := by
      have h := bigCell_borel L T s φ y 1 (1 : Kˣ)
      rw [map_one L.z, L.a_one] at h
      simpa using h
    have hzero : ∀ y ∈ B, bigCell L T s φ
        (L.nbar (Multiplicative.ofAdd (0 : K)) * L.n (Multiplicative.ofAdd y)) = 0 := by
      intro y hy
      rw [hgrp y, hBorel y]
    have hInt : ∫ y in B, A.ψ v (-y) • bigCell L T s φ
        (L.nbar (Multiplicative.ofAdd (0 : K)) * L.n (Multiplicative.ofAdd y)) ∂μ.μ = 0 := by
      have hEq : Set.EqOn (fun y : K => A.ψ v (-y) • bigCell L T s φ
          (L.nbar (Multiplicative.ofAdd (0 : K)) * L.n (Multiplicative.ofAdd y)))
          (fun _ => (0 : T.V)) B := by
        intro y hy
        change A.ψ v (-y) • bigCell L T s φ
          (L.nbar (Multiplicative.ofAdd (0 : K)) * L.n (Multiplicative.ofAdd y)) = 0
        calc
          _ = A.ψ v (-y) • (0 : T.V) := by rw [hzero y hy]
          _ = 0 := smul_zero _
      calc
        _ = ∫ y in B, (fun _ : K => (0 : T.V)) y ∂μ.μ := by
          exact MeasureTheory.setIntegral_congr_fun hBmeas hEq
        _ = 0 := by simp
    simpa [hx] using hInt

open ArtinPrimitiveRoots.Proofs.th_lcoeff_sol in
theorem localWhitAux_inverse_kernel_integral (T : TorusRep D H v) (B : TameTorusBasis T)
    (A : AddCharData F) (μ : LocHaar v) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (hd : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal) (s : ℂ) (hs : 0 < s.re)
    (N : ℕ) (hN : 1 ≤ N) (k : ZMod 3) :
    (∫ x, inverseKernel T B A s N k x ∂μ.μ) =
      tauDiag v s k • B.e (-k) +
        ((qv v : ℂ) ^ (2 * s - 1) * ((qv v : ℂ) ^ ((1 : ℂ) / 2) *
          gaussLoc D A v (2 * ((k.val : ℤ) - 1)))) • B.e (k + 1) := by
  classical
  let q : ℂ := qv v
  let m : ℕ := (-k).val
  let ρ : ℂ := q ^ (-6 * s)
  let c : ℂ := (1 - q⁻¹) * q ^ (-2 * (m : ℂ) * s)
  let scalar : ℕ → ℂ := fun n =>
    if (((n : ℤ) + (k.val : ℤ) : ℤ) : ZMod 3) = 0 then
      (1 - q⁻¹) * q ^ (-2 * (n : ℂ) * s) else 0
  let geom : ℕ → ℂ := fun r => c * ρ ^ r
  have hqpos : 0 < qv v := lt_trans zero_lt_one (qv_gt_one v)
  have hqne : q ≠ 0 := by
    dsimp [q]
    exact_mod_cast hqpos.ne'
  have hρ : ‖ρ‖ < 1 := by
    dsimp [ρ, q]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hqpos]
    apply Real.rpow_lt_one_of_one_lt_of_neg (qv_gt_one v)
    simpa using (show (-6 : ℝ) * s.re < 0 by linarith)
  have hprogression (r : ℕ) : scalar (m + 3 * r) = geom r := by
    have hncast : ((m + 3 * r : ℕ) : ZMod 3) = -k :=
      (ZMod.natCast_eq_iff 3 (m + 3 * r) (-k)).mpr ⟨r, rfl⟩
    have hres : ((((m + 3 * r : ℕ) : ℤ) + (k.val : ℤ) : ℤ) : ZMod 3) = 0 := by
      rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast,
        hncast, ZMod.natCast_zmod_val, neg_add_cancel]
    simp only [scalar, if_pos hres, geom, c, ρ]
    rw [← Complex.cpow_mul_nat]
    have hp : q ^ (-2 * ((m + 3 * r : ℕ) : ℂ) * s) =
        q ^ (-2 * (m : ℂ) * s) * q ^ (-6 * s * (r : ℂ)) := by
      rw [← Complex.cpow_add _ _ hqne]
      congr 1
      push_cast
      ring
    rw [hp]
    exact (mul_assoc _ _ _).symm
  have hscalar : HasSum scalar (tauDiag v s k) := by
    have hg : HasSum geom (c * (1 - ρ)⁻¹) :=
      (hasSum_geometric_of_norm_lt_one hρ).mul_left c
    have hi : Function.Injective (fun r : Function.support geom => m + 3 * r.val) := by
      intro a b h
      apply Subtype.ext
      dsimp only at h
      omega
    have hf : Function.support scalar ⊆
        Set.range (fun r : Function.support geom => m + 3 * r.val) := by
      intro n hn
      have hres : (((n : ℤ) + (k.val : ℤ) : ℤ) : ZMod 3) = 0 := by
        by_contra h
        apply hn
        dsimp only [scalar]
        rw [if_neg h]
      have hncast : (n : ZMod 3) = -k := by
        simpa only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val,
          add_eq_zero_iff_eq_neg] using hres
      obtain ⟨r, hr⟩ := (ZMod.natCast_eq_iff 3 n (-k)).mp hncast
      have hrmem : r ∈ Function.support geom := by
        change geom r ≠ 0
        rw [← hprogression r, ← hr]
        exact hn
      exact ⟨⟨r, hrmem⟩, hr.symm⟩
    have hbij := hasSum_iff_hasSum_of_ne_zero_bij (a := tauDiag v s k)
      (fun r : Function.support geom => m + 3 * r.val) hi hf
      (fun r => hprogression r.val)
    apply hbij.mpr
    simpa only [geom, c, ρ, m, q, tauDiag, div_eq_mul_inv] using hg
  let term : ℕ → T.V := fun n =>
    ∫ x in inverseValShell v (-(N : ℤ) + (n : ℤ)),
      inverseKernel T B A s N k x ∂μ.μ
  have htailTerm (n : ℕ) : term (n + N) = scalar n • B.e (-k) := by
    dsimp only [term]
    rw [show -(N : ℤ) + ((n + N : ℕ) : ℤ) = (n : ℤ) by omega,
      inverse_kernel_shell_integral T B A μ hv hd]
    rw [if_pos (by omega : -(N : ℤ) ≤ (n : ℤ)),
      if_pos (by omega : (0 : ℤ) ≤ (n : ℤ))]
    by_cases hres : (((n : ℤ) + (k.val : ℤ) : ℤ) : ZMod 3) = 0
    · have hncast : (n : ZMod 3) = -k := by
        simpa only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val,
          add_eq_zero_iff_eq_neg] using hres
      have hidx : k + 2 * ((n : ℤ) : ZMod 3) = -k := by
        rw [Int.cast_natCast, hncast]
        ring
      dsimp only [scalar]
      rw [if_pos hres, if_pos hres]
      rw [hidx]
      simp only [Int.cast_natCast]
      exact congrArg (fun z : ℂ => z • B.e (-k)) (mul_comm _ _)
    · dsimp only [scalar]
      rw [if_neg hres, if_neg hres]
      simp only [mul_zero, zero_smul]
  have htail : HasSum (fun n => term (n + N)) (tauDiag v s k • B.e (-k)) := by
    simpa only [htailTerm] using hscalar.smul_const (B.e (-k))
  let G : ℂ := q ^ (2 * s) *
    (q ^ (-(1 / 2 : ℂ)) * gaussLoc D A v (2 * ((k.val : ℤ) - 1)))
  have hprefix : (∑ n ∈ Finset.range N, term n) = G • B.e (k + 1) := by
    have hsingle : (∑ n ∈ Finset.range N, term n) = term (N - 1) := by
      apply Finset.sum_eq_single (N - 1)
      · intro n hn hne
        have hnlt := Finset.mem_range.mp hn
        have hnl : -(N : ℤ) ≤ -(N : ℤ) + (n : ℤ) := by omega
        have hneg : ¬ (0 : ℤ) ≤ -(N : ℤ) + (n : ℤ) := by omega
        have hnot : -(N : ℤ) + (n : ℤ) ≠ -1 := by omega
        dsimp only [term]
        rw [inverse_kernel_shell_integral T B A μ hv hd,
          if_pos hnl, if_neg hneg, if_neg hnot]
        simp only [mul_zero, zero_smul]
      · intro hn
        exact False.elim (hn (Finset.mem_range.mpr (by omega)))
    rw [hsingle]
    dsimp only [term]
    rw [show -(N : ℤ) + ((N - 1 : ℕ) : ℤ) = -1 by omega,
      inverse_kernel_shell_integral T B A μ hv hd]
    have hcut : -(N : ℤ) ≤ -1 := by omega
    have hidx : k + 2 * (-1 : ZMod 3) = k + 1 := by
      rw [show 2 * (-1 : ZMod 3) = 1 by decide]
    simp only [if_pos hcut, show ¬ (0 : ℤ) ≤ -1 by omega, if_false, if_true,
      Int.cast_neg, Int.cast_one, hidx]
    change (q ^ (-2 * (-1 : ℂ) * s) *
      (q ^ (-(1 / 2 : ℂ)) * gaussLoc D A v (2 * ((k.val : ℤ) - 1)))) • _ = _
    rw [show -2 * (-1 : ℂ) * s = 2 * s by ring]
  have hsum : HasSum term (tauDiag v s k • B.e (-k) + G • B.e (k + 1)) := by
    simpa only [hprefix] using (hasSum_nat_add_iff N).mp htail
  have hGauss : G = q ^ (2 * s - 1) *
      (q ^ ((1 : ℂ) / 2) * gaussLoc D A v (2 * ((k.val : ℤ) - 1))) := by
    dsimp [G]
    rw [← mul_assoc, ← mul_assoc, ← Complex.cpow_add _ _ hqne,
      ← Complex.cpow_add _ _ hqne]
    congr 2
    ring
  have hintegral := inverse_kernel_hasSum T B A μ hv s hs N k
  have heq := hintegral.unique hsum
  simpa only [hGauss, q] using heq


end LocalWhit

end ArtinPrimitiveRoots.A1.Theta
