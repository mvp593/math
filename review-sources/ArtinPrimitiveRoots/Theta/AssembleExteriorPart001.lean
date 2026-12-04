import Mathlib.LinearAlgebra.Basis.Basic
import ArtinPrimitiveRoots.A1.ThetaInterface
import ArtinPrimitiveRoots.Spec.Interface
import ArtinPrimitiveRoots.A2.Proofs.«A2-BRIDGES».FINITE_CHAR
import ArtinPrimitiveRoots.Theta.Shared

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1
open Module

variable {F : Type} [Field F] [NumberField F]

local instance thetaExterior_residue_maximal (v : FinPlace F) : v.asIdeal.IsMaximal := v.isMaximal
local instance thetaExterior_residue_field (v : FinPlace F) : Field (𝓞 F ⧸ v.asIdeal) :=
  Ideal.Quotient.field v.asIdeal

/-! ## P-ASSEMBLE -/

section Assemble

open MeasureTheory Filter Topology

variable {D : FieldData F} {CE : ℕ} {condη : Ideal (𝓞 F)} {S : SData F CE condη}
  {H : HilbertData F} {A : AddCharData F}

theorem assembleAux_unitPart_isLocUnit (v : FinPlace F) (x : (v.adicCompletion F)ˣ) :
    IsLocUnit v (unitPart v x) := by
  have hx0 : Valued.v (x : v.adicCompletion F) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr x.ne_zero
  have hxv : Valued.v (x : v.adicCompletion F) = WithZero.exp (-ordv v x) := by
    rw [← WithZero.exp_log hx0]
    simp [ordv, WithZero.toAdd_unzero_eq_log hx0]
  have hπ : Valued.v (unifLoc v : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    change Valued.v ((unif v : F) : v.adicCompletion F) = WithZero.exp (-1 : ℤ)
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact (v.valuation_exists_uniformizer F).choose_spec
  have hval : Valued.v (unitPart v x : v.adicCompletion F) = 1 := by
    simp only [unitPart, Units.val_mul, Units.val_zpow_eq_zpow_val]
    change Valued.v ((x : v.adicCompletion F) *
      (unifLoc v : v.adicCompletion F) ^ (-ordv v x)) = 1
    rw [map_mul, map_zpow₀, hxv, hπ]
    rw [← WithZero.exp_zsmul, ← WithZero.exp_add]
    congr 1
    simp
  constructor
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    rw [hval]
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    have hval' : Valued.v (((unitPart v x)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
      simp [hval]
    rw [hval']

lemma assembleAux_thetaExterior_count_spanSingleton_div (v : FinPlace F) (x y : F)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x / y)) =
      FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) x) -
        FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) y) := by
  rw [← FractionalIdeal.spanSingleton_div_spanSingleton, div_eq_mul_inv,
    FractionalIdeal.count_mul F v
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx)
      (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy)),
    FractionalIdeal.count_inv]
  ring

lemma assembleAux_thetaExterior_count_spanSingleton_integral (v : FinPlace F)
    (r : 𝓞 F) (hr : r ≠ 0) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F))
          (algebraMap (𝓞 F) F r)) = -WithZero.log (v.intValuation r) := by
  have hspan : (Ideal.span {r} : Ideal (𝓞 F)) ≠ 0 := by
    simpa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hr
  rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe F v hspan,
    v.intValuation_if_neg hr, WithZero.log_exp]
  ring

lemma assembleAux_thetaExterior_count_spanSingleton (v : FinPlace F) (z : F) (hz : z ≠ 0) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z) =
      -WithZero.log (HeightOneSpectrum.valuation F v z) := by
  obtain ⟨n, d, hnd⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (𝓞 F)) z
  have hn : n ≠ 0 := by
    intro hn
    apply hz
    rw [← hnd, IsFractionRing.mk'_eq_div, hn, map_zero, zero_div]
  have hd : (d : 𝓞 F) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hmapn : (algebraMap (𝓞 F) F n) ≠ 0 := by
    intro h
    exact hn ((IsFractionRing.injective (𝓞 F) F) (by simpa using h))
  have hmapd : (algebraMap (𝓞 F) F (d : 𝓞 F)) ≠ 0 := by
    intro h
    exact hd ((IsFractionRing.injective (𝓞 F) F) (by simpa using h))
  have hval : HeightOneSpectrum.valuation F v z =
      v.intValuation n / v.intValuation (d : 𝓞 F) := by
    rw [← hnd]
    exact v.valuation_of_mk'
  rw [hval, ← hnd, IsFractionRing.mk'_eq_div,
    assembleAux_thetaExterior_count_spanSingleton_div v (algebraMap (𝓞 F) F n)
      (algebraMap (𝓞 F) F (d : 𝓞 F)) hmapn hmapd,
    assembleAux_thetaExterior_count_spanSingleton_integral v n hn,
    assembleAux_thetaExterior_count_spanSingleton_integral v (d : 𝓞 F) hd,
    WithZero.log_div (v.intValuation_ne_zero n hn)
      (v.intValuation_ne_zero (d : 𝓞 F) hd)]
  ring

lemma assembleAux_thetaExterior_count_principal_eq_ordv (v : FinPlace F) (a : Fˣ) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) =
      ordv v (toLoc v a) := by
  have hval : HeightOneSpectrum.valuation F v (a : F) =
      WithZero.exp (-ordv v (toLoc v a)) := by
    have hx0 : Valued.v (toLoc v a : v.adicCompletion F) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (Units.ne_zero (toLoc v a))
    have hxv : Valued.v (toLoc v a : v.adicCompletion F) =
        WithZero.exp (-ordv v (toLoc v a)) := by
      rw [← WithZero.exp_log hx0]
      simp [ordv, WithZero.toAdd_unzero_eq_log hx0]
    have hcoe : (toLoc v a : v.adicCompletion F) =
        algebraMap F (v.adicCompletion F) (a : F) := rfl
    rw [hcoe] at hxv
    have hxv' : Valued.v ((a : F) : v.adicCompletion F) =
        WithZero.exp (-ordv v (toLoc v a)) := by
      change Valued.v (algebraMap F (v.adicCompletion F) (a : F)) = _
      exact hxv
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hxv'
    exact hxv'
  rw [assembleAux_thetaExterior_count_spanSingleton v (a : F) (Units.ne_zero a), hval]
  simp

lemma assembleAux_thetaExterior_cubeFactorsExterior (𝔄 c n : Ideal (𝓞 F))
    (h𝔄 : S.IsExterior 𝔄) (hfactor : 𝔄 = c * n ^ 3) :
    S.IsExterior c ∧ S.IsExterior n := by
  have hc0 : c ≠ ⊥ := by
    intro hc
    apply h𝔄.1
    rw [hfactor, hc]
    simp
  have hn0 : n ≠ ⊥ := by
    intro hn
    apply h𝔄.1
    rw [hfactor, hn]
    simp
  have hnPow : n ^ 3 ≤ n := by
    rw [pow_succ]
    exact Ideal.mul_le_right (I := n ^ 2) (J := n)
  constructor
  · refine ⟨hc0, ?_⟩
    intro v hvS hcv
    apply h𝔄.2 v hvS
    rw [hfactor]
    exact le_trans (Ideal.mul_le_left (I := c) (J := n ^ 3)) hcv
  · refine ⟨hn0, ?_⟩
    intro v hvS hnv
    apply h𝔄.2 v hvS
    rw [hfactor]
    calc
      c * n ^ 3 ≤ n ^ 3 := Ideal.mul_le_right (I := c) (J := n ^ 3)
      _ ≤ n := hnPow
      _ ≤ v.asIdeal := hnv

lemma assembleAux_thetaExterior_count_spanSingleton_mul (v : FinPlace F) (x y : F)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x * y)) =
      FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) x) +
      FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) y) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul F v
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx)
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy)]

lemma assembleAux_thetaExterior_gen_mul_cube
    (c n : Ideal (𝓞 F)) (cg ng : Fˣ)
    (hA : S.IsExterior (c * n ^ 3))
    (hcg : S.IsGen (cg : F) c) (hng : S.IsGen (ng : F) n) :
    S.IsGen ((cg * ng ^ 3 : Fˣ) : F) (c * n ^ 3) := by
  refine ⟨hA, Units.ne_zero _, ?_⟩
  intro v hv
  have hgenProd : FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F))
          ((cg * ng ^ 3 : Fˣ) : F)) =
        FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (cg : F)) +
          3 * FractionalIdeal.count F v
            (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (ng : F)) := by
      calc
        FractionalIdeal.count F v
            (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F))
              ((cg * ng ^ 3 : Fˣ) : F)) =
          FractionalIdeal.count F v
            (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (cg : F)) +
              FractionalIdeal.count F v
                (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) ((ng : F) ^ 3)) := by
          simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using
            assembleAux_thetaExterior_count_spanSingleton_mul v (cg : F) ((ng : F) ^ 3)
              (Units.ne_zero cg) (pow_ne_zero 3 (Units.ne_zero ng))
        _ = FractionalIdeal.count F v
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (cg : F)) +
              3 * FractionalIdeal.count F v
                (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (ng : F)) := by
          rw [← FractionalIdeal.spanSingleton_pow, FractionalIdeal.count_pow]
          ring
  have hidealProd : FractionalIdeal.count F v
        ((c * n ^ 3 : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
        FractionalIdeal.count F v (c : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) +
          3 * FractionalIdeal.count F v (n : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
      rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_pow,
        FractionalIdeal.count_mul F v
          (FractionalIdeal.coeIdeal_ne_zero.mpr hcg.1.1)
          (pow_ne_zero 3 (FractionalIdeal.coeIdeal_ne_zero.mpr hng.1.1)),
        FractionalIdeal.count_pow]
      ring
  calc
      FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F))
            ((cg * ng ^ 3 : Fˣ) : F)) =
        FractionalIdeal.count F v (c : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) +
          3 * FractionalIdeal.count F v (n : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
          rw [hgenProd, hcg.2.2 v hv, hng.2.2 v hv]
    _ = FractionalIdeal.count F v
          ((c * n ^ 3 : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :=
          hidealProd.symm


end Assemble

end ArtinPrimitiveRoots.A1.Theta
