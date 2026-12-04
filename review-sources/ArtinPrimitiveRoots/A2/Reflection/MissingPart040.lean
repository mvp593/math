import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic040At0024
import ArtinPrimitiveRoots.A2.Reflection.MissingPart039
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic040At0044
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic040At0157
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic040At0181

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Filter Topology Asymptotics
open scoped Classical FourierTransform Pointwise
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section Reflection
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

attribute [local instance] rfResidueMaximal rfResidueField
variable {R}
variable (R)
theorem reflectionAux_rf_generator_valuation_other (v w : FinPlace F)
    (hv : v ∉ S.Sf) (hw : w ∉ S.Sf) (hvw : v ≠ w)
    (p : Fˣ) (hp : S.IsGen (p : F) w.asIdeal) :
    HeightOneSpectrum.valuation F v (p : F) = 1 := by
  have hcount : FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (p : F)) = 0 := by
    calc
      _ = FractionalIdeal.count F v
          (w.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := hp.2.2 v hv
      _ = 0 := FractionalIdeal.count_maximal_coprime F v hvw.symm
  have hlog : WithZero.log (HeightOneSpectrum.valuation F v (p : F)) = 0 := by
    have h := reflectionAux_rfpair_sol_count_spanSingleton_eq_neg_log_valuation v (p : F) p.ne_zero
    rw [hcount] at h
    simpa only [neg_eq_zero] using h.symm
  have hne : HeightOneSpectrum.valuation F v (p : F) ≠ 0 :=
    (v.valuation F).ne_zero_iff.mpr p.ne_zero
  calc
    HeightOneSpectrum.valuation F v (p : F) =
        WithZero.exp (WithZero.log (HeightOneSpectrum.valuation F v (p : F))) :=
      (WithZero.exp_log hne).symm
    _ = 1 := by simp [hlog]

theorem reflectionAux_rf_prime_pairing_identity (v w : FinPlace F)
    (hv : v ∉ S.Sf) (hw : w ∉ S.Sf) (hvw : v ≠ w) :
    chi D v (primeGen R w : F) * chi D w (primeGen R v : F) ^ (-4 : ℤ) =
      chi D v (primeGen R w : F) ^ 3 := by
  have hpv : S.IsGen (primeGen R v : F) v.asIdeal ∧ Bd.Allowed (primeGen R v) := by
    simpa [primeGen, hv, R.exterior.prime_val v hv] using
      (bc.gen_spec (R.exterior.prime v hv))
  have hpw : S.IsGen (primeGen R w : F) w.asIdeal ∧ Bd.Allowed (primeGen R w) := by
    simpa [primeGen, hw, R.exterior.prime_val w hw] using
      (bc.gen_spec (R.exterior.prime w hw))
  have hrec := sextic_reciprocity D S H Bd v w hv hw hvw
    (primeGen R v) (primeGen R w) hpv hpw
  let z := chi D v (primeGen R w : F)
  have hval : HeightOneSpectrum.valuation F v (primeGen R w : F) = 1 :=
    reflectionAux_rf_generator_valuation_other v w hv hw hvw (primeGen R w) hpw.1
  have hzres : residue v (primeGen R w : F) ≠ 0 := by
    exact ((a2_bridge_SYMBOL D S).residue_ne_zero v _ (by rw [hval])).mpr hval
  have hz6 : z ^ (6 : ℕ) = 1 := by
    exact (a2_bridge_SYMBOL D S).chi_six v _ hzres
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz6
    norm_num at hz6
  have hz6z : z ^ (6 : ℤ) = 1 := by simpa using hz6
  have hneg : z ^ (-3 : ℤ) = z ^ (3 : ℤ) := by
    have h := zpow_add₀ hz0 (6 : ℤ) (-3 : ℤ)
    rw [show (6 : ℤ) + (-3 : ℤ) = 3 by norm_num, hz6z, one_mul] at h
    exact h.symm
  calc
    chi D v (primeGen R w : F) * chi D w (primeGen R v : F) ^ (-4 : ℤ) =
        z * z ^ (-4 : ℤ) := by rw [← hrec]
    _ = z ^ (-3 : ℤ) := by
      simpa using (zpow_add₀ hz0 (1 : ℤ) (-4 : ℤ)).symm
    _ = z ^ (3 : ℤ) := hneg
    _ = z ^ 3 := by simp [z]

theorem reflectionAux_rf_idealExp_mul (v : FinPlace F) (I J : Ideal (𝓞 F))
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    idealExp v (I * J) = idealExp v I + idealExp v J := by
  unfold idealExp
  rw [← Associates.mk_mul_mk,
    Associates.count_mul (Associates.mk_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hI))
      (Associates.mk_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hJ)) v.associates_irreducible]

theorem reflectionAux_rf_idealExp_eq_count (v : FinPlace F) (I : Ideal (𝓞 F))
    (hI : I ≠ ⊥) :
    idealExp v I = FractionalIdeal.count F v (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
  unfold idealExp
  rw [FractionalIdeal.count_coe F v hI]

theorem reflectionAux_rf_idealExp_pow (v : FinPlace F) (I : Ideal (𝓞 F))
    (hI : I ≠ ⊥) (n : ℕ) : idealExp v (I ^ n) = n * idealExp v I := by
  have hI0 : (Associates.mk I : Associates (Ideal (𝓞 F))) ≠ 0 :=
    Associates.mk_ne_zero.mpr (by simpa only [Ideal.zero_eq_bot] using hI)
  unfold idealExp
  rw [Associates.mk_pow]
  exact Associates.count_pow (a := Associates.mk I) hI0
    (p := Associates.mk v.asIdeal) v.associates_irreducible n

theorem reflectionAux_rf_not_support_of_idealExp_zero (v : FinPlace F) (I : S.ExtIdeal)
    (hv : idealExp v I.1 = 0) : v ∉ R.exterior.support I := by
  intro hm
  exact (reflectionAux_rf_idealExp_ne_zero_iff_support R v I).mpr hm hv

theorem reflectionAux_rf_no_common_prime (v : FinPlace F) (I J : Ideal (𝓞 F))
    (hcop : IsCoprime I J) (hI : v.asIdeal ∣ I) (hJ : v.asIdeal ∣ J) : False := by
  have hu := hcop.isUnit_of_dvd' hI hJ
  exact v.isPrime.ne_top (Ideal.isUnit_iff.mp hu)

end Reflection

end ArtinPrimitiveRoots.A2
