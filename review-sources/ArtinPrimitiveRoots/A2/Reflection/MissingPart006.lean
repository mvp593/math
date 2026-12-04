import ArtinPrimitiveRoots.A2.Reflection.MissingPart005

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
def unrotated (u : UnitSix S) (y : S.FSˣ) : ℂ := R.T.WS (R.chars.L u) (R.C.aS y)
def rotated (u : UnitSix S) (y : S.FSˣ) : ℂ := R.T.WS (R.chars.L u) (R.C.aS y * R.C.wS)
def sCocycle (x y : S.FSˣ) : ℂ := D.σ0 (((S.HS H x y : Fˣ) : F)) ^ 2

def forwardTerm (r : ReflectionRow S) (ν : Fˣ) (y : S.FSˣ) : ℂ :=
  bCut (Bd := Bd) y * ∑ᶠ d : Digits R r, digitAlpha R r d *
    R.T.W (R.chars.L (rowClass R r)) (R.C.rat (diagGL ν) * digitPoint R r y d)

theorem reflectionAux_rf_local_phase_eq_residue (v : FinPlace F) (hv : v ∉ S.Sf)
    (p : Fˣ) (hp : S.IsGen (p : F) v.asIdeal) (z : F)
    (hz : HeightOneSpectrum.valuation F v z ≤ 1) (x : 𝓞 F ⧸ v.asIdeal) :
    A.ψ v (algebraMap F (v.adicCompletion F) (z * (x.out : F) / (p : F))) =
    A.ψ v (algebraMap F (v.adicCompletion F)
        ((x.out : F) * ((residue v z).out : F) / (p : F))) := by
  obtain ⟨a, ⟨b, hb⟩, hzb⟩ := v.exists_primeCompl_mul_eq_of_integer z hz
  change b ∉ v.asIdeal at hb
  have ht : residue v z = Ideal.Quotient.mk v.asIdeal a / Ideal.Quotient.mk v.asIdeal b :=
    reflectionAux_rf_residue_rep v z a b hb hzb
  have hbq : Ideal.Quotient.mk v.asIdeal b ≠ 0 := by
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hb
  have hquot : residue v z * Ideal.Quotient.mk v.asIdeal b =
      Ideal.Quotient.mk v.asIdeal a := by
    calc
      residue v z * Ideal.Quotient.mk v.asIdeal b =
          (Ideal.Quotient.mk v.asIdeal a / Ideal.Quotient.mk v.asIdeal b) *
            Ideal.Quotient.mk v.asIdeal b := by rw [ht]
      _ = Ideal.Quotient.mk v.asIdeal a := div_mul_cancel₀ _ hbq
  have hmem : a - (residue v z).out * b ∈ v.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    calc
      Ideal.Quotient.mk v.asIdeal (a - (residue v z).out * b) =
          Ideal.Quotient.mk v.asIdeal a -
            (residue v z) * Ideal.Quotient.mk v.asIdeal b := by simp
      _ = 0 := by rw [hquot]; simp
  have hnumVal : HeightOneSpectrum.valuation F v
      (algebraMap (𝓞 F) F (a - (residue v z).out * b)) ≤ WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    have hmemPow : a - (residue v z).out * b ∈ v.asIdeal ^ (1 : ℕ) := by
      simpa using hmem
    exact (v.intValuation_le_pow_iff_mem _ 1).2 hmemPow
  have hbF : algebraMap (𝓞 F) F b ≠ 0 := by
    intro h
    have hbzero : b = 0 := (IsFractionRing.injective (𝓞 F) F) (by simpa using h)
    exact hb (by rw [hbzero]; exact Ideal.zero_mem _)
  have hbVal : HeightOneSpectrum.valuation F v (algebraMap (𝓞 F) F b) = 1 :=
    (v.valuation_eq_one_iff_notMem (K := F) (r := b)).2 hb
  have hdiffEq : z - ((residue v z).out : F) =
      algebraMap (𝓞 F) F (a - (residue v z).out * b) / algebraMap (𝓞 F) F b := by
    apply (eq_div_iff hbF).2
    calc
      (z - ((residue v z).out : F)) * algebraMap (𝓞 F) F b =
          z * algebraMap (𝓞 F) F b -
            ((residue v z).out : F) * algebraMap (𝓞 F) F b := by ring
      _ = algebraMap (𝓞 F) F a -
            ((residue v z).out : F) * algebraMap (𝓞 F) F b := by rw [hzb]
      _ = algebraMap (𝓞 F) F (a - (residue v z).out * b) := by simp [map_sub, map_mul]
  have hdiffVal : HeightOneSpectrum.valuation F v
      (z - ((residue v z).out : F)) ≤ WithZero.exp (-1 : ℤ) := by
    rw [hdiffEq, map_div₀, hbVal, div_one]
    exact hnumVal
  have hxVal : HeightOneSpectrum.valuation F v (x.out : F) ≤ 1 := v.valuation_le_one x.out
  have hprodVal : HeightOneSpectrum.valuation F v
      ((z - ((residue v z).out : F)) * (x.out : F)) ≤ WithZero.exp (-1 : ℤ) := by
    rw [map_mul]
    calc
      _ ≤ WithZero.exp (-1 : ℤ) * 1 :=
        mul_le_mul hdiffVal hxVal (by exact bot_le) (by exact bot_le)
      _ = WithZero.exp (-1 : ℤ) := by simp
  have hp_count : FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (p : F)) = 1 := by
    calc
      _ = FractionalIdeal.count F v (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :=
        hp.2.2 v hv
      _ = 1 := FractionalIdeal.count_self F v
  have hp_log : WithZero.log (HeightOneSpectrum.valuation F v (p : F)) = -1 := by
    have h := reflectionAux_rf_count_spanSingleton_eq_neg_log_valuation v (p : F) (Units.ne_zero p)
    rw [hp_count] at h
    linarith
  have hp_ne : HeightOneSpectrum.valuation F v (p : F) ≠ 0 :=
    (v.valuation F).ne_zero_iff.mpr (Units.ne_zero p)
  have hp_val : HeightOneSpectrum.valuation F v (p : F) = WithZero.exp (-1 : ℤ) := by
    calc
      _ = WithZero.exp (WithZero.log (HeightOneSpectrum.valuation F v (p : F))) :=
        (WithZero.exp_log hp_ne).symm
      _ = WithZero.exp (-1 : ℤ) := by rw [hp_log]
  have hargVal : HeightOneSpectrum.valuation F v
      (((z - ((residue v z).out : F)) * (x.out : F)) / (p : F)) ≤ 1 := by
    rw [map_div₀, hp_val]
    have hpos : 0 < WithZero.exp (-1 : ℤ) :=
      lt_of_le_of_ne zero_le (Ne.symm WithZero.exp_ne_zero)
    exact (div_le_one₀ hpos).2 hprodVal
  have hlocal : A.ψ v (algebraMap F (v.adicCompletion F)
      (((z - ((residue v z).out : F)) * (x.out : F)) / (p : F))) = 1 := by
    have hmemLoc : algebraMap F (v.adicCompletion F)
        (((z - ((residue v z).out : F)) * (x.out : F)) / (p : F)) ∈
          v.adicCompletionIntegers F := by
      change ((((z - ((residue v z).out : F)) * (x.out : F)) / (p : F) : F) :
        v.adicCompletion F) ∈ v.adicCompletionIntegers F
      rw [HeightOneSpectrum.mem_adicCompletionIntegers,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      exact hargVal
    exact A.integral v _ hmemLoc
  have harg : algebraMap F (v.adicCompletion F)
      (((z - ((residue v z).out : F)) * (x.out : F)) / (p : F)) =
    algebraMap F (v.adicCompletion F) (z * (x.out : F) / (p : F)) -
      algebraMap F (v.adicCompletion F)
        ((x.out : F) * ((residue v z).out : F) / (p : F)) := by
    calc
      _ = algebraMap F (v.adicCompletion F)
          (z * (x.out : F) / (p : F) -
            (x.out : F) * ((residue v z).out : F) / (p : F)) := by
        congr 1
        ring
      _ = _ := map_sub _ _ _
  have hdiv := (A.ψ v).map_sub_eq_div
    (algebraMap F (v.adicCompletion F) (z * (x.out : F) / (p : F)))
    (algebraMap F (v.adicCompletion F)
      ((x.out : F) * ((residue v z).out : F) / (p : F)))
  have hψb : A.ψ v (algebraMap F (v.adicCompletion F)
      ((x.out : F) * ((residue v z).out : F) / (p : F))) ≠ 0 :=
    (AddChar.val_isUnit (A.ψ v)
      (algebraMap F (v.adicCompletion F)
        ((x.out : F) * ((residue v z).out : F) / (p : F)))).ne_zero
  calc
    A.ψ v (algebraMap F (v.adicCompletion F) (z * (x.out : F) / (p : F))) =
        (A.ψ v (algebraMap F (v.adicCompletion F) (z * (x.out : F) / (p : F))) /
          A.ψ v (algebraMap F (v.adicCompletion F)
            ((x.out : F) * ((residue v z).out : F) / (p : F)))) *
          A.ψ v (algebraMap F (v.adicCompletion F)
            ((x.out : F) * ((residue v z).out : F) / (p : F))) := by
      rw [div_mul_cancel₀ _ hψb]
    _ = A.ψ v (algebraMap F (v.adicCompletion F)
          (((z - ((residue v z).out : F)) * (x.out : F)) / (p : F))) *
          A.ψ v (algebraMap F (v.adicCompletion F)
            ((x.out : F) * ((residue v z).out : F) / (p : F))) := by
      rw [← hdiv, ← harg]
    _ = _ := by rw [hlocal, one_mul]

theorem reflectionAux_rf_Wv_one_of_valuation_one (v : FinPlace F) (hv : v ∉ S.Sf)
    (ν : Fˣ) (hν : HeightOneSpectrum.valuation F v (ν : F) = 1) :
    R.T.Wv v (R.C.a v (toLoc v ν)) = 1 := by
  let u := toLoc v ν
  have hval : Valued.v (u : v.adicCompletion F) = 1 := by
    change Valued.v (algebraMap F (v.adicCompletion F) (ν : F)) = 1
    simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation', hν]
  have hu : (u : v.adicCompletion F) ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hval]
  have huinv : ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈
      v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    simp only [Units.val_inv_eq_inv_val, map_inv₀, hval, inv_one, le_refl]
  have htable := R.T.Wv_table v hv 0 u hu huinv
  simpa [u, sphericalTable] using htable

theorem reflectionAux_rf_Wv_nonzero_implies_integral (v : FinPlace F) (hv : v ∉ S.Sf)
    (ν : Fˣ) (hW : R.T.Wv v (R.C.a v (toLoc v ν)) ≠ 0) :
    HeightOneSpectrum.valuation F v (ν : F) ≤ 1 := by
  by_contra hnot
  have hgt : 1 < HeightOneSpectrum.valuation F v (ν : F) := lt_of_not_ge hnot
  have hval : Valued.v (toLoc v ν : v.adicCompletion F) =
      HeightOneSpectrum.valuation F v (ν : F) := by
    change Valued.v (algebraMap F (v.adicCompletion F) (ν : F)) = _
    simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation']
  have hvalNe : Valued.v (toLoc v ν : v.adicCompletion F) ≠ 0 := by
    rw [hval]
    exact (v.valuation F).ne_zero_iff.mpr (Units.ne_zero ν)
  have hlog : 0 < WithZero.log (Valued.v (toLoc v ν : v.adicCompletion F)) := by
    have hh := (WithZero.log_lt_log (x := (1 : WithZero (Multiplicative ℤ)))
      one_ne_zero hvalNe).2 (by simpa [hval] using hgt)
    simpa using hh
  have hlog' : 0 < WithZero.log (HeightOneSpectrum.valuation F v (ν : F)) := by
    simpa [hval] using hlog
  have hord : ArtinPrimitiveRoots.A1.ordv v (toLoc v ν) < 0 := by
    unfold ArtinPrimitiveRoots.A1.ordv
    rw [WithZero.toAdd_unzero_eq_log hvalNe, hval]
    linarith [hlog']
  have hunit := ArtinPrimitiveRoots.A1.Theta.thFactorB_unitPart_isLocUnit v (toLoc v ν)
  have htable := R.T.Wv_table v hv (ArtinPrimitiveRoots.A1.ordv v (toLoc v ν))
      (ArtinPrimitiveRoots.A1.unitPart v (toLoc v ν)) hunit.1 hunit.2
  have hfactor := ArtinPrimitiveRoots.A1.Theta.unitPart_factor v (toLoc v ν)
  have hWtable : R.T.Wv v (R.C.a v (toLoc v ν)) =
      sphericalTable D A v (ArtinPrimitiveRoots.A1.ordv v (toLoc v ν))
        (ArtinPrimitiveRoots.A1.unitPart v (toLoc v ν)) := by
    calc
      R.T.Wv v (R.C.a v (toLoc v ν)) =
          R.T.Wv v (R.C.a v (ArtinPrimitiveRoots.A1.Theta.unifLoc v ^
            ArtinPrimitiveRoots.A1.ordv v (toLoc v ν) *
              ArtinPrimitiveRoots.A1.unitPart v (toLoc v ν))) := by
        congr 1
        rw [hfactor]
      _ = sphericalTable D A v (ArtinPrimitiveRoots.A1.ordv v (toLoc v ν))
          (ArtinPrimitiveRoots.A1.unitPart v (toLoc v ν)) := by
        simpa [ArtinPrimitiveRoots.A1.Theta.unifLoc] using htable
  have hz : sphericalTable D A v (ArtinPrimitiveRoots.A1.ordv v (toLoc v ν))
      (ArtinPrimitiveRoots.A1.unitPart v (toLoc v ν)) = 0 := by
    simp [sphericalTable, hord]
  rw [hWtable, hz] at hW
  exact hW rfl


end Reflection

end ArtinPrimitiveRoots.A2
