import ArtinPrimitiveRoots.A2.Reflection.MissingFrequenciesSupport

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
theorem reflectionAux_rf_forward_frequencies_digits :
  (∀ r ν, (ν : F) ∈ S.R →
      (∑ᶠ d : Digits R r, digitAlpha R r d *
        ∏ v : {v : FinPlace F // v ∈ R.exterior.support r.ideal},
          A.ψ v.1 (algebraMap F _ ((ν : F) * algebraMap (𝓞 F) F (d v).out /
            (primeGen R v.1 : F)))) =
        ∏ v ∈ R.exterior.support r.ideal, chiPow D v (ν : F) (digitExponent r v).1) := by
  intro r ν hν
  classical
  change ∀ v : FinPlace F, v ∉ S.Sf →
    HeightOneSpectrum.valuation F v (ν : F) ≤ 1 at hν
  let V := {v : FinPlace F // v ∈ R.exterior.support r.ideal}
  letI : ∀ v : V, Fintype (𝓞 F ⧸ v.1.asIdeal) := fun v => bridgeResidueFintype v.1
  letI : Fintype (Digits R r) := inferInstance
  have hvOut (v : V) : v.1 ∉ S.Sf :=
    R.exterior.support_exterior r.ideal v.1 v.2
  have hpgen (v : V) :
      S.IsGen (primeGen R v.1 : F) v.1.asIdeal ∧ Bd.Allowed (primeGen R v.1) := by
    have hgen := bc.gen_spec (R.exterior.prime v.1 (hvOut v))
    simpa [primeGen, hvOut v, R.exterior.prime_val] using hgen
  have hphase (v : V) (d : 𝓞 F ⧸ v.1.asIdeal) :
      A.ψ v.1 (algebraMap F (v.1.adicCompletion F)
        ((ν : F) * algebraMap (𝓞 F) F d.out / (primeGen R v.1 : F))) =
      maskPhase A v.1 (primeGen R v.1) (residue v.1 (ν : F)) d := by
    unfold maskPhase
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (reflectionAux_rf_local_phase_eq_residue v.1 (hvOut v) (primeGen R v.1) (hpgen v).1
        (ν : F) (hν v.1 (hvOut v)) d)
  have hlocal (v : V) :
      (∑ᶠ d : 𝓞 F ⧸ v.1.asIdeal, maskAlpha D A v.1 (primeGen R v.1)
        (digitExponent r v.1) d *
        A.ψ v.1 (algebraMap F (v.1.adicCompletion F)
          ((ν : F) * algebraMap (𝓞 F) F d.out / (primeGen R v.1 : F)))) =
        chiPow D v.1 (ν : F) (digitExponent r v.1).1 := by
    let t := residue v.1 (ν : F)
    have htAlg : residue v.1 (algebraMap (𝓞 F) F t.out) = t := by
      simpa using (a2_bridge_SYMBOL D S).residue_algebraMap v.1 t.out
    have hres : residue v.1 (ν : F) =
        residue v.1 (algebraMap (𝓞 F) F t.out) := by
      rw [show residue v.1 (ν : F) = t by rfl, htAlg]
    have hchi : chiPow D v.1 (ν : F) (digitExponent r v.1).1 =
        chiPow D v.1 (algebraMap (𝓞 F) F t.out) (digitExponent r v.1).1 := by
      have hchiRaw := (a2_bridge_SYMBOL D S).chi_congr v.1 (ν : F)
        (algebraMap (𝓞 F) F t.out) hres
      unfold chiPow
      rw [hres]
      by_cases hz : residue v.1 (algebraMap (𝓞 F) F t.out) = 0
      · simp [hz]
      · simp [hz, hchiRaw]
    have hmask := rf_mask_identity D S H Bd A v.1 (hvOut v)
      (primeGen R v.1) (hpgen v) (digitExponent r v.1) t
    calc
      _ = ∑ᶠ d : 𝓞 F ⧸ v.1.asIdeal, maskAlpha D A v.1 (primeGen R v.1)
            (digitExponent r v.1) d * maskPhase A v.1 (primeGen R v.1) t d := by
        apply finsum_congr
        intro d
        rw [hphase v d]
      _ = chiPow D v.1 (algebraMap (𝓞 F) F t.out) (digitExponent r v.1).1 := hmask
      _ = chiPow D v.1 (ν : F) (digitExponent r v.1).1 := hchi.symm
  have hterm (d : Digits R r) :
      digitAlpha R r d *
          ∏ v : V, A.ψ v.1 (algebraMap F (v.1.adicCompletion F)
            ((ν : F) * algebraMap (𝓞 F) F (d v).out / (primeGen R v.1 : F))) =
        ∏ v : V, maskAlpha D A v.1 (primeGen R v.1)
          (digitExponent r v.1) (d v) *
            A.ψ v.1 (algebraMap F (v.1.adicCompletion F)
              ((ν : F) * algebraMap (𝓞 F) F (d v).out / (primeGen R v.1 : F))) := by
    classical
    change (∏ v ∈ (Finset.univ : Finset V),
          maskAlpha D A v.1 (primeGen R v.1) (digitExponent r v.1) (d v)) *
        ∏ v ∈ (Finset.univ : Finset V),
          A.ψ v.1 (algebraMap F (v.1.adicCompletion F)
            ((ν : F) * algebraMap (𝓞 F) F (d v).out / (primeGen R v.1 : F))) =
      ∏ v ∈ (Finset.univ : Finset V),
        maskAlpha D A v.1 (primeGen R v.1) (digitExponent r v.1) (d v) *
          A.ψ v.1 (algebraMap F (v.1.adicCompletion F)
            ((ν : F) * algebraMap (𝓞 F) F (d v).out / (primeGen R v.1 : F)))
    rw [← Finset.prod_mul_distrib (s := Finset.univ)]
  have hprod :
      (∑ᶠ d : Digits R r, digitAlpha R r d *
        ∏ v : V, A.ψ v.1 (algebraMap F (v.1.adicCompletion F)
          ((ν : F) * algebraMap (𝓞 F) F (d v).out / (primeGen R v.1 : F)))) =
      ∏ v : V, chiPow D v.1 (ν : F) (digitExponent r v.1).1 := by
    calc
      _ = ∑ d : Digits R r, digitAlpha R r d *
            ∏ v : V, A.ψ v.1 (algebraMap F (v.1.adicCompletion F)
              ((ν : F) * algebraMap (𝓞 F) F (d v).out / (primeGen R v.1 : F))) :=
        finsum_eq_sum_of_fintype _
      _ = ∑ d : Digits R r, ∏ v : V,
            maskAlpha D A v.1 (primeGen R v.1) (digitExponent r v.1) (d v) *
              A.ψ v.1 (algebraMap F (v.1.adicCompletion F)
                ((ν : F) * algebraMap (𝓞 F) F (d v).out / (primeGen R v.1 : F))) := by
        apply Finset.sum_congr rfl
        intro d hd
        exact hterm d
      _ = ∏ v : V, ∑ d : 𝓞 F ⧸ v.1.asIdeal,
            maskAlpha D A v.1 (primeGen R v.1) (digitExponent r v.1) d *
              A.ψ v.1 (algebraMap F (v.1.adicCompletion F)
                ((ν : F) * algebraMap (𝓞 F) F d.out / (primeGen R v.1 : F))) := by
        let f : ∀ v : V, (𝓞 F ⧸ v.1.asIdeal) → ℂ := fun v d =>
          maskAlpha D A v.1 (primeGen R v.1) (digitExponent r v.1) d *
            A.ψ v.1 (algebraMap F (v.1.adicCompletion F)
              ((ν : F) * algebraMap (𝓞 F) F d.out / (primeGen R v.1 : F)) )
        have hprodSum : (∏ v : V, ∑ d : 𝓞 F ⧸ v.1.asIdeal, f v d) =
            ∑ d : Digits R r, ∏ v : V, f v (d v) := Fintype.prod_sum f
        simpa [f] using hprodSum.symm
      _ = ∏ v : V, ∑ᶠ d : 𝓞 F ⧸ v.1.asIdeal,
            maskAlpha D A v.1 (primeGen R v.1) (digitExponent r v.1) d *
              A.ψ v.1 (algebraMap F (v.1.adicCompletion F)
                ((ν : F) * algebraMap (𝓞 F) F d.out / (primeGen R v.1 : F))) := by
        simp only [finsum_eq_sum_of_fintype]
      _ = ∏ v : V, chiPow D v.1 (ν : F) (digitExponent r v.1).1 := by
        apply Finset.prod_congr rfl
        intro v hv
        exact hlocal v
  calc
    (∑ᶠ d : Digits R r, digitAlpha R r d *
        ∏ v : V, A.ψ v.1 (algebraMap F (v.1.adicCompletion F)
          ((ν : F) * algebraMap (𝓞 F) F (d v).out / (primeGen R v.1 : F)))) =
      ∏ v : V, chiPow D v.1 (ν : F) (digitExponent r v.1).1 := hprod
    _ = ∏ v ∈ R.exterior.support r.ideal, chiPow D v (ν : F) (digitExponent r v).1 := by
      simpa [V] using (Finset.prod_attach (R.exterior.support r.ideal)
        (fun v : FinPlace F => chiPow D v (ν : F) (digitExponent r v).1))

end Reflection

end ArtinPrimitiveRoots.A2
