import ArtinPrimitiveRoots.A2.Poisson.MissingPart022

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory
open Filter
open scoped Topology
open scoped Classical
open scoped Topology
noncomputable section
open Lean Elab Tactic
namespace ArtinPrimitiveRoots.A2

-- Reuse the imported closed proofs that the original definition order shared.
run_cmd Lean.Elab.Command.liftCoreM (ArtinPrimitiveRoots.Proofs.a2_euler_sol.seedImportedClosedProofs #[`ArtinPrimitiveRoots.A2.WeightSpec._proof_1, `ArtinPrimitiveRoots.A2.probeIntegrand._proof_1, `ArtinPrimitiveRoots.A2.calFTerm._proof_1, `ArtinPrimitiveRoots.A2.EulerHypotheses._proof_1])
open ArtinPrimitiveRoots A1 A2 ArtinPrimitiveRoots.Proofs.a2_euler_sol
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section PoissonSupplementary
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)
  (W : PoissonWeights (S := S)) (η : HeckeChar F) (U : FrequencyData S D η)
lemma poissonAux_euler_localD_gauss_sum (v : FinPlace F) (hv : v ∉ S.Sf)
    (x : S.R) (hx : residue v (x : F) ≠ 0)
    [instQ1 : Fintype (ResidueRing R.exterior (R.exterior.prime v hv))] :
    ∑ d : ResidueRing R.exterior (R.exterior.prime v hv), chiPow D v (d.out : F) 1 *
      A.ψ v (algebraMap F (v.adicCompletion F)
        ((d.out : F) * (x : F) / (primeGen R v : F))) =
      localT R v 1 1 * star (chi D v (x : F)) := by
  classical
  letI := bridgeResidueField v
  letI := bridgeResidueFintype v
  let pi := R.exterior.prime v hv
  let Q1 := ResidueRing R.exterior pi
  letI : Fintype Q1 := instQ1
  let SB := a2_bridge_SYMBOL D S
  let p : Fˣ := primeGen R v
  have hp : S.IsGen (p : F) v.asIdeal := by
    have h := (bc.gen_spec pi).1
    simpa [p, pi, primeGen, hv, R.exterior.prime_val] using h
  obtain ⟨resEq, hresEqBij, hresEqMk⟩ := poissonAux_euler_residueRing_bijective R v hv
  let resEquiv : Q1 ≃ 𝓞 F ⧸ v.asIdeal := Equiv.ofBijective resEq hresEqBij
  obtain ⟨_, hchiSix, hpsi⟩ := a2_bridge_FINITE_CHAR D S A v hv p hp
  obtain ⟨χ, hχorder, hχeval⟩ := hchiSix
  obtain ⟨ψ, hψprim, hψeval⟩ := hpsi
  let SB := a2_bridge_SYMBOL D S
  let liftResidue : (𝓞 F ⧸ v.asIdeal) → S.R := fun z =>
    ⟨algebraMap (𝓞 F) F z.out, fun w hw => w.valuation_le_one z.out⟩
  have hresLift (z : 𝓞 F ⧸ v.asIdeal) :
      residue v ((liftResidue z : S.R) : F) = z := by
    change residue v (algebraMap (𝓞 F) F z.out) = z
    calc
      _ = Ideal.Quotient.mk v.asIdeal z.out := SB.residue_algebraMap v z.out
      _ = z := Ideal.Quotient.mk_out z
  let a : 𝓞 F ⧸ v.asIdeal := residue v (x : F)
  have ha : a ≠ 0 := by simpa [a] using hx
  have hresD (d : Q1) : residue v (d.out : F) = resEq d := by
    calc
      residue v (d.out : F) = resEq
          (Ideal.Quotient.mk (Ideal.span {R.exterior.genR pi}) d.out) :=
        (hresEqMk d.out).symm
      _ = resEq d := by rw [Ideal.Quotient.mk_out d]
  have hchiD (d : Q1) : chiPow D v (d.out : F) 1 = χ (resEq d) := by
    have hres : residue v (d.out : F) =
        residue v ((liftResidue (resEq d) : S.R) : F) := by
      calc
        _ = resEq d := hresD d
        _ = _ := (hresLift (resEq d)).symm
    calc
      chiPow D v (d.out : F) 1 =
          chiPow D v ((liftResidue (resEq d) : S.R) : F) 1 :=
        poissonAux_euler_chiPow_residue_congr D S v (d.out : F)
          ((liftResidue (resEq d) : S.R) : F) 1 hres
      _ = χ (resEq d) := (hχeval (resEq d)).symm
  have hphaseD (d : Q1) :
      A.ψ v (algebraMap F (v.adicCompletion F)
        ((d.out : F) * (x : F) / (p : F))) =
      ψ (resEq d * a) := by
    let targetR : S.R := d.out * x
    let finiteR : S.R := liftResidue a * liftResidue (resEq d)
    have hresTarget : residue v (targetR : F) = (resEq d) * a := by
      calc
        residue v (targetR : F) =
            residue v ((d.out : F) * (x : F)) := rfl
        _ = residue v (d.out : F) * residue v (x : F) :=
          SB.residue_mul v (d.out : F) (x : F)
            ((d.out).property v hv) (x.property v hv)
        _ = (resEq d) * a := by rw [hresD]
    have hresFinite : residue v (finiteR : F) = (resEq d) * a := by
      calc
        residue v (finiteR : F) =
            residue v (liftResidue a : F) *
              residue v (liftResidue (resEq d) : F) :=
          SB.residue_mul v (liftResidue a : F) (liftResidue (resEq d) : F)
            ((liftResidue a).property v hv) ((liftResidue (resEq d)).property v hv)
        _ = a * resEq d := by rw [hresLift, hresLift]
        _ = (resEq d) * a := mul_comm _ _
    have hresCompare : residue v (targetR : F) = residue v (finiteR : F) := by
      calc
        _ = (resEq d) * a := hresTarget
        _ = _ := hresFinite.symm
    have hcompare := poissonAux_euler_addchar_div_residue_congr D A v hv p
      (poissonAux_euler_primeGen_valuation R v hv) targetR finiteR hresCompare
    have heval := hψeval (resEq d) a
    calc
      _ = A.ψ v (algebraMap F (v.adicCompletion F)
            ((targetR : F) / (p : F))) := by
        have harg : (d.out : F) * (x : F) / (p : F) =
            (targetR : F) / (p : F) := rfl
        exact congrArg (fun z : F => A.ψ v (algebraMap F (v.adicCompletion F) z)) harg
      _ = A.ψ v (algebraMap F (v.adicCompletion F)
            ((finiteR : F) / (p : F))) := hcompare
      _ = ψ (resEq d * a) := by
        simpa [finiteR, liftResidue, p] using heval.symm
  have hresidueSum :
      (∑ d : Q1, chiPow D v (d.out : F) 1 *
        A.ψ v (algebraMap F (v.adicCompletion F)
          ((d.out : F) * (x : F) / (p : F)))) =
        ∑ z : 𝓞 F ⧸ v.asIdeal, χ z * ψ (z * a) := by
    exact Fintype.sum_equiv resEquiv _ _ (by
      intro d
      rw [hchiD d, hphaseD d]
      simpa [resEquiv])
  have houterGauss :
      (∑ d : Q1, chiPow D v (d.out : F) 1 *
        A.ψ v (algebraMap F (v.adicCompletion F)
          ((d.out : F) * (x : F) / (p : F)))) =
        gaussSum χ (ψ.mulShift a) := by
    rw [hresidueSum]
    simp [gaussSum, AddChar.mulShift_apply, mul_comm]
  have hTphase (z : 𝓞 F ⧸ v.asIdeal) :
      A.ψ v (algebraMap F (v.adicCompletion F)
        (-(algebraMap (𝓞 F) F z.out) / (p : F))) =
      ψ ((-1 : 𝓞 F ⧸ v.asIdeal) * z) := by
    let targetR : S.R := -liftResidue z
    let finiteR : S.R := liftResidue z * liftResidue (-1)
    have hresNeg : residue v (targetR : F) = -z := by
      have hadd := poissonAux_euler_residue_add_integral v (targetR : F)
        (liftResidue z : F) (targetR.property v hv) ((liftResidue z).property v hv)
      have hident : (targetR : F) + (liftResidue z : S.R) = 0 := by
        dsimp [targetR]
        ring
      have hzero : residue v (0 : F) = 0 := by
        simpa using SB.residue_algebraMap v (0 : 𝓞 F)
      rw [hident, hzero, hresLift] at hadd
      exact eq_neg_iff_add_eq_zero.mpr hadd.symm
    have hresProd : residue v (finiteR : F) = -z := by
      change residue v ((liftResidue z : S.R) *
        (liftResidue (-1) : S.R) : F) = _
      rw [SB.residue_mul v (liftResidue z : F) (liftResidue (-1) : F)
        ((liftResidue z).property v hv) ((liftResidue (-1)).property v hv),
        hresLift, hresLift]
      simp
    have hresCompare : residue v (targetR : F) = residue v (finiteR : F) := by
      calc
        _ = -z := hresNeg
        _ = _ := hresProd.symm
    have hcompare := poissonAux_euler_addchar_div_residue_congr D A v hv p
      (poissonAux_euler_primeGen_valuation R v hv) targetR finiteR hresCompare
    have heval := hψeval (-1 : 𝓞 F ⧸ v.asIdeal) z
    calc
      _ = A.ψ v (algebraMap F (v.adicCompletion F)
            ((targetR : F) / (p : F))) := by
        simpa [targetR, liftResidue]
      _ = A.ψ v (algebraMap F (v.adicCompletion F)
            ((finiteR : F) / (p : F))) := hcompare
      _ = ψ ((-1 : 𝓞 F ⧸ v.asIdeal) * z) := by
        simpa [finiteR, liftResidue, p] using heval.symm
  have hTone : localT R v 1 1 = gaussSum χ (ψ.mulShift (-1)) := by
    unfold localT
    rw [a2_bridge_FINITE_CHAR_finsum]
    calc
      _ = ∑ z : 𝓞 F ⧸ v.asIdeal, χ z * ψ ((-1 : 𝓞 F ⧸ v.asIdeal) * z) := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [(hχeval z).symm]
        calc
          _ = χ z * A.ψ v (algebraMap F (v.adicCompletion F)
                ((-(algebraMap (𝓞 F) F z.out)) / (p : F))) := by
            apply congrArg (fun w : F => χ z * A.ψ v (algebraMap F (v.adicCompletion F) w))
            ring
          _ = _ := by rw [hTphase z]
      _ = _ := by simp [gaussSum, AddChar.mulShift_apply]
  have hresMinusAlg : residue v
      (algebraMap (𝓞 F) F ((-1 : 𝓞 F ⧸ v.asIdeal).out)) = -1 := by
    simpa using SB.residue_algebraMap v ((-1 : 𝓞 F ⧸ v.asIdeal).out)
  have hresMinus : residue v (-1 : F) = -1 := by
    simpa using SB.residue_algebraMap v (-1 : 𝓞 F)
  have hchiMinus : χ (-1 : 𝓞 F ⧸ v.asIdeal) = 1 := by
    calc
      χ (-1 : 𝓞 F ⧸ v.asIdeal) =
          chiPow D v (algebraMap (𝓞 F) F ((-1 : 𝓞 F ⧸ v.asIdeal).out)) 1 :=
        hχeval _
      _ = chiPow D v (-1 : F) 1 :=
        poissonAux_euler_chiPow_residue_congr D S v _ _ 1 (hresMinusAlg.trans hresMinus.symm)
      _ = chi D v (-1 : F) := by
        rw [SB.chiPow_nonzero v (-1 : F) 1 (by rw [hresMinus]; exact neg_ne_zero.mpr one_ne_zero)]
        simp
      _ = 1 := SB.chi_minus_one v hv
  let u : (𝓞 F ⧸ v.asIdeal)ˣ := (isUnit_iff_ne_zero.mpr ha).unit
  have hu : (u : 𝓞 F ⧸ v.asIdeal) = a := (isUnit_iff_ne_zero.mpr ha).unit_spec
  have hshift : ψ.mulShift a = (ψ.mulShift (-1)).mulShift (-u) := by
    ext z
    simp [AddChar.mulShift_apply, hu, mul_assoc]
  have hGaussShift := gaussSum_mulShift_eq χ (ψ.mulShift (-1)) (-u)
  have hchiU : χ u = chi D v (x : F) := by
    have hresU : residue v (algebraMap (𝓞 F) F (u : 𝓞 F ⧸ v.asIdeal).out) =
        residue v (x : F) := by
      have hresAlgU : residue v
          (algebraMap (𝓞 F) F (u : 𝓞 F ⧸ v.asIdeal).out) =
            (u : 𝓞 F ⧸ v.asIdeal) := by
        simpa using SB.residue_algebraMap v (u : 𝓞 F ⧸ v.asIdeal).out
      calc
        _ = (u : 𝓞 F ⧸ v.asIdeal) := hresAlgU
        _ = a := hu
        _ = _ := rfl
    calc
      χ u = chiPow D v (algebraMap (𝓞 F) F (u : 𝓞 F ⧸ v.asIdeal).out) 1 := hχeval u
      _ = chiPow D v (x : F) 1 :=
        poissonAux_euler_chiPow_residue_congr D S v _ _ 1 hresU
      _ = chi D v (x : F) := by
        rw [SB.chiPow_nonzero v (x : F) 1 hx]
        simp
  have hchiMinusUnit : χ (-1 : (𝓞 F ⧸ v.asIdeal)ˣ) = 1 := by
    simpa using hchiMinus
  have hchiNegU : χ (-u) = chi D v (x : F) := by
    calc
      χ (-u) = χ ((-1 : (𝓞 F ⧸ v.asIdeal)ˣ) * u) := by congr 1 <;> simp
      _ = χ (-1 : (𝓞 F ⧸ v.asIdeal)ˣ) * χ u := map_mul χ _ _
      _ = chi D v (x : F) := by rw [hchiMinusUnit, hchiU]; simp
  have hchiInv : χ⁻¹ (-u) = star (chi D v (x : F)) := by
    calc
      χ⁻¹ (-u) = (χ (-u))⁻¹ := MulChar.inv_apply_eq_inv' χ _
      _ = (chi D v (x : F))⁻¹ := by rw [hchiNegU]
      _ = star (chi D v (x : F)) := Complex.inv_eq_conj (SB.chi_norm v _ hx)
  calc
    _ = gaussSum χ (ψ.mulShift a) := houterGauss
    _ = χ⁻¹ (-u) * gaussSum χ (ψ.mulShift (-1)) := by
      rw [hshift]
      exact hGaussShift
    _ = localT R v 1 1 * star (chi D v (x : F)) := by
      rw [hchiInv, ← hTone]
      ring


end PoissonSupplementary

end ArtinPrimitiveRoots.A2
