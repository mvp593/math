import ArtinPrimitiveRoots.A2.Poisson.MissingPart027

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
theorem poissonAux_euler_additive_phase_at_prime (v : FinPlace F) (hv : v ∉ S.Sf)
    (x : 𝓞 F ⧸ v.asIdeal) :
    S.e A (S.diag (algebraMap (𝓞 F) F x.out / (primeGen R v : F))) =
      A.ψ v (algebraMap F (v.adicCompletion F)
        (-(algebraMap (𝓞 F) F x.out / (primeGen R v : F)))) := by
  classical
  let z : F := algebraMap (𝓞 F) F x.out / (primeGen R v : F)
  let f : FinPlace F → ℂ := fun w => A.ψ w (algebraMap F (w.adicCompletion F) z)
  have hvalz (w : FinPlace F) (hw : w ∉ S.Sf) (hwv : w ≠ v) :
      HeightOneSpectrum.valuation F w z ≤ 1 := by
    by_cases hx : x.out = 0
    · simp [z, hx]
    have hvalx : HeightOneSpectrum.valuation F w (algebraMap (𝓞 F) F x.out) ≤ 1 :=
      w.valuation_le_one x.out
    calc
      HeightOneSpectrum.valuation F w z =
          HeightOneSpectrum.valuation F w (algebraMap (𝓞 F) F x.out) /
            HeightOneSpectrum.valuation F w (primeGen R v : F) := by
              dsimp [z]
              rw [map_div₀]
      _ = HeightOneSpectrum.valuation F w (algebraMap (𝓞 F) F x.out) := by
            rw [poissonAux_euler_primeGen_other_valuation R v hv w hw hwv, div_one]
      _ ≤ 1 := hvalx
  have hsupport : Function.mulSupport f ⊆
      ((insert v S.Sf : Finset (FinPlace F)) : Set (FinPlace F)) := by
    intro w hw
    change f w ≠ 1 at hw
    by_cases hws : w ∈ S.Sf
    · exact Finset.mem_insert_of_mem hws
    · by_cases hwv : w = v
      · simp [hwv]
      · have hmem : (algebraMap F (w.adicCompletion F) z) ∈
          w.adicCompletionIntegers F := by
          change ((z : F) : w.adicCompletion F) ∈ w.adicCompletionIntegers F
          rw [HeightOneSpectrum.mem_adicCompletionIntegers,
            HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
          exact hvalz w hws hwv
        exact (hw (A.integral w _ hmem)).elim
  have hfinprod : (∏ᶠ w : FinPlace F, f w) = ∏ w ∈ insert v S.Sf, f w :=
    finprod_eq_prod_of_mulSupport_subset f hsupport
  have hattach : (∏ w : S.Sf, f w) = ∏ w ∈ S.Sf, f w := by
    simp [Finset.prod_attach]
  have hglobal := (A.trivial_on_F z).2
  have hglobal' : f v * ((∏ w : S.Sf, f w) *
      Complex.exp (-(2 * Real.pi * Complex.I * (Algebra.trace ℚ F z : ℂ)))) = 1 := by
    rw [hfinprod, Finset.prod_insert (by simpa using hv)] at hglobal
    rw [← hattach] at hglobal
    simpa [f, z, mul_assoc] using hglobal
  have hSprod : (∏ w : S.Sf, f w) *
      Complex.exp (-(2 * Real.pi * Complex.I * (Algebra.trace ℚ F z : ℂ))) = (f v)⁻¹ := by
    have hcomm : ((∏ w : S.Sf, f w) *
        Complex.exp (-(2 * Real.pi * Complex.I * (Algebra.trace ℚ F z : ℂ)))) * f v = 1 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hglobal'
    exact eq_inv_of_mul_eq_one_left hcomm
  have hE : S.e A (S.diag z) = (∏ w : S.Sf, f w) *
      Complex.exp (-(2 * Real.pi * Complex.I * (Algebra.trace ℚ F z : ℂ))) := by
    letI : IsTotallyComplex F := D.isTotallyComplex
    change (∏ w : S.Sf, A.ψ w.1 (algebraMap F (w.1.adicCompletion F) z)) *
      ∏ w : InfinitePlace F, psiC (w.embedding z) = _
    rw [poissonAux_euler_arch_exp_eq_trace]
  calc
    S.e A (S.diag z) = (∏ w : S.Sf, f w) *
        Complex.exp (-(2 * Real.pi * Complex.I * (Algebra.trace ℚ F z : ℂ))) := hE
    _ = (f v)⁻¹ := hSprod
    _ = A.ψ v (algebraMap F (v.adicCompletion F) (-z)) := by
      change (A.ψ v (algebraMap F (v.adicCompletion F) z))⁻¹ = _
      rw [← AddChar.inv_apply' (A.ψ v) (algebraMap F (v.adicCompletion F) z)]
      rw [AddChar.inv_apply]
      simp

theorem poissonAux_euler_gamma_localT (v : FinPlace F) (hv : v ∉ S.Sf) (e : ℤ) :
    gamma D S A e v.asIdeal (primeGen R v : F) =
      (((qI v.asIdeal) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * localT R v e 1 := by
  classical
  letI := bridgeResidueField v
  letI := bridgeResidueFintype v
  let Q := 𝓞 F ⧸ v.asIdeal
  have hvprime : Prime v.asIdeal := (Ideal.prime_iff_isPrime v.ne_bot).2 v.isPrime
  have hIdealPow (x : Q) :
      chiIdealPow D v.asIdeal (algebraMap (𝓞 F) F x.out) e =
        chiPow D v (algebraMap (𝓞 F) F x.out) e := by
    unfold chiIdealPow
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hvprime.irreducible]
    simp [v.isPrime, v.ne_bot]
  have hsum :
      (∑ x : Q, chiIdealPow D v.asIdeal (algebraMap (𝓞 F) F x.out) e *
        S.e A (S.diag (algebraMap (𝓞 F) F x.out / (primeGen R v : F)))) =
      ∑ x : Q, chiPow D v (algebraMap (𝓞 F) F x.out) e *
        A.ψ v (algebraMap F (v.adicCompletion F)
          (-(algebraMap (𝓞 F) F x.out / (primeGen R v : F)))) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [hIdealPow x, poissonAux_euler_additive_phase_at_prime R v hv x]
  unfold gamma localT
  simp only [qI, one_mul]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  congr 1

theorem poissonAux_euler_bridge_additive_shift (D0 : FieldData F)
    (v : FinPlace F) (hv : v ∉ S.Sf)
    (p : Fˣ) (hpVal : HeightOneSpectrum.valuation F v (p : F) = WithZero.exp (-1 : ℤ))
    (ψ : AddChar (𝓞 F ⧸ v.asIdeal) ℂ)
    (hψspec : ∀ t x, ψ (t * x) = A.ψ v (algebraMap F (v.adicCompletion F)
      (algebraMap (𝓞 F) F x.out * algebraMap (𝓞 F) F t.out / (p : F))))
    (x : 𝓞 F ⧸ v.asIdeal) :
    A.ψ v (algebraMap F (v.adicCompletion F)
      (-(algebraMap (𝓞 F) F x.out / (p : F)))) = ψ ((-1 : 𝓞 F ⧸ v.asIdeal) * x) := by
  classical
  let SB : SymbolBridge D0 S := a2_bridge_SYMBOL D0 S
  let a : 𝓞 F := x.out * (-1 : 𝓞 F ⧸ v.asIdeal).out
  let b : 𝓞 F := -x.out
  have hres : residue v (algebraMap (𝓞 F) F (a : 𝓞 F)) =
      residue v (algebraMap (𝓞 F) F (b : 𝓞 F)) := by
    rw [SB.residue_algebraMap, SB.residue_algebraMap]
    change Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal b
    dsimp [a, b]
    rw [map_mul]
    simp
  let aR : S.R := ⟨algebraMap (𝓞 F) F a, fun w hw => w.valuation_le_one a⟩
  let bR : S.R := ⟨algebraMap (𝓞 F) F b, fun w hw => w.valuation_le_one b⟩
  have hcmp := poissonAux_euler_addchar_div_residue_congr D0 A v hv p hpVal aR bR (by
    simpa [aR, bR] using hres)
  have hψ := hψspec (-1 : 𝓞 F ⧸ v.asIdeal) x
  calc
    A.ψ v (algebraMap F (v.adicCompletion F) (-(algebraMap (𝓞 F) F x.out / (p : F)))) =
        A.ψ v (algebraMap F (v.adicCompletion F) ((algebraMap (𝓞 F) F b : F) / (p : F))) := by
          congr 2
          simp [b, map_neg, neg_div]
    _ = A.ψ v (algebraMap F (v.adicCompletion F) ((a : F) / (p : F))) := hcmp.symm
    _ = ψ ((-1 : 𝓞 F ⧸ v.asIdeal) * x) := hψ.symm

theorem poissonAux_euler_localT_gaussSum (v : FinPlace F) (hv : v ∉ S.Sf) (e : ℤ)
    [Fintype (𝓞 F ⧸ v.asIdeal)]
    (χ : MulChar (𝓞 F ⧸ v.asIdeal) ℂ) (ψ : AddChar (𝓞 F ⧸ v.asIdeal) ℂ)
    (hχeval : ∀ x, chiPow D v (algebraMap (𝓞 F) F x.out) e = χ x)
    (hψeval : ∀ x, A.ψ v (algebraMap F (v.adicCompletion F)
      (-(algebraMap (𝓞 F) F x.out / (primeGen R v : F)))) =
        ψ ((-1 : 𝓞 F ⧸ v.asIdeal) * x))
    (hχminus : χ (-1 : (𝓞 F ⧸ v.asIdeal)ˣ) = 1) :
    localT R v e 1 = gaussSum χ ψ := by
  classical
  have hsum : localT R v e 1 = gaussSum χ (ψ.mulShift (-1)) := by
    unfold localT
    simp only [one_mul]
    rw [finsum_eq_sum_of_fintype]
    simp only [gaussSum, AddChar.mulShift_apply]
    apply Finset.sum_congr rfl
    intro x hx
    rw [hχeval x, hψeval x]
  have hinv : χ⁻¹ (-1 : (𝓞 F ⧸ v.asIdeal)ˣ) = 1 := by
    rw [MulChar.inv_apply_eq_inv', hχminus]
    simp
  have hsumU : localT R v e 1 =
      gaussSum χ (ψ.mulShift (-1 : (𝓞 F ⧸ v.asIdeal)ˣ)) := by
    simpa using hsum
  have hshift : gaussSum χ (ψ.mulShift (-1 : (𝓞 F ⧸ v.asIdeal)ˣ)) =
      gaussSum χ ψ := by
    rw [gaussSum_mulShift_eq χ ψ (-1 : (𝓞 F ⧸ v.asIdeal)ˣ)]
    simpa only [hinv, one_mul]
  exact hsumU.trans hshift

theorem poissonAux_euler_localT_inverse_product (v : FinPlace F) (hv : v ∉ S.Sf) :
    localT R v 1 1 * localT R v (-1) 1 = (qI v.asIdeal : ℂ) := by
  classical
  letI := bridgeResidueField v
  letI := bridgeResidueFintype v
  let p : Fˣ := primeGen R v
  have hp : S.IsGen (p : F) v.asIdeal := by
    simpa [p, primeGen, hv, R.exterior.prime_val] using
      (bc.gen_spec (R.exterior.prime v hv)).1
  let SB : SymbolBridge D S := a2_bridge_SYMBOL D S
  obtain ⟨χ, hχorder, hχeval⟩ :=
    ((a2_bridge_FINITE_CHAR D S A v hv p hp).2.1)
  obtain ⟨ψ, hψprim, hψspec⟩ :=
    ((a2_bridge_FINITE_CHAR D S A v hv p hp).2.2)
  have hresAlg (x : 𝓞 F ⧸ v.asIdeal) :
      residue v (algebraMap (𝓞 F) F x.out) = x := by
    simpa using SB.residue_algebraMap v x.out
  have hresMinus : residue v (algebraMap (𝓞 F) F ((-1 : 𝓞 F ⧸ v.asIdeal).out)) = -1 := by
    simpa [hresAlg] using hresAlg (-1 : 𝓞 F ⧸ v.asIdeal)
  have hresNeg : residue v (-1 : F) = -1 := by
    simpa using SB.residue_algebraMap v (-1 : 𝓞 F)
  have hχminus : χ (-1 : 𝓞 F ⧸ v.asIdeal) = 1 := by
    calc
      χ (-1 : 𝓞 F ⧸ v.asIdeal) =
          chiPow D v (algebraMap (𝓞 F) F ((-1 : 𝓞 F ⧸ v.asIdeal).out)) 1 := hχeval _
      _ = chi D v (algebraMap (𝓞 F) F ((-1 : 𝓞 F ⧸ v.asIdeal).out)) := by
          simpa [pow_one] using SB.chiPow_nonzero v _ 1
            (by rw [hresMinus]; exact neg_ne_zero.mpr one_ne_zero)
      _ = chi D v (-1 : F) := SB.chi_congr v _ _ (hresMinus.trans hresNeg.symm)
      _ = 1 := SB.chi_minus_one v hv
  have hχunit : χ (-1 : (𝓞 F ⧸ v.asIdeal)ˣ) = 1 := by
    simpa using hχminus
  have hχinvUnit : χ⁻¹ (-1 : (𝓞 F ⧸ v.asIdeal)ˣ) = 1 := by
    rw [MulChar.inv_apply_eq_inv', hχunit]
    simp
  have hχinvEval (x : 𝓞 F ⧸ v.asIdeal) :
      chiPow D v (algebraMap (𝓞 F) F x.out) (-1) = χ⁻¹ x := by
    by_cases hx : x = 0
    · subst x
      have hzero : residue v (algebraMap (𝓞 F) F (Quotient.out (0 : 𝓞 F ⧸ v.asIdeal))) = 0 :=
        hresAlg 0
      have hχzero : χ (0 : 𝓞 F ⧸ v.asIdeal) = 0 := by
        rw [hχeval 0, SB.chiPow_zero v _ 1 hzero]
      rw [SB.chiPow_zero v _ (-1) hzero]
      rw [MulChar.inv_apply_eq_inv', hχzero, inv_zero]
    · have hresx : residue v (algebraMap (𝓞 F) F x.out) ≠ 0 := by
        simpa [hresAlg] using hx
      rw [SB.chiPow_nonzero v _ (-1) hresx,
        MulChar.inv_apply_eq_inv', hχeval x,
        SB.chiPow_nonzero v _ 1 hresx]
      simp
  have hphase (x : 𝓞 F ⧸ v.asIdeal) :
      A.ψ v (algebraMap F (v.adicCompletion F)
          (-(algebraMap (𝓞 F) F x.out / (p : F)))) =
        ψ ((-1 : 𝓞 F ⧸ v.asIdeal) * x) := by
    exact poissonAux_euler_bridge_additive_shift D v hv p
      (poissonAux_euler_primeGen_valuation R v hv) ψ hψspec x
  have hT1 := poissonAux_euler_localT_gaussSum R v hv 1 χ ψ
    (fun x => (hχeval x).symm) hphase hχunit
  have hTneg := poissonAux_euler_localT_gaussSum R v hv (-1) χ⁻¹ ψ
    hχinvEval hphase hχinvUnit
  have hχne : χ ≠ 1 := by
    intro h
    rw [h] at hχorder
    simp at hχorder
  have hpowInv : χ ^ (orderOf χ - 1) = χ⁻¹ := by
    have hmul : χ ^ (orderOf χ - 1) * χ = 1 := by
      have horder : 1 ≤ orderOf χ := Nat.succ_le_of_lt χ.orderOf_pos
      rw [← pow_succ, Nat.sub_add_cancel horder]
      exact pow_orderOf_eq_one χ
    simpa using congrArg Inv.inv (inv_eq_of_mul_eq_one_right hmul)
  have hGauss := gaussSum_mul_gaussSum_pow_orderOf_sub_one hχne hψprim
  have hGauss' : gaussSum χ ψ * gaussSum χ⁻¹ ψ =
      (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℂ) := by
    calc
      gaussSum χ ψ * gaussSum χ⁻¹ ψ =
          gaussSum χ ψ * gaussSum (χ ^ (orderOf χ - 1)) ψ := by
            congr 1
            exact congrArg (fun θ : MulChar (𝓞 F ⧸ v.asIdeal) ℂ => gaussSum θ ψ)
              hpowInv.symm
      _ = χ (-1) * (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℂ) := hGauss
      _ = (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℂ) := by rw [hχminus]; ring
  have hcard : Fintype.card (𝓞 F ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  calc
    localT R v 1 1 * localT R v (-1) 1 = gaussSum χ ψ * gaussSum χ⁻¹ ψ := by
      rw [hT1, hTneg]
    _ = (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℂ) := hGauss'
    _ = (qI v.asIdeal : ℂ) := by
      change (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℂ) =
        ((Ideal.absNorm v.asIdeal : ℝ) : ℂ)
      exact_mod_cast hcard


end PoissonSupplementary

end ArtinPrimitiveRoots.A2
