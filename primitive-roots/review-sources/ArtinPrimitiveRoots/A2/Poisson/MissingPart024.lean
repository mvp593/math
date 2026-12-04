import ArtinPrimitiveRoots.A2.Poisson.MissingPart023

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
lemma poissonAux_euler_localFactor_residue_congr
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (v : FinPlace F) (hv : v ∉ S.Sf) (y x₁ x₂ : S.R) (e : ℤ)
    (hres : residue v (x₁ : F) = residue v (x₂ : F)) :
    chiPow D v (x₁ : F) e * A.ψ v (algebraMap F (v.adicCompletion F)
      (-((y : F) * (x₁ : F) / (primeGen R v : F)))) =
    chiPow D v (x₂ : F) e * A.ψ v (algebraMap F (v.adicCompletion F)
      (-((y : F) * (x₂ : F) / (primeGen R v : F)))) := by
  have hresDiff : residue v ((x₁ : F) - (x₂ : F)) = 0 := by
    have hsum := poissonAux_euler_residue_add_integral v
      ((x₁ : F) - (x₂ : F)) (x₂ : F)
      ((x₁ - x₂).property v hv) (x₂.property v hv)
    have hident : ((x₁ : F) - (x₂ : F)) + (x₂ : F) = (x₁ : F) := by ring
    rw [hident] at hsum
    have hsum' : residue v ((x₁ : F) - (x₂ : F)) + residue v (x₂ : F) =
        0 + residue v (x₂ : F) := by
      simpa using hsum.symm.trans hres
    exact add_right_cancel hsum'
  have hvalDiff := poissonAux_euler_residue_zero_valuation_bound D v hv (x₁ - x₂) hresDiff
  have hyVal : HeightOneSpectrum.valuation F v (y : F) ≤ 1 := y.property v hv
  have hvalProd : HeightOneSpectrum.valuation F v
      ((y : F) * ((x₁ : F) - (x₂ : F))) ≤ WithZero.exp (-1 : ℤ) := by
    rw [(v.valuation F).map_mul]
    calc
      HeightOneSpectrum.valuation F v (y : F) *
          HeightOneSpectrum.valuation F v ((x₁ : F) - (x₂ : F)) ≤
          1 * WithZero.exp (-1 : ℤ) :=
        mul_le_mul hyVal hvalDiff (zero_le) (zero_le)
      _ = WithZero.exp (-1 : ℤ) := one_mul _
  have hpVal := poissonAux_euler_primeGen_valuation R v hv
  have hpPos : 0 < HeightOneSpectrum.valuation F v (primeGen R v : F) := by
    rw [hpVal]
    exact lt_of_le_of_ne zero_le (Ne.symm WithZero.exp_ne_zero)
  have harg : -((y : F) * (x₁ : F) / (primeGen R v : F)) -
      -((y : F) * (x₂ : F) / (primeGen R v : F)) =
        -((y : F) * ((x₁ : F) - (x₂ : F)) / (primeGen R v : F)) := by
    field_simp [Units.ne_zero (primeGen R v)]
    ring
  have hargVal : HeightOneSpectrum.valuation F v
      (-((y : F) * (x₁ : F) / (primeGen R v : F)) -
        -((y : F) * (x₂ : F) / (primeGen R v : F))) ≤ 1 := by
    rw [harg, (v.valuation F).map_neg, map_div₀]
    exact (div_le_one₀ hpPos).2 (by rw [hpVal]; exact hvalProd)
  have hpsi := poissonAux_euler_addchar_congr_integral A v
      (-((y : F) * (x₁ : F) / (primeGen R v : F)))
      (-((y : F) * (x₂ : F) / (primeGen R v : F))) hargVal
  have hchi := poissonAux_euler_chiPow_residue_congr D S v (x₁ : F) (x₂ : F) e hres
  rw [hchi, hpsi]

lemma poissonAux_euler_primePower_localT_sum (v : FinPlace F) (hv : v ∉ S.Sf)
    (t : ℕ) (ht : 0 < t) (e : ℤ) (y : S.R)
    [instQt : Fintype (ResidueRing R.exterior
      (R.exterior.pow (R.exterior.prime v hv) t))] :
    let pi := R.exterior.prime v hv
    let It := R.exterior.pow pi t
    let Qt := ResidueRing R.exterior It
    letI : Fintype Qt := instQt
    ∑ x : Qt,
      chiPow D v (x.out : F) e * A.ψ v (algebraMap F (v.adicCompletion F)
        (-((y : F) * (x.out : F) / (primeGen R v : F) ^ 1))) =
      (qI v.asIdeal : ℂ) ^ (t - 1) * localT R v e (y : F) := by
  classical
  letI := bridgeResidueField v
  letI := bridgeResidueFintype v
  let pi := R.exterior.prime v hv
  let It := R.exterior.pow pi t
  let Qt := ResidueRing R.exterior It
  let Q1 := ResidueRing R.exterior pi
  letI : Fintype Qt := instQt
  letI : Fintype Q1 := R.exterior.residueFinite pi
  obtain ⟨rho, hrho, hrhoMk⟩ := poissonAux_euler_primePower_reduction R v hv t ht
  have hcardQt : @Fintype.card Qt instQt = Ideal.absNorm v.asIdeal ^ t := by
    have hinst : instQt = R.exterior.residueFinite It := Subsingleton.elim _ _
    calc
      @Fintype.card Qt instQt = @Fintype.card Qt (R.exterior.residueFinite It) := by
        rw [hinst]
      _ = Ideal.absNorm v.asIdeal ^ t := by
        simpa [Qt, It, pi] using poissonAux_euler_residue_card_pow R v hv t
  have hcardQ1 : @Fintype.card Q1 (R.exterior.residueFinite pi) =
      Ideal.absNorm v.asIdeal := by
    change @Fintype.card _ (R.exterior.residueFinite pi) = _
    rw [R.exterior.residue_card, R.exterior.prime_val]
  obtain ⟨resEq, hresEqBij, hresEqMk⟩ := poissonAux_euler_residueRing_bijective R v hv
  have hresReduce (x : Qt) : resEq (rho x) = residue v (x.out : F) := by
    have hxmk : rho x = Ideal.Quotient.mk
        (Ideal.span {R.exterior.genR pi}) x.out := by
      calc
        rho x = rho (Ideal.Quotient.mk (Ideal.span {R.exterior.genR It}) x.out) :=
          congrArg rho (Ideal.Quotient.mk_out x).symm
        _ = Ideal.Quotient.mk (Ideal.span {R.exterior.genR pi}) x.out := hrhoMk x.out
    rw [hxmk]
    exact hresEqMk x.out
  let f : Qt →+ Q1 := rho.toAddMonoidHom
  have hcardSum := poissonAux_euler_addHom_card_eq_card_mul_fiber f hrho
  rw [hcardQt, hcardQ1] at hcardSum
  have hpow : Ideal.absNorm v.asIdeal ^ t =
      Ideal.absNorm v.asIdeal * Ideal.absNorm v.asIdeal ^ (t - 1) := by
    have ht' : (t - 1) + 1 = t := by omega
    calc
      _ = Ideal.absNorm v.asIdeal ^ ((t - 1) + 1) :=
        congrArg (fun n : ℕ => Ideal.absNorm v.asIdeal ^ n) ht'.symm
      _ = Ideal.absNorm v.asIdeal ^ (t - 1) * Ideal.absNorm v.asIdeal := by rw [pow_succ]
      _ = _ := Nat.mul_comm _ _
  have hfiber0 : Fintype.card {x : Qt // f x = 0} =
      Ideal.absNorm v.asIdeal ^ (t - 1) := by
    have hqpos : 0 < Ideal.absNorm v.asIdeal :=
      lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm v)
    rw [hpow] at hcardSum
    exact Nat.mul_left_cancel hqpos hcardSum.symm
  have hfiber (b : Q1) : Fintype.card {x : Qt // rho x = b} =
      Ideal.absNorm v.asIdeal ^ (t - 1) := by
    simpa [f] using (poissonAux_euler_addHom_fiber_card f hrho b).trans hfiber0
  let liftResidue : (𝓞 F ⧸ v.asIdeal) → S.R := fun z =>
    ⟨algebraMap (𝓞 F) F z.out, fun w hw => w.valuation_le_one z.out⟩
  have hresLift (z : 𝓞 F ⧸ v.asIdeal) :
      residue v ((liftResidue z : S.R) : F) = z := by
    change residue v (algebraMap (𝓞 F) F z.out) = z
    calc
      _ = Ideal.Quotient.mk v.asIdeal z.out :=
        (a2_bridge_SYMBOL D S).residue_algebraMap v z.out
      _ = z := Ideal.Quotient.mk_out z
  let G' : (𝓞 F ⧸ v.asIdeal) → ℂ := fun z =>
    chiPow D v ((liftResidue z : S.R) : F) e *
      A.ψ v (algebraMap F (v.adicCompletion F)
        (-((y : F) * ((liftResidue z : S.R) : F) / (primeGen R v : F))))
  let g : Qt → ℂ := fun x =>
    chiPow D v (x.out : F) e * A.ψ v (algebraMap F (v.adicCompletion F)
      (-((y : F) * (x.out : F) / (primeGen R v : F))))
  have hconst (x₁ x₂ : Qt) (h : rho x₁ = rho x₂) : g x₁ = g x₂ := by
    have hres : residue v (x₁.out : F) = residue v (x₂.out : F) := by
      rw [← hresReduce x₁, h, hresReduce x₂]
    simpa [g] using poissonAux_euler_localFactor_residue_congr R v hv y x₁.out x₂.out e hres
  have hpoint (b : Q1) :
      g (Classical.choose (hrho b)) = G' (resEq b) := by
    let x₀ : Qt := Classical.choose (hrho b)
    have hx₀ : rho x₀ = b := Classical.choose_spec (hrho b)
    have hres : residue v (x₀.out : F) =
        residue v ((liftResidue (resEq b) : S.R) : F) := by
      calc
        _ = resEq (rho x₀) := (hresReduce x₀).symm
        _ = resEq b := by rw [hx₀]
        _ = _ := (hresLift (resEq b)).symm
    simpa [g, G', x₀] using
      poissonAux_euler_localFactor_residue_congr R v hv y x₀.out
        (liftResidue (resEq b)) e hres
  have hfiberSum : ∑ x : Qt, g x =
      ∑ b : Q1,
        Fintype.card {x : Qt // rho x = b} • G' (resEq b) := by
    calc
      _ = ∑ b : Q1,
          Fintype.card {x : Qt // rho x = b} • g (Classical.choose (hrho b)) :=
        poissonAux_euler_sum_fiberwise_const rho hrho g hconst
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [hpoint b]
  have hfactor :
      ∑ b : Q1, Fintype.card {x : Qt // rho x = b} • G' (resEq b) =
        (qI v.asIdeal : ℂ) ^ (t - 1) *
          ∑ z : 𝓞 F ⧸ v.asIdeal, G' z := by
    have hcardComplex (b : Q1) :
        (Fintype.card {x : Qt // rho x = b} : ℂ) =
          (qI v.asIdeal : ℂ) ^ (t - 1) := by
      rw [hfiber b]
      simp [qI]
    calc
      _ = ∑ b : Q1,
          (qI v.asIdeal : ℂ) ^ (t - 1) * G' (resEq b) := by
        apply Finset.sum_congr rfl
        intro b hb
        calc
          _ = (Fintype.card {x : Qt // rho x = b} : ℂ) * G' (resEq b) := by simp
          _ = _ := by rw [hcardComplex b]
      _ = (qI v.asIdeal : ℂ) ^ (t - 1) *
          ∑ b : Q1, G' (resEq b) := by rw [Finset.mul_sum]
      _ = _ := by
        exact congrArg (fun z : ℂ =>
          (qI v.asIdeal : ℂ) ^ (t - 1) * z)
          (Fintype.sum_equiv (Equiv.ofBijective resEq hresEqBij)
            _ _ (by intro z; rfl))
  have hG : ∑ z : 𝓞 F ⧸ v.asIdeal, G' z = localT R v e (y : F) := by
    unfold localT
    rw [a2_bridge_FINITE_CHAR_finsum]
  calc
    _ = ∑ x : Qt, g x := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [g, pow_one]
    _ = (qI v.asIdeal : ℂ) ^ (t - 1) * localT R v e (y : F) := by
      rw [hfiberSum, hfactor, hG]


end PoissonSupplementary

end ArtinPrimitiveRoots.A2
