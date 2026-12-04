import ArtinPrimitiveRoots.A2.Poisson.MissingPart015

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

section Poisson
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)

variable (W : PoissonWeights (S := S))
local macro "po_weights_sol_private% " id:ident : term =>
  pure (Lean.mkIdent (`ArtinPrimitiveRoots.Proofs.a2_weights_p ++ id.getId))
set_option maxHeartbeats 10000000 in
theorem poissonAux_po_finiteFactor_gamma_invariant
    (s I : S.ExtIdeal) (a : Fˣ) (ha : S.IsGen (a : F) I.1)
    (hallowed : Bd.Allowed a) (h : S.R) (γ : Gamma S) :
    finiteFactor R s I a (((γ.1 : Fˣ) : F) * (h : F)) =
      finiteFactor R s I a (h : F) := by
  classical
  obtain ⟨eps, heps⟩ := γ.2
  have heps6 : eps ^ 6 = γ.1 := by simpa [sixthPowerOnUS] using heps
  let gammaF : Fˣ := (γ.1 : Fˣ)
  have hgammaF : gammaF = (eps : Fˣ) ^ 6 :=
    congrArg (fun u : S.US => (u : Fˣ)) heps6.symm
  let gammaR : S.Rˣ := Set.unitEquivUnitsInteger (S.Sf : Set (FinPlace F)) F γ.1
  have hgammaRVal : ((gammaR : S.Rˣ) : F) = (gammaF : F) := by rfl
  obtain ⟨aR, haR, hSpanI, hSpanTotal, hu⟩ :=
    poissonAux_po_residueProductDecomp R s I a ha hallowed
  let gS : S.R := R.exterior.genR s
  have hgSval : (gS : F) = ((bc.gen s : Fˣ) : F) := R.exterior.genR_val s
  have hgS0 : (gS : F) ≠ 0 := by
    rw [hgSval]
    exact (bc.gen s).ne_zero
  have hgGen0 : (R.exterior.genR s : F) ≠ 0 := by
    simpa [gS] using hgS0
  let J : Ideal S.R := Ideal.span {gS}
  let Q := ResidueRing R.exterior s
  let qMap : S.R →+* Q := Ideal.Quotient.mk J
  let gammaQ : Qˣ := Units.map qMap gammaR
  letI : Fintype Q := R.exterior.residueFinite s
  let e : Q ≃ Q := {
    toFun d := (gammaQ : Q) * d
    invFun d := ((gammaQ⁻¹ : Qˣ) : Q) * d
    left_inv := by intro d; simp [mul_assoc]
    right_inv := by intro d; simp [mul_assoc] }
  have hEclass (d : Q) :
      e d = Ideal.Quotient.mk J ((gammaR : S.R) * d.out) := by
    simp [e, gammaQ, qMap, map_mul]
  let c0 (d : Q) : S.R := h - aR * d.out
  let cGamma (d : Q) : S.R := (gammaR : S.R) * h - aR * d.out
  let cond0 (d : Q) : Prop :=
    ∃ x : S.R, (h : F) - (a : F) * (d.out : F) =
      ((bc.gen s : Fˣ) : F) * (x : F)
  let condGamma (d : Q) : Prop :=
    ∃ x : S.R, ((gammaF : F) * (h : F)) - (a : F) * (d.out : F) =
      ((bc.gen s : Fˣ) : F) * (x : F)
  let arg0 (d : Q) : F :=
    ((h : F) - (a : F) * (d.out : F)) / ((bc.gen s : Fˣ) : F)
  let argGamma (d : Q) : F :=
    ((gammaF : F) * (h : F) - (a : F) * (d.out : F)) /
      ((bc.gen s : Fˣ) : F)
  let term0 (d : Q) : ℂ :=
    if cond0 d then
      chiIdealPow D s.1 (d.out : F) 1 * finiteGaussAt R I a (arg0 d)
    else 0
  let termGamma (d : Q) : ℂ :=
    if condGamma d then
      chiIdealPow D s.1 (d.out : F) 1 * finiteGaussAt R I a (argGamma d)
    else 0
  have hWitness (z : S.R) :
      (∃ x : S.R, (z : F) = (gS : F) * (x : F)) ↔ z ∈ J := by
    constructor
    · rintro ⟨x, hx⟩
      have hxR : z = gS * x := Subtype.ext hx
      apply Ideal.mem_span_singleton'.mpr
      refine ⟨x, ?_⟩
      rw [hxR]
      ring
    · intro hz
      obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hz
      refine ⟨x, ?_⟩
      have hcast := congrArg (fun z : S.R => (z : F)) hx
      calc
        (z : F) = (x : F) * (gS : F) := hcast.symm
        _ = (gS : F) * (x : F) := by ring
  have hCond0Mem (d : Q) : cond0 d ↔ c0 d ∈ J := by
    simpa [cond0, c0, haR, gS, R.exterior.genR_val] using hWitness (c0 d)
  have hCondGammaMem (d : Q) : condGamma d ↔ cGamma d ∈ J := by
    simpa [condGamma, cGamma, haR, hgammaRVal, gS, R.exterior.genR_val] using
      hWitness (cGamma d)
  have hFG0 : finiteFactor R s I a (h : F) = ∑ d : Q, term0 d := by
    unfold finiteFactor
    simp only [finsum_eq_sum_of_fintype]
    rfl
  have hFGamma : finiteFactor R s I a ((gammaF : F) * (h : F)) =
      ∑ d : Q, termGamma d := by
    unfold finiteFactor
    simp only [finsum_eq_sum_of_fintype]
    rfl
  have hpoint (d : Q) : term0 d = termGamma (e d) := by
    let d' : Q := e d
    have hclass : Ideal.Quotient.mk J d'.out =
        Ideal.Quotient.mk J ((gammaR : S.R) * d.out) := by
      calc
        Ideal.Quotient.mk J d'.out = d' := Ideal.Quotient.mk_out d'
        _ = Ideal.Quotient.mk J ((gammaR : S.R) * d.out) := hEclass d
    have hmem : d'.out - (gammaR : S.R) * d.out ∈ J :=
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hclass
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
    have hdOut : d'.out = (gammaR : S.R) * d.out + r * gS := by
      calc
        d'.out = (gammaR : S.R) * d.out +
            (d'.out - (gammaR : S.R) * d.out) := by ring
        _ = (gammaR : S.R) * d.out + r * gS := by rw [← hr]
    have hcGamma : cGamma d' = (gammaR : S.R) * c0 d - aR * r * gS := by
      dsimp [cGamma, c0]
      rw [hdOut]
      ring
    have hArMem : aR * r * gS ∈ J := by
      have hgMem : gS ∈ J := Ideal.mem_span_singleton_self gS
      simpa [mul_assoc] using Ideal.mul_mem_left J (aR * r) hgMem
    have hCondEq : condGamma d' ↔ cond0 d := by
      rw [hCondGammaMem, hCond0Mem]
      constructor
      · intro hc
        have hmul : (gammaR : S.R) * c0 d ∈ J := by
          have hsum : (gammaR : S.R) * c0 d = cGamma d' + aR * r * gS := by
            rw [hcGamma]
            ring
          rw [hsum]
          exact Ideal.add_mem J hc hArMem
        have hinv := Ideal.mul_mem_left J ((gammaR⁻¹ : S.Rˣ) : S.R) hmul
        simpa [mul_assoc] using hinv
      · intro hc
        have hmul := Ideal.mul_mem_left J (gammaR : S.R) hc
        rw [hcGamma]
        exact Ideal.sub_mem J hmul hArMem
    have hcharRep : chiIdealPow D s.1 (d'.out : F) 1 =
        chiIdealPow D s.1 (((gammaR : S.R) * d.out : S.R) : F) 1 :=
      poissonAux_po_chiIdealPow_eq_of_mod R s d'.out ((gammaR : S.R) * d.out) hmem
    have hcharSix : chiIdealPow D s.1
        (((gammaR : S.R) * d.out : S.R) : F) 1 =
        chiIdealPow D s.1 (d.out : F) 1 := by
      have hGammaProd :
          (((gammaR : S.R) * d.out : S.R) : F) = (gammaF : F) * (d.out : F) := by
        simp [hgammaRVal]
      rw [hGammaProd, hgammaF]
      exact poissonAux_po_chiIdealPow_US_six D S s.1 s.2 eps d.out
    have hchar : chiIdealPow D s.1 (d'.out : F) 1 =
        chiIdealPow D s.1 (d.out : F) 1 := hcharRep.trans hcharSix
    by_cases hc : cond0 d
    · obtain ⟨x, hx⟩ := hc
      have hx0 : (c0 d : F) = (gS : F) * (x : F) := by
        simpa [c0, gS, haR, hgSval] using hx
      let xGamma : S.R := (gammaR : S.R) * x - aR * r
      have hxGamma : (cGamma d' : F) = (gS : F) * (xGamma : F) := by
        have h : (cGamma d' : F) =
            ((gammaR : S.R) : F) * (c0 d : F) -
              (aR : F) * (r : F) * (gS : F) := by
          simpa using congrArg (fun z : S.R => (z : F)) hcGamma
        rw [hx0] at h
        dsimp [xGamma]
        calc
          (cGamma d' : F) =
              ((gammaR : S.R) : F) * ((gS : S.R) : F) * (x : F) -
                (aR : F) * (r : F) * (gS : F) := by
                  simpa [mul_assoc] using h
          _ = (gS : F) *
                (((gammaR : S.R) : F) * (x : F) - (aR : F) * (r : F)) := by ring
          _ = (gS : F) * (xGamma : F) := by rfl
      have hcGamma' : condGamma d' := by
        refine ⟨xGamma, ?_⟩
        simpa [condGamma, cGamma, haR, hgammaRVal, gS, R.exterior.genR_val] using hxGamma
      have hArg0 : arg0 d = (x : F) := by
        dsimp [arg0]
        rw [← R.exterior.genR_val s]
        have hnum : (h : F) - (a : F) * (d.out : F) = (c0 d : F) := by
          simp [c0, haR]
        rw [hnum, hx0]
        dsimp [gS]
        field_simp [hgGen0]
      have hArgGamma : argGamma d' = (xGamma : F) := by
        dsimp [argGamma]
        rw [← R.exterior.genR_val s]
        have hnum : ((gammaF : F) * (h : F)) - (a : F) * (d'.out : F) =
            (cGamma d' : F) := by
          simp [cGamma, haR, hgammaRVal]
        rw [hnum, hxGamma]
        dsimp [gS]
        field_simp [hgGen0]
      let kGamma : S.R := (gammaR : S.R) * x
      have hKGamma : (kGamma : F) = ((gammaF : F) * (x : F)) := by
        simp [kGamma, hgammaRVal]
      have hXGamma : (xGamma : F) = (kGamma : F) + (a : F) * (-r : S.R) := by
        dsimp [xGamma, kGamma]
        rw [haR]
        ring
      have hGauss : finiteGaussAt R I a (x : F) =
          finiteGaussAt R I a (xGamma : F) := by
        calc
          finiteGaussAt R I a (x : F) =
              finiteGaussAt R I a ((gammaF : F) * (x : F)) :=
                (poissonAux_po_finiteGaussAt_gamma_scale R I a ha γ x).symm
          _ = finiteGaussAt R I a (kGamma : F) := by rw [hKGamma]
          _ = finiteGaussAt R I a ((kGamma : F) + (a : F) * (-r : S.R)) :=
                (poissonAux_po_finiteGaussAt_add_aR R I a kGamma (-r)).symm
          _ = finiteGaussAt R I a (xGamma : F) := by rw [hXGamma]
      have hArgGauss : finiteGaussAt R I a (arg0 d) =
          finiteGaussAt R I a (argGamma d') := by rw [hArg0, hArgGamma, hGauss]
      have hcond0 : cond0 d := ⟨x, hx⟩
      simp [term0, termGamma, d', hcond0, hcGamma', hchar, hArgGauss]
    · have hcGamma' : ¬ condGamma d' := by
        intro hcGamma'
        exact hc ((hCondEq).mp hcGamma')
      simp [term0, termGamma, d', hc, hcGamma']
  have hSum : (∑ d : Q, term0 d) = ∑ d : Q, termGamma d :=
    Fintype.sum_bijective e e.bijective term0 termGamma hpoint
  calc
    finiteFactor R s I a (((gammaF : F) * (h : F))) =
        ∑ d : Q, termGamma d := hFGamma
    _ = ∑ d : Q, term0 d := hSum.symm
    _ = finiteFactor R s I a (h : F) := hFG0.symm


end Poisson

end ArtinPrimitiveRoots.A2
