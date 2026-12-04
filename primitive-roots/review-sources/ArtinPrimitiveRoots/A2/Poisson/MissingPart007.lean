import ArtinPrimitiveRoots.A2.Poisson.MissingPart006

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
theorem poissonAux_po_chiIdealPow_US_six (D : FieldData F) (S : SData F CE condη)
    (I : Ideal (𝓞 F)) (hI : S.IsExterior I) (u : S.US) (x : S.R) :
    chiIdealPow D I (((u : Fˣ) : F) ^ 6 * (x : F)) 1 =
      chiIdealPow D I (x : F) 1 := by
  let SB := a2_bridge_SYMBOL D S
  have hu (v : FinPlace F) (hvI : v.asIdeal ∣ I) :
      HeightOneSpectrum.valuation F v ((u : Fˣ) : F) = 1 := by
    have hvS : v ∉ S.Sf := fun hv => hI.2 v hv (Ideal.le_of_dvd hvI)
    exact u.property v hvS
  have hmul : chiIdealPow D I ((((u : Fˣ) : F) ^ 6) * (x : F)) 1 =
      chiIdealPow D I (((u : Fˣ) : F) ^ 6) 1 * chiIdealPow D I (x : F) 1 :=
    SB.ideal_element_mul I hI (((u : Fˣ) : F) ^ 6) (x : F) 1 (by
      intro v hvI
      have hvS : v ∉ S.Sf := fun hv => hI.2 v hv (Ideal.le_of_dvd hvI)
      constructor
      · rw [map_pow, hu v hvI]
        norm_num
      · exact x.property v hvS)
  rw [poissonAux_po_chiIdealPow_sixArg D S I hI ((u : Fˣ) : F) hu, one_mul] at hmul
  exact hmul

def poissonAux_po_probe_actUnit (S : SData F CE condη) : Gamma S →* S.FSˣ :=
  S.diagU.comp (S.US.subtype.comp (Gamma S).subtype)

instance poissonAux_po_probe_smul (S : SData F CE condη) : SMul (Gamma S) S.FS :=
  ⟨fun γ y => (poissonAux_po_probe_actUnit S γ : S.FS) * y⟩

instance poissonAux_po_probe_mulAction (S : SData F CE condη) : MulAction (Gamma S) S.FS where
  one_smul := by
    intro y
    change (poissonAux_po_probe_actUnit S 1 : S.FS) * y = y
    simp [poissonAux_po_probe_actUnit]
  mul_smul := by
    intro γ δ y
    change (poissonAux_po_probe_actUnit S (γ * δ) : S.FS) * y =
      (poissonAux_po_probe_actUnit S γ : S.FS) * ((poissonAux_po_probe_actUnit S δ : S.FS) * y)
    rw [map_mul]
    simp [mul_assoc]

instance poissonAux_po_probe_measurableConstSMul (S : SData F CE condη) :
    MeasurableConstSMul (Gamma S) S.FS :=
  ⟨fun γ => by
    change Measurable (fun y : S.FS => (poissonAux_po_probe_actUnit S γ : S.FS) * y)
    exact (continuous_const.mul continuous_id).measurable⟩

theorem poissonAux_po_probe_measurePreserving (γ : Gamma S) :
    MeasurePreserving (fun y : S.FS => γ • y)
      (R.sheets.sheet 1) (R.sheets.sheet 1) := by
  refine ⟨(continuous_const.mul continuous_id).measurable, ?_⟩
  change Measure.map (fun y : S.FS => (poissonAux_po_probe_actUnit S γ : S.FS) * y)
    (R.sheets.sheet 1) = R.sheets.sheet 1
  have hnorm : S.absS (poissonAux_po_probe_actUnit S γ : S.FS) = 1 :=
    (a2_bridge_NORM D S).2.2.2.1 (γ.1 : S.US)
  have htrans := R.sheets.sheet_translate (poissonAux_po_probe_actUnit S γ) 1 (by norm_num)
  rw [hnorm, one_mul] at htrans
  exact htrans

instance poissonAux_po_probe_smulInvariantMeasure :
    SMulInvariantMeasure (Gamma S) S.FS (R.sheets.sheet 1) :=
  ⟨fun γ E hE => (poissonAux_po_probe_measurePreserving (R := R) γ).measure_preimage
      hE.nullMeasurableSet⟩

set_option maxHeartbeats 3000000 in
theorem poissonAux_po_probe_fundamentalDomain (O : Set S.FS)
    (hO : IsFundamentalAt (S := S) O 1) :
    MeasureTheory.IsFundamentalDomain (Gamma S) O (R.sheets.sheet 1) := by
  classical
  have hMP (γ : Gamma S) :
      MeasurePreserving (fun y : S.FS => γ • y)
        (R.sheets.sheet 1) (R.sheets.sheet 1) := poissonAux_po_probe_measurePreserving (R := R) γ
  have hQMP (γ : Gamma S) :
      Measure.QuasiMeasurePreserving (fun y : S.FS => γ • y)
        (R.sheets.sheet 1) (R.sheets.sheet 1) :=
    (hMP γ).quasiMeasurePreserving
  apply MeasureTheory.IsFundamentalDomain.mk''
  · exact hO.1.nullMeasurableSet
  · have hcover : ∀ᵐ y ∂(R.sheets.sheet 1), ∃ γ : Gamma S, γ • y ∈ O := by
      filter_upwards [R.sheets.sheet_support 1 (by norm_num)] with y hy
      let u : S.FSˣ := hy.1.unit
      have hval : (u : S.FS) = y := hy.1.unit_spec
      have hnorm : S.absS (u : S.FS) = 1 := by
        simpa [hval] using hy.2
      obtain ⟨δ, hδ, hδuniq⟩ := hO.2.2 u hnorm
      refine ⟨δ⁻¹, ?_⟩
      have hact : (poissonAux_po_probe_actUnit S (δ⁻¹) : S.FS) * y =
          (((S.diagU (δ.1 : Fˣ))⁻¹ * u : S.FSˣ) : S.FS) := by
        simp [poissonAux_po_probe_actUnit, hval]
      change (poissonAux_po_probe_actUnit S (δ⁻¹) : S.FS) * y ∈ O
      rw [hact]
      exact hδ
    exact hcover
  · intro g hg
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    intro y hyImage hyO
    obtain ⟨x, hxO, hgy⟩ := hyImage
    let u : S.FSˣ := (hO.2.1 y hyO).1.unit
    have hval : (u : S.FS) = y := (hO.2.1 y hyO).1.unit_spec
    have hnorm : S.absS (u : S.FS) = 1 := (hO.2.1 y hyO).2
    obtain ⟨γ₀, hγ₀, hγ₀uniq⟩ := hO.2.2 u hnorm
    have hOne : ((S.diagU (1 : Fˣ))⁻¹ * u : S.FSˣ).val ∈ O := by
      simpa [u, hval] using hyO
    have hgy' : (poissonAux_po_probe_actUnit S g : S.FS) * x = (u : S.FS) := by
      calc
        (poissonAux_po_probe_actUnit S g : S.FS) * x = y := hgy
        _ = (u : S.FS) := hval.symm
    have hG : ((S.diagU (g.1 : Fˣ))⁻¹ * u : S.FSˣ).val ∈ O := by
      have hInvEq : (poissonAux_po_probe_actUnit S (g⁻¹) : S.FS) * (u : S.FS) = x := by
        rw [← hgy']
        simp [poissonAux_po_probe_actUnit, mul_assoc]
      change ((poissonAux_po_probe_actUnit S (g⁻¹) : S.FSˣ) * u : S.FSˣ).val ∈ O
      have hvalG : ((poissonAux_po_probe_actUnit S (g⁻¹) : S.FSˣ) * u : S.FSˣ).val = x := hInvEq
      rw [hvalG]
      exact hxO
    have hγ₁ : (1 : Gamma S) = γ₀ := hγ₀uniq 1 hOne
    have hγg : g = γ₀ := hγ₀uniq g hG
    have hEq : (1 : Gamma S) = g := hγ₁.trans hγg.symm
    exact hg hEq.symm
  · exact hQMP

/-- `po:probe-well-defined`, 05:82–112. Finiteness means finite support, not `tsum` definedness.
The generator-independence frequency is restricted to `k : S.R`, since its
residue phase needs integrality. -/
theorem po_probe_well_defined :
  (∀ I (a b : Fˣ), S.IsGen (a : F) I.1 → Bd.Allowed a → S.IsGen (b : F) I.1 → Bd.Allowed b →
    ∀ k : S.R, finiteGaussAt R I a (k : F) = finiteGaussAt R I b (k : F)) ∧
  (∀ X Y Z, 0 < X → 0 < Y → 0 < Z →
    (∀ γ : Gamma S, ∀ t, probeIntegrand R W X Y Z (S.diagU (γ.1 : Fˣ) * t) = probeIntegrand R W X Y Z t) ∧
    (∀ t (s : S.ExtIdeal), (Function.support (fun m : S.R =>
      W.W0 (S.diag (m : F) * ((t * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val))).Finite) ∧
    IntegrableOn (onUnits (probeIntegrand R W X Y Z)) (omegaAt R 1) (R.sheets.sheet 1) ∧
    (∀ O, IsFundamentalAt (S := S) O 1 →
      (∫ y in O, onUnits (probeIntegrand R W X Y Z) y ∂(R.sheets.sheet 1)) = probe R W X Y Z)) ∧
  W.W0 0 = 0 := by
  have hgen :
      (∀ I (a b : Fˣ), S.IsGen (a : F) I.1 → Bd.Allowed a →
        S.IsGen (b : F) I.1 → Bd.Allowed b → ∀ k : S.R,
          finiteGaussAt R I a (k : F) = finiteGaussAt R I b (k : F)) := by
    intro I a b ha haAllowed hb hbAllowed k
    classical
    letI := R.exterior.residueFinite I
    obtain ⟨ε, hε, hrel⟩ :=
      Bd.allowed_unique I.1 a b ⟨ha, haAllowed⟩ ⟨hb, hbAllowed⟩
    let epsUS : S.US := ⟨ε, hε⟩
    let uR : S.Rˣ := Set.unitEquivUnitsInteger (S.Sf : Set (FinPlace F)) F epsUS
    have huR : ((uR : S.R) : F) = (ε : Fˣ) := by rfl
    have habF : (a : F) = ((ε : Fˣ) : F) ^ 6 * (b : F) := by
      have h := congrArg (fun z : Fˣ => (z : F)) hrel
      simpa using h
    let Q : Type := ResidueRing R.exterior I
    let J : Ideal S.R := Ideal.span {R.exterior.genR I}
    let qMap : S.R →+* Q := Ideal.Quotient.mk J
    let uQ : Qˣ := Units.map qMap uR
    let uQ6 : Qˣ := uQ ^ 6
    let e : Q ≃ Q := {
      toFun x := (uQ6 : Q) * x
      invFun x := ((uQ6⁻¹ : Qˣ) : Q) * x
      left_inv := by intro x; simp [mul_assoc]
      right_inv := by intro x; simp [mul_assoc] }
    let fA : Q → ℂ := fun x =>
      chiIdealPow D I.1 (x.out : F) 1 *
        S.e A (S.diag ((k : F) * (x.out : F) / (a : F)))
    let fB : Q → ℂ := fun x =>
      chiIdealPow D I.1 (x.out : F) 1 *
        S.e A (S.diag ((k : F) * (x.out : F) / (b : F)))
    have hmap (x : Q) :
        Ideal.Quotient.mk J ((uR : S.R) ^ 6 * x.out) = e x := by
      simp [e, uQ6, uQ, qMap, Q]
    have hterm : ∀ x : Q, fA (e x) = fB x := by
      intro x
      dsimp [fA, fB]
      let base : S.R := (uR : S.R) ^ 6 * x.out
      have hclass : Ideal.Quotient.mk J base = e x := by
        simpa [base] using hmap x
      have houtClass : Ideal.Quotient.mk J (e x).out = e x :=
        Ideal.Quotient.mk_out _
      have hbaseOut : Ideal.Quotient.mk J base =
          Ideal.Quotient.mk J (e x).out := hclass.trans houtClass.symm
      have hmem : base - (e x).out ∈ J :=
        (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hbaseOut
      obtain ⟨r₀, hr₀⟩ := Ideal.mem_span_singleton'.mp (by simpa [J] using hmem)
      let r : S.R := -r₀
      have hout : (e x).out = base + R.exterior.genR I * r := by
        dsimp [r]
        calc
          _ = base - (base - (e x).out) := by ring
          _ = base - (r₀ * R.exterior.genR I) := by rw [hr₀]
          _ = base + R.exterior.genR I * (-r₀) := by ring
      have houtF : ((e x).out : F) =
          ((uR : S.R) : F) ^ 6 * (x.out : F) +
            (R.exterior.genR I : F) * (r : F) := by
        have h := congrArg (fun z : S.R => (z : F)) hout
        simpa [base] using h
      have hdiffF : ((e x).out : F) - (base : F) =
          (R.exterior.genR I : F) * (r : F) := by
        have hdiffR : (e x).out - base = R.exterior.genR I * r := by
          rw [hout]
          ring
        exact congrArg (fun z : S.R => (z : F)) hdiffR
      have hbaseF : (base : F) = ((uR : S.R) : F) ^ 6 * (x.out : F) := by
        dsimp [base]
      have hratioR : ((R.exterior.genR I : F) / (a : F)) ∈ S.R :=
        poissonAux_po_gen_ratio_mem_R R I a ha
      let ratioR : S.R := ⟨(R.exterior.genR I : F) / (a : F), hratioR⟩
      let z : S.R := k * ratioR * r
      have hz : (z : F) = (k : F) * (R.exterior.genR I : F) * (r : F) / (a : F) := by
        dsimp [z, ratioR]
        field_simp [a.ne_zero]
      have hvS (v : FinPlace F) (hvI : v.asIdeal ∣ I.1) : v ∉ S.Sf :=
        fun hv => I.2.2 v hv (Ideal.le_of_dvd hvI)
      have hchar : chiIdealPow D I.1 ((e x).out : F) 1 =
          chiIdealPow D I.1 (x.out : F) 1 := by
        calc
          chiIdealPow D I.1 ((e x).out : F) 1 =
              chiIdealPow D I.1 (base : F) 1 := by
                apply poissonAux_po_chiIdealPow_congr I.1 I.2 _ _ ?_
                intro v hvI
                refine ⟨(e x).out.property v (hvS v hvI),
                  base.property v (hvS v hvI), ?_⟩
                rw [hdiffF, map_mul]
                have hgenlt := poissonAux_po_gen_lt_one R I v hvI
                have hrv : HeightOneSpectrum.valuation F v (r : F) ≤ 1 :=
                  r.property v (hvS v hvI)
                calc
                  _ ≤ HeightOneSpectrum.valuation F v (R.exterior.genR I : F) * 1 :=
                    mul_le_mul_of_nonneg_left hrv (by exact zero_le)
                  _ < 1 := by simpa using hgenlt
          _ = chiIdealPow D I.1 (((uR : S.R) : F) ^ 6 * (x.out : F)) 1 := by
                rw [hbaseF]
          _ = chiIdealPow D I.1 (x.out : F) 1 := by
                simpa [huR] using
                  poissonAux_po_chiIdealPow_US_six D S I.1 I.2 epsUS x.out
      have hphaseAlg : (k : F) * ((e x).out : F) / (a : F) =
          (k : F) * (x.out : F) / (b : F) + (k : F) *
            (R.exterior.genR I : F) * (r : F) / (a : F) := by
        rw [houtF, huR, habF]
        field_simp [a.ne_zero, b.ne_zero, (ε : Fˣ).ne_zero]
      have hphaseDiag : S.diag ((k : F) * ((e x).out : F) / (a : F)) =
          S.diag ((k : F) * (x.out : F) / (b : F)) + S.diag (z : F) := by
        rw [hphaseAlg, ← hz]
        exact map_add _ _ _
      have hphase : S.e A (S.diag ((k : F) * ((e x).out : F) / (a : F))) =
          S.e A (S.diag ((k : F) * (x.out : F) / (b : F))) := by
        rw [hphaseDiag, poissonAux_po_e_add S A, poissonAux_po_e_diagR_one S D A z]
        simp
      rw [hchar, hphase]
    change (∑ᶠ x : Q, fA x) = ∑ᶠ x : Q, fB x
    rw [finsum_eq_sum_of_fintype fA, finsum_eq_sum_of_fintype fB]
    exact Fintype.sum_bijective e.symm e.symm.bijective fA fB (by
      intro x
      simpa using hterm (e.symm x))
  constructor
  · exact hgen
  · constructor
    · intro X Y Z hX hY hZ
      have hInvariant :
          (∀ γ : Gamma S, ∀ t : S.FSˣ,
            probeIntegrand R W X Y Z (S.diagU (γ.1 : Fˣ) * t) =
              probeIntegrand R W X Y Z t) := by
        intro γ t
        obtain ⟨eps, heps⟩ := γ.2
        have heps6 : eps ^ 6 = γ.1 := by
          simpa [sixthPowerOnUS] using heps
        let gammaF : Fˣ := (γ.1 : Fˣ)
        have hgammaF : gammaF = (eps : Fˣ) ^ 6 := by
          exact congrArg (fun u : S.US => (u : Fˣ)) heps6.symm
        have hgammaVal (v : FinPlace F) (hv : v ∉ S.Sf) :
            HeightOneSpectrum.valuation F v (gammaF : F) = 1 :=
          (γ.1).property v hv
        have hdiagGamma : S.diagU gammaF ∈
            (powMonoidHom 6 : S.FSˣ →* S.FSˣ).range := by
          refine ⟨S.diagU (eps : Fˣ), ?_⟩
          calc
            (S.diagU (eps : Fˣ)) ^ 6 = S.diagU ((eps : Fˣ) ^ 6) := by simp
            _ = S.diagU gammaF := by rw [← hgammaF]
        have hquotGamma : (QuotientGroup.mk (S.diagU gammaF) : S.V) = 1 :=
          (QuotientGroup.eq_one_iff _).2 hdiagGamma
        have hallowedDiv (a : Fˣ) (ha : Bd.Allowed a) :
            Bd.Allowed (a / gammaF) := by
          have hclass : (QuotientGroup.mk (S.diagU (a / gammaF)) : S.V) =
              QuotientGroup.mk (S.diagU a) := by
            simp [map_div, hquotGamma]
          change (QuotientGroup.mk (S.diagU (a / gammaF)) : S.V) ∈ Bd.B
          rw [hclass]
          exact ha
        have hgenDiv (s : S.ExtIdeal) (a : Fˣ)
            (ha : S.IsGen (a : F) s.1) : S.IsGen ((a / gammaF : Fˣ) : F) s.1 := by
          refine ⟨ha.1, (a / gammaF).ne_zero, ?_⟩
          intro v hv
          have hcountGamma : FractionalIdeal.count F v
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (gammaF : F)) = 0 := by
            rw [poissonAux_po_count_spanSingleton_eq_neg_log_valuation v (gammaF : F) gammaF.ne_zero,
              hgammaVal v hv]
            simp
          have hcount := poissonAux_po_count_spanSingleton_div v (a : F) (gammaF : F)
            ha.2.1 gammaF.ne_zero
          rw [ha.2.2 v hv, hcountGamma] at hcount
          simpa using hcount
        have hgaussScale (s : S.ExtIdeal) (m : S.R) :
            finiteGauss R s (-((gammaF : F) * (m : F))) =
              finiteGaussAt R s (bc.gen s / gammaF) (-(m : F)) := by
          letI := R.exterior.residueFinite s
          unfold finiteGauss finiteGaussAt
          apply finsum_congr
          intro x
          have harg :
              (-((gammaF : F) * (m : F))) * (x.out : F) / (bc.gen s : F) =
                (-(m : F)) * (x.out : F) / ((bc.gen s / gammaF : Fˣ) : F) := by
            simp only [Units.val_div_eq_div_val]
            field_simp [gammaF.ne_zero, (bc.gen s).ne_zero]
          rw [harg]
        have hgaussInv (s : S.ExtIdeal) (m : S.R) :
            finiteGauss R s (-((gammaF : F) * (m : F))) =
              finiteGauss R s (-(m : F)) := by
          calc
            finiteGauss R s (-((gammaF : F) * (m : F))) =
                finiteGaussAt R s (bc.gen s / gammaF) (-(m : F)) := hgaussScale s m
            _ = finiteGaussAt R s (bc.gen s) (-(m : F)) :=
              hgen s (bc.gen s / gammaF) (bc.gen s)
                (hgenDiv s (bc.gen s) (bc.gen_spec s).1)
                (hallowedDiv (bc.gen s) (bc.gen_spec s).2)
                (bc.gen_spec s).1 (bc.gen_spec s).2 (-m : S.R)
            _ = finiteGauss R s (-(m : F)) := rfl
        have hBmInv (m : S.R) :
            Bm D S A ϑ (cgen R) ((gammaF : F) * (m : F)) Z =
              Bm D S A ϑ (cgen R) (m : F) Z := by
          unfold Bm
          apply tsum_congr
          intro p
          have hAext : S.IsExterior (p.1.1 * p.2.1 ^ 3) := by
            simpa [Aideal, R.exterior.mul_val, R.exterior.ofSqf_val,
              R.exterior.pow_val] using (Aideal R p.1 p.2).2
          have hchi : chiIdealPow D (p.1.1 * p.2.1 ^ 3)
              ((gammaF : F) * (m : F)) 1 =
                chiIdealPow D (p.1.1 * p.2.1 ^ 3) (m : F) 1 := by
            rw [hgammaF]
            exact poissonAux_po_chiIdealPow_US_six D S (p.1.1 * p.2.1 ^ 3) hAext eps m
          rw [hchi]
        let gammaR : S.Rˣ := Set.unitEquivUnitsInteger (S.Sf : Set (FinPlace F)) F γ.1
        have hgammaR : ((gammaR : S.R) : F) = (gammaF : F) := by rfl
        let em : S.R ≃ S.R := {
          toFun m := (gammaR : S.R) * m
          invFun m := ((gammaR⁻¹ : S.Rˣ) : S.R) * m
          left_inv := by intro m; simp [mul_assoc]
          right_inv := by intro m; simp [mul_assoc] }
        have hdiagGammaVal : S.diag (gammaF : F) = (S.diagU gammaF : S.FS) := by rfl
        have hWarg (s : S.ExtIdeal) (m : S.R) :
            S.diag ((gammaF : F) * (m : F)) *
                (((S.diagU gammaF * t) * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val =
              S.diag (m : F) * ((t * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val := by
          calc
            _ = (S.diagU gammaF : S.FS) * S.diag (m : F) *
                (((S.diagU gammaF * t) * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val := by
                  rw [map_mul, hdiagGammaVal]
            _ = _ := by simp [mul_assoc, mul_left_comm, mul_comm]
        let fLeft (s : S.ExtIdeal) (m : S.R) : ℂ :=
          (qI s.1 ^ (-(1 / 2 : ℝ)) : ℝ) * finiteGauss R s (-(m : F)) *
            W.W0 (S.diag (m : F) *
              (((S.diagU gammaF * t) * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val) *
            Bm D S A ϑ (cgen R) (m : F) Z
        let fRight (s : S.ExtIdeal) (m : S.R) : ℂ :=
          (qI s.1 ^ (-(1 / 2 : ℝ)) : ℝ) * finiteGauss R s (-(m : F)) *
            W.W0 (S.diag (m : F) *
              ((t * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val) *
            Bm D S A ϑ (cgen R) (m : F) Z
        have htermSum (s : S.ExtIdeal) (m : S.R) :
            fLeft s (em m) = fRight s m := by
          dsimp [fLeft, fRight]
          have hGauss : finiteGauss R s (-((em m : S.R) : F)) =
              finiteGauss R s (-(m : F)) := by
            simpa [em, hgammaR] using hgaussInv s m
          have hB : Bm D S A ϑ (cgen R) ((em m : S.R) : F) Z =
              Bm D S A ϑ (cgen R) (m : F) Z := by
            simpa [em, hgammaR] using hBmInv m
          have hargW : S.diag ((em m : S.R) : F) *
                (((S.diagU gammaF * t) * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val =
              S.diag (m : F) * ((t * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val := by
            simpa [em, hgammaR] using hWarg s m
          rw [hGauss, hargW, hB]
        have hinner (s : S.ExtIdeal) :
            (∑' m : S.R, fLeft s m) = ∑' m : S.R, fRight s m := by
          calc
            _ = ∑' m : S.R, fLeft s (em m) := (em.tsum_eq (fun m => fLeft s m)).symm
            _ = _ := tsum_congr (htermSum s)
        unfold probeIntegrand
        apply congrArg (fun z : ℂ => (Y : ℂ)⁻¹ * z)
        apply tsum_congr
        intro s
        rw [hinner s]
      constructor
      · exact hInvariant
      · constructor
        · intro t s
          exact poissonAux_po_probe_row_support_finite R W X t s
        · constructor
          · have hOuterSupport :
                (Function.support (fun s : S.ExtIdeal => W.W1 (qI s.1 / Y))).Finite := by
              classical
              have hcompact : IsCompact (tsupport W.W1) := W.W1_compact
              obtain ⟨B, hB⟩ :=
                (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hcompact.isBounded
              let cutoff : ℝ := Y * max B 1
              have hcutoff : 0 ≤ cutoff := by dsimp [cutoff]; positivity
              have hfinite := a2_bridge_COUNT_finite S cutoff hcutoff
              apply hfinite.1.subset
              intro I hI
              have hts : qI I.1 / Y ∈ tsupport W.W1 := by
                apply subset_closure
                exact Function.mem_support.mpr hI
              have hball := hB hts
              have hdist : dist (qI I.1 / Y) 0 ≤ B := by
                simpa only [Metric.mem_closedBall, dist_zero_right] using hball
              have hfrac : qI I.1 / Y ≤ max B 1 := by
                calc
                  qI I.1 / Y ≤ |qI I.1 / Y| := le_abs_self _
                  _ = dist (qI I.1 / Y) 0 := by
                    simpa only [sub_zero] using (Real.dist_eq (qI I.1 / Y) 0).symm
                  _ ≤ B := hdist
                  _ ≤ max B 1 := le_max_left _ _
              have hq : qI I.1 ≤ cutoff := by
                dsimp [cutoff]
                calc
                  qI I.1 ≤ max B 1 * Y := (div_le_iff₀ hY).mp hfrac
                  _ = Y * max B 1 := by ring
              simpa [qI, idealNorm] using hq
            let Sfin : Finset S.ExtIdeal := hOuterSupport.toFinset
            obtain ⟨K0, hK0, hOmegaK⟩ := R.sheets.omega_bounded
            have hOmegaClosureK : closure R.sheets.omega ⊆ K0 :=
              closure_minimal hOmegaK hK0.isClosed
            let OmegaClosure : Set S.FS := closure R.sheets.omega
            have hOmegaClosureCompact : IsCompact OmegaClosure :=
              hK0.of_isClosed_subset isClosed_closure hOmegaClosureK
            have hOmegaClosureNorm : ∀ y ∈ OmegaClosure, S.absS y = 1 := by
              have hclosed : IsClosed {y : S.FS | S.absS y = 1} :=
                isClosed_singleton.preimage (poissonAux_po_absS_continuous S)
              have hsub : R.sheets.omega ⊆ {y : S.FS | S.absS y = 1} := by
                intro y hy
                exact (R.sheets.omega_norm y hy).2
              exact closure_minimal hsub hclosed
            let a0 : S.FSˣ := R.sheets.ellU 1
            let Kdom : Set S.FS := (fun y : S.FS => (a0 : S.FS) * y) '' OmegaClosure
            have hKdom : IsCompact Kdom := by
              change IsCompact ((fun y : S.FS => (a0 : S.FS) * y) '' OmegaClosure)
              exact hOmegaClosureCompact.image (continuous_const.mul continuous_id)
            have hKdomUnit : ∀ y ∈ Kdom, IsUnit y := by
              intro y hy
              rcases hy with ⟨x, hx, rfl⟩
              exact a0.isUnit.mul (poissonAux_po_absS_one_isUnit S x (hOmegaClosureNorm x hx))
            have hOmegaAtK : omegaAt R 1 ⊆ Kdom := by
              intro y hy
              rcases hy with ⟨x, hx, rfl⟩
              exact ⟨x, subset_closure hx, rfl⟩
            let rowFin : S.ExtIdeal → Finset S.R := fun s =>
              (poissonAux_po_probe_rows_on_compact R W X s Kdom hKdom).toFinset
            let innerTerm (s : S.ExtIdeal) (u : S.FSˣ) (m : S.R) : ℂ :=
              (qI s.1 ^ (-(1 / 2 : ℝ)) : ℝ) * finiteGauss R s (-(m : F)) *
                W.W0 (S.diag (m : F) *
                  ((u * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val) *
                Bm D S A ϑ (cgen R) (m : F) Z
            let outerTerm (u : S.FSˣ) (s : S.ExtIdeal) : ℂ :=
              W.W1 (qI s.1 / Y) * ((qI s.1 * X) ^ (-(1 / 2 : ℝ)) : ℝ) *
                ∑' m : S.R, innerTerm s u m
            let outerFiniteTerm (u : S.FSˣ) (s : S.ExtIdeal) : ℂ :=
              W.W1 (qI s.1 / Y) * ((qI s.1 * X) ^ (-(1 / 2 : ℝ)) : ℝ) *
                ∑ m ∈ rowFin s, innerTerm s u m
            let approxUnit (u : S.FSˣ) : ℂ :=
              (Y : ℂ)⁻¹ * ∑ s ∈ Sfin, outerFiniteTerm u s
            have hrowMem (s : S.ExtIdeal) (u : S.FSˣ)
                (hu : (u : S.FS) ∈ Kdom) (m : S.R)
                (hm : W.W0 (S.diag (m : F) *
                  ((u * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val) ≠ 0) :
                m ∈ rowFin s := by
              apply (poissonAux_po_probe_rows_on_compact R W X s Kdom hKdom).mem_toFinset.mpr
              exact ⟨u, hu, hm⟩
            have hInnerTrunc (s : S.ExtIdeal) (u : S.FSˣ)
                (hu : (u : S.FS) ∈ Kdom) :
                (∑' m : S.R, innerTerm s u m) = ∑ m ∈ rowFin s, innerTerm s u m := by
              apply tsum_eq_sum
              intro m hm
              by_cases hW : W.W0 (S.diag (m : F) *
                  ((u * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val) = 0
              · change innerTerm s u m = 0
                dsimp [innerTerm]
                rw [hW]
                simp
              · exact (hm (hrowMem s u hu m hW)).elim
            have hOuterTrunc (u : S.FSˣ) :
                (∑' s : S.ExtIdeal, outerTerm u s) = ∑ s ∈ Sfin, outerTerm u s := by
              apply tsum_eq_sum
              intro s hs
              by_cases hW : W.W1 (qI s.1 / Y) = 0
              · simp [outerTerm, hW]
              · have hmem : s ∈ Sfin :=
                  hOuterSupport.mem_toFinset.mpr (Function.mem_support.mpr hW)
                exact (hs hmem).elim
            have hOuterFinCong (u : S.FSˣ) (hu : (u : S.FS) ∈ Kdom) :
                (∑ s ∈ Sfin, outerTerm u s) = ∑ s ∈ Sfin, outerFiniteTerm u s := by
              apply Finset.sum_congr rfl
              intro s hs
              simp only [outerTerm, outerFiniteTerm]
              rw [hInnerTrunc s u hu]
            have hApproxEq (u : S.FSˣ) (hu : (u : S.FS) ∈ Kdom) :
                probeIntegrand R W X Y Z u = approxUnit u := by
              change (Y : ℂ)⁻¹ * (∑' s : S.ExtIdeal, outerTerm u s) = approxUnit u
              rw [hOuterTrunc u, hOuterFinCong u hu]

            have hW0cont : Continuous W.W0 := poissonAux_po_probe_weight_continuous W
            have hWtermCont (s : S.ExtIdeal) (m : S.R) :
                Continuous (fun u : S.FSˣ => W.W0 (S.diag (m : F) *
                  ((u * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val)) := by
              have hInv : Continuous (fun u : S.FSˣ =>
                  (u * R.sheets.ellU (qI s.1 * X))⁻¹) :=
                continuous_inv.comp (continuous_id.mul continuous_const)
              have hvalInv : Continuous (fun u : S.FSˣ =>
                  (((u * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ) : S.FS)) :=
                Units.continuous_val.comp hInv
              exact hW0cont.comp (continuous_const.mul hvalInv)
            have hInnerCont (s : S.ExtIdeal) :
                Continuous (fun u : S.FSˣ => ∑ m ∈ rowFin s, innerTerm s u m) := by
              apply continuous_finsetSum (rowFin s)
              intro m hm
              dsimp [innerTerm]
              exact ((continuous_const.mul continuous_const).mul (hWtermCont s m)).mul
                continuous_const
            have hOuterFiniteCont :
                Continuous (fun u : S.FSˣ => ∑ s ∈ Sfin, outerFiniteTerm u s) := by
              apply continuous_finsetSum Sfin
              intro s hs
              dsimp [outerFiniteTerm]
              exact (continuous_const.mul continuous_const).mul (hInnerCont s)
            have hApproxCont : Continuous approxUnit := by
              dsimp [approxUnit]
              exact continuous_const.mul hOuterFiniteCont
            let KdomUnits := {y : S.FS // y ∈ Kdom}
            let unitLift : KdomUnits → S.FSˣ :=
              fun y => (hKdomUnit y.1 y.2).unit
            have hvalLift : Continuous (fun y : KdomUnits => (unitLift y : S.FS)) := by
              convert continuous_subtype_val using 1
              funext y
              exact (hKdomUnit y.1 y.2).unit_spec
            have hRingInvK : ContinuousOn (fun y : S.FS => Ring.inverse y) Kdom := by
              have hfin (v : S.Sf) :
                  ContinuousOn (fun y : S.FS => (Ring.inverse y).1 v) Kdom := by
                have hcoord : ContinuousOn (fun y : S.FS => y.1 v) Kdom :=
                  ((continuous_apply v).comp continuous_fst).continuousOn
                have hnz : ∀ y ∈ Kdom, y.1 v ≠ 0 := by
                  intro y hy
                  have hu := hKdomUnit y hy
                  exact (Pi.isUnit_iff.mp (Prod.isUnit_iff.mp hu).1 v).ne_zero
                have hcoordInv : ContinuousOn (fun y : S.FS => (y.1 v)⁻¹) Kdom :=
                  hcoord.inv₀ hnz
                apply hcoordInv.congr
                intro y hy
                simp [Ring.inverse, hKdomUnit y hy]
              have harch (w : InfinitePlace F) :
                  ContinuousOn (fun y : S.FS => (Ring.inverse y).2 w) Kdom := by
                have hcoord : ContinuousOn (fun y : S.FS => y.2 w) Kdom :=
                  ((continuous_apply w).comp continuous_snd).continuousOn
                have hnz : ∀ y ∈ Kdom, y.2 w ≠ 0 := by
                  intro y hy
                  have hu := hKdomUnit y hy
                  exact (Pi.isUnit_iff.mp (Prod.isUnit_iff.mp hu).2 w).ne_zero
                have hcoordInv : ContinuousOn (fun y : S.FS => (y.2 w)⁻¹) Kdom :=
                  hcoord.inv₀ hnz
                apply hcoordInv.congr
                intro y hy
                simp [Ring.inverse, hKdomUnit y hy]
              exact (continuousOn_pi.2 hfin).prodMk (continuousOn_pi.2 harch)
            have hInvLift : Continuous (fun y : KdomUnits =>
                (((unitLift y)⁻¹ : S.FSˣ) : S.FS)) := by
              have hcont :=
                (continuousOn_iff_continuous_domRestrict).mp hRingInvK
              convert hcont using 1
              funext y
              change (((unitLift y)⁻¹ : S.FSˣ) : S.FS) = Ring.inverse y.1
              rw [Ring.inverse_of_isUnit (hKdomUnit y.1 y.2)]
            have hUnitLiftCont : Continuous unitLift :=
              Units.continuous_iff.mpr ⟨hvalLift, hInvLift⟩
            have hRestrictedCont :
                Continuous (fun y : KdomUnits => onUnits (probeIntegrand R W X Y Z) y.1) := by
              convert hApproxCont.comp hUnitLiftCont using 1
              funext y
              have hunit := hKdomUnit y.1 y.2
              have hval : (unitLift y : S.FS) = y.1 := hunit.unit_spec
              have hEq := hApproxEq (unitLift y) (by simpa [hval] using y.2)
              simpa [onUnits, unitLift, hunit] using hEq
            have hRestrictedContOn :
                ContinuousOn (onUnits (probeIntegrand R W X Y Z)) Kdom :=
              (continuousOn_iff_continuous_domRestrict).2 hRestrictedCont
            have hSheet := a2_bridge_SHEET R.sheets 1 (by norm_num)
            have hOmegaMeas : MeasurableSet (omegaAt R 1) := by
              simpa [omegaAt, bridgeOmegaAt] using hSheet.1.1
            have hOmegaMeasure : R.sheets.sheet 1 (omegaAt R 1) ≠ ⊤ := by
              have hlt : R.sheets.sheet 1 (bridgeOmegaAt R.sheets 1) < ⊤ := hSheet.2.1
              simpa [omegaAt, bridgeOmegaAt] using ne_of_lt hlt
            exact hRestrictedContOn.integrableOn_of_subset_isCompact
              hKdom hOmegaMeas hOmegaAtK hOmegaMeasure
          · intro O hO
            classical
            let actUnit : Gamma S →* S.FSˣ := poissonAux_po_probe_actUnit S
            have hSheet := a2_bridge_SHEET R.sheets 1 (by norm_num)
            have hfd (E : Set S.FS) (hE : IsFundamentalAt (S := S) E 1) :
                MeasureTheory.IsFundamentalDomain (Gamma S) E (R.sheets.sheet 1) :=
              poissonAux_po_probe_fundamentalDomain (R := R) E hE
            have hOmegaFund : IsFundamentalAt (S := S) (omegaAt R 1) 1 := by
              exact hSheet.1
            have hInvOnUnits (γ : Gamma S) (y : S.FS) :
                onUnits (probeIntegrand R W X Y Z) (γ • y) =
                  onUnits (probeIntegrand R W X Y Z) y := by
              change onUnits (probeIntegrand R W X Y Z) ((actUnit γ : S.FS) * y) =
                onUnits (probeIntegrand R W X Y Z) y
              by_cases hy : IsUnit y
              · let u : S.FSˣ := hy.unit
                have hval : (u : S.FS) = y := hy.unit_spec
                have hmul : IsUnit ((actUnit γ : S.FS) * y) := (actUnit γ).isUnit.mul hy
                have hmulVal : hmul.unit = actUnit γ * u := by
                  apply Units.ext
                  simp [hval]
                calc
                  onUnits (probeIntegrand R W X Y Z) ((actUnit γ : S.FS) * y) =
                      probeIntegrand R W X Y Z (actUnit γ * u) := by
                        simp [onUnits, hmul, hmulVal]
                  _ = probeIntegrand R W X Y Z u := by
                        simpa [actUnit, poissonAux_po_probe_actUnit] using hInvariant γ u
                  _ = onUnits (probeIntegrand R W X Y Z) y := by
                        simp [onUnits, hy, u]
              · have hmul : ¬ IsUnit ((actUnit γ : S.FS) * y) := by
                  intro h
                  exact hy ((actUnit γ).isUnit.mul_left_iff.mp h)
                simp [onUnits, hy, hmul]
            letI : Countable (Gamma S) := hSheet.2.2
            have hIntegralEq :=
              (hfd O hO).setIntegral_eq (hfd (omegaAt R 1) hOmegaFund) hInvOnUnits
            calc
              (∫ y in O, onUnits (probeIntegrand R W X Y Z) y ∂(R.sheets.sheet 1)) =
                  ∫ y in omegaAt R 1,
                    onUnits (probeIntegrand R W X Y Z) y ∂(R.sheets.sheet 1) := hIntegralEq
              _ = probe R W X Y Z := by rfl
    · exact poissonAux_po_probe_weight_zero W

end Poisson

end ArtinPrimitiveRoots.A2
