import ArtinPrimitiveRoots.A2.Poisson.MissingPart013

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
instance poissonAux_po_residueFintype (R0 : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (I : S.ExtIdeal) : Fintype (ResidueRing R0.exterior I) :=
  R0.exterior.residueFinite I

theorem poissonAux_po_finiteGaussAt_add_aR (R0 : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (I : S.ExtIdeal) (a : Fˣ) (k r : S.R) :
    finiteGaussAt R0 I a ((k : F) + (a : F) * (r : F)) =
      finiteGaussAt R0 I a (k : F) := by
  classical
  letI := R0.exterior.residueFinite I
  unfold finiteGaussAt
  simp only [finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro x hx
  have harg : ((k : F) + (a : F) * (r : F)) * (x.out : F) / (a : F) =
      (k : F) * (x.out : F) / (a : F) + (r : F) * (x.out : F) := by
    field_simp [a.ne_zero]
  rw [harg, map_add,
    poissonAux_po_e_add S A (S.diag ((k : F) * (x.out : F) / (a : F)))
      (S.diag ((r : F) * (x.out : F)))]
  have htriv : S.e A (S.diag ((r * x.out : S.R) : F)) = 1 :=
    poissonAux_po_e_diagR_one S D A (r * x.out)
  rw [show (r : F) * (x.out : F) = ((r * x.out : S.R) : F) by simp, htriv]
  simp

theorem poissonAux_po_finiteGaussAt_gamma_scale
    (I : S.ExtIdeal) (a : Fˣ) (ha : S.IsGen (a : F) I.1)
    (γ : Gamma S) (k : S.R) :
    finiteGaussAt R I a (((γ.1 : Fˣ) : F) * (k : F)) =
      finiteGaussAt R I a (k : F) := by
  classical
  obtain ⟨eps, heps⟩ := γ.2
  have heps6 : eps ^ 6 = γ.1 := by simpa [sixthPowerOnUS] using heps
  let gammaF : Fˣ := (γ.1 : Fˣ)
  have hgammaF : gammaF = (eps : Fˣ) ^ 6 :=
    congrArg (fun u : S.US => (u : Fˣ)) heps6.symm
  let gammaR : S.Rˣ := Set.unitEquivUnitsInteger (S.Sf : Set (FinPlace F)) F γ.1
  have hgammaRVal : ((gammaR : S.Rˣ) : F) = (gammaF : F) := by rfl
  let gI : S.R := R.exterior.genR I
  have hgIdiv : ((gI : F) / (a : F)) ∈ S.R :=
    poissonAux_po_gen_ratio_mem_R (R := R) I a ha
  let ratioR : S.R := ⟨(gI : F) / (a : F), hgIdiv⟩
  let Q : Type := ResidueRing R.exterior I
  let J : Ideal S.R := Ideal.span {gI}
  let qMap : S.R →+* Q := Ideal.Quotient.mk J
  let gammaQ : Qˣ := Units.map qMap gammaR
  letI : Fintype Q := R.exterior.residueFinite I
  let e : Q ≃ Q := {
    toFun x := (gammaQ : Q) * x
    invFun x := ((gammaQ⁻¹ : Qˣ) : Q) * x
    left_inv := by intro x; simp [mul_assoc]
    right_inv := by intro x; simp [mul_assoc] }
  have hEclass (x : Q) :
      e x = Ideal.Quotient.mk J ((gammaR : S.R) * x.out) := by
    simp [e, gammaQ, qMap, map_mul]
  let f (x : Q) : ℂ :=
    chiIdealPow D I.1 (x.out : F) 1 *
      S.e A (S.diag (((gammaF : F) * (k : F)) * (x.out : F) / (a : F)))
  let g (x : Q) : ℂ :=
    chiIdealPow D I.1 (x.out : F) 1 *
      S.e A (S.diag ((k : F) * (x.out : F) / (a : F)))
  have hEadd (x y : F) :
      S.e A (S.diag (x + y)) = S.e A (S.diag x) * S.e A (S.diag y) := by
    calc
      S.e A (S.diag (x + y)) = S.e A (S.diag x + S.diag y) := by rw [map_add]
      _ = S.e A (S.diag x) * S.e A (S.diag y) := poissonAux_po_e_add S A _ _
  have hterm (x : Q) : f x = g (e x) := by
    dsimp [f, g]
    have hclass : Ideal.Quotient.mk J (e x).out =
        Ideal.Quotient.mk J ((gammaR : S.R) * x.out) := by
      calc
        Ideal.Quotient.mk J (e x).out = e x := Ideal.Quotient.mk_out (e x)
        _ = Ideal.Quotient.mk J ((gammaR : S.R) * x.out) := hEclass x
    have hmem : (e x).out - (gammaR : S.R) * x.out ∈ J :=
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hclass
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
    have hrep : (e x).out = (gammaR : S.R) * x.out + r * gI := by
      calc
        (e x).out = (gammaR : S.R) * x.out +
            ((e x).out - (gammaR : S.R) * x.out) := by ring
        _ = (gammaR : S.R) * x.out + r * gI := by rw [← hr]
    have hmemI : (e x).out - (gammaR : S.R) * x.out ∈
        Ideal.span {R.exterior.genR I} := by
      change (e x).out - (gammaR : S.R) * x.out ∈ J
      exact hmem
    have hcharRep : chiIdealPow D I.1 ((e x).out : F) 1 =
        chiIdealPow D I.1 (((gammaR : S.R) * x.out : S.R) : F) 1 :=
      poissonAux_po_chiIdealPow_eq_of_mod R I (e x).out ((gammaR : S.R) * x.out) hmemI
    have hcharSix : chiIdealPow D I.1
        (((gammaR : S.R) * x.out : S.R) : F) 1 =
          chiIdealPow D I.1 (x.out : F) 1 := by
      have hGammaProd : (((gammaR : S.R) * x.out : S.R) : F) =
          (gammaF : F) * (x.out : F) := by simp [hgammaRVal]
      rw [hGammaProd, hgammaF]
      exact poissonAux_po_chiIdealPow_US_six D S I.1 I.2 eps x.out
    have hchar : chiIdealPow D I.1 ((e x).out : F) 1 =
        chiIdealPow D I.1 (x.out : F) 1 := hcharRep.trans hcharSix
    have hrepF : ((e x).out : F) = (gammaF : F) * (x.out : F) +
        (r : F) * (gI : F) := by
      have h := congrArg (fun z : S.R => (z : F)) hrep
      simpa [hgammaRVal] using h
    have harg : (k : F) * ((e x).out : F) / (a : F) =
        (((gammaF : F) * (k : F)) * (x.out : F) / (a : F)) +
          (k : F) * (r : F) * (ratioR : F) := by
      rw [hrepF]
      dsimp [ratioR]
      field_simp [a.ne_zero] <;> ring
    have hphase : S.e A (S.diag ((k : F) * ((e x).out : F) / (a : F))) =
        S.e A (S.diag ((((gammaF : F) * (k : F)) * (x.out : F) / (a : F)))) := by
      rw [harg]
      have hz : (k : F) * (r : F) * (ratioR : F) =
          ((k * r * ratioR : S.R) : F) := by simp
      rw [hz, hEadd, poissonAux_po_e_diagR_one S D A (k * r * ratioR)]
      simp
    rw [hchar, hphase]
  change (∑ᶠ x : Q, f x) = ∑ᶠ x : Q, g x
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Fintype.sum_bijective e e.bijective f g (by
    intro x
    exact hterm x)

noncomputable def poissonAux_po_exteriorResidueProductEquiv
    (R0 : ReflectionSetup D S H Bd A ϑ bc μ v0) (s I : S.ExtIdeal) (aR : S.R)
    (hI : Ideal.span {R0.exterior.genR I} = Ideal.span {aR})
    (hT : Ideal.span {R0.exterior.genR (R0.exterior.mul s I)} =
      Ideal.span {aR * R0.exterior.genR s}) :
    ResidueRing R0.exterior (R0.exterior.mul s I) ≃
      (S.R ⧸ Ideal.span {aR}) × ResidueRing R0.exterior s := by
  classical
  let QI := ResidueRing R0.exterior I
  let QS := ResidueRing R0.exterior s
  let QT := ResidueRing R0.exterior (R0.exterior.mul s I)
  let QA := S.R ⧸ Ideal.span {aR}
  let QP := S.R ⧸ Ideal.span {aR * R0.exterior.genR s}
  let total := R0.exterior.mul s I
  let eI : QI ≃ QA := Ideal.quotEquivOfEq hI
  let eT : QT ≃ QP := Ideal.quotEquivOfEq hT
  letI : Fintype QI := R0.exterior.residueFinite I
  letI : Fintype QS := R0.exterior.residueFinite s
  letI : Fintype QT := R0.exterior.residueFinite total
  letI : Fintype QA := Fintype.ofEquiv QI eI
  letI : Fintype QP := Fintype.ofEquiv QT eT
  have hcardA : Fintype.card QA = Ideal.absNorm I.1 := by
    calc
      Fintype.card QA = Fintype.card QI := Fintype.card_congr eI.symm
      _ = Ideal.absNorm I.1 := R0.exterior.residue_card I
  have hcardS : Fintype.card QS = Ideal.absNorm s.1 := R0.exterior.residue_card s
  have hcardT : Fintype.card QT = Ideal.absNorm total.1 :=
    R0.exterior.residue_card total
  have hnorm : Ideal.absNorm total.1 = Ideal.absNorm s.1 * Ideal.absNorm I.1 := by
    dsimp [total]
    rw [R0.exterior.mul_val]
    exact map_mul Ideal.absNorm s.1 I.1
  have hcard : Fintype.card QP =
      Fintype.card (QA × QS) := by
    calc
      Fintype.card QP = Fintype.card QT := (Fintype.card_congr eT).symm
      _ = Ideal.absNorm total.1 := hcardT
      _ = Ideal.absNorm s.1 * Ideal.absNorm I.1 := hnorm
      _ = Fintype.card QA * Fintype.card QS := by
        rw [hcardA, hcardS, mul_comm]
      _ = Fintype.card (QA × QS) := by rw [Fintype.card_prod]
  exact eT.trans (poissonAux_po_quotientProdEquiv aR (R0.exterior.genR s) hcard)

theorem poissonAux_po_exteriorResidueProductEquiv_symm_mk
    (R0 : ReflectionSetup D S H Bd A ϑ bc μ v0) (s I : S.ExtIdeal) (aR : S.R)
    (haR : aR ≠ 0)
    (hI : Ideal.span {R0.exterior.genR I} = Ideal.span {aR})
    (hT : Ideal.span {R0.exterior.genR (R0.exterior.mul s I)} =
      Ideal.span {aR * R0.exterior.genR s})
    (v : S.R ⧸ Ideal.span {aR}) (j : ResidueRing R0.exterior s) :
    (poissonAux_po_exteriorResidueProductEquiv R0 s I aR hI hT).symm (v, j) =
      Ideal.Quotient.mk (Ideal.span {R0.exterior.genR (R0.exterior.mul s I)})
        (v.out + aR * j.out) := by
  classical
  let QI := ResidueRing R0.exterior I
  let QS := ResidueRing R0.exterior s
  let QT := ResidueRing R0.exterior (R0.exterior.mul s I)
  let QA := S.R ⧸ Ideal.span {aR}
  let QP := S.R ⧸ Ideal.span {aR * R0.exterior.genR s}
  let total := R0.exterior.mul s I
  let eI : QI ≃ QA := Ideal.quotEquivOfEq hI
  let eT : QT ≃ QP := Ideal.quotEquivOfEq hT
  letI : Fintype QI := R0.exterior.residueFinite I
  letI : Fintype QS := R0.exterior.residueFinite s
  letI : Fintype QT := R0.exterior.residueFinite total
  letI : Fintype QA := Fintype.ofEquiv QI eI
  letI : Fintype QP := Fintype.ofEquiv QT eT
  have hcardA : Fintype.card QA = Ideal.absNorm I.1 := by
    calc
      Fintype.card QA = Fintype.card QI := Fintype.card_congr eI.symm
      _ = Ideal.absNorm I.1 := R0.exterior.residue_card I
  have hcardS : Fintype.card QS = Ideal.absNorm s.1 := R0.exterior.residue_card s
  have hcardT : Fintype.card QT = Ideal.absNorm total.1 :=
    R0.exterior.residue_card total
  have hnorm : Ideal.absNorm total.1 = Ideal.absNorm s.1 * Ideal.absNorm I.1 := by
    dsimp [total]
    rw [R0.exterior.mul_val]
    exact map_mul Ideal.absNorm s.1 I.1
  have hcard : Fintype.card QP =
      Fintype.card (QA × QS) := by
    calc
      Fintype.card QP = Fintype.card QT := (Fintype.card_congr eT).symm
      _ = Ideal.absNorm total.1 := hcardT
      _ = Ideal.absNorm s.1 * Ideal.absNorm I.1 := hnorm
      _ = Fintype.card QA * Fintype.card QS := by
        rw [hcardA, hcardS, mul_comm]
      _ = Fintype.card (QA × QS) := by rw [Fintype.card_prod]
  change (eT.trans (poissonAux_po_quotientProdEquiv aR (R0.exterior.genR s) hcard)).symm
      (v, j) = _
  rw [Equiv.symm_trans_apply]
  rw [poissonAux_po_quotientProdEquiv_symm_mk aR (R0.exterior.genR s) haR]
  change (Ideal.quotEquivOfEq hT).symm
      (Ideal.Quotient.mk (Ideal.span {aR * R0.exterior.genR s}) (v.out + aR * j.out)) = _
  rw [Ideal.quotEquivOfEq_symm]
  exact Ideal.quotEquivOfEq_mk hT.symm _


end Poisson

end ArtinPrimitiveRoots.A2
