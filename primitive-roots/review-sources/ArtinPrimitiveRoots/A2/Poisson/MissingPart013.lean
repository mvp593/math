import ArtinPrimitiveRoots.A2.Poisson.MissingPart012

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
theorem poissonAux_po_quotientProdEquiv_symm_mk {R : Type*} [CommRing R] [IsDomain R]
    (a b : R) (ha : a ≠ 0) [Fintype (R ⧸ Ideal.span {a * b})]
    [Fintype (R ⧸ Ideal.span {a})] [Fintype (R ⧸ Ideal.span {b})]
    (hcard : Fintype.card (R ⧸ Ideal.span {a * b}) =
      Fintype.card ((R ⧸ Ideal.span {a}) × (R ⧸ Ideal.span {b})))
    (v : R ⧸ Ideal.span {a}) (j : R ⧸ Ideal.span {b}) :
    (poissonAux_po_quotientProdEquiv a b hcard).symm (v, j) =
      Ideal.Quotient.mk (Ideal.span {a * b}) (v.out + a * j.out) := by
  let C : Ideal R := Ideal.span {a * b}
  let A : Ideal R := Ideal.span {a}
  let B : Ideal R := Ideal.span {b}
  let m : R ⧸ C := Ideal.Quotient.mk C (v.out + a * j.out)
  let v' : R ⧸ A := Ideal.Quotient.mk A m.out
  have hCsubA : C ≤ A := by
    apply Ideal.span_singleton_le_span_singleton.mpr
    exact ⟨b, by ring⟩
  have hmOut : Ideal.Quotient.mk C m.out = Ideal.Quotient.mk C (v.out + a * j.out) := by
    rw [Ideal.Quotient.mk_out]
  have hmDiff : m.out - (v.out + a * j.out) ∈ C :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hmOut
  have hma : Ideal.Quotient.mk A m.out =
      Ideal.Quotient.mk A (v.out + a * j.out) :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (hCsubA hmDiff)
  have hAj : a * j.out ∈ A := Ideal.mem_span_singleton'.mpr ⟨j.out, by ring⟩
  have hxa : Ideal.Quotient.mk A (v.out + a * j.out) = v := by
    calc
      Ideal.Quotient.mk A (v.out + a * j.out) =
          Ideal.Quotient.mk A v.out + Ideal.Quotient.mk A (a * j.out) := by rw [map_add]
      _ = v + 0 := by rw [Ideal.Quotient.mk_out, Ideal.Quotient.eq_zero_iff_mem.mpr hAj]
      _ = v := by simp
  have hfirst : v' = v := hma.trans hxa
  have hsecond :
      Ideal.Quotient.mk B (poissonAux_po_quotientProdSecond a b m) = j := by
    have hr := poissonAux_po_quotientProdSecond_spec a b m
    have hvOut : v'.out = v.out := congrArg Quotient.out hfirst
    let t := Classical.choose (Ideal.mem_span_singleton'.mp hmDiff)
    have hChoose : t * (a * b) = m.out - (v.out + a * j.out) :=
      Classical.choose_spec (Ideal.mem_span_singleton'.mp hmDiff)
    have hsplit : m.out - v.out = a * j.out + (m.out - (v.out + a * j.out)) := by ring
    have hsecondMul : poissonAux_po_quotientProdSecond a b m * a = (j.out + t * b) * a := by
      rw [hr, hvOut, hsplit, hChoose.symm]
      ring
    have hrEq : poissonAux_po_quotientProdSecond a b m =
        j.out + t * b :=
      mul_right_cancel₀ ha hsecondMul
    have htMem : t * b ∈ B := Ideal.mem_span_singleton'.mpr ⟨t, by ring⟩
    calc
      Ideal.Quotient.mk B (poissonAux_po_quotientProdSecond a b m) =
          Ideal.Quotient.mk B (j.out + t * b) := by rw [hrEq]
      _ = Ideal.Quotient.mk B j.out := by
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr htMem, add_zero]
      _ = j := Ideal.Quotient.mk_out j
  have hmap : poissonAux_po_quotientProdMap a b m = (v, j) := by
    apply Prod.ext
    · dsimp [poissonAux_po_quotientProdMap, m, v']
      exact hfirst
    · exact hsecond
  let e := poissonAux_po_quotientProdEquiv a b hcard
  apply e.injective
  rw [e.apply_symm_apply]
  change (v, j) = poissonAux_po_quotientProdMap a b m
  exact hmap.symm

set_option maxHeartbeats 5000000 in
theorem poissonAux_po_residueProductDecomp (R0 : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (s I : S.ExtIdeal) (a : Fˣ) (ha : S.IsGen (a : F) I.1)
    (hallowed : Bd.Allowed a) :
    ∃ (aR : S.R), (aR : F) = (a : F) ∧
      Ideal.span {R0.exterior.genR I} = Ideal.span {aR} ∧
      Ideal.span {R0.exterior.genR (R0.exterior.mul s I)} =
        Ideal.span {aR * R0.exterior.genR s} ∧
      ∃ u : S.Rˣ, aR * R0.exterior.genR s = u * R0.exterior.genR (R0.exterior.mul s I) := by
  classical
  obtain ⟨uI, huI⟩ := poissonAux_po_allowed_generator_lift R0 I a ha hallowed
  let aR : S.R := uI ^ 6 * R0.exterior.genR I
  have haRVal : (aR : F) = (a : F) := by simpa [aR] using huI
  let gI : S.R := R0.exterior.genR I
  let gS : S.R := R0.exterior.genR s
  let total : S.ExtIdeal := R0.exterior.mul s I
  let gTotal : S.R := R0.exterior.genR total
  have hAssocA : Associated aR gI := by
    dsimp [aR, gI]
    exact associated_unit_mul_left (R0.exterior.genR I) (uI ^ 6) (uI ^ 6).isUnit
  have hSpanA : Ideal.span {gI} = Ideal.span {aR} := by
    exact Ideal.span_singleton_eq_span_singleton.mpr hAssocA.symm
  have hProdGen : S.IsGen ((bc.gen s * a : Fˣ) : F) total.1 := by
    dsimp [total]
    rw [R0.exterior.mul_val]
    exact poissonAux_po_isGen_mul s.1 I.1 (bc.gen s) a (bc.gen_spec s).1 ha
  have hProdAllowed : Bd.Allowed (bc.gen s * a) := by
    change (QuotientGroup.mk (S.diagU (bc.gen s * a)) : S.V) ∈ Bd.B
    rw [map_mul]
    exact Bd.B.mul_mem (bc.gen_spec s).2 hallowed
  obtain ⟨ε, hε, hrel⟩ :=
    Bd.allowed_unique total.1 (bc.gen s * a) (bc.gen total)
      ⟨hProdGen, hProdAllowed⟩ (bc.gen_spec total)
  let epsUS : S.US := ⟨ε, hε⟩
  let epsR : S.Rˣ := Set.unitEquivUnitsInteger (S.Sf : Set (FinPlace F)) F epsUS
  have hepsR : ((epsR : S.Rˣ) : F) = (ε : Fˣ) := by rfl
  have hrelF : ((bc.gen s * a : Fˣ) : F) =
      ((ε : Fˣ) : F) ^ 6 * (bc.gen total : F) := by
    simpa using congrArg (fun z : Fˣ => (z : F)) hrel
  have hprodVal : ((gS * aR : S.R) : F) =
      ((epsR ^ 6 * gTotal : S.R) : F) := by
    change ((gS : S.R) : F) * (aR : F) =
      ((epsR ^ 6 * gTotal : S.R) : F)
    calc
      _ = (bc.gen s : F) * (aR : F) := by rw [R0.exterior.genR_val s]
      _ = (bc.gen s : F) * (a : F) := by rw [haRVal]
      _ = ((ε : Fˣ) : F) ^ 6 * (bc.gen total : F) := hrelF
      _ = ((epsR ^ 6 * gTotal : S.R) : F) := by
        dsimp [gTotal]
        rw [hepsR, R0.exterior.genR_val]
  have hprodEq : gS * aR = epsR ^ 6 * gTotal := Subtype.ext hprodVal
  have hprodEq' : aR * gS = epsR ^ 6 * gTotal := by
    rw [mul_comm, hprodEq]
  have hAssocTotal : Associated (aR * gS) gTotal := by
    rw [hprodEq']
    exact associated_unit_mul_left gTotal (epsR ^ 6) (epsR ^ 6).isUnit
  have hSpanTotal : Ideal.span {gTotal} = Ideal.span {aR * gS} :=
    Ideal.span_singleton_eq_span_singleton.mpr hAssocTotal.symm
  exact ⟨aR, haRVal, hSpanA, hSpanTotal, epsR ^ 6, hprodEq'⟩

theorem poissonAux_po_chiIdealPow_eq_of_mod (R0 : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (I : S.ExtIdeal) (x y : S.R)
    (hxy : (x : S.R) - y ∈ Ideal.span {R0.exterior.genR I}) :
    chiIdealPow D I.1 (x : F) 1 = chiIdealPow D I.1 (y : F) 1 := by
  apply poissonAux_po_chiIdealPow_congr I.1 I.2 (x : F) (y : F)
  intro v hvI
  have hvS : v ∉ S.Sf := by
    intro hv
    exact I.2.2 v hv (Ideal.le_of_dvd hvI)
  have hx : HeightOneSpectrum.valuation F v (x : F) ≤ 1 := x.property v hvS
  have hy : HeightOneSpectrum.valuation F v (y : F) ≤ 1 := y.property v hvS
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hxy
  have hdiff : (x : F) - (y : F) = (r : F) * (R0.exterior.genR I : F) := by
    have := congrArg (fun z : S.R => (z : F)) hr
    simpa using this.symm
  have hrval : HeightOneSpectrum.valuation F v (r : F) ≤ 1 := r.property v hvS
  have hgen : HeightOneSpectrum.valuation F v (R0.exterior.genR I : F) < 1 :=
    poissonAux_po_gen_lt_one (R := R0) I v hvI
  have hdiffval : HeightOneSpectrum.valuation F v ((x : F) - (y : F)) < 1 := by
    rw [hdiff, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right hrval zero_le hgen
  exact ⟨hx, hy, hdiffval⟩

theorem poissonAux_po_finiteGaussAt_quotientEq
    (R0 : ReflectionSetup D S H Bd A ϑ bc μ v0) (I : S.ExtIdeal)
    (a : Fˣ) (aR : S.R) (haR : (aR : F) = (a : F))
    (hspan : Ideal.span {R0.exterior.genR I} = Ideal.span {aR}) (k : S.R) :
    finiteGaussAt R0 I a (k : F) =
      ∑ᶠ v : S.R ⧸ Ideal.span {aR},
        chiIdealPow D I.1 (v.out : F) 1 *
          S.e A (S.diag ((k : F) * (v.out : F) / (a : F))) := by
  classical
  let QI := ResidueRing R0.exterior I
  let QA := S.R ⧸ Ideal.span {aR}
  let e : QI ≃ QA := Ideal.quotEquivOfEq hspan
  letI : Fintype QI := R0.exterior.residueFinite I
  letI : Fintype QA := Fintype.ofEquiv QI e
  let f : QI → ℂ := fun x =>
    chiIdealPow D I.1 (x.out : F) 1 *
      S.e A (S.diag ((k : F) * (x.out : F) / (a : F)))
  let g : QA → ℂ := fun x =>
    chiIdealPow D I.1 (x.out : F) 1 *
      S.e A (S.diag ((k : F) * (x.out : F) / (a : F)))
  have headd (x y : F) :
      S.e A (S.diag (x + y)) = S.e A (S.diag x) * S.e A (S.diag y) := by
    calc
      S.e A (S.diag (x + y)) = S.e A (S.diag x + S.diag y) := by rw [map_add]
      _ = S.e A (S.diag x) * S.e A (S.diag y) := poissonAux_po_e_add S A _ _
  have hterm (x : QI) : f x = g (e x) := by
    dsimp [f, g]
    have hclass : Ideal.Quotient.mk (Ideal.span {aR}) (e x).out =
        Ideal.Quotient.mk (Ideal.span {aR}) x.out := by
      calc
        Ideal.Quotient.mk (Ideal.span {aR}) (e x).out = e x :=
          Ideal.Quotient.mk_out (e x)
        _ = Ideal.Quotient.mk (Ideal.span {aR}) x.out :=
          by simpa [e] using Ideal.quotEquivOfEq_mk hspan x.out
    have hmem : (e x).out - x.out ∈ Ideal.span {aR} :=
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hclass
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
    have hrep : ((e x).out : F) = (x.out : F) + (r : F) * (aR : F) := by
      have hcast := congrArg (fun z : S.R => (z : F)) hr
      change (r : F) * (aR : F) = ((e x).out : F) - (x.out : F) at hcast
      calc
        ((e x).out : F) = (x.out : F) +
            (((e x).out : F) - (x.out : F)) := by ring
        _ = (x.out : F) + (r : F) * (aR : F) := by rw [← hcast]
    have hmemI : (e x).out - x.out ∈ Ideal.span {R0.exterior.genR I} :=
      (congrArg (fun J : Ideal S.R => (e x).out - x.out ∈ J) hspan.symm).mp hmem
    have hchar : chiIdealPow D I.1 ((e x).out : F) 1 =
        chiIdealPow D I.1 (x.out : F) 1 :=
      poissonAux_po_chiIdealPow_eq_of_mod R0 I (e x).out x.out hmemI
    have harg : (k : F) * ((e x).out : F) / (a : F) =
        (k : F) * (x.out : F) / (a : F) + (k : F) * (r : F) := by
      rw [hrep, haR]
      field_simp [a.ne_zero]
    have hphase : S.e A (S.diag ((k : F) * ((e x).out : F) / (a : F))) =
        S.e A (S.diag ((k : F) * (x.out : F) / (a : F))) := by
      rw [harg, headd]
      have hkr : (k : F) * (r : F) = ((k * r : S.R) : F) := by simp
      rw [hkr, poissonAux_po_e_diagR_one S D A (k * r)]
      simp
    rw [hchar, hphase]
  change (∑ᶠ x : QI, f x) = ∑ᶠ x : QA, g x
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Fintype.sum_bijective e e.bijective f g (by
    intro x
    exact hterm x)


end Poisson

end ArtinPrimitiveRoots.A2
