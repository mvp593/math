import ArtinPrimitiveRoots.A2.Poisson.MissingPart011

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
set_option maxHeartbeats 3000000 in
theorem poissonAux_po_finiteFactor_norm_le (R0 : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (s I : S.ExtIdeal) (a : Fˣ) (ha : S.IsGen (a : F) I.1) (h : F) :
    ‖finiteFactor R0 s I a h‖ ≤ qI s.1 * qI I.1 := by
  classical
  let Q : Type := ResidueRing R0.exterior s
  letI : Fintype Q := R0.exterior.residueFinite s
  let term (d : Q) : ℂ :=
    if ∃ x : S.R, h - (a : F) * (d.out : F) =
        (bc.gen s : F) * (x : F) then
      chiIdealPow D s.1 (d.out : F) 1 *
        finiteGaussAt R0 I a ((h - (a : F) * (d.out : F)) / (bc.gen s : F))
    else 0
  have hterm (d : Q) : ‖term d‖ ≤ qI I.1 := by
    dsimp [term]
    by_cases hc : ∃ x : S.R, h - (a : F) * (d.out : F) =
        (bc.gen s : F) * (x : F)
    · obtain ⟨x, hx⟩ := hc
      have hb0 : (bc.gen s : F) ≠ 0 := Units.ne_zero (bc.gen s)
      have harg : (h - (a : F) * (d.out : F)) / (bc.gen s : F) = (x : F) := by
        rw [hx]
        field_simp [hb0]
      rw [if_pos (show ∃ x : S.R, h - (a : F) * (d.out : F) =
        (bc.gen s : F) * (x : F) from ⟨x, hx⟩), harg]
      have hchi : ‖chiIdealPow D s.1 (d.out : F) 1‖ ≤ 1 :=
        poissonAux_po_chiIdealPow_norm_le_one D s.1 (d.out : F) 1
      have hgauss : ‖finiteGaussAt R0 I a (x : F)‖ ≤ qI I.1 :=
        poissonAux_po_finiteGaussAt_norm_le R0 I a ha x
      calc
        ‖chiIdealPow D s.1 (d.out : F) 1 * finiteGaussAt R0 I a (x : F)‖ =
            ‖chiIdealPow D s.1 (d.out : F) 1‖ *
              ‖finiteGaussAt R0 I a (x : F)‖ := norm_mul _ _
        _ ≤ 1 * qI I.1 := mul_le_mul hchi hgauss (norm_nonneg _) (by positivity)
        _ = qI I.1 := one_mul _
    · simp [hc, qI]
  have hsumEq : finiteFactor R0 s I a h = ∑ d : Q, term d := by
    dsimp [finiteFactor, term]
    exact finsum_eq_sum_of_fintype _
  have hcard : (Fintype.card Q : ℝ) = qI s.1 := by
    change (Fintype.card Q : ℝ) = (Ideal.absNorm s.1 : ℝ)
    exact_mod_cast R0.exterior.residue_card s
  have hqnonneg : 0 ≤ qI I.1 := by dsimp [qI]; positivity
  calc
    ‖finiteFactor R0 s I a h‖ = ‖∑ d : Q, term d‖ := by rw [hsumEq]
    _ ≤ ∑ d : Q, ‖term d‖ := norm_sum_le _ _
    _ ≤ ∑ _d : Q, qI I.1 := Finset.sum_le_sum fun d hd => hterm d
    _ = (Fintype.card Q : ℝ) * qI I.1 := by simp
    _ = qI s.1 * qI I.1 := by rw [hcard]

theorem poissonAux_po_isGen_mul (I J : Ideal (𝓞 F)) (a b : Fˣ)
    (ha : S.IsGen (a : F) I) (hb : S.IsGen (b : F) J) :
    S.IsGen ((a * b : Fˣ) : F) (I * J) := by
  have hExt : S.IsExterior (I * J) := by
    constructor
    · exact mul_ne_zero ha.1.1 hb.1.1
    · intro v hvS hsub
      have hdiv := v.isPrime.mul_le.mp hsub
      rcases hdiv with hI | hJ
      · exact ha.1.2 v hvS hI
      · exact hb.1.2 v hvS hJ
  have hI0 : (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 := by
    simpa [Ideal.zero_eq_bot] using ha.1.1
  have hJ0 : (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 := by
    simpa [Ideal.zero_eq_bot] using hb.1.1
  have hcoe : ((I * J : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) *
        (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :=
    FractionalIdeal.coeIdeal_mul I J
  refine ⟨hExt, mul_ne_zero a.ne_zero b.ne_zero, ?_⟩
  intro v hvS
  calc
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) ((a : F) * (b : F))) =
        FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F) *
            FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b : F)) := by
      rw [← FractionalIdeal.spanSingleton_mul_spanSingleton]
    _ = FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) +
        FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b : F)) :=
      FractionalIdeal.count_mul F v
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr a.ne_zero)
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr b.ne_zero)
    _ = FractionalIdeal.count F v (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) +
        FractionalIdeal.count F v (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
      rw [ha.2.2 v hvS, hb.2.2 v hvS]
    _ = FractionalIdeal.count F v
        ((I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) *
          (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) :=
      (FractionalIdeal.count_mul F v hI0 hJ0).symm
    _ = FractionalIdeal.count F v
        ((I * J : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
      exact congrArg (FractionalIdeal.count F v) hcoe.symm

theorem poissonAux_po_allowed_generator_lift (R0 : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (I : S.ExtIdeal) (a : Fˣ) (ha : S.IsGen (a : F) I.1) (hallowed : Bd.Allowed a) :
    ∃ u : S.Rˣ, ((u ^ 6 * R0.exterior.genR I : S.R) : F) = (a : F) := by
  obtain ⟨ε, hε, hrel⟩ :=
    Bd.allowed_unique I.1 a (bc.gen I) ⟨ha, hallowed⟩ (bc.gen_spec I)
  let epsUS : S.US := ⟨ε, hε⟩
  let epsR : S.Rˣ := Set.unitEquivUnitsInteger (S.Sf : Set (FinPlace F)) F epsUS
  have hrelF : (a : F) = ((ε : Fˣ) : F) ^ 6 * (bc.gen I : F) := by
    have h := congrArg (fun z : Fˣ => (z : F)) hrel
    simpa using h
  have hepsR : ((epsR : S.Rˣ) : F) = (ε : Fˣ) := by rfl
  refine ⟨epsR, ?_⟩
  calc
    ((epsR ^ 6 * R0.exterior.genR I : S.R) : F) =
        ((epsR : S.Rˣ) : F) ^ 6 * ((R0.exterior.genR I : S.R) : F) := by simp
    _ = ((ε : Fˣ) : F) ^ 6 * (bc.gen I : F) := by
      rw [hepsR, R0.exterior.genR_val]
    _ = (a : F) := hrelF.symm

theorem poissonAux_po_quotientProd_diff_mem {R : Type*} [CommRing R]
    (a b : R) (m : R ⧸ Ideal.span {a * b}) :
    m.out - (Ideal.Quotient.mk (Ideal.span {a}) m.out).out ∈ Ideal.span {a} := by
  have heq : Ideal.Quotient.mk (Ideal.span {a}) m.out =
      Ideal.Quotient.mk (Ideal.span {a})
        (Ideal.Quotient.mk (Ideal.span {a}) m.out).out := by
    rw [Ideal.Quotient.mk_out]
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp heq

noncomputable def poissonAux_po_quotientProdSecond {R : Type*} [CommRing R]
    (a b : R) (m : R ⧸ Ideal.span {a * b}) : R :=
  Classical.choose (Ideal.mem_span_singleton'.mp (poissonAux_po_quotientProd_diff_mem a b m))

theorem poissonAux_po_quotientProdSecond_spec {R : Type*} [CommRing R]
    (a b : R) (m : R ⧸ Ideal.span {a * b}) :
    poissonAux_po_quotientProdSecond a b m * a =
      m.out - (Ideal.Quotient.mk (Ideal.span {a}) m.out).out :=
  Classical.choose_spec (Ideal.mem_span_singleton'.mp (poissonAux_po_quotientProd_diff_mem a b m))

noncomputable def poissonAux_po_quotientProdMap {R : Type*} [CommRing R]
    (a b : R) (m : R ⧸ Ideal.span {a * b}) :
    (R ⧸ Ideal.span {a}) × (R ⧸ Ideal.span {b}) :=
  (Ideal.Quotient.mk (Ideal.span {a}) m.out,
    Ideal.Quotient.mk (Ideal.span {b}) (poissonAux_po_quotientProdSecond a b m))

theorem poissonAux_po_quotientProdMap_injective {R : Type*} [CommRing R]
    (a b : R) :
    Function.Injective (poissonAux_po_quotientProdMap a b) := by
  intro m n h
  have hv : Ideal.Quotient.mk (Ideal.span {a}) m.out =
      Ideal.Quotient.mk (Ideal.span {a}) n.out := congrArg Prod.fst h
  have hj : Ideal.Quotient.mk (Ideal.span {b}) (poissonAux_po_quotientProdSecond a b m) =
      Ideal.Quotient.mk (Ideal.span {b}) (poissonAux_po_quotientProdSecond a b n) := congrArg Prod.snd h
  have hvOut : (Ideal.Quotient.mk (Ideal.span {a}) m.out).out =
      (Ideal.Quotient.mk (Ideal.span {a}) n.out).out := congrArg Quotient.out hv
  have hrdiff : poissonAux_po_quotientProdSecond a b m - poissonAux_po_quotientProdSecond a b n ∈
      Ideal.span {b} := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hj
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hrdiff
  have hdiff : m.out - n.out =
      (poissonAux_po_quotientProdSecond a b m - poissonAux_po_quotientProdSecond a b n) * a := by
    calc
      m.out - n.out =
          (m.out - (Ideal.Quotient.mk (Ideal.span {a}) m.out).out) -
            (n.out - (Ideal.Quotient.mk (Ideal.span {a}) n.out).out) := by
              rw [hvOut]
              ring
      _ = _ := by rw [← poissonAux_po_quotientProdSecond_spec a b m,
        ← poissonAux_po_quotientProdSecond_spec a b n]; ring
  have hmem : m.out - n.out ∈ Ideal.span {a * b} := by
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨t, ?_⟩
    calc
      t * (a * b) = (t * b) * a := by ring
      _ = (poissonAux_po_quotientProdSecond a b m - poissonAux_po_quotientProdSecond a b n) * a := by rw [ht]
      _ = m.out - n.out := hdiff.symm
  have hmk : Ideal.Quotient.mk (Ideal.span {a * b}) m.out =
      Ideal.Quotient.mk (Ideal.span {a * b}) n.out :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 hmem
  simpa only [Ideal.Quotient.mk_out] using hmk

noncomputable def poissonAux_po_quotientProdEquiv {R : Type*} [CommRing R]
    (a b : R) [Fintype (R ⧸ Ideal.span {a * b})]
    [Fintype (R ⧸ Ideal.span {a})] [Fintype (R ⧸ Ideal.span {b})]
    (hcard : Fintype.card (R ⧸ Ideal.span {a * b}) =
      Fintype.card ((R ⧸ Ideal.span {a}) × (R ⧸ Ideal.span {b}))) :
    (R ⧸ Ideal.span {a * b}) ≃ (R ⧸ Ideal.span {a}) × (R ⧸ Ideal.span {b}) :=
  Equiv.ofBijective (poissonAux_po_quotientProdMap a b)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨poissonAux_po_quotientProdMap_injective a b, hcard⟩)


end Poisson

end ArtinPrimitiveRoots.A2
