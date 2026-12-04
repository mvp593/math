import ArtinPrimitiveRoots.A2.Poisson.MissingPart020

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
lemma poissonAux_euler_residue_card_pow (v : FinPlace F) (hv : v ∉ S.Sf) (k : ℕ) :
    @Fintype.card (ResidueRing R.exterior
      (R.exterior.pow (R.exterior.prime v hv) k))
      (R.exterior.residueFinite (R.exterior.pow (R.exterior.prime v hv) k)) =
      Ideal.absNorm v.asIdeal ^ k := by
  let pi := R.exterior.prime v hv
  let I := R.exterior.pow pi k
  have hI : I.1 = v.asIdeal ^ k := by
    change (R.exterior.pow pi k).1 = _
    rw [R.exterior.pow_val, R.exterior.prime_val]
  calc
    @Fintype.card _ (R.exterior.residueFinite I) = Ideal.absNorm I.1 :=
      R.exterior.residue_card I
    _ = Ideal.absNorm (v.asIdeal ^ k) := by rw [hI]
    _ = Ideal.absNorm v.asIdeal ^ k := map_pow Ideal.absNorm v.asIdeal k

lemma poissonAux_euler_finsum_unique {α : Type} [Fintype α] [Unique α] (f : α → ℂ) :
    (∑ᶠ x, f x) = f default := by
  rw [finsum_eq_sum_of_fintype, Fintype.sum_unique]

lemma poissonAux_euler_addchar_one_of_S_R (v : FinPlace F) (hv : v ∉ S.Sf) (x : S.R) :
    A.ψ v (algebraMap F (v.adicCompletion F) (x : F)) = 1 := by
  have hxval : HeightOneSpectrum.valuation F v (x : F) ≤ 1 := x.property v hv
  have hxint : algebraMap F (v.adicCompletion F) (x : F) ∈ v.adicCompletionIntegers F := by
    change ((x : F) : v.adicCompletion F) ∈ v.adicCompletionIntegers F
    rw [HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hxval
  exact A.integral v _ hxint

lemma poissonAux_euler_primeGen_valuation (v : FinPlace F) (hv : v ∉ S.Sf) :
    HeightOneSpectrum.valuation F v (primeGen R v : F) = WithZero.exp (-1 : ℤ) := by
  let pi := R.exterior.prime v hv
  let p := primeGen R v
  have hp : S.IsGen (p : F) v.asIdeal := by
    have h := (bc.gen_spec pi).1
    simpa [p, pi, primeGen, hv, R.exterior.prime_val] using h
  have hcount : FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (p : F)) = 1 := by
    calc
      FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (p : F)) =
        FractionalIdeal.count F v (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :=
          hp.2.2 v hv
      _ = 1 := FractionalIdeal.count_self F v
  have hlog : WithZero.log (HeightOneSpectrum.valuation F v (p : F)) = -1 := by
    have h := poissonAux_euler_count_spanSingleton_eq_neg_log_valuation v (p : F) hp.2.1
    rw [hcount] at h
    linarith
  have hpvalne : HeightOneSpectrum.valuation F v (p : F) ≠ 0 :=
    (v.valuation F).ne_zero_iff.mpr hp.2.1
  calc
    HeightOneSpectrum.valuation F v (p : F) =
        WithZero.exp (WithZero.log (HeightOneSpectrum.valuation F v (p : F))) :=
      (WithZero.exp_log hpvalne).symm
    _ = WithZero.exp (-1 : ℤ) := by rw [hlog]

lemma poissonAux_euler_residueRing_bijective (v : FinPlace F) (hv : v ∉ S.Sf) :
    ∃ f : ResidueRing R.exterior (R.exterior.prime v hv) → 𝓞 F ⧸ v.asIdeal,
      Function.Bijective f ∧ ∀ a : S.R,
        f (Ideal.Quotient.mk (Ideal.span {R.exterior.genR (R.exterior.prime v hv)}) a) =
          residue v (a : F) := by
  classical
  let pi := R.exterior.prime v hv
  let g := R.exterior.genR pi
  letI : Fintype (ResidueRing R.exterior pi) := R.exterior.residueFinite pi
  letI := bridgeResidueField v
  letI := bridgeResidueFintype v
  let rho : S.R →+* (𝓞 F ⧸ v.asIdeal) := by
    refine {
      toFun := fun x => residue v (x : F)
      map_one' := ?_
      map_mul' := ?_
      map_zero' := ?_
      map_add' := ?_ }
    · simpa using (a2_bridge_SYMBOL D S).residue_algebraMap v (1 : 𝓞 F)
    · intro x y
      exact (a2_bridge_SYMBOL D S).residue_mul v (x : F) (y : F)
        (x.property v hv) (y.property v hv)
    · simpa using (a2_bridge_SYMBOL D S).residue_algebraMap v (0 : 𝓞 F)
    · intro x y
      exact poissonAux_euler_residue_add_integral v (x : F) (y : F)
        (x.property v hv) (y.property v hv)
  let SB : SymbolBridge D S := a2_bridge_SYMBOL D S
  have hp : S.IsGen (primeGen R v : F) v.asIdeal := by
    have h := (bc.gen_spec pi).1
    simpa [pi, primeGen, hv, R.exterior.prime_val] using h
  have hg : S.IsGen (g : F) v.asIdeal := by
    have h := (bc.gen_spec pi).1
    simpa [g, pi, R.exterior.genR_val, R.exterior.prime_val] using h
  obtain ⟨u, hu⟩ := poissonAux_euler_generators_unit_ratio v.asIdeal
    (primeGen R v : F) (g : F) hp hg
  have huVal : HeightOneSpectrum.valuation F v (u : Fˣ) = 1 := u.property v hv
  have hvalpg : HeightOneSpectrum.valuation F v (primeGen R v : F) =
      HeightOneSpectrum.valuation F v (u : Fˣ) * HeightOneSpectrum.valuation F v (g : F) := by
    calc
      _ = HeightOneSpectrum.valuation F v ((u : Fˣ) * (g : F)) := by rw [hu]
      _ = _ := (v.valuation F).map_mul _ _
  have hvalg : HeightOneSpectrum.valuation F v (g : F) =
      WithZero.exp (-1 : ℤ) := by
    rw [huVal, one_mul] at hvalpg
    rw [← hvalpg]
    exact poissonAux_euler_primeGen_valuation R v hv
  have hvalgLt : HeightOneSpectrum.valuation F v (g : F) < 1 := by
    rw [hvalg]
    simp
  have hresg : residue v (g : F) = 0 := by
    by_contra hne
    have hvalone := (SB.residue_ne_zero v (g : F) hvalgLt.le).mp hne
    exact (ne_of_lt hvalgLt) hvalone
  have hIle : Ideal.span ({g} : Set S.R) ≤ RingHom.ker rho := by
    rw [Ideal.span_singleton_le_iff_mem]
    change rho g = 0
    exact hresg
  have hIzero : ∀ a : S.R, a ∈ Ideal.span ({g} : Set S.R) → rho a = 0 := by
    intro a ha
    have h : a ∈ RingHom.ker rho := hIle ha
    simpa using h
  let f : ResidueRing R.exterior pi →+* (𝓞 F ⧸ v.asIdeal) :=
    Ideal.Quotient.lift (Ideal.span {g}) rho hIzero
  have hsurj : Function.Surjective f := by
    intro z
    let a : S.R := ⟨algebraMap (𝓞 F) F z.out, fun w hw => w.valuation_le_one z.out⟩
    refine ⟨Ideal.Quotient.mk (Ideal.span {g}) a, ?_⟩
    change Ideal.Quotient.lift (Ideal.span {g}) rho hIzero
      (Ideal.Quotient.mk (Ideal.span {g}) a) = z
    rw [Ideal.Quotient.lift_mk]
    change residue v (a : F) = z
    simpa [a] using SB.residue_algebraMap v z.out
  have hcardQ : Fintype.card (ResidueRing R.exterior pi) = Ideal.absNorm v.asIdeal := by
    calc
      Fintype.card (ResidueRing R.exterior pi) = Ideal.absNorm pi.1 := R.exterior.residue_card pi
      _ = Ideal.absNorm v.asIdeal := by rw [R.exterior.prime_val]
  have hcardO : Fintype.card (𝓞 F ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).2 ⟨hsurj, hcardQ.trans hcardO.symm⟩
  refine ⟨f, hbij, ?_⟩
  intro a
  change (Ideal.Quotient.lift (Ideal.span {g}) rho hIzero)
      (Ideal.Quotient.mk (Ideal.span {g}) a) = residue v (a : F)
  rw [Ideal.Quotient.lift_mk]
  rfl

lemma poissonAux_euler_primePower_reduction (v : FinPlace F) (hv : v ∉ S.Sf) (t : ℕ)
    (ht : 0 < t) :
    ∃ rho : ResidueRing R.exterior (R.exterior.pow (R.exterior.prime v hv) t) →+*
        ResidueRing R.exterior (R.exterior.prime v hv),
      Function.Surjective rho ∧ ∀ a : S.R,
        rho (Ideal.Quotient.mk (Ideal.span {R.exterior.genR (R.exterior.pow (R.exterior.prime v hv) t)}) a) =
          Ideal.Quotient.mk (Ideal.span {R.exterior.genR (R.exterior.prime v hv)}) a := by
  classical
  let pi := R.exterior.prime v hv
  let It := R.exterior.pow pi t
  let I1 := pi
  let gt := R.exterior.genR It
  let g1 := R.exterior.genR I1
  obtain ⟨_, ct, pt, hpt, hptgen⟩ := poissonAux_euler_prime_power_quotient_generator R v hv t
  obtain ⟨_, c1, p1, hp1, hp1gen⟩ := poissonAux_euler_prime_power_quotient_generator R v hv 1
  obtain ⟨_, _, pm, hpm, _⟩ := poissonAux_euler_prime_power_quotient_generator R v hv (t - 1)
  have hptmul : pt = p1 * pm := by
    apply Subtype.ext
    change (pt : F) = (p1 : F) * (pm : F)
    rw [← hpt, ← hp1, ← hpm]
    have he : 1 + (t - 1) = t := by omega
    calc
      (primeGen R v : F) ^ t = (primeGen R v : F) ^ (1 + (t - 1)) := by rw [he]
      _ = (primeGen R v : F) ^ 1 * (primeGen R v : F) ^ (t - 1) := by rw [pow_add]
  have hspanT : Ideal.span ({pt} : Set S.R) = Ideal.span {gt} := by
    rw [hptgen]
    exact Ideal.span_singleton_mul_left_unit ct.isUnit gt
  have hgenP : S.IsGen (primeGen R v : F) v.asIdeal := by
    have h := (bc.gen_spec pi).1
    simpa [pi, primeGen, hv, R.exterior.prime_val] using h
  have hp1eq : (p1 : F) = (primeGen R v : F) := by simpa using hp1.symm
  have hgenP1 : S.IsGen (p1 : F) v.asIdeal := by rw [hp1eq]; exact hgenP
  have hgenG1 : S.IsGen (g1 : F) v.asIdeal := by
    have h := (bc.gen_spec pi).1
    simpa [g1, pi, R.exterior.genR_val, R.exterior.prime_val] using h
  have hspan1 : Ideal.span ({p1} : Set S.R) = Ideal.span {g1} := by
    exact poissonAux_euler_span_singleton_eq_of_generators v hv v.asIdeal p1 g1 hgenP1 hgenG1
  have hdiv : p1 ∣ pt := ⟨pm, hptmul⟩
  have hle : Ideal.span ({gt} : Set S.R) ≤ Ideal.span {g1} := by
    calc
      Ideal.span ({gt} : Set S.R) = Ideal.span {pt} := hspanT.symm
      _ ≤ Ideal.span {p1} := Ideal.span_singleton_le_span_singleton.mpr hdiv
      _ = Ideal.span {g1} := hspan1
  let rho : ResidueRing R.exterior It →+* ResidueRing R.exterior I1 :=
    Ideal.quotientMap (Ideal.span {g1}) (RingHom.id S.R) hle
  have hsurj : Function.Surjective rho := by
    change Function.Surjective
      (Ideal.quotientMap (Ideal.span {g1}) (RingHom.id S.R) hle)
    exact Ideal.quotientMap_surjective (f := RingHom.id S.R) (H := hle)
      (fun x => ⟨x, rfl⟩)
  refine ⟨rho, hsurj, ?_⟩
  intro a
  exact Ideal.quotientMap_mk (J := Ideal.span {gt}) (I := Ideal.span {g1})
    (f := RingHom.id S.R) (H := hle) (x := a)


end PoissonSupplementary

end ArtinPrimitiveRoots.A2
