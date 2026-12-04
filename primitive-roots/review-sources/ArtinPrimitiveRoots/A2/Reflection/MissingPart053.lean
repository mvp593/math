import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic043At0136
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic043At0024
import ArtinPrimitiveRoots.A2.Reflection.MissingPart040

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
variable {R}
variable (R)
theorem reflectionAux_rf_pairing_local_mask_split
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (v : FinPlace F) (hv : v ∉ S.Sf) (j : Fin 6) (ν : Fˣ) (e : ℤ) :
    (∑ᶠ x : 𝓞 F ⧸ v.asIdeal,
      maskAlpha D A v (primeGen R v) j x *
        R.T.Wv v (R.C.a v (toLoc v ν) * R.C.w v *
          R.C.n v (Multiplicative.ofAdd (algebraMap F _
            (algebraMap (𝓞 F) F x.out / (primeGen R v : F)))))) =
      localR R v j e (toLoc v ν * toLoc v (primeGen R v) ^ (2 - e)) +
      (if j = 0 then (1 - (qI v.asIdeal : ℂ)⁻¹) *
        R.T.Wv v (R.C.a v (toLoc v ν)) else 0) := by
  classical
  letI := bridgeResidueFintype v
  let p : Fˣ := primeGen R v
  let m (x : 𝓞 F ⧸ v.asIdeal) : ℂ :=
    maskAlpha D A v p j x *
      R.T.Wv v (R.C.a v (toLoc v ν) * R.C.w v *
        R.C.n v (Multiplicative.ofAdd (algebraMap F _
          (algebraMap (𝓞 F) F x.out / (p : F)))))
  have hcancel : toLoc v p ^ (e - 2) *
      (toLoc v ν * toLoc v p ^ (2 - e)) = toLoc v ν := by
    calc
      _ = toLoc v ν * (toLoc v p ^ (e - 2) * toLoc v p ^ (2 - e)) := by
        ac_rfl
      _ = toLoc v ν := by
        rw [← zpow_add, show e - 2 + (2 - e) = 0 by omega]
        simp
  have hnonzero :
      localR R v j e (toLoc v ν * toLoc v p ^ (2 - e)) =
        ∑ x : 𝓞 F ⧸ v.asIdeal, if x = 0 then 0 else m x := by
    simp only [localR, finsum_eq_sum_of_fintype]
    have harg : toLoc v (primeGen R v) ^ (e - 2) *
        (toLoc v ν * toLoc v p ^ (2 - e)) = toLoc v ν := hcancel
    rw [harg]
  have hpgen : S.IsGen (p : F) v.asIdeal := by
    have h := bc.gen_spec (R.exterior.prime v hv)
    simpa [p, primeGen, hv, R.exterior.prime_val] using h.1
  have hres0 : residue v (0 : F) = (0 : 𝓞 F ⧸ v.asIdeal) := by
    simpa using (a2_bridge_SYMBOL D S).residue_algebraMap v (0 : 𝓞 F)
  have hquot := reflectionAux_rf_residue_div_prime_integral v hv p hpgen (0 : F)
    (by simp) (0 : 𝓞 F ⧸ v.asIdeal) hres0
  have hquotVal : HeightOneSpectrum.valuation F v
      (algebraMap (𝓞 F) F (0 : 𝓞 F ⧸ v.asIdeal).out / (p : F)) ≤ 1 := by
    simpa only [zero_sub, neg_div, Valuation.map_neg] using hquot
  have hquotInt : algebraMap F (v.adicCompletion F)
      (algebraMap (𝓞 F) F (0 : 𝓞 F ⧸ v.asIdeal).out / (p : F)) ∈
        v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation']
    exact hquotVal
  have hzero : m 0 =
      if j = 0 then (1 - (qI v.asIdeal : ℂ)⁻¹) *
        R.T.Wv v (R.C.a v (toLoc v ν)) else 0 := by
    dsimp only [m]
    rw [R.T.Wv_right v hv (R.C.a v (toLoc v ν) * R.C.w v)
      (R.C.n v (Multiplicative.ofAdd (algebraMap F _
        (algebraMap (𝓞 F) F (0 : 𝓞 F ⧸ v.asIdeal).out / (p : F)))))
      (R.C.n_Kext v hv _ hquotInt) (R.C.n_mem v _)]
    by_cases hj : j = 0
    · subst j
      simpa [p] using rf_local_zero_digit R v hv ν
    · simp [maskAlpha, hj]
  have hsplit : (∑ x : 𝓞 F ⧸ v.asIdeal, m x) =
      (∑ x : 𝓞 F ⧸ v.asIdeal, if x = 0 then 0 else m x) + m 0 := by
    calc
      _ = ∑ x : 𝓞 F ⧸ v.asIdeal,
          ((if x = 0 then 0 else m x) + (if x = 0 then m 0 else 0)) := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases h : x = 0 <;> simp [h]
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  change (∑ᶠ x : 𝓞 F ⧸ v.asIdeal, m x) =
    localR R v j e (toLoc v ν * toLoc v p ^ (2 - e)) +
      (if j = 0 then (1 - (qI v.asIdeal : ℂ)⁻¹) *
        R.T.Wv v (R.C.a v (toLoc v ν)) else 0)
  rw [finsum_eq_sum_of_fintype, hnonzero, hsplit, hzero]

theorem reflectionAux_rf_pairing_row_support
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (r : ReflectionRow S) :
    R.exterior.support r.ideal = R.exterior.support r.d ∪ R.exterior.support r.h ∧
      Disjoint (R.exterior.support r.d) (R.exterior.support r.h) ∧
      (∀ v ∈ R.exterior.support r.d, digitExponent r v = 1) ∧
      (∀ v ∈ R.exterior.support r.h,
        (digitExponent r v).val = idealExp v r.h.1 % 6) := by
  classical
  have hexp (v : FinPlace F) :
      idealExp v r.ideal.1 = idealExp v r.h.1 + idealExp v r.d.1 := by
    rw [r.factorization, reflectionAux_rf_idealExp_mul v r.h.1 r.d.1 r.h.property.1 r.d.property.1]
  have hdis : Disjoint (R.exterior.support r.d) (R.exterior.support r.h) := by
    apply Finset.disjoint_left.mpr
    intro v hvd hvh
    exact reflectionAux_rf_no_common_prime v r.h.1 r.d.1 r.coprime
      ((R.exterior.mem_support r.h v).mp hvh)
      ((R.exterior.mem_support r.d v).mp hvd)
  have hunion : R.exterior.support r.ideal =
      R.exterior.support r.d ∪ R.exterior.support r.h := by
    ext v
    simp only [Finset.mem_union]
    rw [← reflectionAux_rf_idealExp_ne_zero_iff_support R v r.ideal,
      ← reflectionAux_rf_idealExp_ne_zero_iff_support R v r.d,
      ← reflectionAux_rf_idealExp_ne_zero_iff_support R v r.h, hexp v]
    omega
  refine ⟨hunion, hdis, ?_, ?_⟩
  · intro v hvd
    have hnotH : v ∉ R.exterior.support r.h := by
      intro hvh
      exact Finset.disjoint_left.mp hdis hvd hvh
    have hzero := reflectionAux_rf_idealExp_zero_of_not_support R v r.h hnotH
    have hone := reflectionAux_rf_idealExp_eq_one_of_squarefree_support R v r.d r.d_squarefree hvd
    apply Fin.ext
    change idealExp v r.ideal.1 % 6 = 1
    norm_num [hexp v, hzero, hone]
  · intro v hvh
    have hnotD : v ∉ R.exterior.support r.d := by
      intro hvd
      exact Finset.disjoint_left.mp hdis hvd hvh
    have hzero := reflectionAux_rf_idealExp_zero_of_not_support R v r.d hnotD
    change idealExp v r.ideal.1 % 6 = idealExp v r.h.1 % 6
    rw [hexp v, hzero, Nat.add_zero]

theorem reflectionAux_rf_pairing_sqf_support_exists
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (s : Finset (FinPlace F)) (hgood : ∀ v ∈ s, v ∉ S.Sf) :
    ∃ f : S.ExtIdeal, Squarefree f.1 ∧ R.exterior.support f = s := by
  classical
  obtain ⟨f, hf, _, _⟩ := reflectionAux_rf_prime_product_ext R s hgood
  refine ⟨f, ?_, ?_⟩
  · rw [hf]
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro v hv w hw hne
      exact (v.isCoprime_of_ne w hne).isRelPrime
    · intro v hv
      exact v.prime.squarefree
  · ext v
    constructor
    · intro hv
      by_contra hvs
      have hle : (∏ w ∈ s, w.asIdeal) ≤ v.asIdeal := by
        rw [← hf]
        exact Ideal.dvd_iff_le.mp ((R.exterior.mem_support f v).mp hv)
      exact reflectionAux_rf_prime_product_not_le v s (fun w hw heq => hvs (heq ▸ hw)) hle
    · intro hv
      rw [R.exterior.mem_support f v, hf]
      exact Finset.dvd_prod_of_mem (fun w : FinPlace F => w.asIdeal) hv

theorem reflectionAux_rf_pairing_active_support_equiv
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (h : S.ExtIdeal) :
    ∃ e :
      {s : Finset (FinPlace F) // s ⊆ R.exterior.support h ∧
        ∀ v ∈ R.exterior.support h, idealExp v h.1 % 6 ≠ 0 → v ∈ s} ≃
      {f : S.ExtIdeal // activeFactor R h f},
      ∀ s, R.exterior.support (e s).1 = s.1 := by
  classical
  let SS := {s : Finset (FinPlace F) // s ⊆ R.exterior.support h ∧
    ∀ v ∈ R.exterior.support h, idealExp v h.1 % 6 ≠ 0 → v ∈ s}
  let AF := {f : S.ExtIdeal // activeFactor R h f}
  let φ : AF → SS := fun f => ⟨R.exterior.support f.1, f.2.2.1, f.2.2.2⟩
  have hfactor (f : AF) : f.1.1 = ∏ v ∈ R.exterior.support f.1, v.asIdeal := by
    let c : S.SqfExtIdeal := ⟨f.1.1, f.1.property, f.2.1⟩
    have hof : R.exterior.ofSqf c = f.1 := Subtype.ext (R.exterior.ofSqf_val c)
    simpa only [hof] using reflectionAux_rf_sqfIdeal_factorization R c
  have hinj : Function.Injective φ := by
    intro f g heq
    have hs : R.exterior.support f.1 = R.exterior.support g.1 :=
      congrArg (fun s : SS => s.1) heq
    apply Subtype.ext
    apply Subtype.ext
    rw [hfactor f, hfactor g, hs]
  have hsurj : Function.Surjective φ := by
    intro s
    have hgood : ∀ v ∈ s.1, v ∉ S.Sf := fun v hv =>
      R.exterior.support_exterior h v (s.2.1 hv)
    obtain ⟨f, hfsq, hs⟩ := reflectionAux_rf_pairing_sqf_support_exists R s.1 hgood
    have hfactive : activeFactor R h f := by
      refine ⟨hfsq, ?_, ?_⟩
      · intro v hv
        exact s.2.1 (hs ▸ hv)
      · intro v hv hnon
        rw [hs]
        exact s.2.2 v hv hnon
    refine ⟨⟨f, hfactive⟩, ?_⟩
    apply Subtype.ext
    exact hs
  let E : AF ≃ SS := Equiv.ofBijective φ ⟨hinj, hsurj⟩
  refine ⟨E.symm, ?_⟩
  intro s
  have hs : φ (E.symm s) = s := E.apply_symm_apply s
  exact congrArg (fun s : SS => s.1) hs


end Reflection

end ArtinPrimitiveRoots.A2
