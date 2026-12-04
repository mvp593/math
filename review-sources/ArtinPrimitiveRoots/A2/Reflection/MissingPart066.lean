import ArtinPrimitiveRoots.A2.Reflection.MissingPart065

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
/-- lem:reflection-quadratic-pairing, 04:625–657. -/
theorem lem_reflection_quadratic_pairing : ∀ r Z, 0 < Z →
  Summable (fun p => ‖reflectedTerm R (rowClass R r) r.h r.d Z p‖) ∧
  Bm D S A ϑ (cgen R) (r.m : F) Z = ∑' p, reflectedTerm R (rowClass R r) r.h r.d Z p := by
  intro r Z hZ
  refine ⟨reflectionAux_rf_reflected_row_summable R r Z hZ, ?_⟩
  calc
    Bm D S A ϑ (cgen R) (r.m : F) Z =
        ∑' q : FrozenIndex R r.h × S.SqfExtIdeal,
          ∫ T in Set.Ioi (0 : ℝ), reflectionAux_rf_pairing_grouped_kernel_term R r q Z T :=
      reflectionAux_rf_pairing_Bm_grouped_kernel_integrals R r Z hZ
    _ = ∑' q : FrozenIndex R r.h × S.SqfExtIdeal,
        ∑' sd : Bd.B, ∑' sc : Bd.B,
          reflectedTerm R (rowClass R r) r.h r.d Z (q.1, sd, sc, q.2) :=
      tsum_congr (fun q => reflectionAux_rf_pairing_grouped_kernel_reflected_term R r q Z hZ)
    _ = ∑' p, reflectedTerm R (rowClass R r) r.h r.d Z p :=
      reflectionAux_rf_pairing_reflected_term_reindex R r Z hZ
/-- Retained and discarded masses use the same dyadic threshold, with the row support explicit. -/
def splitReflection (retained : Bool) (υ : UnitSix S) (h d : S.ExtIdeal) (Z R0 : ℝ) : ℂ :=
  if Squarefree d.1 ∧ IsCoprime d.1 h.1 then
    ∑' p : FrozenIndex R h × Bd.B × Bd.B × S.SqfExtIdeal,
      if (qI p.1.a.1 * qI p.2.2.2.1 * qI p.1.n.1 ^ 3 ≤ R0) = retained then
        reflectedTerm R υ h d Z p else 0
  else 0

/-- Sum over actual ideals, not ReflectionRow structures with auxiliary choices. -/
def reflectionMass (retained : Bool) (υ : UnitSix S) (P D0 Z δ : ℝ) : ℝ :=
  ∑' hd : S.ExtIdeal × S.ExtIdeal, if IsPowerful hd.1.1 ∧ P ≤ qI hd.1.1 ∧ qI hd.1.1 < 2 * P ∧
    D0 ≤ qI hd.2.1 ∧ qI hd.2.1 < 2 * D0 then
      ‖splitReflection R retained υ hd.1 hd.2 Z (reflectionColumnCutoff P D0 Z δ)‖ ^ 2 else 0

lemma reflectionAux_rf_idealExp_zero_of_not_dvd (v : FinPlace F) {I : Ideal (𝓞 F)}
    (hI : I ≠ ⊥) (hnd : ¬ v.asIdeal ∣ I) : idealExp v I = 0 := by
  by_contra hne
  have hpos : 0 < idealExp v I := Nat.pos_of_ne_zero hne
  have hpowdvd : v.asIdeal ^ idealExp v I ∣ I := by
    change v.asIdeal ^ (Associates.mk v.asIdeal).count (Associates.mk I).factors ∣ I
    rw [← Associates.mk_dvd_mk, Associates.mk_pow]
    exact (Associates.prime_pow_dvd_iff_le
      (Associates.mk_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hI))
      v.associates_irreducible).2 le_rfl
  exact hnd (dvd_trans (dvd_pow_self _ (Nat.ne_of_gt hpos)) hpowdvd)

lemma reflectionAux_rf_extIdeal_eq_of_numerator_exponents (f a b : S.ExtIdeal)
    (ha : activeNumerator R f a) (hb : activeNumerator R f b)
    (hexp : ∀ v ∈ R.exterior.support f, idealExp v a.1 = idealExp v b.1) : a = b := by
  apply Subtype.ext
  have ha0 : a.1 ≠ 0 := by simpa only [Ideal.zero_eq_bot] using a.2.1
  have hb0 : b.1 ≠ 0 := by simpa only [Ideal.zero_eq_bot] using b.2.1
  have hmax (v : FinPlace F) : v.maxPowDividing a.1 = v.maxPowDividing b.1 := by
    by_cases hvf : v ∈ R.exterior.support f
    · have he := hexp v hvf
      change v.asIdeal ^ idealExp v a.1 = v.asIdeal ^ idealExp v b.1
      rw [he]
    · have hnotA : ¬ v.asIdeal ∣ a.1 := by
        intro hdiv
        exact hvf (ha.1 v ((R.exterior.mem_support a v).2 hdiv))
      have hnotB : ¬ v.asIdeal ∣ b.1 := by
        intro hdiv
        exact hvf (hb.1 v ((R.exterior.mem_support b v).2 hdiv))
      have hzeroA := reflectionAux_rf_idealExp_zero_of_not_dvd v
        (by simpa [Ideal.zero_eq_bot] using a.2.1) hnotA
      have hzeroB := reflectionAux_rf_idealExp_zero_of_not_dvd v
        (by simpa [Ideal.zero_eq_bot] using b.2.1) hnotB
      change v.asIdeal ^ idealExp v a.1 = v.asIdeal ^ idealExp v b.1
      rw [hzeroA, hzeroB]
  calc
    a.1 = ∏ᶠ v : FinPlace F, v.maxPowDividing a.1 :=
      (Ideal.finprod_heightOneSpectrum_factorization ha0).symm
    _ = ∏ᶠ v : FinPlace F, v.maxPowDividing b.1 := finprod_congr hmax
    _ = b.1 := Ideal.finprod_heightOneSpectrum_factorization hb0

lemma reflectionAux_rf_betaIdeal_sum_le_Eideal (f : S.ExtIdeal) (Aset : Finset S.ExtIdeal)
    (hA : ∀ a ∈ Aset, activeNumerator R f a) :
    (∑ a ∈ Aset, betaIdeal R f a) ≤ Eideal R f 0 := by
  classical
  let V : Type := {v : FinPlace F // v ∈ R.exterior.support f}
  letI : Fintype V := Finset.Subtype.fintype (R.exterior.support f)
  let E : V → Finset ℕ := fun v => Aset.image (fun a => idealExp v.1 a.1)
  let Aidx : Type := {a : S.ExtIdeal // a ∈ Aset}
  letI : Fintype Aidx := Aset.finite_toSet.fintype
  let ExpVec : Type := V → ℕ
  let expCode (a : Aidx) : ExpVec := fun v => idealExp v.1 a.1.1
  have hExpCodeIn (a : Aidx) : expCode a ∈ Fintype.piFinset E := by
    apply Fintype.mem_piFinset.mpr
    intro v
    exact Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩
  have hExpCodeInj : Function.Injective expCode := by
    intro a b hab
    apply Subtype.ext
    apply reflectionAux_rf_extIdeal_eq_of_numerator_exponents R f a.1 b.1 (hA a.1 a.2) (hA b.1 b.2)
    intro v hv
    have h := congrFun hab ⟨v, hv⟩
    exact h
  let localBeta (v : V) (e : ℕ) : ℝ :=
    betaPrime (qI v.1.asIdeal) (qI_prime_gt_one v.1) e
  let codeWeight (x : ExpVec) : ℝ := ∏ v : V, localBeta v (x v)
  have hlocalNonneg (v : V) (e : ℕ) : 0 ≤ localBeta v e := by
    have hvS : v.1 ∉ S.Sf := R.exterior.support_exterior f v.1 v.2
    have hbound := (rf_active_support_bounds R).2.1 v.1 hvS 0 e
    exact le_trans (norm_nonneg _) hbound
  have hcodeNonneg (x : ExpVec) : 0 ≤ codeWeight x := by
    unfold codeWeight
    apply Finset.prod_nonneg
    intro v hv
    exact hlocalNonneg v (x v)
  have hBetaIdealCode (a : Aidx) : betaIdeal R f a.1 = codeWeight (expCode a) := by
    unfold betaIdeal
    rw [← Finset.prod_coe_sort]
  have hsumA (g : S.ExtIdeal → ℝ) :
      (∑ a : Aidx, g a.1) = ∑ a ∈ Aset, g a := by
    change (∑ a ∈ (Finset.univ : Finset Aidx), g a.1) = _
    refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
    · intro a ha
      exact a.2
    · intro a ha b hb hab
      exact Subtype.ext hab
    · intro b hb
      exact ⟨⟨b, hb⟩, by simp, rfl⟩
    · intro a ha
      rfl
  let codeSet : Finset ExpVec := (Finset.univ : Finset Aidx).image expCode
  have hcodeSet : codeSet ⊆ Fintype.piFinset E := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact hExpCodeIn a
  have hsumCodes :
      (∑ a : Aidx, codeWeight (expCode a)) = ∑ x ∈ codeSet, codeWeight x := by
    dsimp [codeSet]
    symm
    exact Finset.sum_image (fun a ha b hb hab => hExpCodeInj hab)
  have hpiSum :
      (∑ x ∈ Fintype.piFinset E, codeWeight x) =
        ∏ v : V, ∑ e ∈ E v, localBeta v e := by
    dsimp [codeWeight]
    exact (Finset.prod_univ_sum E localBeta).symm
  have hlocalSum (v : V) :
      (∑ e ∈ E v, localBeta v e) ≤ Eprime v.1 0 := by
    have hvS : v.1 ∉ S.Sf := R.exterior.support_exterior f v.1 v.2
    obtain ⟨hsummable, _, _⟩ :=
      (rf_active_support_bounds R).2.2.1 v.1 hvS 0 (by norm_num)
    have hs : Summable (fun e : ℕ => localBeta v e) := by
      simpa [localBeta, zero_mul, Real.rpow_zero] using hsummable
    calc
      _ ≤ ∑' e : ℕ, localBeta v e :=
        hs.sum_le_tsum (E v) (fun e he => hlocalNonneg v e)
      _ = Eprime v.1 0 := by
        simp [Eprime, localBeta, zero_mul]
  have hlocalSumNonneg (v : V) : 0 ≤ ∑ e ∈ E v, localBeta v e := by
    apply Finset.sum_nonneg
    intro e he
    exact hlocalNonneg v e
  have hEprimeNonneg (v : V) : 0 ≤ Eprime v.1 0 :=
    (hlocalSumNonneg v).trans (hlocalSum v)
  have hprodBound :
      (∏ v : V, ∑ e ∈ E v, localBeta v e) ≤ ∏ v : V, Eprime v.1 0 := by
    apply Finset.prod_le_prod₀
    · intro v hv
      exact hlocalSumNonneg v
    · intro v hv
      exact hlocalSum v
  have hprodE : (∏ v : V, Eprime v.1 0) = Eideal R f 0 := by
    unfold Eideal
    exact Finset.prod_coe_sort (R.exterior.support f) (fun v => Eprime v 0)
  calc
    (∑ a ∈ Aset, betaIdeal R f a) = ∑ a : Aidx, betaIdeal R f a.1 :=
      (hsumA (betaIdeal R f)).symm
    _ = ∑ a : Aidx, codeWeight (expCode a) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hBetaIdealCode a
    _ = ∑ x ∈ codeSet, codeWeight x := hsumCodes
    _ ≤ ∑ x ∈ Fintype.piFinset E, codeWeight x :=
      Finset.sum_le_sum_of_subset_of_nonneg hcodeSet (fun x hx hnot => hcodeNonneg x)
    _ = ∏ v : V, ∑ e ∈ E v, localBeta v e := hpiSum
    _ ≤ ∏ v : V, Eprime v.1 0 := hprodBound
    _ = Eideal R f 0 := hprodE


end Reflection

end ArtinPrimitiveRoots.A2
