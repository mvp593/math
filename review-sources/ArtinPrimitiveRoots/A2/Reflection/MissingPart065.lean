import ArtinPrimitiveRoots.A2.Reflection.MissingPart064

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
theorem reflectionAux_rf_pairing_chiIdealPow_zero
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (d : S.ExtIdeal) (c : S.SqfExtIdeal)
    (h : ¬ IsCoprime d.1 c.1) :
    chiIdealPow D d.1 (cgen R c) 3 = 0 := by
  classical
  have hsup : d.1 ⊔ c.1 ≠ ⊤ := fun ht => h (Ideal.isCoprime_iff_sup_eq.mpr ht)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hsup
  have hdM : d.1 ≤ M := le_trans le_sup_left hle
  have hcM : c.1 ≤ M := le_trans le_sup_right hle
  have hM0 : M ≠ ⊥ := by
    intro hbot
    exact d.property.1 (bot_unique (hbot ▸ hdM))
  let v : FinPlace F := ⟨M, hM.isPrime, hM0⟩
  have hvC : v ∈ R.exterior.support (R.exterior.ofSqf c) := by
    rw [R.exterior.mem_support, R.exterior.ofSqf_val]
    exact Ideal.dvd_iff_le.mpr hcM
  have hvS : v ∉ S.Sf := R.exterior.support_exterior _ v hvC
  have he : idealExp v c.1 = 1 := by
    simpa only [R.exterior.ofSqf_val] using
      reflectionAux_rf_idealExp_eq_one_of_squarefree_support R v
        (R.exterior.ofSqf c) (by simpa only [R.exterior.ofSqf_val] using c.property.2) hvC
  have hgen : S.IsGen (cgen R c) c.1 := by
    simpa only [cgen, R.exterior.ofSqf_val] using (bc.gen_spec (R.exterior.ofSqf c)).1
  have hcount : FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (cgen R c)) = 1 := by
    rw [hgen.2.2 v hvS, ← reflectionAux_rf_idealExp_eq_count v c.1 c.property.1.1, he]
    norm_num
  have hlog := reflectionAux_rfpair_sol_count_spanSingleton_eq_neg_log_valuation
    v (cgen R c) hgen.2.1
  have hlog' : WithZero.log (HeightOneSpectrum.valuation F v (cgen R c)) = -1 := by
    rw [hcount] at hlog
    omega
  have hvalne : HeightOneSpectrum.valuation F v (cgen R c) ≠ 0 :=
    (v.valuation F).ne_zero_iff.mpr hgen.2.1
  have hval : HeightOneSpectrum.valuation F v (cgen R c) = WithZero.exp (-1 : ℤ) := by
    rw [← WithZero.exp_log hvalne, hlog']
  have hvalLt : HeightOneSpectrum.valuation F v (cgen R c) < 1 := by
    rw [hval, WithZero.exp_lt_one_iff]
    norm_num
  have hres : residue v (cgen R c) = 0 := by
    by_contra hres
    exact hvalLt.ne ((a2_bridge_SYMBOL D S).residue_ne_zero v _ hvalLt.le |>.mp hres)
  have hmem : M ∈ UniqueFactorizationMonoid.normalizedFactors d.1 :=
    (Ideal.mem_normalizedFactors_iff d.property.1).mpr ⟨hM.isPrime, hdM⟩
  have hprime : M.IsPrime ∧ M ≠ ⊥ := ⟨hM.isPrime, hM0⟩
  have hfactor : (if h' : M.IsPrime ∧ M ≠ ⊥ then
      chiPow D ⟨M, h'.1, h'.2⟩ (cgen R c) 3 else 1) = 0 := by
    rw [dif_pos hprime]
    change chiPow D v (cgen R c) 3 = 0
    simp [chiPow, hres]
  unfold chiIdealPow
  apply Multiset.prod_eq_zero
  exact Multiset.mem_map.mpr ⟨M, hmem, hfactor⟩

theorem reflectionAux_rf_pairing_grouped_kernel_reflected_term
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (q : FrozenIndex R r.h × S.SqfExtIdeal)
    (Z : ℝ) (hZ : 0 < Z) :
    (∫ T in Set.Ioi (0 : ℝ), reflectionAux_rf_pairing_grouped_kernel_term R r q Z T) =
      ∑' sd : Bd.B, ∑' sc : Bd.B,
        reflectedTerm R (rowClass R r) r.h r.d Z (q.1, sd, sc, q.2) := by
  classical
  letI : Fintype S.V := R.sheets.classFinite
  let rt (sd sc : Bd.B) : ℂ :=
    reflectedTerm R (rowClass R r) r.h r.d Z (q.1, sd, sc, q.2)
  let sd0 : Bd.B := ⟨cls (S.diagU (bc.gen r.d)), (bc.gen_spec r.d).2⟩
  let sc0 : Bd.B := ⟨cls (S.diagU (bc.gen (R.exterior.ofSqf q.2))),
    (bc.gen_spec (R.exterior.ofSqf q.2)).2⟩
  have hSd (sd sc : Bd.B) (hne : sd ≠ sd0) : rt sd sc = 0 := by
    have hNo : ¬ (Squarefree r.d.1 ∧ IsCoprime r.d.1 (r.h.1 * q.1.n.1) ∧
        cls (S.diagU (bc.gen r.d)) = sd.1) := by
      intro h
      exact hne (Subtype.ext h.2.2.symm)
    dsimp only [rt, reflectedTerm]
    rw [frozenRho, if_neg hNo]
    simp only [mul_zero, zero_mul]
  have hSc (sc : Bd.B) (hne : sc ≠ sc0) : rt sd0 sc = 0 := by
    have hNo : ¬ (IsCoprime q.2.1 q.1.f.1 ∧
        cls (S.diagU (bc.gen (R.exterior.ofSqf q.2))) = sc.1) := by
      intro h
      exact hne (Subtype.ext h.2.symm)
    dsimp only [rt, reflectedTerm]
    rw [frozenLambda, if_neg hNo]
    simp only [mul_zero, zero_mul]
  have hSum : (∑' sd : Bd.B, ∑' sc : Bd.B, rt sd sc) = rt sd0 sc0 := by
    simp_rw [tsum_fintype]
    calc
      _ = ∑ sc : Bd.B, rt sd0 sc := by
        apply Finset.sum_eq_single sd0
        · intro sd hsd hne
          exact Finset.sum_eq_zero (fun sc hsc => hSd sd sc hne)
        · intro hsd
          exact (hsd (Finset.mem_univ sd0)).elim
      _ = rt sd0 sc0 := by
        apply Finset.sum_eq_single sc0
        · intro sc hsc hne
          exact hSc sc hne
        · intro hsc
          exact (hsc (Finset.mem_univ sc0)).elim
  have hInt := (reflectionAux_rf_pairing_grouped_kernel_integral R r q Z hZ).2
  change (∫ T in Set.Ioi (0 : ℝ), reflectionAux_rf_pairing_grouped_kernel_term R r q Z T) =
    ∑' sd : Bd.B, ∑' sc : Bd.B, rt sd sc
  by_cases hcf : IsCoprime q.2.1 q.1.f.1
  · by_cases hdn : IsCoprime r.d.1 q.1.n.1
    · by_cases hdc : IsCoprime r.d.1 q.2.1
      · have hGuard : IsCoprime (q.2.1 * q.1.n.1) (r.d.1 * q.1.f.1) :=
          (hdc.symm.mul_right hcf).mul_left (hdn.symm.mul_right q.1.coprime)
        have hNC := reflectionAux_rf_pairing_frequency_norm_class R r.h q.1 r.d q.2 sd0 sc0 rfl rfl
        have hArg : Z * S.absS (S.diagU (frozenFrequency R q.1 r.d q.2) : S.FS) =
            Z * qI q.1.a.1 * qI q.2.1 * qI q.1.n.1 ^ 3 /
              (qI r.d.1 ^ 2 * qI q.1.f.1 ^ 2) := by
          rw [hNC.1]
          ring
        have hFactor := (rf_exterior_factorization R).2 (rowClass R r) r.h q.1
          sd0 sc0 r.d q.2 r.d_squarefree (r.coprime.symm.mul_right hdn) hcf hdc rfl rfl
        rw [hSum]
        calc
          _ = groupedExterior R q.1 r.d (frozenFrequency R q.1 r.d q.2) *
              (Lvalue R (rowClass R r) (S.diagU (frozenFrequency R q.1 r.d q.2)))⁻¹ *
              profilePhi R (rowClass R r) (kappaSix R q.1 sd0 sc0)
                (Z * qI q.1.a.1 * qI q.2.1 * qI q.1.n.1 ^ 3 /
                  (qI r.d.1 ^ 2 * qI q.1.f.1 ^ 2)) := by
            rw [hInt, if_pos hGuard, hNC.2, hArg]
          _ = rt sd0 sc0 := by
            dsimp only [rt, reflectedTerm]
            rw [hFactor]
      · have hGuard : ¬ IsCoprime (q.2.1 * q.1.n.1) (r.d.1 * q.1.f.1) := by
          intro h
          exact hdc h.of_mul_left_left.of_mul_right_left.symm
        have hChi : chiIdealPow D r.d.1 (cgen R q.2) 3 = 0 :=
          reflectionAux_rf_pairing_chiIdealPow_zero R r.d q.2 hdc
        have hAll (sd sc : Bd.B) : rt sd sc = 0 := by
          dsimp only [rt, reflectedTerm]
          rw [hChi]
          simp only [mul_zero, zero_mul]
        rw [hInt, if_neg hGuard]
        simp only [hAll, tsum_zero]
    · have hGuard : ¬ IsCoprime (q.2.1 * q.1.n.1) (r.d.1 * q.1.f.1) := by
        intro h
        exact hdn h.of_mul_left_right.of_mul_right_left.symm
      have hAll (sd sc : Bd.B) : rt sd sc = 0 := by
        have hNo : ¬ (Squarefree r.d.1 ∧ IsCoprime r.d.1 (r.h.1 * q.1.n.1) ∧
            cls (S.diagU (bc.gen r.d)) = sd.1) := by
          intro h
          exact hdn h.2.1.of_mul_right_right
        dsimp only [rt, reflectedTerm]
        rw [frozenRho, if_neg hNo]
        simp only [mul_zero, zero_mul]
      rw [hInt, if_neg hGuard]
      simp only [hAll, tsum_zero]
  · have hGuard : ¬ IsCoprime (q.2.1 * q.1.n.1) (r.d.1 * q.1.f.1) := by
      intro h
      exact hcf h.of_mul_left_left.of_mul_right_right
    have hAll (sd sc : Bd.B) : rt sd sc = 0 := by
      have hNo : ¬ (IsCoprime q.2.1 q.1.f.1 ∧
          cls (S.diagU (bc.gen (R.exterior.ofSqf q.2))) = sc.1) := by
        intro h
        exact hcf h.1
      dsimp only [rt, reflectedTerm]
      rw [frozenLambda, if_neg hNo]
      simp only [mul_zero, zero_mul]
    rw [hInt, if_neg hGuard]
    simp only [hAll, tsum_zero]

theorem reflectionAux_rf_pairing_reflected_term_reindex
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (Z : ℝ) (hZ : 0 < Z) :
    (∑' q : FrozenIndex R r.h × S.SqfExtIdeal,
      ∑' sd : Bd.B, ∑' sc : Bd.B,
        reflectedTerm R (rowClass R r) r.h r.d Z (q.1, sd, sc, q.2)) =
      ∑' p : FrozenIndex R r.h × Bd.B × Bd.B × S.SqfExtIdeal,
        reflectedTerm R (rowClass R r) r.h r.d Z p := by
  classical
  let J := FrozenIndex R r.h × S.SqfExtIdeal
  let I := J × Bd.B × Bd.B
  let P := FrozenIndex R r.h × Bd.B × Bd.B × S.SqfExtIdeal
  let f : P → ℂ := reflectedTerm R (rowClass R r) r.h r.d Z
  let e : I ≃ P := {
    toFun := fun p => (p.1.1, p.2.1, p.2.2, p.1.2)
    invFun := fun p => ((p.1, p.2.2.2), p.2.1, p.2.2.1)
    left_inv := by
      rintro ⟨⟨t, c⟩, sd, sc⟩
      rfl
    right_inv := by
      rintro ⟨t, sd, sc, c⟩
      rfl }
  have hs : Summable f := Summable.of_norm (reflectionAux_rf_reflected_row_summable R r Z hZ)
  have hsI : Summable (f ∘ e) := (e.summable_iff).2 hs
  have hNested : (∑' p : I, (f ∘ e) p) =
      ∑' q : J, ∑' sd : Bd.B, ∑' sc : Bd.B,
        reflectedTerm R (rowClass R r) r.h r.d Z (q.1, sd, sc, q.2) := by
    calc
      _ = ∑' q : J, ∑' s : Bd.B × Bd.B, (f ∘ e) (q, s) := hsI.tsum_prod
      _ = _ := tsum_congr (fun q => (hsI.prod_factor q).tsum_prod)
  exact hNested.symm.trans (e.tsum_eq f)


end Reflection

end ArtinPrimitiveRoots.A2
