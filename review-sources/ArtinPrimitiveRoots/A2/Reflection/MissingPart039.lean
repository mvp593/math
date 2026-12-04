import ArtinPrimitiveRoots.A2.Reflection.MissingPart038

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
theorem reflectionAux_rf_norm_finset_product_le_one {α : Type*} (s : Finset α) (f : α → ℂ)
    (hf : ∀ a ∈ s, ‖f a‖ ≤ 1) : ‖∏ a ∈ s, f a‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, norm_mul]
      exact mul_le_one₀ (hf a (by simp)) (norm_nonneg _) (ih (by
        intro b hb
        exact hf b (Finset.mem_insert_of_mem hb)))

theorem reflectionAux_rf_betaPrime_nonneg (v : FinPlace F) (e : ℕ) :
    0 ≤ betaPrime (qI v.asIdeal) (qI_prime_gt_one v) e := by
  have hq : 0 < qI v.asIdeal := lt_trans zero_lt_one (qI_prime_gt_one v)
  by_cases h0 : e = 0
  · simp [betaPrime, h0]
  · by_cases h1 : e % 3 = 1
    · simp [betaPrime, h0, h1]
      positivity
    · by_cases h3 : e % 3 = 0
      · simp [betaPrime, h0, h1, h3]
        positivity
      · simp [betaPrime, h0, h1, h3]

theorem reflectionAux_rf_betaIdeal_nonneg (f a : S.ExtIdeal) : 0 ≤ betaIdeal R f a := by
  unfold betaIdeal
  apply Finset.prod_nonneg
  intro v hv
  exact reflectionAux_rf_betaPrime_nonneg v (idealExp v a.1)

theorem reflectionAux_rf_exterior_factor_bounds :
    ∀ υ h (t : FrozenIndex R h), ‖frozenOmega R υ t‖ ≤ betaIdeal R t.f t.a ∧
      (∀ sd d, ‖frozenRho R υ t sd d‖ ≤ 1) ∧
      (∀ sc c, ‖frozenLambda R υ t sc c‖ ≤ 1) := by
  intro υ h t
  have hsym := a2_bridge_SYMBOL D S
  have hlocal (v : FinPlace F) (hv : v ∉ S.Sf) (j : Fin 6) (e : ℕ) :
      ‖localR R v j (e : ℤ) 1‖ ≤ betaPrime (qI v.asIdeal) (qI_prime_gt_one v) e :=
    (rf_active_support_bounds R).2.1 v hv j e
  have hL (x : S.FSˣ) : ‖Lvalue R υ x‖ = 1 := by
    simpa [Lvalue] using (R.chars.L υ).unitary x
  have hLinv (x : S.FSˣ) : ‖(Lvalue R υ x)⁻¹‖ = 1 := by
    rw [norm_inv, hL]
    norm_num
  have hLpow (x : S.FSˣ) (e : ℤ) : ‖Lvalue R υ x ^ e‖ = 1 := by
    rw [norm_zpow, hL]
    norm_num
  have hlocalOmega (v : FinPlace F) (hv : v ∉ S.Sf) : ‖localOmega R v‖ = 1 := by
    have ht : (1 : v.adicCompletion F) ∈ v.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      simp
    have hw := lem_reflection_local_Weyl R v hv 1 0 1 ht ht
    exact hw.2.2.2.2.1
  constructor
  · dsimp [frozenOmega]
    have hinactive : ‖inactiveScalar R h t.f‖ ≤ 1 := by
      dsimp [inactiveScalar]
      apply reflectionAux_rf_norm_finset_product_le_one
      intro v hv
      have hq : 1 < qI v.asIdeal := qI_prime_gt_one v
      have hqpos : 0 < qI v.asIdeal := lt_trans zero_lt_one hq
      have hinv0 : 0 ≤ (qI v.asIdeal)⁻¹ := inv_nonneg.mpr hqpos.le
      have hinvlt : (qI v.asIdeal)⁻¹ < 1 := (inv_lt_one₀ hqpos).2 hq
      have hfactor : 0 ≤ 1 - (qI v.asIdeal)⁻¹ := by linarith
      have hcast : (1 : ℂ) - (qI v.asIdeal : ℂ)⁻¹ =
          ((1 - (qI v.asIdeal)⁻¹ : ℝ) : ℂ) := by norm_cast
      calc
        ‖(1 : ℂ) - (qI v.asIdeal : ℂ)⁻¹‖ =
            ‖((1 - (qI v.asIdeal)⁻¹ : ℝ) : ℂ)‖ := by rw [hcast]
        _ = |1 - (qI v.asIdeal)⁻¹| := Complex.norm_real _
        _ = 1 - (qI v.asIdeal)⁻¹ := abs_of_nonneg hfactor
        _ ≤ 1 := by linarith
    have hprod : ‖∏ v ∈ R.exterior.support t.f,
        localR R v (frozenJ t v) (idealExp v t.a.1) 1 *
          chi D v (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) /
            (primeGen R v : F) ^ idealExp v t.a.1 * (bc.gen t.n : F) ^ 3 *
            ((bc.gen t.f : F) / (primeGen R v : F)) ^ (-2 : ℤ)) ^ frozenB t v‖ ≤
        betaIdeal R t.f t.a := by
      rw [norm_prod]
      unfold betaIdeal
      apply Finset.prod_le_prod₀
      · intro v hv
        exact norm_nonneg _
      · intro v hv
        have hvS : v ∉ S.Sf := R.exterior.support_exterior t.f v hv
        have hχ := hsym.chi_zpow_norm_le v
          (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) /
            (primeGen R v : F) ^ idealExp v t.a.1 * (bc.gen t.n : F) ^ 3 *
            ((bc.gen t.f : F) / (primeGen R v : F)) ^ (-2 : ℤ)) (frozenB t v)
        calc
          ‖localR R v (frozenJ t v) (idealExp v t.a.1) 1 *
              chi D v (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) /
                (primeGen R v : F) ^ idealExp v t.a.1 * (bc.gen t.n : F) ^ 3 *
                ((bc.gen t.f : F) / (primeGen R v : F)) ^ (-2 : ℤ)) ^ frozenB t v‖
              = ‖localR R v (frozenJ t v) (idealExp v t.a.1) 1‖ *
                ‖chi D v (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) /
                  (primeGen R v : F) ^ idealExp v t.a.1 * (bc.gen t.n : F) ^ 3 *
                  ((bc.gen t.f : F) / (primeGen R v : F)) ^ (-2 : ℤ)) ^ frozenB t v‖ := norm_mul _ _
          _ ≤ betaPrime (qI v.asIdeal) (qI_prime_gt_one v) (idealExp v t.a.1) * 1 := by
            calc
              _ ≤ betaPrime (qI v.asIdeal) (qI_prime_gt_one v) (idealExp v t.a.1) *
                    ‖chi D v (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) /
                      (primeGen R v : F) ^ idealExp v t.a.1 * (bc.gen t.n : F) ^ 3 *
                      ((bc.gen t.f : F) / (primeGen R v : F)) ^ (-2 : ℤ)) ^ frozenB t v‖ :=
                  mul_le_mul_of_nonneg_right (hlocal v hvS (frozenJ t v) (idealExp v t.a.1))
                    (norm_nonneg _)
              _ ≤ betaPrime (qI v.asIdeal) (qI_prime_gt_one v) (idealExp v t.a.1) * 1 :=
                  mul_le_mul_of_nonneg_left hχ
                    (reflectionAux_rf_betaPrime_nonneg v (idealExp v t.a.1))
          _ = betaPrime (qI v.asIdeal) (qI_prime_gt_one v) (idealExp v t.a.1) := mul_one _
    calc
      ‖inactiveScalar R h t.f * (Lvalue R υ (S.diagU (bc.gen t.a)))⁻¹ *
          Lvalue R υ (S.diagU (bc.gen t.n)) ^ (-3 : ℤ) *
          Lvalue R υ (S.diagU (bc.gen t.f)) ^ 2 *
          ∏ v ∈ R.exterior.support t.f,
            localR R v (frozenJ t v) (idealExp v t.a.1) 1 *
              chi D v (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) /
                (primeGen R v : F) ^ idealExp v t.a.1 * (bc.gen t.n : F) ^ 3 *
                ((bc.gen t.f : F) / (primeGen R v : F)) ^ (-2 : ℤ)) ^ frozenB t v‖
          = ‖inactiveScalar R h t.f‖ *
              ‖(Lvalue R υ (S.diagU (bc.gen t.a)))⁻¹‖ *
              ‖Lvalue R υ (S.diagU (bc.gen t.n)) ^ (-3 : ℤ)‖ *
              ‖Lvalue R υ (S.diagU (bc.gen t.f)) ^ 2‖ *
              ‖∏ v ∈ R.exterior.support t.f,
                localR R v (frozenJ t v) (idealExp v t.a.1) 1 *
                  chi D v (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) /
                    (primeGen R v : F) ^ idealExp v t.a.1 * (bc.gen t.n : F) ^ 3 *
                    ((bc.gen t.f : F) / (primeGen R v : F)) ^ (-2 : ℤ)) ^ frozenB t v‖ := by
            repeat rw [norm_mul]
      _ = ‖inactiveScalar R h t.f‖ *
              ‖∏ v ∈ R.exterior.support t.f,
                localR R v (frozenJ t v) (idealExp v t.a.1) 1 *
                  chi D v (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) /
                    (primeGen R v : F) ^ idealExp v t.a.1 * (bc.gen t.n : F) ^ 3 *
                    ((bc.gen t.f : F) / (primeGen R v : F)) ^ (-2 : ℤ)) ^ frozenB t v‖ := by
            simp [norm_inv, norm_zpow, hL]
      _ ≤ 1 * betaIdeal R t.f t.a := by
            calc
              ‖inactiveScalar R h t.f‖ *
                  ‖∏ v ∈ R.exterior.support t.f,
                    localR R v (frozenJ t v) (idealExp v t.a.1) 1 *
                      chi D v (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) /
                        (primeGen R v : F) ^ idealExp v t.a.1 * (bc.gen t.n : F) ^ 3 *
                        ((bc.gen t.f : F) / (primeGen R v : F)) ^ (-2 : ℤ)) ^ frozenB t v‖
                ≤ 1 * ‖∏ v ∈ R.exterior.support t.f,
                    localR R v (frozenJ t v) (idealExp v t.a.1) 1 *
                      chi D v (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) /
                        (primeGen R v : F) ^ idealExp v t.a.1 * (bc.gen t.n : F) ^ 3 *
                        ((bc.gen t.f : F) / (primeGen R v : F)) ^ (-2 : ℤ)) ^ frozenB t v‖ :=
                  mul_le_mul_of_nonneg_right hinactive (norm_nonneg _)
              _ ≤ 1 * betaIdeal R t.f t.a :=
                  mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = betaIdeal R t.f t.a := one_mul _
  · constructor
    · intro sd d
      by_cases hρ : Squarefree d.1 ∧ IsCoprime d.1 (h.1 * t.n.1) ∧
          cls (S.diagU (bc.gen d)) = sd.1
      · rw [frozenRho, if_pos hρ]
        have hprod1 : ‖∏ v ∈ R.exterior.support d, localOmega R v *
            chi D v (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) *
              (bc.gen t.n : F) ^ 3 * ((bc.gen d : F) / (primeGen R v : F)) ^ (-2 : ℤ) *
              (bc.gen t.f : F) ^ (-2 : ℤ))‖ ≤ 1 := by
          apply reflectionAux_rf_norm_finset_product_le_one
          intro v hv
          have hvS := R.exterior.support_exterior d v hv
          calc
            ‖localOmega R v * chi D v _‖ = ‖localOmega R v‖ * ‖chi D v _‖ := norm_mul _ _
            _ ≤ 1 := mul_le_one₀ (by simpa [hlocalOmega v hvS]) (norm_nonneg _)
              (hsym.chi_norm_le v
                (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) *
                  (bc.gen t.n : F) ^ 3 * ((bc.gen d : F) / (primeGen R v : F)) ^ (-2 : ℤ) *
                  (bc.gen t.f : F) ^ (-2 : ℤ)))
        have hprod2 : ‖∏ v ∈ R.exterior.support t.f,
            chi D v (bc.gen d : F) ^ (-2 * frozenB t v)‖ ≤ 1 := by
          apply reflectionAux_rf_norm_finset_product_le_one
          intro v hv
          exact hsym.chi_zpow_norm_le v _ _
        have hmul :
            ‖∏ v ∈ R.exterior.support d, localOmega R v *
              chi D v (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) *
                (bc.gen t.n : F) ^ 3 * ((bc.gen d : F) / (primeGen R v : F)) ^ (-2 : ℤ) *
                (bc.gen t.f : F) ^ (-2 : ℤ))‖ *
            ‖∏ v ∈ R.exterior.support t.f,
              chi D v (bc.gen d : F) ^ (-2 * frozenB t v)‖ ≤ 1 :=
          mul_le_one₀ hprod1 (norm_nonneg _) hprod2
        change ‖Lvalue R υ (S.diagU (bc.gen d)) ^ 2 *
          (∏ v ∈ R.exterior.support d, localOmega R v *
            chi D v (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) *
              (bc.gen t.n : F) ^ 3 * ((bc.gen d : F) / (primeGen R v : F)) ^ (-2 : ℤ) *
              (bc.gen t.f : F) ^ (-2 : ℤ))) *
          ∏ v ∈ R.exterior.support t.f,
            chi D v (bc.gen d : F) ^ (-2 * frozenB t v)‖ ≤ 1
        rw [norm_mul, norm_mul]
        simpa [norm_pow, hL] using hmul
      · rw [frozenRho, if_neg hρ]
        simp
    · intro sc c
      by_cases hLam : IsCoprime c.1 t.f.1 ∧
          cls (S.diagU (bc.gen (R.exterior.ofSqf c))) = sc.1
      · rw [frozenLambda, if_pos hLam]
        have hprodF : ‖∏ v ∈ R.exterior.support t.f,
            chi D v (cgen R c) ^ frozenB t v‖ ≤ 1 := by
          apply reflectionAux_rf_norm_finset_product_le_one
          intro v hv
          exact hsym.chi_zpow_norm_le v (cgen R c) (frozenB t v)
        have hprodC : ‖∏ v ∈ R.exterior.support (R.exterior.ofSqf c),
            gamma D S A 2 v.asIdeal (primeGen R v : F) *
              chi D v (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) *
                (cgen R c / (primeGen R v : F)) * (bc.gen t.f : F) ^ (-2 : ℤ)) ^ 2‖ ≤ 1 := by
          apply reflectionAux_rf_norm_finset_product_le_one
          intro v hv
          have hvS := R.exterior.support_exterior (R.exterior.ofSqf c) v hv
          have hpgen : S.IsGen (primeGen R v : F) v.asIdeal := by
            simpa [primeGen, hvS, R.exterior.prime_val v hvS] using
              (bc.gen_spec (R.exterior.prime v hvS)).1
          have hgamma := reflectionAux_rf_gamma_prime_norm_one (D := D) (S := S) (A := A)
            v hvS (primeGen R v) hpgen
          have hχ := hsym.chi_zpow_norm_le v
            (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) *
              (cgen R c / (primeGen R v : F)) * (bc.gen t.f : F) ^ (-2 : ℤ)) 2
          calc
            ‖gamma D S A 2 v.asIdeal (primeGen R v : F) *
                chi D v (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) *
                  (cgen R c / (primeGen R v : F)) * (bc.gen t.f : F) ^ (-2 : ℤ)) ^ 2‖
                = ‖gamma D S A 2 v.asIdeal (primeGen R v : F)‖ *
                  ‖chi D v (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) *
                    (cgen R c / (primeGen R v : F)) * (bc.gen t.f : F) ^ (-2 : ℤ)) ^ 2‖ :=
                    norm_mul _ _
            _ ≤ 1 := mul_le_one₀ (by rw [hgamma]) (norm_nonneg _)
              hχ
        have hmul : ‖∏ v ∈ R.exterior.support t.f,
            chi D v (cgen R c) ^ frozenB t v‖ *
            ‖∏ v ∈ R.exterior.support (R.exterior.ofSqf c),
              gamma D S A 2 v.asIdeal (primeGen R v : F) *
                chi D v (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) *
                  (cgen R c / (primeGen R v : F)) * (bc.gen t.f : F) ^ (-2 : ℤ)) ^ 2‖ ≤ 1 :=
          mul_le_one₀ hprodF (norm_nonneg _) hprodC
        change ‖(Lvalue R υ (S.diagU (bc.gen (R.exterior.ofSqf c))))⁻¹ *
          (∏ v ∈ R.exterior.support t.f,
            chi D v (cgen R c) ^ frozenB t v) *
          ∏ v ∈ R.exterior.support (R.exterior.ofSqf c),
            gamma D S A 2 v.asIdeal (primeGen R v : F) *
              chi D v (((R.sheets.eps t.u : Fˣ) : F) * (bc.gen t.a : F) *
                (cgen R c / (primeGen R v : F)) * (bc.gen t.f : F) ^ (-2 : ℤ)) ^ 2‖ ≤ 1
        rw [norm_mul, norm_mul, hLinv]
        simpa only [one_mul] using hmul
      · rw [frozenLambda, if_neg hLam]
        simp


end Reflection

end ArtinPrimitiveRoots.A2
