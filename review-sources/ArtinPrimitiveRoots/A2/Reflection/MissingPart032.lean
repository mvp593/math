import ArtinPrimitiveRoots.A2.Reflection.MissingPart031
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic032At0022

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
theorem reflectionAux_rf_local_norm_ideal_factorization
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (I : S.ExtIdeal) :
    qI I.1 = ∏ v ∈ R.exterior.support I,
      qI v.asIdeal ^ (idealExp v I.1 : ℝ) := by
  classical
  have hI0 : I.1 ≠ 0 := by simpa [Ideal.zero_eq_bot] using I.property.1
  let s := R.exterior.support I
  have hsupp : Function.mulSupport (fun v : FinPlace F => v.maxPowDividing I.1) ⊆ s := by
    intro v hv
    simp only [Function.mem_mulSupport] at hv
    by_contra hnot
    have he0 : idealExp v I.1 = 0 := by
      by_contra hne
      exact hnot ((reflectionAux_rf_local_exp_ne_zero_iff_support R v I).mp hne)
    have htop : v.maxPowDividing I.1 = ⊤ := by
      rw [show v.maxPowDividing I.1 = v.asIdeal ^ idealExp v I.1 by rfl, he0]
      simp
    simp [htop] at hv
  have hfac : I.1 = ∏ v ∈ s, v.asIdeal ^ idealExp v I.1 := by
    calc
      I.1 = ∏ᶠ v : FinPlace F, v.maxPowDividing I.1 :=
        (Ideal.finprod_heightOneSpectrum_factorization hI0).symm
      _ = ∏ v ∈ s, v.maxPowDividing I.1 :=
        finprod_eq_prod_of_mulSupport_subset _ hsupp
      _ = ∏ v ∈ s, v.asIdeal ^ idealExp v I.1 := rfl
  have hnorm : qI I.1 = ∏ v ∈ s, qI v.asIdeal ^ (idealExp v I.1 : ℝ) := by
    have h := congrArg (fun J : Ideal (𝓞 F) => (Ideal.absNorm J : ℝ)) hfac
    simpa only [qI, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow,
      ← Real.rpow_natCast] using h
  simpa [s] using hnorm

theorem reflectionAux_rf_local_support_norm_prod_le
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (I : S.ExtIdeal) :
    (∏ v ∈ R.exterior.support I, qI v.asIdeal) ≤ qI I.1 := by
  rw [reflectionAux_rf_local_norm_ideal_factorization R I]
  apply Finset.prod_le_prod₀
  · intro v hv
    exact le_of_lt (lt_trans zero_lt_one (qI_prime_gt_one v))
  · intro v hv
    have hExpNe : idealExp v I.1 ≠ 0 :=
      (reflectionAux_rf_local_exp_ne_zero_iff_support R v I).2 hv
    have hExpPos : 1 ≤ idealExp v I.1 := Nat.one_le_iff_ne_zero.mpr hExpNe
    calc
      qI v.asIdeal = qI v.asIdeal ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ qI v.asIdeal ^ (idealExp v I.1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (qI_prime_gt_one v).le (by exact_mod_cast hExpPos)

theorem reflectionAux_rf_local_active_squarefree_dvd
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (h f : S.ExtIdeal)
    (hsq : Squarefree f.1)
    (hsub : ∀ v ∈ R.exterior.support f, v ∈ R.exterior.support h) :
    f.1 ∣ h.1 := by
  have hf0 : f.1 ≠ 0 := by simpa [Ideal.zero_eq_bot] using f.property.1
  rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hf0]
  intro P hP
  by_cases hPf : P ∣ f.1
  · let v : FinPlace F := HeightOneSpectrum.ofPrime hP
    have hvf : v ∈ R.exterior.support f := by
      rw [R.exterior.mem_support]
      simpa [v] using hPf
    have hvh : v ∈ R.exterior.support h := hsub v hvf
    have hPh : P ∣ h.1 := by
      simpa [v] using (R.exterior.mem_support h v).1 hvh
    have hmultF : emultiplicity P f.1 ≤ 1 :=
      ((squarefree_iff_emultiplicity_le_one f.1).mp hsq P).resolve_right hP.not_isUnit
    have hPpow : P ^ 1 ∣ h.1 := by simpa using hPh
    have hmultH : (1 : ℕ∞) ≤ emultiplicity P h.1 :=
      (pow_dvd_iff_le_emultiplicity).mp hPpow
    exact hmultF.trans hmultH
  · have hmultF : emultiplicity P f.1 = 0 := by
      by_contra hne
      have hpos : 0 < emultiplicity P f.1 := pos_iff_ne_zero.mpr hne
      exact hPf ((dvd_iff_emultiplicity_pos).mp hpos)
    simp [hmultF]

/-- rf:active-support, 04:433-503. Prime support and norm bounds use one uniform exponent range. -/
theorem rf_active_support_bounds :
  (∀ h f, IsPowerful h.1 → activeFactor R h f → (qI f.1) ^ 2 ≤ qI h.1) ∧
  (∀ v, v ∉ S.Sf → ∀ j : Fin 6, ∀ e : ℕ,
    ‖localR R v j e 1‖ ≤ betaPrime (qI v.asIdeal) (qI_prime_gt_one v) e) ∧
  (∀ v, v ∉ S.Sf → ∀ σ, 0 ≤ σ →
    Summable (fun e : ℕ => betaPrime (qI v.asIdeal) (qI_prime_gt_one v) e *
      qI v.asIdeal ^ (-σ * (e : ℝ))) ∧
    Eprime v σ = 1 + (qI v.asIdeal ^ (-σ) + qI v.asIdeal ^ (-1 / 2 - 3 * σ)) /
      (1 - qI v.asIdeal ^ (-1 - 3 * σ)) ∧ Eprime v σ ≤ 3 + Real.sqrt 2) ∧
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h σ, 0 ≤ σ →
    (∑ᶠ f : {f : S.ExtIdeal // Squarefree f.1 ∧
      ∀ v ∈ R.exterior.support f, v ∈ R.exterior.support h}, Eideal R f.1 σ) ≤ C * qI h.1 ^ ε := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h f hpower hactive
    have hf0 : f.1 ≠ 0 := by
      simpa [Ideal.zero_eq_bot] using f.property.1
    have hh0 : h.1 ≠ 0 := by
      simpa [Ideal.zero_eq_bot] using h.property.1
    have hdiv : f.1 ^ 2 ∣ h.1 := by
      rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (pow_ne_zero 2 hf0)]
      intro P hP
      rw [emultiplicity_pow hP]
      by_cases hPf : P ∣ f.1
      · let v : FinPlace F := HeightOneSpectrum.ofPrime hP
        have hvf : v ∈ R.exterior.support f := by
          rw [R.exterior.mem_support]
          simpa [v] using hPf
        have hvh : v ∈ R.exterior.support h := hactive.2.1 v hvf
        have hPh : P ∣ h.1 := by
          simpa [v] using (R.exterior.mem_support h v).1 hvh
        have hP2h : P ^ 2 ∣ h.1 := by
          simpa [v] using hpower v hPh
        have hmultH : (2 : ℕ∞) ≤ emultiplicity P h.1 :=
          (pow_dvd_iff_le_emultiplicity).mp hP2h
        have hmultF : emultiplicity P f.1 ≤ 1 :=
          ((squarefree_iff_emultiplicity_le_one f.1).mp hactive.1 P).resolve_right
            hP.not_isUnit
        calc
          (2 : ℕ∞) * emultiplicity P f.1 ≤ 2 * 1 := by gcongr
          _ = 2 := by norm_num
          _ ≤ emultiplicity P h.1 := hmultH
      · have hmultF : emultiplicity P f.1 = 0 := by
          by_contra hne'
          have hpos : 0 < emultiplicity P f.1 := pos_iff_ne_zero.mpr hne'
          exact hPf ((dvd_iff_emultiplicity_pos).mp hpos)
        simp [hmultF]
    have hNdiv : Ideal.absNorm (f.1 ^ 2) ∣ Ideal.absNorm h.1 :=
      Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdiv)
    have hhPos : 0 < Ideal.absNorm h.1 :=
      Ideal.absNorm_pos_of_nonZeroDivisors
        ⟨h.1, mem_nonZeroDivisors_iff_ne_zero.mpr hh0⟩
    have hNle : Ideal.absNorm (f.1 ^ 2) ≤ Ideal.absNorm h.1 :=
      Nat.le_of_dvd hhPos hNdiv
    have hNpow : Ideal.absNorm (f.1 ^ 2) = Ideal.absNorm f.1 ^ 2 := by simp
    have hreal : (Ideal.absNorm f.1 : ℝ) ^ 2 ≤ (Ideal.absNorm h.1 : ℝ) := by
      exact_mod_cast (hNpow ▸ hNle)
    simpa [qI] using hreal
  · intro v hv j e
    have hOneLoc :
        ArtinPrimitiveRoots.A1.Theta.IsLocUnit v (1 : (v.adicCompletion F)ˣ) := by
      constructor <;> simp [HeightOneSpectrum.mem_adicCompletionIntegers]
    rcases lem_reflection_local_Weyl R v hv j (e : ℤ) 1 hOneLoc.1 hOneLoc.2 with
      ⟨_, _, _, _, _, hzero, hpositive, _, _, _⟩
    by_cases he0 : e = 0
    · subst e
      simpa [betaPrime] using hzero
    · have heNat : 0 < e := Nat.pos_of_ne_zero he0
      have heInt : (0 : ℤ) < (e : ℤ) := by exact_mod_cast heNat
      let pLoc := toLoc v (primeGen R v)
      let πLoc := toLoc v (Units.mk0 (unif v) (unif_ne_zero v))
      let bLoc : (v.adicCompletion F)ˣ := pLoc / πLoc
      have hbData := reflectionAux_rf_local_primeGen_ratio_isLocUnit R v hv
      have hbVal : Valued.v (bLoc : v.adicCompletion F) = 1 := by
        simpa [bLoc, pLoc, πLoc] using hbData.1
      have hbPowVal : Valued.v ((bLoc ^ (e : ℤ) : (v.adicCompletion F)ˣ) :
          v.adicCompletion F) = 1 := by
        simp [Units.val_zpow_eq_zpow_val, hbVal]
      have hbPowLoc : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v (bLoc ^ (e : ℤ)) := by
        constructor
        · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hbPowVal]
        · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
          have hinv : Valued.v ((((bLoc ^ (e : ℤ))⁻¹ :
              (v.adicCompletion F)ˣ) : v.adicCompletion F)) = 1 := by
            simp [Units.val_inv_eq_inv_val, hbVal]
          rw [hinv]
      have hlocalChiNorm :=
        (ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S).localChi_norm v hv
          (bLoc ^ (e : ℤ)) hbPowLoc
      have hcharNorm :
          ‖localChi D v (bLoc ^ (e : ℤ)) ^ (2 * (e : ℤ))‖ = 1 := by
        rw [norm_zpow, hlocalChiNorm]
        norm_num
      have hg2Norm := reflectionAux_rf_local_g2_norm_one R v hv
      have hdivZ : (e : ℤ) / 3 = ((e / 3 : ℕ) : ℤ) := by omega
      have hdivR : (((e : ℤ) / 3 : ℤ) : ℝ) = ((e / 3 : ℕ) : ℝ) := by
        rw [hdivZ]
        rfl
      have hneg : ¬ (e : ℤ) < 0 := by omega
      by_cases hm2 : e % 3 = 2
      · have hm2Z : (e : ℤ) % 3 = 2 := by omega
        have hWzero : localW R v (e : ℤ) = 0 := by
          rw [reflectionAux_rf_localW_table R v hv (e : ℤ)]
          simp [ArtinPrimitiveRoots.A1.sphericalTable, hneg, hm2Z]
        have hRzero : ‖localR R v j (e : ℤ) 1‖ = 0 := by
          have h := hpositive heInt
          rw [hWzero] at h
          exact le_antisymm (by simpa using h) (norm_nonneg _)
        rw [hRzero]
        simp [betaPrime, he0, hm2]
      · by_cases hm0 : e % 3 = 0
        · have hm0Z : (e : ℤ) % 3 = 0 := by omega
          have hWnorm : ‖localW R v (e : ℤ)‖ =
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-((e / 3 : ℕ) : ℝ)) := by
            rw [reflectionAux_rf_localW_table R v hv (e : ℤ), ArtinPrimitiveRoots.A1.sphericalTable]
            rw [if_neg hneg, if_pos hm0Z, norm_mul, hcharNorm]
            simp only [one_mul]
            rw [hdivR]
            rw [Complex.norm_real, Real.norm_eq_abs]
            rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          have hBeta : betaPrime (qI v.asIdeal) (qI_prime_gt_one v) e =
              qI v.asIdeal ^ ((1 / 2 : ℝ) - ((e / 3 : ℕ) : ℝ)) := by
            simp [betaPrime, he0, hm0]
          have hcombine :
              qI v.asIdeal ^ (1 / 2 : ℝ) *
                qI v.asIdeal ^ (-((e / 3 : ℕ) : ℝ)) =
                  qI v.asIdeal ^ ((1 / 2 : ℝ) - ((e / 3 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add (lt_trans zero_lt_one (qI_prime_gt_one v))]
            congr 1
          calc
            ‖localR R v j (e : ℤ) 1‖ ≤
                qI v.asIdeal ^ (1 / 2 : ℝ) * ‖localW R v (e : ℤ)‖ :=
                  hpositive heInt
            _ = qI v.asIdeal ^ (1 / 2 : ℝ) *
                  qI v.asIdeal ^ (-((e / 3 : ℕ) : ℝ)) := by
                    rw [hWnorm]
                    simp [qI, idealNorm]
            _ = qI v.asIdeal ^ ((1 / 2 : ℝ) - ((e / 3 : ℕ) : ℝ)) := hcombine
            _ = betaPrime (qI v.asIdeal) (qI_prime_gt_one v) e := hBeta.symm
        · have hm1 : e % 3 = 1 := by omega
          have hm1Z : (e : ℤ) % 3 = 1 := by omega
          have hWnorm : ‖localW R v (e : ℤ)‖ =
              (Ideal.absNorm v.asIdeal : ℝ) ^
                (-((e / 3 : ℕ) : ℝ) - 1 / 2) := by
            rw [reflectionAux_rf_localW_table R v hv (e : ℤ), ArtinPrimitiveRoots.A1.sphericalTable]
            rw [if_neg hneg, if_neg (by omega : (e : ℤ) % 3 ≠ 0), if_pos hm1Z]
            rw [norm_mul, hcharNorm, norm_mul, hg2Norm]
            simp only [one_mul, mul_one]
            rw [Complex.norm_real, Real.norm_eq_abs, hdivR]
            rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          have hBeta : betaPrime (qI v.asIdeal) (qI_prime_gt_one v) e =
              qI v.asIdeal ^ (-((e / 3 : ℕ) : ℝ)) := by
            simp [betaPrime, he0, hm1]
          have hcombine :
              qI v.asIdeal ^ (1 / 2 : ℝ) *
                qI v.asIdeal ^ (-((e / 3 : ℕ) : ℝ) - 1 / 2) =
                  qI v.asIdeal ^ (-((e / 3 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add (lt_trans zero_lt_one (qI_prime_gt_one v))]
            congr 1
            ring
          calc
            ‖localR R v j (e : ℤ) 1‖ ≤
                qI v.asIdeal ^ (1 / 2 : ℝ) * ‖localW R v (e : ℤ)‖ :=
                  hpositive heInt
            _ = qI v.asIdeal ^ (1 / 2 : ℝ) *
                  qI v.asIdeal ^ (-((e / 3 : ℕ) : ℝ) - 1 / 2) := by
                    rw [hWnorm]
                    simp [qI, idealNorm]
            _ = qI v.asIdeal ^ (-((e / 3 : ℕ) : ℝ)) := hcombine
            _ = betaPrime (qI v.asIdeal) (qI_prime_gt_one v) e := hBeta.symm
  · exact reflectionAux_rf_local_euler_data
  · intro ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let B : ℝ := 4 + Real.sqrt 2
    have hBgt : 1 < B := by
      dsimp [B]
      have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
      linarith
    have hBpos : 0 < B := lt_trans zero_lt_one hBgt
    have hBge : 1 ≤ B := hBgt.le
    obtain ⟨Cdiv, hCdiv, hDivBound⟩ :=
      ArtinPrimitiveRoots.A2.Proofs.A2Z1.ideal_divisor_count_small_power (F := F) δ hδ
    obtain ⟨Cprod, hCprod, hPrimeProduct⟩ :=
      a2_bridge_SMALL_PRIME (F := F) B hBgt δ hδ
    refine ⟨Cdiv * Cprod, mul_pos hCdiv (lt_of_lt_of_le zero_lt_one hCprod), ?_⟩
    intro h σ hσ
    have hh0 : h.1 ≠ 0 := by simpa [Ideal.zero_eq_bot] using h.property.1
    have hqpos : 0 < qI h.1 := by
      unfold qI
      exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors
        ⟨h.1, mem_nonZeroDivisors_iff_ne_zero.mpr hh0⟩
    let AF : Type := {f : S.ExtIdeal // Squarefree f.1 ∧
      ∀ v ∈ R.exterior.support f, v ∈ R.exterior.support h}
    let Div : Type := {J : Ideal (𝓞 F) // J ∣ h.1}
    letI : Fintype Div := UniqueFactorizationMonoid.fintypeSubtypeDvd h.1 hh0
    let toDiv : AF → Div := fun f =>
      ⟨f.1.1, reflectionAux_rf_local_active_squarefree_dvd R h f.1 f.2.1 f.2.2⟩
    have htoDiv : Function.Injective toDiv := by
      intro f g hfg
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : Div => z.1) hfg
    letI : Fintype AF := Fintype.ofInjective toDiv htoDiv
    have hdivCard : Fintype.card Div =
        Set.ncard {J : Ideal (𝓞 F) | J ∣ h.1} := by
      calc
        Fintype.card Div = Nat.card Div := (Nat.card_eq_fintype_card).symm
        _ = Set.ncard {J : Ideal (𝓞 F) | J ∣ h.1} := Nat.card_coe_set_eq _
    have hdivCardReal : (Fintype.card Div : ℝ) =
        (Set.ncard {J : Ideal (𝓞 F) | J ∣ h.1} : ℝ) := by
      exact_mod_cast hdivCard
    have hdivBound : (Fintype.card Div : ℝ) ≤ Cdiv * qI h.1 ^ δ := by
      rw [hdivCardReal]
      simpa [qI] using hDivBound h.1 hh0
    have hcardAF : (Fintype.card AF : ℝ) ≤ Cdiv * qI h.1 ^ δ := by
      calc
        (Fintype.card AF : ℝ) ≤ Fintype.card Div := by
          exact_mod_cast (Fintype.card_le_of_injective toDiv htoDiv)
        _ ≤ Cdiv * qI h.1 ^ δ := hdivBound
    have hnormSupport :
        (∏ v ∈ R.exterior.support h, idealNorm v.asIdeal) ≤ qI h.1 := by
      simpa [idealNorm, qI] using reflectionAux_rf_local_support_norm_prod_le R h
    have hnormSupportNonneg :
        0 ≤ ∏ v ∈ R.exterior.support h, idealNorm v.asIdeal := by
      apply Finset.prod_nonneg
      intro v hv
      unfold idealNorm
      exact Nat.cast_nonneg _
    have hprimeProduct :
        (∏ v ∈ R.exterior.support h, B) ≤ Cprod * qI h.1 ^ δ := by
      calc
        (∏ v ∈ R.exterior.support h, B) ≤
            Cprod * Real.rpow (∏ v ∈ R.exterior.support h, idealNorm v.asIdeal) δ :=
          hPrimeProduct (R.exterior.support h)
        _ ≤ Cprod * qI h.1 ^ δ := by
          apply mul_le_mul_of_nonneg_left ?_ (le_of_lt (lt_of_lt_of_le zero_lt_one hCprod))
          exact Real.rpow_le_rpow hnormSupportNonneg hnormSupport hδ.le
    have hEprimeNonneg (v : FinPlace F) : 0 ≤ Eprime v σ := by
      have hq : 0 < qI v.asIdeal := lt_trans zero_lt_one (qI_prime_gt_one v)
      have hterm (e : ℕ) :
          0 ≤ betaPrime (qI v.asIdeal) (qI_prime_gt_one v) e *
            qI v.asIdeal ^ (-σ * (e : ℝ)) := by
        have hβ : 0 ≤ betaPrime (qI v.asIdeal) (qI_prime_gt_one v) e := by
          unfold betaPrime
          split_ifs
          · norm_num
          · exact Real.rpow_nonneg hq.le _
          · exact Real.rpow_nonneg hq.le _
          · norm_num
        exact mul_nonneg hβ (Real.rpow_nonneg hq.le _)
      exact tsum_nonneg hterm
    let P : ℝ := ∏ v ∈ R.exterior.support h, B
    have hPnonneg : 0 ≤ P := by
      dsimp [P]
      exact Finset.prod_nonneg fun v hv => zero_le_one.trans hBge
    have hEbound (f : AF) : Eideal R f.1 σ ≤ P := by
      have hsub : R.exterior.support f.1 ⊆ R.exterior.support h := by
        intro v hv
        exact f.2.2 v hv
      have hfac :
          (∏ v ∈ R.exterior.support f.1, Eprime v σ) ≤
            ∏ v ∈ R.exterior.support h, B := by
        apply Finset.prod_mono_of_subset_of_one_le₀ hsub
          (fun v hv => hEprimeNonneg v)
        · intro v hv
          have hvS : v ∉ S.Sf := R.exterior.support_exterior f.1 v hv
          have hloc := (reflectionAux_rf_local_euler_data v hvS σ hσ).2.2
          dsimp [B]
          linarith
        · intro v hv hnot
          exact hBge
      simpa only [Eideal, P] using hfac
    have hsum : (∑ f : AF, Eideal R f.1 σ) ≤ (Fintype.card AF : ℝ) * P := by
      calc
        (∑ f : AF, Eideal R f.1 σ) ≤ ∑ _f : AF, P := by
          apply Finset.sum_le_sum
          intro f hf
          exact hEbound f
        _ = (Fintype.card AF : ℝ) * P := by simp [mul_comm]
    change (∑ᶠ f : AF, Eideal R f.1 σ) ≤ Cdiv * Cprod * qI h.1 ^ ε
    rw [finsum_eq_sum_of_fintype]
    calc
      (∑ f : AF, Eideal R f.1 σ) ≤ (Fintype.card AF : ℝ) * P := hsum
      _ ≤ (Cdiv * qI h.1 ^ δ) * (Cprod * qI h.1 ^ δ) :=
        mul_le_mul hcardAF hprimeProduct hPnonneg
          (mul_nonneg hCdiv.le (Real.rpow_nonneg hqpos.le _))
      _ = Cdiv * Cprod * (qI h.1 ^ δ * qI h.1 ^ δ) := by ring
      _ = Cdiv * Cprod * qI h.1 ^ (δ + δ) := by
        rw [Real.rpow_add hqpos δ δ]
      _ = Cdiv * Cprod * qI h.1 ^ ε := by
        rw [show δ + δ = ε by dsimp [δ]; ring]

end Reflection

end ArtinPrimitiveRoots.A2
