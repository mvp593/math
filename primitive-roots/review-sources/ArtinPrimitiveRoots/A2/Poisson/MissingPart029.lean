import ArtinPrimitiveRoots.A2.Poisson.MissingPart028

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
theorem poissonAux_euler_residue_primeGen_pow_zero (v : FinPlace F) (hv : v ∉ S.Sf)
    (n : ℕ) (hn : 0 < n) :
    residue v ((primeGen R v : F) ^ n) = 0 := by
  classical
  letI := bridgeResidueField v
  let p : Fˣ := primeGen R v
  let SB : SymbolBridge D S := a2_bridge_SYMBOL D S
  have hpVal : HeightOneSpectrum.valuation F v (p : F) = WithZero.exp (-1 : ℤ) := by
    simpa [p] using poissonAux_euler_primeGen_valuation R v hv
  have hpValLt : HeightOneSpectrum.valuation F v (p : F) < 1 := by
    rw [hpVal]
    simp
  have hpValLe : HeightOneSpectrum.valuation F v (p : F) ≤ 1 := hpValLt.le
  have hvalPowLe (m : ℕ) : HeightOneSpectrum.valuation F v ((p : F) ^ m) ≤ 1 := by
    obtain ⟨_, _, pR, hpR, _⟩ := poissonAux_euler_prime_power_quotient_generator R v hv m
    rw [hpR]
    exact pR.property v hv
  have hvalPowLt : HeightOneSpectrum.valuation F v ((p : F) ^ n) < 1 := by
    rw [(v.valuation F).map_pow]
    exact pow_lt_one₀ zero_le hpValLt hn.ne'
  have hresOne : residue v (1 : F) = 1 := by
    simpa using SB.residue_algebraMap v (1 : 𝓞 F)
  have hresPow : ∀ m : ℕ, residue v ((p : F) ^ m) = residue v (p : F) ^ m := by
    intro m
    induction m with
    | zero => simp [hresOne]
    | succ m ih =>
      calc
        residue v ((p : F) ^ (m + 1)) = residue v ((p : F) ^ m * (p : F)) := by rw [pow_succ]
        _ = residue v ((p : F) ^ m) * residue v (p : F) :=
          SB.residue_mul v _ _ (hvalPowLe m) hpValLe
        _ = residue v (p : F) ^ m * residue v (p : F) := by rw [ih]
        _ = residue v (p : F) ^ (m + 1) := by rw [pow_succ]
  have hresPzero : residue v (p : F) = 0 := by
    by_contra hne
    have hvalOne := (SB.residue_ne_zero v (p : F) hpValLe).mp hne
    have hexpOne : WithZero.exp (-1 : ℤ) = 1 := hpVal.symm.trans hvalOne
    have hlog := congrArg WithZero.log hexpOne
    simp at hlog
  rw [hresPow, hresPzero]
  simp [hn.ne']

theorem poissonAux_euler_localT_primeGen_pow (v : FinPlace F) (hv : v ∉ S.Sf)
    (e : ℤ) (n : ℕ) :
    localT R v e ((primeGen R v : F) ^ n) =
      if n = 0 then localT R v e 1 else if e % 6 = 0 then qI v.asIdeal - 1 else 0 := by
  classical
  letI := bridgeResidueField v
  letI := bridgeResidueFintype v
  by_cases hn : n = 0
  · subst n
    simp
  · obtain ⟨_, _, pR, hpR, _⟩ := poissonAux_euler_prime_power_quotient_generator R v hv n
    have hres : residue v (pR : F) = 0 := by
      rw [← hpR]
      exact poissonAux_euler_residue_primeGen_pow_zero R v hv n (Nat.pos_of_ne_zero hn)
    have hT := (po_C_local_T_values R v hv e pR).1
    rw [hres] at hT
    simpa [hn, hpR] using hT

theorem poissonAux_euler_localT_periodic_six (v : FinPlace F) (hv : v ∉ S.Sf)
    (e : ℤ) (d : ℕ) : localT R v (e + 6 * (d : ℤ)) 1 = localT R v e 1 := by
  classical
  letI := bridgeResidueField v
  letI := bridgeResidueFintype v
  let SB : SymbolBridge D S := a2_bridge_SYMBOL D S
  unfold localT
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro x hx
  have hres : residue v (algebraMap (𝓞 F) F x.out) = x := by
    simpa using SB.residue_algebraMap v x.out
  by_cases hx0 : x = 0
  · have hzero : residue v (algebraMap (𝓞 F) F x.out) = 0 := by simpa [hx0] using hres
    simp [chiPow, hzero]
  · have hxres : residue v (algebraMap (𝓞 F) F x.out) ≠ 0 := by simpa [hres] using hx0
    have hchi6 : chi D v (algebraMap (𝓞 F) F x.out) ^ (6 : ℕ) = 1 :=
      SB.chi_six v _ hxres
    have hchi0 : chi D v (algebraMap (𝓞 F) F x.out) ≠ 0 := by
      have hnorm := SB.chi_norm v _ hxres
      exact norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
    have hchi6z : chi D v (algebraMap (𝓞 F) F x.out) ^ (6 : ℤ) = 1 := by
      simpa using hchi6
    have hpow6d : chi D v (algebraMap (𝓞 F) F x.out) ^ (6 * (d : ℤ)) = 1 := by
      rw [zpow_mul, hchi6z]
      simp
    have hpow : chi D v (algebraMap (𝓞 F) F x.out) ^ (e + 6 * (d : ℤ)) =
        chi D v (algebraMap (𝓞 F) F x.out) ^ e := by
      rw [zpow_add₀ hchi0, hpow6d, mul_one]
    simp only [chiPow, if_neg hxres]
    rw [hpow]

theorem poissonAux_euler_frequency_zero_residue (u : U.U) (v : FinPlace F)
    (hv : v ∉ S.Sf) (hfreq : frequencyValuation η U u v = 0) :
    residue v (U.repr u : F) ≠ 0 := by
  classical
  let SB : SymbolBridge D S := a2_bridge_SYMBOL D S
  let x : S.R := U.repr u
  have hcountNonneg := (U.sixth_power_free u v hv).1
  have htoNat :
      (FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F))).toNat = 0 := by
    simpa [frequencyValuation, x] using hfreq
  have hcount : FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) = 0 := by
    have h := Int.toNat_of_nonneg hcountNonneg
    rw [htoNat] at h
    exact h.symm
  have hx : (x : F) ≠ 0 := U.repr_nonzero u
  have hcountLog := poissonAux_euler_count_spanSingleton_eq_neg_log_valuation v (x : F) hx
  rw [hcount] at hcountLog
  have hlog : WithZero.log (HeightOneSpectrum.valuation F v (x : F)) = 0 := by
    linarith
  have hvalne : HeightOneSpectrum.valuation F v (x : F) ≠ 0 :=
    (v.valuation F).ne_zero_iff.mpr hx
  have hvalOne : HeightOneSpectrum.valuation F v (x : F) = 1 := by
    calc
      HeightOneSpectrum.valuation F v (x : F) =
          WithZero.exp (WithZero.log (HeightOneSpectrum.valuation F v (x : F))) :=
        (WithZero.exp_log hvalne).symm
      _ = 1 := by rw [hlog, WithZero.exp_zero]
  have hxval : HeightOneSpectrum.valuation F v (x : F) ≤ 1 := x.property v hv
  exact (SB.residue_ne_zero v (x : F) hxval).mpr hvalOne

theorem poissonAux_euler_good_t_zero_term (u : U.U) (v : FinPlace F)
    (hv : v ∉ S.Sf) (ξ w z : ℂ) (hfreq : frequencyValuation η U u v = 0)
    (k m : ℕ) :
    localEulerTerm R η U u v hv ξ w z ((0 : Fin 2), 0, k, m) =
      if k = 0 then localV v z ^ m else if m = 0 then
        localWvar η U u v w ^ k else 0 := by
  classical
  have hCbase := po_C_local_values R v hv (6 * m)
  have hC : localC R v hv 0 k (6 * m) =
      if k = 0 then 1 else if m = 0 then 1 else 0 := by
    by_cases hk : k = 0
    · subst k
      simpa using hCbase.1
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hCk := hCbase.2.1 k hkpos
      by_cases hm : m = 0
      · subst m
        simpa using hCk
      · have hJ : 6 * m ≠ 0 := by omega
        simpa [hJ, hk, hm] using hCk
  let Q : ℂ := (qI v.asIdeal : ℂ)
  have hWpow : localWvar η U u v w ^ k =
      chi D v (U.repr u : F) ^ k * Q ^ (-(k : ℂ) * w) := by
    dsimp [localWvar, Q]
    calc
      (chi D v (U.repr u : F) * (qI v.asIdeal : ℂ) ^ (-w)) ^ k =
          chi D v (U.repr u : F) ^ k * ((qI v.asIdeal : ℂ) ^ (-w)) ^ k := mul_pow _ _ _
      _ = chi D v (U.repr u : F) ^ k * (qI v.asIdeal : ℂ) ^ ((-w) * (k : ℂ)) := by
          rw [← Complex.cpow_mul_nat]
      _ = chi D v (U.repr u : F) ^ k * (qI v.asIdeal : ℂ) ^ (-(k : ℂ) * w) := by
          congr 2
          ring
  by_cases hk : k = 0
  · subst k
    have hVpow : localV v z ^ m = Q ^ (-(6 : ℂ) * (m : ℂ) * z) := by
      dsimp [localV, Q]
      calc
        ((qI v.asIdeal : ℂ) ^ (-(6 : ℂ) * z)) ^ m =
            (qI v.asIdeal : ℂ) ^ ((-(6 : ℂ) * z) * (m : ℂ)) := by
              rw [Complex.cpow_mul_nat]
        _ = (qI v.asIdeal : ℂ) ^ (-(6 : ℂ) * (m : ℂ) * z) := by
              congr 1
              ring
    simpa [localEulerTerm, hC, localV, Q, hfreq] using hVpow.symm
  · by_cases hm : m = 0
    · subst m
      simpa [localEulerTerm, hC, localWvar, Q, hfreq, hk] using hWpow.symm
    · simp [localEulerTerm, hC, hk, hm, hfreq]

theorem poissonAux_euler_good_k_ge_two_term_zero (u : U.U) (v : FinPlace F)
    (hv : v ∉ S.Sf) (ξ w z : ℂ) (hfreq : frequencyValuation η U u v = 0)
    (e : Fin 2) (l k m : ℕ) (ht : 0 < (e : ℕ) + 3 * l) (hk : 2 ≤ k) :
    localEulerTerm R η U u v hv ξ w z (e, l, k, m) = 0 := by
  have hC := (po_C_local_values R v hv (6 * m)).2.2 ((e : ℕ) + 3 * l) ht
  have hCzero : localC R v hv ((e : ℕ) + 3 * l) k (6 * m) = 0 := hC.2.2.1 k hk
  simp [localEulerTerm, hCzero, hfreq]


end PoissonSupplementary

end ArtinPrimitiveRoots.A2
