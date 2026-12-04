import ArtinPrimitiveRoots.A2.Poisson.MissingPart030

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
theorem poissonAux_euler_good_localC_e1_even_k0 (v : FinPlace F) (hv : v ∉ S.Sf)
    (d m : ℕ) :
    localC R v hv (6 * d + 1) 0 (6 * m) =
      if m = d then (qI v.asIdeal : ℂ) ^ (6 * d) * localT R v 1 1 else 0 := by
  classical
  have hC := (po_C_local_values R v hv (6 * m)).2.2 (6 * d + 1) (by omega)
  have hCformula := hC.1
  have hExp : ((6 * d + 1 : ℕ) : ℤ) = 1 + 6 * (d : ℤ) := by push_cast; ring
  have hTperiod : localT R v ((6 * d + 1 : ℕ) : ℤ) 1 = localT R v 1 1 := by
    calc
      localT R v ((6 * d + 1 : ℕ) : ℤ) 1 = localT R v (1 + 6 * (d : ℤ)) 1 := by
        rw [hExp]
      _ = localT R v 1 1 := poissonAux_euler_localT_periodic_six R v hv 1 d
  by_cases hdm : d ≤ m
  · by_cases hmeq : m = d
    · subst m
      rw [hCformula, if_pos (by omega)]
      rw [show 6 * d + 1 - (6 * d + 1) = 0 by omega, pow_zero, hTperiod]
      simp
    · have hlt : d < m := lt_of_le_of_ne hdm (Ne.symm hmeq)
      have hn : 0 < 6 * m - 6 * d := by omega
      have hmod : ¬ (6 : ℤ) ∣ ((6 * d + 1 : ℕ) : ℤ) := by omega
      have hT := poissonAux_euler_localT_primeGen_pow R v hv ((6 * d + 1 : ℕ) : ℤ)
        (6 * m - 6 * d)
      have hTzero : localT R v ((6 * d + 1 : ℕ) : ℤ)
          ((primeGen R v : F) ^ (6 * m - 6 * d)) = 0 := by
        have hne : 6 * m - 6 * d ≠ 0 := by omega
        simpa [hne, hmod] using hT
      rw [hCformula, if_pos (by omega)]
      rw [show 6 * m + 1 - (6 * d + 1) = 6 * m - 6 * d by omega]
      rw [hTzero]
      simp [hmeq]
  · have hcond : ¬ (6 * d + 1) - 1 ≤ 6 * m := by omega
    rw [hCformula, if_neg hcond]
    have hmeq : m ≠ d := by omega
    simp [hmeq]

theorem poissonAux_euler_good_localC_e1_even_k1 (v : FinPlace F) (hv : v ∉ S.Sf)
    (d m : ℕ) :
    localC R v hv (6 * d + 1) 1 (6 * m) =
      if d < m then localT R v 1 1 * (qI v.asIdeal : ℂ) ^ (6 * d) *
        ((qI v.asIdeal : ℂ) - 1) else 0 := by
  classical
  have hC := (po_C_local_values R v hv (6 * m)).2.2 (6 * d + 1) (by omega)
  have hCformula := hC.2.1
  by_cases hdm : d < m
  · have hdm' : d + 1 ≤ m := Nat.succ_le_of_lt hdm
    have hcond : 6 * d + 1 ≤ 6 * m := by omega
    have hn : 0 < 6 * m - (6 * d + 1) := by omega
    have hdiv : (6 : ℤ) ∣ (6 * (d : ℤ)) := ⟨(d : ℤ), by ring⟩
    have hmod : (6 * (d : ℤ)) % 6 = 0 := Int.dvd_iff_emod_eq_zero.mp hdiv
    have hT := poissonAux_euler_localT_primeGen_pow R v hv (6 * (d : ℤ)) (6 * m - (6 * d + 1))
    have hTval : localT R v (6 * (d : ℤ))
        ((primeGen R v : F) ^ (6 * m - (6 * d + 1))) =
        (qI v.asIdeal : ℂ) - 1 := by
      have hne : 6 * m - (6 * d + 1) ≠ 0 := by omega
      simpa [hne, hmod] using hT
    have htInt : ((6 * d + 1 : ℕ) : ℤ) - 1 = 6 * (d : ℤ) := by omega
    have hTvalRaw : localT R v (((6 * d + 1 : ℕ) : ℤ) - 1)
        ((primeGen R v : F) ^ (6 * m - (6 * d + 1))) = (qI v.asIdeal : ℂ) - 1 := by
      rw [htInt]
      exact hTval
    rw [hCformula, if_pos hcond, hTvalRaw]
    have hnot : ¬ m ≤ d := by omega
    simp [hdm, hnot]
  · have hcond : ¬ 6 * d + 1 ≤ 6 * m := by omega
    rw [hCformula, if_neg hcond]
    simp [hdm]

theorem poissonAux_euler_good_E1_pow (v : FinPlace F) (ξ z : ℂ) (d : ℕ) :
    localEvar (ϑ := ϑ) v ξ z ^ d =
      ϑ.primeValue v ^ (6 * d) * (qI v.asIdeal : ℂ) ^
        ((4 - 6 * ξ) * (d : ℂ)) * localV v z ^ d := by
  classical
  let Q : ℂ := (qI v.asIdeal : ℂ)
  calc
    localEvar (ϑ := ϑ) v ξ z ^ d =
        (ϑ.primeValue v ^ 6 * Q ^ (4 - 6 * ξ) * localV v z) ^ d := by
          rfl
    _ = (ϑ.primeValue v ^ 6) ^ d * (Q ^ (4 - 6 * ξ)) ^ d * localV v z ^ d := by
          rw [mul_pow, mul_pow]
    _ = ϑ.primeValue v ^ (6 * d) * Q ^ ((4 - 6 * ξ) * (d : ℂ)) * localV v z ^ d := by
          rw [← pow_mul, ← Complex.cpow_mul_nat]

theorem poissonAux_euler_good_chi_norm_facts (u : U.U) (v : FinPlace F)
    (hv : v ∉ S.Sf) (hfreq : frequencyValuation η U u v = 0) :
    chi D v (U.repr u : F) ^ (6 : ℕ) = 1 ∧
      chi D v (U.repr u : F) ≠ 0 ∧
      star (chi D v (U.repr u : F)) = (chi D v (U.repr u : F))⁻¹ := by
  let SB : SymbolBridge D S := a2_bridge_SYMBOL D S
  have hres := poissonAux_euler_frequency_zero_residue η U u v hv hfreq
  have h6 := SB.chi_six v (U.repr u : F) hres
  have hnorm := SB.chi_norm v (U.repr u : F) hres
  have hne : chi D v (U.repr u : F) ≠ 0 := by
    exact norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
  exact ⟨h6, hne, (Complex.inv_eq_conj hnorm).symm⟩

theorem poissonAux_euler_good_gammaTheta_localT (hE : EulerHypotheses R η)
    (v : FinPlace F) (hv : v ∉ S.Sf) :
    gamma D S A 2 v.asIdeal (primeGen R v : F) * ϑ.primeValue v *
        (((qI v.asIdeal) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * localT R v 1 1 =
      -η.primeValue v := by
  have hEuler := hE.2.2 v hv
  have hgamma := poissonAux_euler_gamma_localT R v hv 1
  calc
    gamma D S A 2 v.asIdeal (primeGen R v : F) * ϑ.primeValue v *
        (((qI v.asIdeal) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * localT R v 1 1 =
        (((qI v.asIdeal) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * localT R v 1 1 *
          gamma D S A 2 v.asIdeal (primeGen R v : F) * ϑ.primeValue v := by ring
    _ = gamma D S A 1 v.asIdeal (primeGen R v : F) *
          gamma D S A 2 v.asIdeal (primeGen R v : F) * ϑ.primeValue v := by
        rw [← hgamma]
    _ = -η.primeValue v := hEuler

theorem poissonAux_euler_good_even_e0_k0_term (hE : EulerHypotheses R η)
    (u : U.U) (v : FinPlace F) (hv : v ∉ S.Sf)
    (ξ w z : ℂ) (hfreq : frequencyValuation η U u v = 0)
    (d : ℕ) (hd : 0 < d) (m : ℕ) (hdm : d ≤ m) :
    localEulerTerm R η U u v hv ξ w z ((0 : Fin 2), 2 * d, 0, m) =
      eulerGoodTermModel (qI v.asIdeal) (localV v z)
        (localWvar η U u v w) (localDvar η U u v ξ) (localEvar (ϑ := ϑ) v ξ z)
        0 (2 * d) 0 m := by
  classical
  let Q : ℂ := (qI v.asIdeal : ℂ)
  let V : ℂ := localV v z
  let E1 : ℂ := localEvar (ϑ := ϑ) v ξ z
  let c : ℂ := chi D v (U.repr u : F)
  have hqreal : 0 < qI v.asIdeal := lt_trans zero_lt_one (qI_prime_gt_one v)
  have hqne : qI v.asIdeal ≠ 0 := ne_of_gt hqreal
  have hQ : Q ≠ 0 := by
    dsimp [Q]
    exact_mod_cast hqreal.ne'
  have hχ := poissonAux_euler_good_chi_norm_facts η U u v hv hfreq
  have hχ6z : c ^ (6 : ℤ) = 1 := by
    dsimp [c]
    simpa using hχ.1
  have hχpow6d : c ^ (6 * (d : ℤ)) = 1 := by
    rw [zpow_mul, hχ6z]
    simp
  have hχpowNeg6d : c ^ (-(6 * (d : ℤ))) = 1 := by
    rw [zpow_neg, hχpow6d]
    simp
  have hexpχ : (0 : ℤ) - 0 - 3 * ((2 * d : ℕ) : ℤ) = -(6 * (d : ℤ)) := by
    push_cast
    ring
  have hχeval : c ^ ((0 : ℤ) - 0 - 3 * ((2 * d : ℕ) : ℤ)) = 1 := by
    rw [hexpχ]
    exact hχpowNeg6d
  have hχpow6dNat : c ^ (6 * d) = 1 := by
    rw [pow_mul, hχ.1]
    simp
  have hχpowTerm : c ^ (3 * (2 * (d : ℤ))) = 1 := by
    have he : 3 * (2 * (d : ℤ)) = 6 * (d : ℤ) := by ring
    rw [he, hχpow6d]
  have hC := poissonAux_euler_good_localC_e0_even_k0 R v hv d hd m
  have hCval : localC R v hv (6 * d) 0 (6 * m) =
      (qI v.asIdeal : ℂ) ^ (6 * d - 1) * ((qI v.asIdeal : ℂ) - 1) := by
    simpa [hdm] using hC
  have htNat : 3 * (2 * d) = 6 * d := by omega
  have hterm : localEulerTerm R η U u v hv ξ w z ((0 : Fin 2), 2 * d, 0, m) =
      ϑ.primeValue v ^ (6 * d) * Q ^ (6 * d - 1) * (Q - 1) *
        Q ^ (-(2 * (d : ℂ)) * (1 + 3 * ξ) - 6 * (m : ℂ) * z) := by
    simp [localEulerTerm, hfreq, hCval, Q, c, htNat, hχpowTerm, hqne]
    ring
  let B : ℂ := (4 - 6 * ξ) * (d : ℂ) - 6 * z * (m : ℂ)
  let A : ℂ := -(2 * (d : ℂ)) * (1 + 3 * ξ) - 6 * (m : ℂ) * z
  have hcastNat : ((6 * d - 1 : ℕ) : ℂ) = (6 * d : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 6 * d)]
    simp
  have hqexp : Q ^ (6 * d - 1) * Q ^ A = Q ^ (B - 1) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hQ]
    congr 1
    rw [hcastNat]
    dsimp [A, B]
    push_cast
    ring
  have hqfactor : Q ^ (B - 1) * (Q - 1) = Q ^ B * (1 - Q⁻¹) := by
    rw [Complex.cpow_sub _ _ hQ]
    field_simp [hQ]
    simp only [Complex.cpow_one]
  have hEpow : E1 ^ d =
      ϑ.primeValue v ^ (6 * d) * Q ^ ((4 - 6 * ξ) * (d : ℂ)) * V ^ d := by
    simpa [E1, V, Q] using poissonAux_euler_good_E1_pow v ξ z d
  have hVtail : V ^ d * V ^ (m - d) = Q ^ (-6 * z * (m : ℂ)) := by
    calc
      V ^ d * V ^ (m - d) = V ^ (d + (m - d)) := by rw [← pow_add]
      _ = V ^ m := by rw [Nat.add_sub_of_le hdm]
      _ = Q ^ (-6 * z * (m : ℂ)) := by
        dsimp [V, localV, Q]
        exact (Complex.cpow_mul_nat (qI v.asIdeal : ℂ) (-6 * z) m).symm
  have hQrest : Q ^ ((4 - 6 * ξ) * (d : ℂ)) * V ^ d * V ^ (m - d) = Q ^ B := by
    calc
      Q ^ ((4 - 6 * ξ) * (d : ℂ)) * V ^ d * V ^ (m - d) =
          Q ^ ((4 - 6 * ξ) * (d : ℂ)) * Q ^ (-6 * z * (m : ℂ)) := by
            rw [mul_assoc, hVtail]
      _ = Q ^ (((4 - 6 * ξ) * (d : ℂ)) + (-6 * z * (m : ℂ))) := by
            rw [← Complex.cpow_add _ _ hQ]
      _ = Q ^ B := by congr 1 <;> dsimp [B] <;> ring
  have hmonomial : ϑ.primeValue v ^ (6 * d) * Q ^ (6 * d - 1) *
      (Q - 1) * Q ^ A =
      E1 ^ d * (1 - Q⁻¹) * V ^ (m - d) := by
    calc
      ϑ.primeValue v ^ (6 * d) * Q ^ (6 * d - 1) * (Q - 1) * Q ^ A =
          ϑ.primeValue v ^ (6 * d) * Q ^ B * (1 - Q⁻¹) := by
        calc
          _ = ϑ.primeValue v ^ (6 * d) *
              (Q ^ (6 * d - 1) * Q ^ A) * (Q - 1) := by ring
          _ = ϑ.primeValue v ^ (6 * d) * Q ^ (B - 1) * (Q - 1) := by rw [hqexp]
          _ = ϑ.primeValue v ^ (6 * d) * (Q ^ (B - 1) * (Q - 1)) := by ring
          _ = ϑ.primeValue v ^ (6 * d) * (Q ^ B * (1 - Q⁻¹)) := by rw [hqfactor]
          _ = ϑ.primeValue v ^ (6 * d) * Q ^ B * (1 - Q⁻¹) := by ring
      _ = E1 ^ d * (1 - Q⁻¹) * V ^ (m - d) := by
        rw [hEpow]
        calc
          ϑ.primeValue v ^ (6 * d) * Q ^ B * (1 - Q⁻¹) =
              ϑ.primeValue v ^ (6 * d) *
                (Q ^ ((4 - 6 * ξ) * (d : ℂ)) * V ^ d * V ^ (m - d)) *
                (1 - Q⁻¹) := by rw [hQrest]
          _ = ϑ.primeValue v ^ (6 * d) * Q ^ ((4 - 6 * ξ) * (d : ℂ)) *
                V ^ d * (1 - Q⁻¹) * V ^ (m - d) := by ring
  calc
    localEulerTerm R η U u v hv ξ w z ((0 : Fin 2), 2 * d, 0, m) =
        ϑ.primeValue v ^ (6 * d) * Q ^ (6 * d - 1) * (Q - 1) *
          Q ^ (-(2 * (d : ℂ)) * (1 + 3 * ξ) - 6 * (m : ℂ) * z) := hterm
    _ = E1 ^ d * (1 - Q⁻¹) * V ^ (m - d) := hmonomial
    _ = eulerGoodTermModel (qI v.asIdeal) (localV v z)
        (localWvar η U u v w) (localDvar η U u v ξ) (localEvar (ϑ := ϑ) v ξ z)
        0 (2 * d) 0 m := by
      simp [eulerGoodTermModel, V, E1, Q, hdm, hd.ne']


end PoissonSupplementary

end ArtinPrimitiveRoots.A2
