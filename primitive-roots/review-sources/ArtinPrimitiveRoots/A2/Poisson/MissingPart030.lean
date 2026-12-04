import ArtinPrimitiveRoots.A2.Poisson.MissingPart029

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
theorem poissonAux_euler_good_odd_l_term_zero (u : U.U) (v : FinPlace F)
    (hv : v ∉ S.Sf) (ξ w z : ℂ) (hfreq : frequencyValuation η U u v = 0)
    (e : Fin 2) (l k m : ℕ) (hlmod : l % 2 = 1) :
    localEulerTerm R η U u v hv ξ w z (e, l, k, m) = 0 := by
  classical
  let d : ℕ := l / 2
  have hldecomp : l = 2 * d + 1 := by
    have h := Nat.mod_add_div l 2
    rw [hlmod] at h
    omega
  have htpos : 0 < (e : ℕ) + 3 * l := by omega
  have hCT := po_C_local_values R v hv (6 * m)
  have hCpos := hCT.2.2 ((e : ℕ) + 3 * l) htpos
  by_cases hk2 : 2 ≤ k
  · exact poissonAux_euler_good_k_ge_two_term_zero R η U u v hv ξ w z hfreq e l k m htpos hk2
  · have hkeq : k = 0 ∨ k = 1 := by omega
    rcases hkeq with rfl | rfl
    · have hCzero : localC R v hv ((e : ℕ) + 3 * l) 0 (6 * m) = 0 := by
        by_cases he0 : (e : ℕ) = 0
        · have ht : (e : ℕ) + 3 * l = 6 * d + 3 := by rw [he0, hldecomp]; omega
          have hmod : ¬ (6 : ℤ) ∣ ((6 * d + 3 : ℕ) : ℤ) := by omega
          have hCformula := hCpos.1
          by_cases hcond : (6 * d + 3) - 1 ≤ 6 * m
          · have hn : 0 < 6 * m + 1 - (6 * d + 3) := by omega
            have hT := poissonAux_euler_localT_primeGen_pow R v hv ((6 * d + 3 : ℕ) : ℤ)
              (6 * m + 1 - (6 * d + 3))
            have hTzero : localT R v ((6 * d + 3 : ℕ) : ℤ)
                ((primeGen R v : F) ^ (6 * m + 1 - (6 * d + 3))) = 0 := by
              have hne : 6 * m - (6 * d + 2) ≠ 0 := by omega
              simpa [hne, hmod] using hT
            rw [ht] at hCformula
            rw [ht]
            rw [hCformula]
            rw [hTzero]
            simp [hcond]
          · rw [ht] at hCformula
            rw [ht]
            rw [hCformula]
            have hfalse : ¬ 6 * d + 2 ≤ 6 * m := by omega
            simp [hcond, hfalse]
        · have ht : (e : ℕ) + 3 * l = 6 * d + 4 := by
            have he1 : (e : ℕ) = 1 := by have := e.isLt; omega
            rw [he1, hldecomp]
            omega
          have hmod : ¬ (6 : ℤ) ∣ ((6 * d + 4 : ℕ) : ℤ) := by omega
          have hCformula := hCpos.1
          by_cases hcond : (6 * d + 4) - 1 ≤ 6 * m
          · have hn : 0 < 6 * m + 1 - (6 * d + 4) := by omega
            have hT := poissonAux_euler_localT_primeGen_pow R v hv ((6 * d + 4 : ℕ) : ℤ)
              (6 * m + 1 - (6 * d + 4))
            have hTzero : localT R v ((6 * d + 4 : ℕ) : ℤ)
                ((primeGen R v : F) ^ (6 * m + 1 - (6 * d + 4))) = 0 := by
              have hne : 6 * m - (6 * d + 3) ≠ 0 := by omega
              simpa [hne, hmod] using hT
            rw [ht] at hCformula
            rw [ht]
            rw [hCformula]
            rw [hTzero]
            simp [hcond]
          · rw [ht] at hCformula
            rw [ht]
            rw [hCformula]
            have hfalse : ¬ 6 * d + 3 ≤ 6 * m := by omega
            simp [hcond, hfalse]
      simp [localEulerTerm, hfreq, hCzero]

    · have hCzero : localC R v hv ((e : ℕ) + 3 * l) 1 (6 * m) = 0 := by
        by_cases he0 : (e : ℕ) = 0
        · have ht : (e : ℕ) + 3 * l = 6 * d + 3 := by rw [he0, hldecomp]; omega
          have hmod : ¬ (6 : ℤ) ∣ (6 * (d : ℤ) + 2) := by omega
          have htInt : (((6 * d + 3 : ℕ) : ℤ) - 1) = 6 * (d : ℤ) + 2 := by omega
          have hCformula := hCpos.2.1
          by_cases hcond : 6 * d + 3 ≤ 6 * m
          · have hn : 0 < 6 * m - (6 * d + 3) := by omega
            have hT := poissonAux_euler_localT_primeGen_pow R v hv (6 * (d : ℤ) + 2)
              (6 * m - (6 * d + 3))
            have hTzero : localT R v (6 * (d : ℤ) + 2)
                ((primeGen R v : F) ^ (6 * m - (6 * d + 3))) = 0 := by
              have hne : 6 * m - (6 * d + 3) ≠ 0 := by omega
              simpa [hne, hmod] using hT
            have hTzeroRaw : localT R v (((6 * d + 3 : ℕ) : ℤ) - 1)
                ((primeGen R v : F) ^ (6 * m - (6 * d + 3))) = 0 := by
              rw [htInt]
              exact hTzero
            rw [ht]
            rw [ht] at hCformula
            rw [hCformula]
            rw [hTzeroRaw]
            simp [hcond]
          · rw [ht] at hCformula
            rw [ht]
            rw [hCformula]
            have hfalse : ¬ 6 * d + 3 ≤ 6 * m := by omega
            simp [hcond, hfalse]
        · have ht : (e : ℕ) + 3 * l = 6 * d + 4 := by
            have he1 : (e : ℕ) = 1 := by have := e.isLt; omega
            rw [he1, hldecomp]
            omega
          have hmod : ¬ (6 : ℤ) ∣ (6 * (d : ℤ) + 3) := by omega
          have htInt : (((6 * d + 4 : ℕ) : ℤ) - 1) = 6 * (d : ℤ) + 3 := by omega
          have hCformula := hCpos.2.1
          by_cases hcond : 6 * d + 4 ≤ 6 * m
          · have hn : 0 < 6 * m - (6 * d + 4) := by omega
            have hT := poissonAux_euler_localT_primeGen_pow R v hv (6 * (d : ℤ) + 3)
              (6 * m - (6 * d + 4))
            have hTzero : localT R v (6 * (d : ℤ) + 3)
                ((primeGen R v : F) ^ (6 * m - (6 * d + 4))) = 0 := by
              have hne : 6 * m - (6 * d + 4) ≠ 0 := by omega
              simpa [hne, hmod] using hT
            have hTzeroRaw : localT R v (((6 * d + 4 : ℕ) : ℤ) - 1)
                ((primeGen R v : F) ^ (6 * m - (6 * d + 4))) = 0 := by
              rw [htInt]
              exact hTzero
            rw [ht]
            rw [ht] at hCformula
            rw [hCformula]
            rw [hTzeroRaw]
            simp [hcond]
          · rw [ht] at hCformula
            rw [ht]
            rw [hCformula]
            have hfalse : ¬ 6 * d + 4 ≤ 6 * m := by omega
            simp [hcond, hfalse]
      simp [localEulerTerm, hfreq, hCzero]

theorem poissonAux_euler_good_localC_e0_even_k0 (v : FinPlace F) (hv : v ∉ S.Sf)
    (d : ℕ) (hd : 0 < d) (m : ℕ) :
    localC R v hv (6 * d) 0 (6 * m) =
      if d ≤ m then (qI v.asIdeal : ℂ) ^ (6 * d - 1) *
        ((qI v.asIdeal : ℂ) - 1) else 0 := by
  classical
  have hC := (po_C_local_values R v hv (6 * m)).2.2 (6 * d) (by omega)
  have hCformula := hC.1
  by_cases hdm : d ≤ m
  · have hcond : 6 * d - 1 ≤ 6 * m := by omega
    let n : ℕ := 6 * m + 1 - 6 * d
    have hn : 0 < n := by dsimp [n]; omega
    have hdiv : (6 : ℤ) ∣ (6 * (d : ℤ)) := ⟨(d : ℤ), by ring⟩
    have hmod : (6 * (d : ℤ)) % 6 = 0 := Int.dvd_iff_emod_eq_zero.mp hdiv
    have hT := poissonAux_euler_localT_primeGen_pow R v hv (6 * (d : ℤ)) n
    have hTval : localT R v (6 * (d : ℤ)) ((primeGen R v : F) ^ n) =
        (qI v.asIdeal : ℂ) - 1 := by
      simpa [n, hn.ne', hmod] using hT
    have hcast : ((6 * d : ℕ) : ℤ) = 6 * (d : ℤ) := by push_cast; ring
    have hTval' : localT R v ((6 * d : ℕ) : ℤ) ((primeGen R v : F) ^ n) =
        (qI v.asIdeal : ℂ) - 1 := by
      rw [hcast]
      exact hTval
    rw [hCformula]
    rw [if_pos hcond]
    rw [if_pos hdm]
    rw [show 6 * m + 1 - 6 * d = n by rfl]
    rw [hTval']
  · have hcond : ¬ 6 * d - 1 ≤ 6 * m := by omega
    simp [hCformula, hdm, hcond]

theorem poissonAux_euler_good_localC_e0_even_k1 (v : FinPlace F) (hv : v ∉ S.Sf)
    (d : ℕ) (hd : 0 < d) (m : ℕ) :
    localC R v hv (6 * d) 1 (6 * m) =
      if m = d then (qI v.asIdeal : ℂ) ^ (6 * d) else 0 := by
  classical
  have hC := (po_C_local_values R v hv (6 * m)).2.2 (6 * d) (by omega)
  have hCformula := hC.2.1
  have hExp : (((6 * d : ℕ) : ℤ) - 1) = -1 + 6 * (d : ℤ) := by push_cast; ring
  have hTperiod : localT R v (((6 * d : ℕ) : ℤ) - 1) 1 = localT R v (-1) 1 := by
    calc
      localT R v (((6 * d : ℕ) : ℤ) - 1) 1 = localT R v (-1 + 6 * (d : ℤ)) 1 := by
        rw [hExp]
      _ = localT R v (-1) 1 := poissonAux_euler_localT_periodic_six R v hv (-1) d
  have hTprod := poissonAux_euler_localT_inverse_product R v hv
  by_cases hdm : d ≤ m
  · by_cases hmeq : m = d
    · subst m
      have hE : localT R v 1 1 * (qI v.asIdeal : ℂ) ^ (6 * d - 1) *
          localT R v (-1) 1 = (qI v.asIdeal : ℂ) ^ (6 * d) := by
        calc
          _ = (qI v.asIdeal : ℂ) ^ (6 * d - 1) *
              (localT R v 1 1 * localT R v (-1) 1) := by ring
          _ = (qI v.asIdeal : ℂ) ^ (6 * d - 1) * (qI v.asIdeal : ℂ) := by rw [hTprod]
          _ = (qI v.asIdeal : ℂ) ^ (6 * d) := by
            have hpow : 6 * d - 1 + 1 = 6 * d := by omega
            rw [← pow_succ, hpow]
      rw [hCformula, if_pos (by omega), Nat.sub_self, pow_zero, hTperiod]
      simpa using hE
    · have hlt : d < m := lt_of_le_of_ne hdm (Ne.symm hmeq)
      have hn : 0 < 6 * m - 6 * d := by omega
      have hmod : ¬ (6 : ℤ) ∣ (((6 * d : ℕ) : ℤ) - 1) := by omega
      have hT := poissonAux_euler_localT_primeGen_pow R v hv (((6 * d : ℕ) : ℤ) - 1)
        (6 * m - 6 * d)
      have hTzero : localT R v (((6 * d : ℕ) : ℤ) - 1)
          ((primeGen R v : F) ^ (6 * m - 6 * d)) = 0 := by
        have hne : 6 * m - 6 * d ≠ 0 := by omega
        simpa [hne, hmod] using hT
      rw [hCformula, if_pos (by omega), hTzero]
      simp [hmeq]
  · have hcond : ¬ 6 * d ≤ 6 * m := by omega
    rw [hCformula, if_neg hcond]
    have hmeq : m ≠ d := by omega
    simp [hmeq]


end PoissonSupplementary

end ArtinPrimitiveRoots.A2
