import ArtinPrimitiveRoots.A2.Poisson.MissingPart032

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
theorem poissonAux_euler_good_even_e1_k1_term (hE : EulerHypotheses R η)
    (u : U.U) (v : FinPlace F) (hv : v ∉ S.Sf)
    (ξ w z : ℂ) (hfreq : frequencyValuation η U u v = 0) (d m : ℕ) :
    localEulerTerm R η U u v hv ξ w z ((1 : Fin 2), 2 * d, 1, m) =
      eulerGoodTermModel (qI v.asIdeal) (localV v z)
        (localWvar η U u v w) (localDvar η U u v ξ) (localEvar (ϑ := ϑ) v ξ z)
        1 (2 * d) 1 m := by
  let Q : ℂ := (qI v.asIdeal : ℂ)
  let V : ℂ := localV v z
  let E1 : ℂ := localEvar (ϑ := ϑ) v ξ z
  let c : ℂ := chi D v (U.repr u : F)
  let G : ℂ := gamma D S A 2 v.asIdeal (primeGen R v : F)
  have hqreal : 0 < qI v.asIdeal := lt_trans zero_lt_one (qI_prime_gt_one v)
  have hQ : Q ≠ 0 := by dsimp [Q]; exact_mod_cast hqreal.ne'
  have htNat : 1 + 3 * (2 * d) = 6 * d + 1 := by omega
  have hC := poissonAux_euler_good_localC_e1_even_k1 R v hv d m
  by_cases hm : d < m
  · have hdm : d ≤ m := hm.le
    have hCval : localC R v hv (6 * d + 1) 1 (6 * m) =
        localT R v 1 1 * Q ^ (6 * d) * (Q - 1) := by
      simpa [Q, hm] using hC
    have hχ := poissonAux_euler_good_chi_norm_facts η U u v hv hfreq
    have hχ6z : c ^ (6 : ℤ) = 1 := by simpa [c] using hχ.1
    have hχpow6d : c ^ (6 * (d : ℤ)) = 1 := by
      rw [zpow_mul, hχ6z]
      simp
    have hχpos : c ^ (3 * (2 * (d : ℤ))) = 1 := by
      have hexp : 3 * (2 * (d : ℤ)) = 6 * (d : ℤ) := by ring
      rw [hexp, hχpow6d]
    have hχterm : c ^ (-(3 * (2 * (d : ℤ)))) = 1 := by
      rw [zpow_neg, hχpos]
      simp
    have hscale : (((qI v.asIdeal) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        Q ^ (-(1 / 2 : ℂ)) := by
      simpa [Q] using Complex.ofReal_cpow hqreal.le (-(1 / 2 : ℝ))
    have hγ : G * ϑ.primeValue v * Q ^ (-(1 / 2 : ℂ)) * localT R v 1 1 =
        -η.primeValue v := by
      dsimp only [G]
      rw [← hscale]
      exact poissonAux_euler_good_gammaTheta_localT R η hE v hv
    let E : ℂ := -(1 / 2 + ξ) - (2 * (d : ℂ)) * (1 + 3 * ξ) - w - 6 * (m : ℂ) * z
    let B : ℂ := (4 - 6 * ξ) * (d : ℂ) - 6 * z * (m : ℂ)
    have hterm : localEulerTerm R η U u v hv ξ w z ((1 : Fin 2), 2 * d, 1, m) =
        G * ϑ.primeValue v * ϑ.primeValue v ^ (6 * d) * localT R v 1 1 *
          Q ^ (6 * d) * (Q - 1) * Q ^ E := by
      simp [localEulerTerm, hfreq, hCval, G, Q, c, htNat, hχterm,
        E, pow_add] <;> ring_nf <;> simp
    have hqexp : Q ^ (6 * d) * Q ^ E =
        Q ^ (-(1 / 2 : ℂ)) * Q ^ B * Q ^ (-ξ) * Q ^ (-w) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hQ,
        ← Complex.cpow_add _ _ hQ, ← Complex.cpow_add _ _ hQ,
        ← Complex.cpow_add _ _ hQ]
      congr 1
      dsimp [E, B]
      push_cast
      ring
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
    have hQrest : Q ^ ((4 - 6 * ξ) * (d : ℂ)) * V ^ d * V ^ (m - d) =
        Q ^ B := by
      rw [mul_assoc, hVtail, ← Complex.cpow_add _ _ hQ]
      congr 1
      dsimp [B]
      ring
    have hEpowTail : E1 ^ d * V ^ (m - d) =
        ϑ.primeValue v ^ (6 * d) * Q ^ B := by
      rw [hEpow]
      calc
        _ = ϑ.primeValue v ^ (6 * d) *
            (Q ^ ((4 - 6 * ξ) * (d : ℂ)) * V ^ d * V ^ (m - d)) := by ring
        _ = ϑ.primeValue v ^ (6 * d) * Q ^ B := by rw [hQrest]
    have hDmulW : localDvar η U u v ξ * localWvar η U u v w =
        η.primeValue v * Q ^ (-ξ) * Q ^ (-w) := by
      have hχcancel : star c * c = 1 := by
        rw [hχ.2.2, inv_mul_cancel₀ hχ.2.1]
      change (η.primeValue v * star c * Q ^ (-ξ)) * (c * Q ^ (-w)) = _
      calc
        _ = η.primeValue v * (star c * c) * Q ^ (-ξ) * Q ^ (-w) := by ring
        _ = η.primeValue v * Q ^ (-ξ) * Q ^ (-w) := by rw [hχcancel, mul_one]
    have hmonomial : G * ϑ.primeValue v * ϑ.primeValue v ^ (6 * d) *
        localT R v 1 1 * Q ^ (6 * d) * (Q - 1) * Q ^ E =
        -(Q - 1) * localDvar η U u v ξ * E1 ^ d *
          localWvar η U u v w * V ^ (m - d) := by
      calc
        _ = G * ϑ.primeValue v * ϑ.primeValue v ^ (6 * d) *
            localT R v 1 1 * (Q - 1) * (Q ^ (6 * d) * Q ^ E) := by ring
        _ = G * ϑ.primeValue v * ϑ.primeValue v ^ (6 * d) *
            localT R v 1 1 * (Q - 1) *
              (Q ^ (-(1 / 2 : ℂ)) * Q ^ B * Q ^ (-ξ) * Q ^ (-w)) := by rw [hqexp]
        _ = (G * ϑ.primeValue v * Q ^ (-(1 / 2 : ℂ)) * localT R v 1 1) *
            ϑ.primeValue v ^ (6 * d) * (Q - 1) * Q ^ B * Q ^ (-ξ) * Q ^ (-w) := by ring
        _ = (-η.primeValue v) * ϑ.primeValue v ^ (6 * d) * (Q - 1) *
            Q ^ B * Q ^ (-ξ) * Q ^ (-w) := by rw [hγ]
        _ = -(Q - 1) * (localDvar η U u v ξ * localWvar η U u v w) *
            (E1 ^ d * V ^ (m - d)) := by
          rw [hDmulW, hEpowTail]
          ring
        _ = -(Q - 1) * localDvar η U u v ξ * E1 ^ d *
            localWvar η U u v w * V ^ (m - d) := by ring
    calc
      _ = G * ϑ.primeValue v * ϑ.primeValue v ^ (6 * d) * localT R v 1 1 *
          Q ^ (6 * d) * (Q - 1) * Q ^ E := hterm
      _ = -(Q - 1) * localDvar η U u v ξ * E1 ^ d *
          localWvar η U u v w * V ^ (m - d) := hmonomial
      _ = _ := by simp [eulerGoodTermModel, Q, E1, V, hm]
  · have hCzero : localC R v hv (6 * d + 1) 1 (6 * m) = 0 := by
      simpa [hm] using hC
    have hzero : localEulerTerm R η U u v hv ξ w z ((1 : Fin 2), 2 * d, 1, m) = 0 := by
      simp [localEulerTerm, hfreq, htNat, hCzero]
    rw [hzero]
    simp [eulerGoodTermModel, hm]

theorem poissonAux_euler_good_term_model (hE : EulerHypotheses R η)
    (u : U.U) (v : FinPlace F) (hv : v ∉ S.Sf)
    (ξ w z : ℂ) (hfreq : frequencyValuation η U u v = 0)
    (i : Fin 2 × ℕ × ℕ × ℕ) :
    localEulerTerm R η U u v hv ξ w z i =
      eulerGoodTermModel (qI v.asIdeal) (localV v z)
        (localWvar η U u v w) (localDvar η U u v ξ) (localEvar (ϑ := ϑ) v ξ z)
        i.1.1 i.2.1 i.2.2.1 i.2.2.2 := by
  classical
  rcases i with ⟨e, l, k, m⟩
  change localEulerTerm R η U u v hv ξ w z (e, l, k, m) =
    eulerGoodTermModel (qI v.asIdeal) (localV v z)
      (localWvar η U u v w) (localDvar η U u v ξ) (localEvar (ϑ := ϑ) v ξ z)
      e.1 l k m
  by_cases hl : l % 2 = 0
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, l = 2 * d := by
      have hdecomp := Nat.mod_add_div l 2
      exact ⟨l / 2, by omega⟩
    fin_cases e
    · by_cases hd : d = 0
      · subst d
        simpa [eulerGoodTermModel] using poissonAux_euler_good_t_zero_term R η U u v hv ξ w z hfreq k m
      · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
        by_cases hk0 : k = 0
        · subst k
          by_cases hdm : d ≤ m
          · exact poissonAux_euler_good_even_e0_k0_term R η U hE u v hv ξ w z hfreq d hdpos m hdm
          · have hCzero : localC R v hv (6 * d) 0 (6 * m) = 0 := by
              simpa [hdm] using poissonAux_euler_good_localC_e0_even_k0 R v hv d hdpos m
            have htNat : 3 * (2 * d) = 6 * d := by omega
            simp [localEulerTerm, hfreq, htNat, hCzero, eulerGoodTermModel, hd, hdm]
        · by_cases hk1 : k = 1
          · subst k
            exact poissonAux_euler_good_even_e0_k1_term R η U u v hv ξ w z hfreq d hdpos m
          · have hk2 : 2 ≤ k := by omega
            have hzero := poissonAux_euler_good_k_ge_two_term_zero R η U u v hv ξ w z hfreq
              (0 : Fin 2) (2 * d) k m (by change 0 < 0 + 3 * (2 * d); omega) hk2
            simpa [eulerGoodTermModel, hd, hk0, hk1] using hzero
    · by_cases hk0 : k = 0
      · subst k
        exact poissonAux_euler_good_even_e1_k0_term R η U hE u v hv ξ w z hfreq d m
      · by_cases hk1 : k = 1
        · subst k
          exact poissonAux_euler_good_even_e1_k1_term R η U hE u v hv ξ w z hfreq d m
        · have hk2 : 2 ≤ k := by omega
          have hzero := poissonAux_euler_good_k_ge_two_term_zero R η U u v hv ξ w z hfreq
            (1 : Fin 2) (2 * d) k m (by change 0 < 1 + 3 * (2 * d); omega) hk2
          simpa [eulerGoodTermModel, hk0, hk1] using hzero
  · have hlodd : l % 2 = 1 := by omega
    have hlne : l ≠ 0 := by omega
    have hzero := poissonAux_euler_good_odd_l_term_zero R η U u v hv ξ w z hfreq e l k m hlodd
    rw [hzero]
    simp [eulerGoodTermModel, hlne, hl]

theorem poissonAux_euler_good_model_tsum (Q V W D1 E1 : ℂ)
    (hV : ‖V‖ < 1) (hW : ‖W‖ < 1) (hE1 : ‖E1‖ < 1)
    (hs : Summable (fun i : Fin 2 × ℕ × ℕ × ℕ =>
      eulerGoodTermModel Q V W D1 E1 i.1.1 i.2.1 i.2.2.1 i.2.2.2)) :
    (∑' i : Fin 2 × ℕ × ℕ × ℕ,
      eulerGoodTermModel Q V W D1 E1 i.1.1 i.2.1 i.2.2.1 i.2.2.2) =
      eulerGoodClosed Q V W D1 E1 := by
  classical
  let M : ℕ → ℕ → ℕ → ℕ → ℂ := eulerGoodTermModel Q V W D1 E1
  let F : ℕ → ℕ → ℂ := fun e l => ∑' k, ∑' m, M e l k m
  let A0 : ℂ := (1 - Q⁻¹) * (1 - V)⁻¹ + W
  let A1 : ℂ := 1 + (Q - 1) * W * V * (1 - V)⁻¹
  have hsm : Summable (fun i : Fin 2 × ℕ × ℕ × ℕ =>
      M i.1.1 i.2.1 i.2.2.1 i.2.2.2) := hs
  have hVG : (∑' n : ℕ, V ^ n) = (1 - V)⁻¹ := tsum_geometric_of_norm_lt_one hV
  have hWG : (∑' n : ℕ, W ^ n) = (1 - W)⁻¹ := tsum_geometric_of_norm_lt_one hW
  have hEG : (∑' n : ℕ, E1 ^ n) = (1 - E1)⁻¹ := tsum_geometric_of_norm_lt_one hE1
  have htail (A : ℂ) (d : ℕ) :
      (∑' m : ℕ, if d ≤ m then A * V ^ (m - d) else 0) = A * (1 - V)⁻¹ := by
    let f : ℕ → ℂ := fun m => if d ≤ m then A * V ^ (m - d) else 0
    have hg : Function.Injective (fun n : ℕ => n + d) := by
      intro x y h
      change x + d = y + d at h
      omega
    have hsupport : Function.support f ⊆ Set.range (fun n : ℕ => n + d) := by
      intro m hm
      change f m ≠ 0 at hm
      have hdm : d ≤ m := by
        by_contra h
        exact hm (by simp [f, h])
      exact ⟨m - d, by change (m - d) + d = m; omega⟩
    calc
      _ = ∑' n : ℕ, f (n + d) := (hg.tsum_eq hsupport).symm
      _ = ∑' n : ℕ, A * V ^ n := by
        apply tsum_congr
        intro n
        simp [f]
      _ = A * (1 - V)⁻¹ := by rw [tsum_mul_left, hVG]
  have htailStrict (A : ℂ) (d : ℕ) :
      (∑' m : ℕ, if d < m then A * V ^ (m - d) else 0) =
        A * V * (1 - V)⁻¹ := by
    calc
      _ = ∑' m : ℕ, if d + 1 ≤ m then (A * V) * V ^ (m - (d + 1)) else 0 := by
        apply tsum_congr
        intro m
        by_cases hdm : d < m
        · have hdm' : d + 1 ≤ m := by omega
          have hexp : m - d = (m - (d + 1)) + 1 := by omega
          simp only [if_pos hdm, if_pos hdm', hexp, pow_succ]
          ring
        · have hdm' : ¬ d + 1 ≤ m := by omega
          simp [hdm, hdm']
      _ = _ := htail (A * V) (d + 1)
  have htwo (e l : ℕ) (ht : e ≠ 0 ∨ l ≠ 0) :
      F e l = (∑' m, M e l 0 m) + (∑' m, M e l 1 m) := by
    have hzero (k : ℕ) (hk : k ∉ ({0, 1} : Finset ℕ)) :
        (∑' m, M e l k m) = 0 := by
      have hk0 : k ≠ 0 := by simpa using (fun h : k = 0 => hk (by simp [h]))
      have hk1 : k ≠ 1 := by simpa using (fun h : k = 1 => hk (by simp [h]))
      rcases ht with he | hl
      · simp [M, eulerGoodTermModel, he, hk0, hk1]
      · by_cases he : e = 0
        · simp [M, eulerGoodTermModel, he, hl, hk0, hk1]
        · simp [M, eulerGoodTermModel, he, hk0, hk1]
    change (∑' k, ∑' m, M e l k m) = _
    rw [tsum_eq_sum (s := {0, 1}) hzero]
    simp
  have hcolumn (e : Fin 2) :
      (∑' lkm : ℕ × ℕ × ℕ, M e.1 lkm.1 lkm.2.1 lkm.2.2) = ∑' l, F e.1 l := by
    rw [(hsm.prod_factor e).tsum_prod]
    apply tsum_congr
    intro l
    exact ((hsm.prod_factor e).prod_factor l).tsum_prod
  have hsF (e : Fin 2) : Summable (F e.1) := by
    apply ((hsm.prod_factor e).prod).congr
    intro l
    exact ((hsm.prod_factor e).prod_factor l).tsum_prod
  have hbaseK (k : ℕ) :
      (∑' m, M 0 0 k m) = if k = 0 then (1 - V)⁻¹ else W ^ k := by
    by_cases hk : k = 0
    · subst k
      simpa [M, eulerGoodTermModel] using hVG
    · simp [M, eulerGoodTermModel, hk, tsum_ite_eq]
  have hbase : F 0 0 = (1 - V)⁻¹ + W * (1 - W)⁻¹ := by
    have hsk : Summable (fun k : ℕ => if k = 0 then (1 - V)⁻¹ else W ^ k) := by
      apply (((hsm.prod_factor (0 : Fin 2)).prod_factor 0).prod).congr
      intro k
      exact hbaseK k
    calc
      F 0 0 = ∑' k : ℕ, if k = 0 then (1 - V)⁻¹ else W ^ k :=
        tsum_congr hbaseK
      _ = (1 - V)⁻¹ + ∑' k : ℕ, W ^ (k + 1) := by
        simpa using hsk.tsum_eq_zero_add
      _ = (1 - V)⁻¹ + W * (1 - W)⁻¹ := by
        simp_rw [pow_succ]
        rw [tsum_mul_right, hWG]
        ring
  have heven0 (d : ℕ) (hd : 0 < d) : F 0 (2 * d) = E1 ^ d * A0 := by
    have hzero : (∑' m, M 0 (2 * d) 0 m) =
        E1 ^ d * (1 - Q⁻¹) * (1 - V)⁻¹ := by
      simpa [M, eulerGoodTermModel, hd.ne'] using htail (E1 ^ d * (1 - Q⁻¹)) d
    have hone : (∑' m, M 0 (2 * d) 1 m) = E1 ^ d * W := by
      simp [M, eulerGoodTermModel, hd.ne', tsum_ite_eq]
    rw [htwo 0 (2 * d) (Or.inr (by omega)), hzero, hone]
    dsimp [A0]
    ring
  have heven1 (d : ℕ) : F 1 (2 * d) = -D1 * E1 ^ d * A1 := by
    have hzero : (∑' m, M 1 (2 * d) 0 m) = -D1 * E1 ^ d := by
      simp [M, eulerGoodTermModel, tsum_ite_eq]
    have hone : (∑' m, M 1 (2 * d) 1 m) =
        (-(Q - 1) * D1 * E1 ^ d * W) * V * (1 - V)⁻¹ := by
      simpa [M, eulerGoodTermModel] using htailStrict (-(Q - 1) * D1 * E1 ^ d * W) d
    rw [htwo 1 (2 * d) (Or.inl (by norm_num)), hzero, hone]
    dsimp [A1]
    ring
  have hodd (e l : ℕ) (hl : l % 2 ≠ 0) : F e l = 0 := by
    have hlne : l ≠ 0 := by omega
    simp [F, M, eulerGoodTermModel, hl, hlne]
  have hg : Function.Injective (fun d : ℕ => 2 * d) := by
    intro x y h
    change 2 * x = 2 * y at h
    omega
  have hevenSum (e : ℕ) : (∑' l, F e l) = ∑' d, F e (2 * d) := by
    have hsupport : Function.support (F e) ⊆ Set.range (fun d : ℕ => 2 * d) := by
      intro l hl
      change F e l ≠ 0 at hl
      have hmod : l % 2 = 0 := by
        by_contra h
        exact hl (hodd e l h)
      have hdecomp := Nat.mod_add_div l 2
      exact ⟨l / 2, by change 2 * (l / 2) = l; omega⟩
    exact (hg.tsum_eq hsupport).symm
  have hsum0 : (∑' l, F 0 l) =
      (1 - V)⁻¹ + W * (1 - W)⁻¹ + E1 * (1 - E1)⁻¹ * A0 := by
    have hse : Summable (fun d : ℕ => F 0 (2 * d)) :=
      (hsF (0 : Fin 2)).comp_injective hg
    calc
      _ = ∑' d, F 0 (2 * d) := hevenSum 0
      _ = F 0 0 + ∑' d, F 0 (2 * (d + 1)) := by
        simpa using hse.tsum_eq_zero_add
      _ = (1 - V)⁻¹ + W * (1 - W)⁻¹ + ∑' d, E1 ^ (d + 1) * A0 := by
        rw [hbase]
        congr 1
        apply tsum_congr
        intro d
        exact heven0 (d + 1) (by omega)
      _ = (1 - V)⁻¹ + W * (1 - W)⁻¹ + E1 * (1 - E1)⁻¹ * A0 := by
        simp_rw [pow_succ]
        rw [tsum_mul_right, tsum_mul_right, hEG]
        ring
  have hsum1 : (∑' l, F 1 l) = -D1 * (1 - E1)⁻¹ * A1 := by
    calc
      _ = ∑' d, F 1 (2 * d) := hevenSum 1
      _ = ∑' d, -D1 * E1 ^ d * A1 := tsum_congr heven1
      _ = _ := by rw [tsum_mul_right, tsum_mul_left, hEG]
  have hmain : (∑' i : Fin 2 × ℕ × ℕ × ℕ, M i.1.1 i.2.1 i.2.2.1 i.2.2.2) =
      (∑' l, F 0 l) + (∑' l, F 1 l) := by
    calc
      _ = ∑' e : Fin 2, ∑' lkm : ℕ × ℕ × ℕ, M e.1 lkm.1 lkm.2.1 lkm.2.2 :=
        hsm.tsum_prod
      _ = ∑' e : Fin 2, ∑' l, F e.1 l := tsum_congr hcolumn
      _ = _ := by simp [tsum_fintype, Fin.sum_univ_two]
  change (∑' i : Fin 2 × ℕ × ℕ × ℕ, M i.1.1 i.2.1 i.2.2.1 i.2.2.2) = _
  rw [hmain, hsum0, hsum1]
  dsimp only [A0, A1]
  simp only [eulerGoodClosed, div_eq_mul_inv]
  ring


end PoissonSupplementary

end ArtinPrimitiveRoots.A2
