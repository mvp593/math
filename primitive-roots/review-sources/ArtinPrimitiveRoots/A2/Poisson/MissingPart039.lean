import ArtinPrimitiveRoots.A2.Poisson.MissingPart038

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
variable (HC : EulerCorrection R η U)
variable (HA : HeckeAnalysis F)
theorem poissonAux_po_frequency_q_inv_sq_summable :
    Summable (fun u : U.U => U.q u ^ (-2 : ℝ)) := by
  classical
  obtain ⟨Cdyad, hCdyad, hdyad⟩ := U.dyadic_count
  obtain ⟨Clow, hClow, hlowFinite, hlowBound⟩ := U.low_shell_bound
  let C : ℝ := max Cdyad Clow
  have hC : 0 < C := lt_of_lt_of_le hCdyad (le_max_left _ _)
  have hShellFinite (k : ℕ) : (poissonAux_po_frequencyShell η U k).Finite := by
    by_cases hk : k = 0
    · subst k
      apply hlowFinite.subset
      intro u hu
      constructor
      · simpa using hu.1
      · exact lt_trans hu.2 (by norm_num)
    · have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hX : 2 ≤ ((2 ^ k : ℕ) : ℝ) := by
        have : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num : 0 < 2) hkpos
        exact_mod_cast this
      obtain ⟨hfin, _⟩ := hdyad ((2 ^ k : ℕ) : ℝ) hX
      refine hfin.subset ?_
      intro u hu
      exact ⟨hu.1, hu.2.trans_eq (by
        rw [pow_succ]
        push_cast
        ring)⟩
  have hCount (k : ℕ) :
      (poissonAux_po_frequencyShell η U k).ncard ≤ C * ((2 ^ k : ℕ) : ℝ) := by
    by_cases hk : k = 0
    · subst k
      have hsub : poissonAux_po_frequencyShell η U 0 ⊆ {u | 1 ≤ U.q u ∧ U.q u < 4} := by
        intro u hu
        exact ⟨by simpa using hu.1, lt_trans hu.2 (by norm_num)⟩
      have hcard := Set.ncard_le_ncard hsub hlowFinite
      calc
        (poissonAux_po_frequencyShell η U 0).ncard ≤ ({u | 1 ≤ U.q u ∧ U.q u < 4}.ncard : ℝ) := by
          exact_mod_cast hcard
        _ ≤ Clow := hlowBound
        _ ≤ C := le_max_right _ _
        _ = C * ((2 ^ 0 : ℕ) : ℝ) := by simp [C]
    · have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hX : 2 ≤ ((2 ^ k : ℕ) : ℝ) := by
        have : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num : 0 < 2) hkpos
        exact_mod_cast this
      obtain ⟨hfin, hbound⟩ := hdyad ((2 ^ k : ℕ) : ℝ) hX
      have hsub : poissonAux_po_frequencyShell η U k ⊆ {u | ((2 ^ k : ℕ) : ℝ) ≤ U.q u ∧
          U.q u < 2 * ((2 ^ k : ℕ) : ℝ)} := by
        intro u hu
        exact ⟨hu.1, hu.2.trans_eq (by
          rw [pow_succ]
          push_cast
          ring)⟩
      have hcard := Set.ncard_le_ncard hsub hfin
      calc
        (poissonAux_po_frequencyShell η U k).ncard ≤
            ({u | ((2 ^ k : ℕ) : ℝ) ≤ U.q u ∧ U.q u < 2 * ((2 ^ k : ℕ) : ℝ)}.ncard : ℝ) := by
          exact_mod_cast hcard
        _ ≤ Cdyad * ((2 ^ k : ℕ) : ℝ) := hbound
        _ ≤ C * ((2 ^ k : ℕ) : ℝ) := by
          dsimp [C]
          gcongr
          exact le_max_left _ _
  have hInner (k : ℕ) :
      Summable (fun u : poissonAux_po_frequencyShell η U k => U.q u.1 ^ (-2 : ℝ)) := by
    letI := (hShellFinite k).fintype
    exact Summable.of_finite
  have hMass (k : ℕ) :
      (∑' u : poissonAux_po_frequencyShell η U k, U.q u.1 ^ (-2 : ℝ)) ≤
        C * (1 / 2 : ℝ) ^ k := by
    let X : ℝ := ((2 ^ k : ℕ) : ℝ)
    have hX : 0 < X := by positivity
    have hterm (u : poissonAux_po_frequencyShell η U k) : U.q u.1 ^ (-2 : ℝ) ≤ X ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hX (by simpa [X] using u.2.1) (by norm_num)
    letI := (hShellFinite k).fintype
    calc
      _ ≤ ∑' u : poissonAux_po_frequencyShell η U k, X ^ (-2 : ℝ) :=
        (hInner k).tsum_le_tsum (fun u => hterm u) (by
          letI := (hShellFinite k).fintype
          exact Summable.of_finite)
      _ = (Fintype.card (poissonAux_po_frequencyShell η U k) : ℝ) * X ^ (-2 : ℝ) := by simp
      _ = ((poissonAux_po_frequencyShell η U k).ncard : ℝ) * X ^ (-2 : ℝ) := by simp
      _ ≤ (C * X) * X ^ (-2 : ℝ) := by
        gcongr
        exact hCount k
      _ = C * (1 / 2 : ℝ) ^ k := by
        have hXcast : X = (2 : ℝ) ^ k := by
          dsimp [X]
          norm_cast
        rw [hXcast, Real.rpow_neg (by positivity : 0 ≤ (2 : ℝ) ^ k) 2,
          Real.rpow_two]
        simp only [one_div_pow, one_pow]
        field_simp
  have hOuter : Summable (fun k : ℕ => ∑' u : poissonAux_po_frequencyShell η U k, U.q u.1 ^ (-2 : ℝ)) := by
    have hgeom : Summable (fun k : ℕ => C * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C
    refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun u => ?_) hMass hgeom
    exact Real.rpow_nonneg (U.q_pos u.1).le _
  have hpart : ∀ u : U.U, ∃! k : ℕ, u ∈ poissonAux_po_frequencyShell η U k :=
    poissonAux_po_frequencyShell_partition η U
  have hf0 : ∀ u : U.U, 0 ≤ U.q u ^ (-2 : ℝ) :=
    fun u => Real.rpow_nonneg (U.q_pos u).le _
  exact (summable_partition hf0 hpart).2 ⟨hInner, hOuter⟩

theorem poissonAux_po_frequency_type_countable : Countable U.U := by
  classical
  obtain ⟨_, _, hdyad⟩ := U.dyadic_count
  obtain ⟨_, _, hlowFinite, _⟩ := U.low_shell_bound
  have hShellFinite (k : ℕ) : (poissonAux_po_frequencyShell η U k).Finite := by
    by_cases hk : k = 0
    · subst k
      apply hlowFinite.subset
      intro u hu
      constructor
      · simpa using hu.1
      · exact lt_trans hu.2 (by norm_num)
    · have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hX : 2 ≤ ((2 ^ k : ℕ) : ℝ) := by
        have hn : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num : 0 < 2) hkpos
        exact_mod_cast hn
      obtain ⟨hfin, _⟩ := hdyad ((2 ^ k : ℕ) : ℝ) hX
      apply hfin.subset
      intro u hu
      refine ⟨hu.1, hu.2.trans_eq ?_⟩
      rw [pow_succ]
      push_cast
      ring
  have hcover : (Set.univ : Set U.U) = ⋃ k : ℕ, poissonAux_po_frequencyShell η U k := by
    ext u
    simp only [Set.mem_univ, true_iff, Set.mem_iUnion]
    obtain ⟨k, hk, _⟩ := poissonAux_po_frequencyShell_partition η U u
    exact ⟨k, hk⟩
  apply Set.countable_univ_iff.mp
  rw [hcover]
  exact Set.countable_iUnion (fun k => (hShellFinite k).countable)

theorem poissonAux_po_calFTerm_abs_summable (u : U.U) (ξ w z : ℂ)
    (hξ : ξ.re = 4) (hw : w.re = 4) (hz : z.re = 2) :
    Summable (fun p : S.SqfExtIdeal × S.ExtIdeal × S.ExtIdeal × S.ExtIdeal =>
      ‖calFTerm R η U u ξ w z p‖) := by
  let fC : S.SqfExtIdeal → ℝ := fun c => qI c.1 ^ (-3 : ℝ)
  let fN : S.ExtIdeal → ℝ := fun n => qI n.1 ^ (-10 : ℝ)
  let fS : S.ExtIdeal → ℝ := fun s => qI s.1 ^ (-3 : ℝ)
  let fR : S.ExtIdeal → ℝ := fun r => qI r.1 ^ (-12 : ℝ)
  have hC := poissonAux_po_sqf_ideal_rpow_summable R 3 (by norm_num)
  have hN := poissonAux_po_ext_ideal_rpow_summable (S := S) 10 (by norm_num)
  have hS := poissonAux_po_ext_ideal_rpow_summable (S := S) 3 (by norm_num)
  have hR := poissonAux_po_ext_ideal_rpow_summable (S := S) 12 (by norm_num)
  have hProd := poissonAux_po_real_summable_product4 fC fN fS fR hC hN hS hR
    (fun c => Real.rpow_nonneg (poissonAux_po_qI_sqf_pos (S := S) c).le _)
    (fun n => Real.rpow_nonneg (poissonAux_po_qI_ext_pos (S := S) n).le _)
    (fun s => Real.rpow_nonneg (poissonAux_po_qI_ext_pos (S := S) s).le _)
    (fun r => Real.rpow_nonneg (poissonAux_po_qI_ext_pos (S := S) r).le _)
  refine hProd.of_norm_bounded_eventually ?_
  exact Filter.Eventually.of_forall fun p => by
    simpa [fC, fN, fS, fR] using poissonAux_po_calFTerm_norm_bound R η U u ξ w z hξ hw hz p

theorem poissonAux_po_calF_frequency_summable (ξ w z : ℂ)
    (hξ : ξ.re = 4) (hw : w.re = 4) (hz : z.re = 2) :
    Summable (fun u : U.U => ‖(U.q u : ℂ) ^ (-z) * calF R η U u ξ w z‖) ∧
      (∑' u : U.U, ‖(U.q u : ℂ) ^ (-z) * calF R η U u ξ w z‖) ≤
        (∑' p : S.SqfExtIdeal × S.ExtIdeal × S.ExtIdeal × S.ExtIdeal,
          qI p.1.1 ^ (-3 : ℝ) * qI p.2.1.1 ^ (-10 : ℝ) *
            qI p.2.2.1.1 ^ (-3 : ℝ) * qI p.2.2.2.1 ^ (-12 : ℝ)) *
          ∑' u : U.U, U.q u ^ (-2 : ℝ) := by
  let fC : S.SqfExtIdeal → ℝ := fun c => qI c.1 ^ (-3 : ℝ)
  let fN : S.ExtIdeal → ℝ := fun n => qI n.1 ^ (-10 : ℝ)
  let fS : S.ExtIdeal → ℝ := fun s => qI s.1 ^ (-3 : ℝ)
  let fR : S.ExtIdeal → ℝ := fun r => qI r.1 ^ (-12 : ℝ)
  have hC := poissonAux_po_sqf_ideal_rpow_summable R 3 (by norm_num)
  have hN := poissonAux_po_ext_ideal_rpow_summable (S := S) 10 (by norm_num)
  have hS := poissonAux_po_ext_ideal_rpow_summable (S := S) 3 (by norm_num)
  have hR := poissonAux_po_ext_ideal_rpow_summable (S := S) 12 (by norm_num)
  have hfC0 : ∀ c, 0 ≤ fC c := fun c => Real.rpow_nonneg (poissonAux_po_qI_sqf_pos (S := S) c).le _
  have hfN0 : ∀ n, 0 ≤ fN n := fun n => Real.rpow_nonneg (poissonAux_po_qI_ext_pos (S := S) n).le _
  have hfS0 : ∀ s, 0 ≤ fS s := fun s => Real.rpow_nonneg (poissonAux_po_qI_ext_pos (S := S) s).le _
  have hfR0 : ∀ r, 0 ≤ fR r := fun r => Real.rpow_nonneg (poissonAux_po_qI_ext_pos (S := S) r).le _
  have hProd := poissonAux_po_real_summable_product4 fC fN fS fR hC hN hS hR
    hfC0 hfN0 hfS0 hfR0
  let C0 : ℝ := ∑' p : S.SqfExtIdeal × S.ExtIdeal × S.ExtIdeal × S.ExtIdeal,
    fC p.1 * fN p.2.1 * fS p.2.2.1 * fR p.2.2.2
  have hC0 : 0 ≤ C0 := by
    dsimp [C0]
    apply tsum_nonneg
    intro p
    exact mul_nonneg (mul_nonneg (mul_nonneg (hfC0 p.1) (hfN0 p.2.1))
      (hfS0 p.2.2.1)) (hfR0 p.2.2.2)
  have hmajor (u : U.U) (p : S.SqfExtIdeal × S.ExtIdeal × S.ExtIdeal × S.ExtIdeal) :
      ‖calFTerm R η U u ξ w z p‖ ≤
        fC p.1 * fN p.2.1 * fS p.2.2.1 * fR p.2.2.2 := by
    simpa [fC, fN, fS, fR] using poissonAux_po_calFTerm_norm_bound R η U u ξ w z hξ hw hz p
  have hcalF (u : U.U) : ‖calF R η U u ξ w z‖ ≤ C0 := by
    have hrow := poissonAux_po_calFTerm_abs_summable R η U u ξ w z hξ hw hz
    calc
      _ = ‖∑' p : S.SqfExtIdeal × S.ExtIdeal × S.ExtIdeal × S.ExtIdeal,
          calFTerm R η U u ξ w z p‖ := rfl
      _ ≤ ∑' p : S.SqfExtIdeal × S.ExtIdeal × S.ExtIdeal × S.ExtIdeal,
          ‖calFTerm R η U u ξ w z p‖ :=
        norm_tsum_le_tsum_norm hrow
      _ ≤ C0 := by
        dsimp [C0]
        exact hrow.tsum_le_tsum (hmajor u) hProd
  have hpoint (u : U.U) :
      ‖(U.q u : ℂ) ^ (-z) * calF R η U u ξ w z‖ ≤ C0 * U.q u ^ (-2 : ℝ) := by
    have hcpow : ‖(U.q u : ℂ) ^ (-z)‖ = U.q u ^ (-2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (U.q_pos u)]
      simp [hz]
    calc
      _ = U.q u ^ (-2 : ℝ) * ‖calF R η U u ξ w z‖ := by rw [norm_mul, hcpow]
      _ ≤ U.q u ^ (-2 : ℝ) * C0 :=
        mul_le_mul_of_nonneg_left (hcalF u) (Real.rpow_nonneg (U.q_pos u).le _)
      _ = C0 * U.q u ^ (-2 : ℝ) := by ring
  have hmajorSummable : Summable (fun u : U.U => C0 * U.q u ^ (-2 : ℝ)) :=
    (poissonAux_po_frequency_q_inv_sq_summable η U).mul_left C0
  have hfreq := poissonAux_po_frequency_q_inv_sq_summable η U
  have hsum : Summable (fun u : U.U =>
      ‖(U.q u : ℂ) ^ (-z) * calF R η U u ξ w z‖) :=
    Summable.of_nonneg_of_le (fun u => norm_nonneg _) hpoint hmajorSummable
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' u : U.U, C0 * U.q u ^ (-2 : ℝ) := hsum.tsum_le_tsum hpoint hmajorSummable
    _ = C0 * ∑' u : U.U, U.q u ^ (-2 : ℝ) := hfreq.tsum_mul_left C0
    _ = _ := by simp [C0, fC, fN, fS, fR]


end PoissonSupplementary

end ArtinPrimitiveRoots.A2
