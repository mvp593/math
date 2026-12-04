import ArtinPrimitiveRoots.A2.Poisson.MissingPart037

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
set_option maxHeartbeats 5000000 in
theorem poissonAux_po_calFTerm_norm_bound (u : U.U) (ξ w z : ℂ)
    (hξ : ξ.re = 4) (hw : w.re = 4) (hz : z.re = 2)
    (p : S.SqfExtIdeal × S.ExtIdeal × S.ExtIdeal × S.ExtIdeal) :
    ‖calFTerm R η U u ξ w z p‖ ≤
      qI p.1.1 ^ (-3 : ℝ) * qI p.2.1.1 ^ (-10 : ℝ) *
        qI p.2.2.1.1 ^ (-3 : ℝ) * qI p.2.2.2.1 ^ (-12 : ℝ) := by
  let qC : ℝ := qI (p.1.1)
  let qN : ℝ := qI (p.2.1.1)
  let qS : ℝ := qI (p.2.2.1.1)
  let qR : ℝ := qI (p.2.2.2.1)
  have hγ : ‖gamma D S A 2 (p.1.1) (cgen R p.1)‖ ≤ qC ^ (1 / 2 : ℝ) := by
    simpa [qC] using poissonAux_po_gamma_norm_le_sqrt R p.1
  have hθ : ‖ϑ.idealValue (Aideal R p.1 p.2.1).1‖ ≤ 1 :=
    poissonAux_po_HeckeChar_idealValue_norm_le_one ϑ R.vartheta_unitary (Aideal R p.1 p.2.1).1
  have hFF : ‖finiteFactor R p.2.2.1 (Aideal R p.1 p.2.1) (Agen R p.1 p.2.1)
      ((U.repr u : F) * (bc.gen p.2.2.2 : F) ^ 6)‖ ≤
      qS * qI (Aideal R p.1 p.2.1).1 :=
    poissonAux_po_finiteFactor_norm_le R p.2.2.1 (Aideal R p.1 p.2.1) (Agen R p.1 p.2.1)
      (poissonAux_po_Agen_isGen R p.1 p.2.1)
      ((U.repr u : F) * (bc.gen p.2.2.2 : F) ^ 6)
  have hcpos : 0 < qC := by dsimp [qC]; exact poissonAux_po_ideal_norm_pos p.1.1 p.1.2.1.1
  have hnpos : 0 < qN := by dsimp [qN]; exact poissonAux_po_ideal_norm_pos p.2.1.1 p.2.1.2.1
  have hspos : 0 < qS := by dsimp [qS]; exact poissonAux_po_ideal_norm_pos p.2.2.1.1 p.2.2.1.2.1
  have hrpos : 0 < qR := by dsimp [qR]; exact poissonAux_po_ideal_norm_pos p.2.2.2.1 p.2.2.2.2.1
  have hAq : qI (Aideal R p.1 p.2.1).1 = qC * qN ^ 3 := by
    simp [qC, qN, Aideal, qI, R.exterior.mul_val, R.exterior.ofSqf_val,
      R.exterior.pow_val]
  have hcPow : ‖(qC : ℂ) ^ ((-1 / 2 : ℂ) - ξ)‖ =
      qC ^ (-1 / 2 - ξ.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hcpos]
    simp
  have hnPow : ‖(qN : ℂ) ^ ((-1 : ℂ) - 3 * ξ)‖ =
      qN ^ (-1 - 3 * ξ.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
    simp
  have hsPow : ‖(qS : ℂ) ^ (-w)‖ = qS ^ (-w.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hspos]
    simp
  have hrPow : ‖(qR : ℂ) ^ (-6 * z)‖ = qR ^ (-6 * z.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hrpos]
    simp
  have hnorm : ‖calFTerm R η U u ξ w z p‖ =
      ‖gamma D S A 2 p.1.1 (cgen R p.1)‖ *
        ‖ϑ.idealValue (Aideal R p.1 p.2.1).1‖ *
          ‖finiteFactor R p.2.2.1 (Aideal R p.1 p.2.1) (Agen R p.1 p.2.1)
            ((U.repr u : F) * (bc.gen p.2.2.2 : F) ^ 6)‖ *
              ‖(qC : ℂ) ^ ((-1 / 2 : ℂ) - ξ)‖ *
                  ‖(qN : ℂ) ^ ((-1 : ℂ) - 3 * ξ)‖ *
                  ‖(qS : ℂ) ^ (-w)‖ * ‖(qR : ℂ) ^ (-6 * z)‖ := by
    simp [calFTerm, qC, qN, qS, qR, norm_mul]
  have hFF' : ‖finiteFactor R p.2.2.1 (Aideal R p.1 p.2.1) (Agen R p.1 p.2.1)
      ((U.repr u : F) * (bc.gen p.2.2.2 : F) ^ 6)‖ ≤
      qS * (qC * qN ^ 3) := by
    calc
      _ ≤ qS * qI (Aideal R p.1 p.2.1).1 := hFF
      _ = qS * (qC * qN ^ 3) := by rw [hAq]
  have hmajor : ‖calFTerm R η U u ξ w z p‖ ≤
      qC ^ (1 / 2 : ℝ) * 1 * (qS * (qC * qN ^ 3)) *
        qC ^ ((-1 / 2 - 4 : ℝ)) * qN ^ ((-1 - 3 * 4 : ℝ)) *
          qS ^ (-4 : ℝ) * qR ^ (-12 : ℝ) := by
    calc
      _ = _ := hnorm
      _ ≤ _ := by
        rw [hcPow, hnPow, hsPow, hrPow, hξ, hw, hz]
        gcongr
        all_goals first
        | exact hFF'
        | exact poissonAux_po_qI_ext_ge_one (S := S) p.2.2.2
        | norm_num
  have hcGroup : qC ^ (1 / 2 : ℝ) * qC * qC ^ ((-1 / 2 - 4 : ℝ)) =
      qC ^ (-3 : ℝ) := by
    calc
      qC ^ (1 / 2 : ℝ) * qC * qC ^ ((-1 / 2 - 4 : ℝ)) =
          qC ^ ((1 / 2 : ℝ) + 1) * qC ^ ((-1 / 2 - 4 : ℝ)) := by
        rw [← Real.rpow_add_one hcpos.ne' (1 / 2 : ℝ)]
      _ = qC ^ ((1 / 2 : ℝ) + 1 + (-1 / 2 - 4)) := by rw [← Real.rpow_add hcpos]
      _ = qC ^ (-3 : ℝ) := by congr 1 <;> ring
  have hnGroup : qN ^ (3 : ℝ) * qN ^ ((-1 - 3 * 4 : ℝ)) = qN ^ (-10 : ℝ) := by
    rw [← Real.rpow_add hnpos]
    congr 1 <;> ring
  have hsGroup : qS * qS ^ (-4 : ℝ) = qS ^ (-3 : ℝ) := by
    calc
      qS * qS ^ (-4 : ℝ) = qS ^ ((0 : ℝ) + 1) * qS ^ (-4 : ℝ) := by
        rw [Real.rpow_add_one hspos.ne' 0, Real.rpow_zero]
        simp
      _ = qS ^ ((0 : ℝ) + 1 + (-4 : ℝ)) := by rw [← Real.rpow_add hspos]
      _ = qS ^ (-3 : ℝ) := by congr 1 <;> ring
  have hRegroup :
      qC ^ (1 / 2 : ℝ) * 1 * (qS * (qC * qN ^ 3)) *
        qC ^ ((-1 / 2 - 4 : ℝ)) * qN ^ ((-1 - 3 * 4 : ℝ)) *
          qS ^ (-4 : ℝ) * qR ^ (-12 : ℝ) =
      (qC ^ (1 / 2 : ℝ) * qC * qC ^ ((-1 / 2 - 4 : ℝ))) *
        (qN ^ (3 : ℝ) * qN ^ ((-1 - 3 * 4 : ℝ))) *
          (qS * qS ^ (-4 : ℝ)) * qR ^ (-12 : ℝ) := by
    rw [← Real.rpow_natCast qN 3]
    ring
  calc
    _ ≤ qC ^ (1 / 2 : ℝ) * 1 * (qS * (qC * qN ^ 3)) *
        qC ^ ((-1 / 2 - 4 : ℝ)) * qN ^ ((-1 - 3 * 4 : ℝ)) *
          qS ^ (-4 : ℝ) * qR ^ (-12 : ℝ) := hmajor
    _ = qC ^ (-3 : ℝ) * qN ^ (-10 : ℝ) * qS ^ (-3 : ℝ) * qR ^ (-12 : ℝ) := by
      rw [hRegroup, hcGroup, hnGroup, hsGroup]
    _ = qI p.1.1 ^ (-3 : ℝ) * qI p.2.1.1 ^ (-10 : ℝ) *
        qI p.2.2.1.1 ^ (-3 : ℝ) * qI p.2.2.2.1 ^ (-12 : ℝ) := by
      simp [qC, qN, qS, qR]

theorem poissonAux_po_real_summable_product {α β : Type*} (f : α → ℝ) (g : β → ℝ)
    (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) :
    Summable (fun p : α × β => f p.1 * g p.2) := by
  apply (summable_prod_of_nonneg (fun p : α × β => mul_nonneg (hf0 p.1) (hg0 p.2))).2
  constructor
  · intro x
    exact hg.mul_left (f x)
  · have hpoint : (fun x : α => ∑' y : β, f x * g y) =
        fun x => f x * ∑' y, g y := by
      funext x
      exact hg.tsum_mul_left (f x)
    rw [hpoint]
    exact hf.mul_right (∑' y, g y)

theorem poissonAux_po_real_summable_product4
    {α β γ δ : Type*} (f : α → ℝ) (g : β → ℝ) (h : γ → ℝ) (k : δ → ℝ)
    (hf : Summable f) (hg : Summable g) (hh : Summable h) (hk : Summable k)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hh0 : ∀ x, 0 ≤ h x) (hk0 : ∀ x, 0 ≤ k x) :
    Summable (fun p : α × β × γ × δ =>
      f p.1 * g p.2.1 * h p.2.2.1 * k p.2.2.2) := by
  have hhk := poissonAux_po_real_summable_product h k hh hk hh0 hk0
  have hghk := poissonAux_po_real_summable_product g (fun p : γ × δ => h p.1 * k p.2)
    hg hhk hg0 (fun p => mul_nonneg (hh0 p.1) (hk0 p.2))
  have hfghk := poissonAux_po_real_summable_product f
    (fun p : β × γ × δ => g p.1 * (h p.2.1 * k p.2.2))
    hf hghk hf0 (fun p => mul_nonneg (hg0 p.1)
      (mul_nonneg (hh0 p.2.1) (hk0 p.2.2)))
  refine hfghk.congr ?_
  intro p
  ring

theorem poissonAux_po_ext_ideal_rpow_summable (s : ℝ) (hs : 1 < s) :
    Summable (fun I : S.ExtIdeal => qI I.1 ^ (-s)) := by
  simpa [qI, idealNorm] using a2_bridge_COUNT_summable S s hs

theorem poissonAux_po_sqf_ideal_rpow_summable
    (R0 : ReflectionSetup D S H Bd A ϑ bc μ v0) (s : ℝ) (hs : 1 < s) :
    Summable (fun c : S.SqfExtIdeal => qI c.1 ^ (-s)) := by
  have hExt := poissonAux_po_ext_ideal_rpow_summable (S := S) s hs
  let e : S.SqfExtIdeal → S.ExtIdeal := R0.exterior.ofSqf
  have he : Function.Injective e := by
    intro c d h
    apply Subtype.ext
    have hval := congrArg Subtype.val h
    simpa [e, R0.exterior.ofSqf_val] using hval
  have h := hExt.comp_injective he
  change Summable (fun c : S.SqfExtIdeal => qI (e c).1 ^ (-s)) at h
  simpa [e, qI, R0.exterior.ofSqf_val] using h

def poissonAux_po_frequencyShell (k : ℕ) : Set U.U :=
  {u | ((2 ^ k : ℕ) : ℝ) ≤ U.q u ∧ U.q u < ((2 ^ (k + 1) : ℕ) : ℝ)}

theorem poissonAux_po_frequencyShell_partition : ∀ u : U.U, ∃! k : ℕ, u ∈ poissonAux_po_frequencyShell η U k := by
  intro u
  have hq := U.q_ge_one u
  let n : ℕ := Nat.floor (U.q u)
  have hn : n ≠ 0 := by
    intro hn
    have hfloorLt : U.q u < (n + 1 : ℕ) := by
      exact_mod_cast (Nat.lt_floor_add_one (U.q u))
    rw [hn] at hfloorLt
    norm_num at hfloorLt
    linarith [hq]
  let k : ℕ := Nat.log 2 n
  have hloNat : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn
  have hhiNat : n < 2 ^ (k + 1) := by
    simpa [k, Nat.succ_eq_add_one] using
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hlo : ((2 ^ k : ℕ) : ℝ) ≤ U.q u := by
    calc
      _ ≤ (n : ℝ) := by exact_mod_cast hloNat
      _ ≤ U.q u := Nat.floor_le (by linarith)
  have hfloorLt : U.q u < (n + 1 : ℕ) := by
    exact_mod_cast (Nat.lt_floor_add_one (U.q u))
  have hsuccNat : n + 1 ≤ 2 ^ (k + 1) := Nat.succ_le_iff.mpr hhiNat
  have hhi : U.q u < ((2 ^ (k + 1) : ℕ) : ℝ) := by
    exact hfloorLt.trans_le (by exact_mod_cast hsuccNat)
  refine ⟨k, ⟨hlo, hhi⟩, ?_⟩
  intro j hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · have hpow : 2 ^ (j + 1) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_iff.mpr hjk)
    have hpowR : ((2 ^ (j + 1) : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hpow
    linarith [hj.2, hlo]
  · have hpow : 2 ^ (k + 1) ≤ 2 ^ j :=
      Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_iff.mpr hkj)
    have hpowR : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hpow
    linarith [hj.1, hhi]


end PoissonSupplementary

end ArtinPrimitiveRoots.A2
