/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part62a
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomDSBlockA
open MeasureTheory Set
noncomputable section
namespace Distinct67.WPF.MD
def kfun (κ : List ℚ) (s r : ℝ) : ℝ := if s + r ≤ 1 / 2 then pe κ (s + r) else 0
theorem pe_affine (κ : List ℚ) (hκ : κ.length ≤ 2) (y : ℝ) :
    pe κ y = ((peval κ 0 : ℚ) : ℝ) + ((peval κ 1 - peval κ 0 : ℚ) : ℝ) * y := by
  match κ, hκ with
  | [], _ => simp [peval]
  | [a], _ => simp [peval, pe_cons]
  | [a, b], _ => simp [peval, pe_cons]; ring
theorem pe_simpI (κ : List ℚ) (E : ℕ) (s : ℝ) :
    pe (simpI κ E) s = 1 / ((E : ℝ) + 1) * ((peval κ 0 : ℝ) + ((peval κ 1 - peval κ 0 : ℚ) : ℝ) * s) *
      (1 / 2 - s) ^ (E + 1) + ((peval κ 1 - peval κ 0 : ℚ) : ℝ) / ((E : ℝ) + 2) * (1 / 2 - s) ^ (E + 2) := by
  simp only [simpI, pe_padd, pe_pscale, pe_pmul, pe_ppow, pe_cons, pe_nil]
  push_cast; ring
theorem kfun_bdd (κ : List ℚ) : ∃ M, 0 ≤ M ∧ ∀ s r, 0 ≤ s → 0 ≤ r → |kfun κ s r| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
    (pe_continuous κ).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun s r hs hr => ?_⟩
  unfold kfun; split_ifs with h
  · have := hM (s + r) ⟨by linarith, h⟩; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  · simp
theorem kfun_measurable (κ : List ℚ) (s : ℝ) : Measurable (kfun κ s) :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const) ((pe_continuous κ).measurable.comp (by fun_prop))
    measurable_const
theorem kfun_zero_of_gt (κ : List ℚ) {s r : ℝ} (h : 1 / 2 < s + r) : kfun κ s r = 0 := by
  unfold kfun; rw [if_neg (not_le.mpr h)]
theorem simpI_eq (κ : List ℚ) (hκ : κ.length ≤ 2) (E : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    ∫ r in Ici 0, r ^ E * kfun κ s r = pe (simpI κ E) s := by
  rw [setIntegral_Ici_eq_interval (R := 1 / 2 - s) (by linarith)
    (fun t ht => by rw [kfun_zero_of_gt κ (by linarith), mul_zero])]
  have e : ∫ r in (0:ℝ)..(1 / 2 - s), r ^ E * kfun κ s r =
      ∫ r in (0:ℝ)..(1 / 2 - s), ((((peval κ 0 : ℚ) : ℝ) + ((peval κ 1 - peval κ 0 : ℚ) : ℝ) * s) * r ^ E +
        ((peval κ 1 - peval κ 0 : ℚ) : ℝ) * r ^ (E + 1)) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (by linarith)] at hr
    simp only [kfun, if_pos (show s + r ≤ 1 / 2 by linarith [hr.2]), pe_affine κ hκ]
    ring
  rw [e, intervalIntegral.integral_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, pe_simpI]
  · generalize ((peval κ 0 : ℚ) : ℝ) = A
    generalize ((peval κ 1 - peval κ 0 : ℚ) : ℝ) = B
    push_cast
    have h1 : ((E : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((E : ℝ) + 1 + 1) ≠ 0 := by positivity
    simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
    field_simp
    ring
  · exact ((continuous_pow E).const_mul _).intervalIntegrable _ _
  · exact ((continuous_pow (E + 1)).const_mul _).intervalIntegrable _ _
def kphi (κ : List ℚ) (s : ℝ) (e : ℕ) (r : ℝ) : ℝ := if 0 ≤ r then r ^ e * kfun κ s r else 0
theorem kphi_meas (κ : List ℚ) (s : ℝ) (e : ℕ) : Measurable (kphi κ s e) :=
  Measurable.ite measurableSet_Ici ((measurable_id.pow_const e).mul (kfun_measurable κ s)) measurable_const
theorem kphi_bdd (κ : List ℚ) {s : ℝ} (hs : 0 ≤ s) (e : ℕ) : ∃ C, ∀ y, |kphi κ s e y| ≤ C := by
  obtain ⟨M, hM0, hM⟩ := kfun_bdd κ
  refine ⟨M, fun y => ?_⟩
  unfold kphi; split_ifs with hy
  · by_cases h : s + y ≤ 1 / 2
    · rw [abs_mul, abs_of_nonneg (pow_nonneg hy _)]
      have : y ^ e ≤ 1 := pow_le_one₀ hy (by linarith)
      calc y ^ e * |kfun κ s y| ≤ 1 * M := mul_le_mul this (hM s y hs hy) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    · rw [kfun_zero_of_gt κ (not_le.mp h)]; simp [hM0]
  · simp [hM0]
theorem kphi_supp (κ : List ℚ) {s : ℝ} (hs : 0 ≤ s) (e : ℕ) : ∀ y, 1 / 2 < y → kphi κ s e y = 0 := by
  intro y hy
  unfold kphi
  rw [if_pos (by linarith), kfun_zero_of_gt κ (by linarith), mul_zero]
theorem sum_Ici_nonneg {m : ℕ} {z : Fin m → ℝ} (hz : z ∈ Ici (0 : Fin m → ℝ)) : 0 ≤ ∑ i, z i :=
  Finset.sum_nonneg fun i _ => (mem_Ici_iff z).mp hz i
theorem dir_pow (κ : List ℚ) (d e : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ z in Ici (0 : Fin (d + 1) → ℝ), kfun κ s (∑ i, z i) * (∑ i, z i) ^ e =
      1 / (d.factorial : ℝ) * ∫ r in Ici 0, r ^ (d + e) * kfun κ s r := by
  have h := Raw.dirichlet_sum d (fun _ => 0) (kphi κ s e) (kphi_meas κ s e) (kphi_bdd κ hs e)
    ⟨1 / 2, kphi_supp κ hs e⟩
  simp only [pow_zero, Finset.prod_const_one, one_mul, Nat.factorial_zero, Nat.cast_one,
    Finset.sum_const_zero, zero_add] at h
  rw [setIntegral_congr_fun measurableSet_Ici (g := fun z => kphi κ s e (∑ i, z i)) (fun z hz => by
    simp only [kphi, if_pos (sum_Ici_nonneg hz)]; ring), h,
    setIntegral_congr_fun measurableSet_Ici (f := fun y => y ^ d * kphi κ s e y)
      (g := fun r => r ^ (d + e) * kfun κ s r) (fun y hy => by
        simp only [kphi, if_pos (show (0:ℝ) ≤ y from hy), pow_add]; ring)]
  try ring
theorem dir_sq (κ : List ℚ) (d : ℕ) (i : Fin (d + 1)) {s : ℝ} (hs : 0 ≤ s) :
    ∫ z in Ici (0 : Fin (d + 1) → ℝ), kfun κ s (∑ j, z j) * z i ^ 2 =
      2 / ((d + 2).factorial : ℝ) * ∫ r in Ici 0, r ^ (d + 2) * kfun κ s r := by
  have h := Raw.dirichlet_sum d (Pi.single i 2) (kphi κ s 0) (kphi_meas κ s 0) (kphi_bdd κ hs 0)
    ⟨1 / 2, kphi_supp κ hs 0⟩
  have hp : ∀ z : Fin (d + 1) → ℝ, ∏ j, z j ^ (Pi.single i 2 : Fin (d + 1) → ℕ) j = z i ^ 2 := by
    intro z
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero]) (by simp)]
    simp
  have hf : ∏ j, (((Pi.single i 2 : Fin (d + 1) → ℕ) j).factorial : ℝ) = 2 := by
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (by simp)]
    simp
  have hs2 : ∑ j, (Pi.single i 2 : Fin (d + 1) → ℕ) j = 2 := by
    rw [Finset.sum_eq_single i (fun j _ hj => Pi.single_eq_of_ne hj _) (by simp)]; simp
  simp only [hp, hf, hs2] at h
  rw [setIntegral_congr_fun measurableSet_Ici (g := fun z => z i ^ 2 * kphi κ s 0 (∑ j, z j)) (fun z hz => by
    simp only [kphi, if_pos (sum_Ici_nonneg hz), pow_zero, one_mul]; ring), h,
    setIntegral_congr_fun measurableSet_Ici (f := fun y => y ^ (2 + d) * kphi κ s 0 y)
      (g := fun r => r ^ (d + 2) * kfun κ s r) (fun y hy => by
        simp only [kphi, if_pos (show (0:ℝ) ≤ y from hy), pow_zero, one_mul]; rw [add_comm 2 d])]
  rw [add_comm 2 d]
theorem wS_zero {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) : wS S 0 x = 1 := by simp [wS]
theorem wS_one {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    wS S 1 x = 1 / 2 - ∑ i ∈ Sᶜ, x i + (∑ i ∈ Sᶜ, x i) ^ 2 / 2 - ∑ i ∈ Sᶜ, x i ^ 2 := by simp [wS]
theorem wS_two {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) : wS S 2 x = ∑ i ∈ Sᶜ, x i := by simp [wS]
def Psi (κ : List ℚ) (m w : ℕ) (s : ℝ) : ℝ :=
  ∫ z in Ici (0 : Fin m → ℝ), kfun κ s (∑ i, z i) * wS (∅ : Finset (Fin m)) w z
theorem intOn_kfun_mul {m : ℕ} (κ : List ℚ) {s : ℝ} (hs : 0 ≤ s) {g : (Fin m → ℝ) → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ z ∈ Ici (0 : Fin m → ℝ), ∑ i, z i ≤ 1 / 2 → |g z| ≤ B) :
    IntegrableOn (fun z => kfun κ s (∑ i, z i) * g z) (Ici 0) := by
  obtain ⟨M, hM0, hM⟩ := kfun_bdd κ
  refine intOn_Ici_box (C := M * |B|) (R := 1 / 2) (((kfun_measurable κ s).comp (by fun_prop)).mul hg)
    (fun z hz => ?_) (fun z hz hne i => ?_)
  · by_cases h : s + ∑ i, z i ≤ 1 / 2
    · rw [abs_mul]
      exact mul_le_mul (hM s _ hs (sum_Ici_nonneg hz)) ((hB z hz (by linarith)).trans (le_abs_self B))
        (abs_nonneg _) hM0
    · rw [kfun_zero_of_gt κ (not_le.mp h)]; simp; positivity
  · have h : s + ∑ i, z i ≤ 1 / 2 := by
      by_contra h; exact hne (by rw [kfun_zero_of_gt κ (not_le.mp h), zero_mul])
    have h0 := (mem_Ici_iff z).mp hz
    have : z i ≤ ∑ j, z j := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
    linarith
theorem Psi_eq (κ : List ℚ) (hκ : κ.length ≤ 2) (m w : ℕ) (hw : w < 3) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    Psi κ m w s = pe (simpPsi κ m w) s := by
  cases m with
  | zero =>
    rw [Psi, setIntegral_Ici_fin0]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, kfun, if_pos hs1]
    rw [show (∅ : Finset (Fin 0)) = Finset.univ from Subsingleton.elim _ _, wS_univ w hw]
    show _ = pe (pscale (w0 w) κ) s
    rw [pe_pscale]; ring
  | succ d =>
    have hZ : ∀ z : Fin (d + 1) → ℝ, ∑ i ∈ (∅ : Finset (Fin (d + 1)))ᶜ, z i = ∑ i, z i := by
      intro z; rw [Finset.compl_empty]
    have hQ : ∀ z : Fin (d + 1) → ℝ, ∑ i ∈ (∅ : Finset (Fin (d + 1)))ᶜ, z i ^ 2 = ∑ i, z i ^ 2 := by
      intro z; rw [Finset.compl_empty]
    have hI : ∀ e, ∫ z in Ici (0 : Fin (d + 1) → ℝ), kfun κ s (∑ i, z i) * (∑ i, z i) ^ e =
        1 / (d.factorial : ℝ) * pe (simpI κ (d + e)) s := fun e => by rw [dir_pow κ d e hs0, simpI_eq κ hκ _ hs0 hs1]
    have hInt : ∀ e, IntegrableOn (fun z : Fin (d + 1) → ℝ => kfun κ s (∑ i, z i) * (∑ i, z i) ^ e) (Ici 0) :=
      fun e => intOn_kfun_mul κ hs0 (by fun_prop) (B := 1) fun z hz h => by
        rw [abs_of_nonneg (pow_nonneg (sum_Ici_nonneg hz) _)]
        exact pow_le_one₀ (sum_Ici_nonneg hz) (by linarith)
    have hIntQ : ∀ i : Fin (d + 1), IntegrableOn (fun z : Fin (d + 1) → ℝ => kfun κ s (∑ j, z j) * z i ^ 2) (Ici 0) :=
      fun i => intOn_kfun_mul κ hs0 (by fun_prop) (B := 1) fun z hz h => by
        have h0 := (mem_Ici_iff z).mp hz
        have : z i ≤ ∑ j, z j := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
        rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [h0 i]
    have hc : ((((Nat.factorial d : ℕ) : ℚ))⁻¹ : ℚ) = 1 / (d.factorial : ℚ) := by ring
    interval_cases w
    ·
      rw [Psi]
      simp only [wS_zero, mul_one]
      have := hI 0; simp only [pow_zero, mul_one, add_zero] at this
      rw [this]
      show _ = pe (pscale (1 / ((Nat.factorial d : ℕ) : ℚ)) (simpI κ d)) s
      rw [pe_pscale]; push_cast; ring
    ·
      rw [Psi]
      have e : (fun z : Fin (d + 1) → ℝ => kfun κ s (∑ i, z i) * wS (∅ : Finset (Fin (d + 1))) 1 z) =
          fun z => (1 / 2 * (kfun κ s (∑ i, z i) * (∑ i, z i) ^ 0) - kfun κ s (∑ i, z i) * (∑ i, z i) ^ 1 +
            1 / 2 * (kfun κ s (∑ i, z i) * (∑ i, z i) ^ 2)) - ∑ i, kfun κ s (∑ j, z j) * z i ^ 2 := by
        funext z
        rw [wS_one, hZ, hQ, ← Finset.mul_sum]
        ring
      rw [e, integral_sub, integral_add, integral_sub, integral_const_mul, integral_const_mul,
        integral_finsetSum _ (fun i _ => hIntQ i), hI 0, hI 1, hI 2]
      · simp only [dir_sq κ d _ hs0, simpI_eq κ hκ _ hs0 hs1, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        show _ = pe (padd (pscale (1 / ((Nat.factorial d : ℕ) : ℚ)) (padd (padd (pscale (1 / 2) (simpI κ d))
          (pscale (-1) (simpI κ (d + 1)))) (pscale (1 / 2) (simpI κ (d + 2)))))
          (pscale (-(2 * ((d : ℚ) + 1)) / ((Nat.factorial (d + 2) : ℕ) : ℚ)) (simpI κ (d + 2)))) s
        simp only [pe_padd, pe_pscale, add_zero]
        push_cast; ring
      · exact (hInt 0).const_mul _
      · exact hInt 1
      · exact ((hInt 0).const_mul _).sub (hInt 1)
      · exact (hInt 2).const_mul _
      · exact (((hInt 0).const_mul _).sub (hInt 1)).add ((hInt 2).const_mul _)
      · exact integrable_finsetSum _ fun i _ => hIntQ i
    ·
      rw [Psi]
      simp only [wS_two, hZ]
      have := hI 1; simp only [pow_one] at this
      rw [this]
      show _ = pe (pscale (1 / ((Nat.factorial d : ℕ) : ℚ)) (simpI κ (d + 1))) s
      rw [pe_pscale]; push_cast; ring
theorem Psi_zero_of_gt (κ : List ℚ) (m w : ℕ) {s : ℝ} (hs : 1 / 2 < s) : Psi κ m w s = 0 := by
  rw [Psi]
  refine integral_eq_zero_of_ae ((ae_restrict_iff' measurableSet_Ici).mpr (Filter.Eventually.of_forall fun z hz => ?_))
  show kfun κ s (∑ i, z i) * wS ∅ w z = 0
  rw [kfun_zero_of_gt κ (by linarith [sum_Ici_nonneg hz]), zero_mul]
end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSBlockA
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
