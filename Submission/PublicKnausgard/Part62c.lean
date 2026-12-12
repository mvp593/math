/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part62b
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomDSBlockA2
open MeasureTheory Set
noncomputable section
namespace Distinct67.WPF.MD
def simF (κ : List ℚ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 / 2 then pe κ (∑ i, x i) else 0
theorem simF_perm (κ : List ℚ) {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n → ℝ) :
    simF κ (fun i => u (π i)) = simF κ u := by
  have h1 : ∑ i, u (π i) = ∑ i, u i := Equiv.sum_comp π u
  have h2 : (∀ i, 0 ≤ u (π i)) ↔ ∀ i, 0 ≤ u i :=
    ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩
  simp only [simF, h1, h2]
theorem simF_measurable (κ : List ℚ) (n : ℕ) : Measurable (simF κ (n := n)) := by
  have hs : MeasurableSet {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 / 2} := by
    have : {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 / 2} =
        (⋂ i, {x : Fin n → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i ≤ 1 / 2} := by
      ext x; simp
    rw [this]
    exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (by fun_prop) measurable_const)
  exact Measurable.ite hs ((pe_continuous κ).measurable.comp (by fun_prop)) measurable_const
theorem sum_perm_set {n : ℕ} {S T : Finset (Fin n)} {π : Equiv.Perm (Fin n)} (hπ : ∀ i, π i ∈ T ↔ i ∈ S)
    (g : Fin n → ℝ) : ∑ i ∈ T, g (π.symm i) = ∑ j ∈ S, g j :=
  Finset.sum_equiv π.symm (fun i => by rw [← hπ (π.symm i)]; simp) (fun _ _ => rfl)
theorem sum_perm_compl {n : ℕ} {S T : Finset (Fin n)} {π : Equiv.Perm (Fin n)} (hπ : ∀ i, π i ∈ T ↔ i ∈ S)
    (g : Fin n → ℝ) : ∑ i ∈ Tᶜ, g (π.symm i) = ∑ j ∈ Sᶜ, g j :=
  Finset.sum_equiv π.symm (fun i => by simp only [Finset.mem_compl]; rw [← hπ (π.symm i)]; simp)
    (fun _ _ => rfl)
theorem lam_congr_card {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (hF : ∀ (π : Equiv.Perm (Fin n)) (u : Fin n → ℝ), F (fun i => u (π i)) = F u) (S T : Finset (Fin n))
    (h : S.card = T.card) (w : ℕ) (φ : ℝ → ℝ) : Lam F S w φ = Lam F T w φ := by
  obtain ⟨π, hπ⟩ := exists_perm_of_card_eq S T h
  unfold Lam
  rw [← setIntegral_Ici_perm (fun x => F x * wS T w x * φ (∑ i ∈ T, x i)) π.symm]
  congr 1; funext u
  simp only
  rw [hF, sum_perm_set hπ u]
  congr 2
  unfold wS
  rw [sum_perm_compl hπ u, sum_perm_compl hπ (fun i => u i ^ 2)]
def Tk (k m : ℕ) : Finset (Fin (k + m)) := Finset.univ.filter fun i => (i : ℕ) < k
theorem sum_Tk (k m : ℕ) (g : Fin (k + m) → ℝ) : ∑ i ∈ Tk k m, g i = ∑ j : Fin k, g (Fin.castAdd m j) := by
  rw [Tk, Finset.sum_filter, Fin.sum_univ_add]
  simp
theorem sum_Tk_compl (k m : ℕ) (g : Fin (k + m) → ℝ) :
    ∑ i ∈ (Tk k m)ᶜ, g i = ∑ j : Fin m, g (Fin.natAdd k j) := by
  rw [Tk, Finset.compl_filter, Finset.sum_filter, Fin.sum_univ_add]
  simp
theorem card_Tk (k m : ℕ) : (Tk k m).card = k := by
  have := sum_Tk k m (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this
theorem sum_append {k m : ℕ} (y : Fin k → ℝ) (z : Fin m → ℝ) : ∑ i, Fin.append y z i = ∑ i, y i + ∑ j, z j := by
  rw [Fin.sum_univ_add]; simp
theorem lam_Tk (κ : List ℚ) (hκ : κ.length ≤ 2) (k m w : ℕ) (hw : w < 3) (φ : ℝ → ℝ) (hφ : Adm φ) :
    Lam (simF κ) (Tk k m) w φ = bval (bdata (LD.A (k + m) κ) k w) φ := by
  obtain ⟨Cφ, hCφ⟩ := hφ.bdd
  obtain ⟨Mκ, hMκ⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
    (pe_continuous κ).continuousOn
  have hInt : IntegrableOn (fun x => simF κ x * wS (Tk k m) w x * φ (∑ i ∈ Tk k m, x i)) (Ici 0) := by
    refine intOn_Ici_box (C := |Mκ| * 4 * |Cφ|) (R := 1 / 2)
      (((simF_measurable κ _).mul (wS_measurable _ w)).mul (hφ.meas.comp (by fun_prop))) (fun x hx => ?_)
      (fun x hx hne i => ?_)
    · by_cases h : (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 / 2
      · rw [simF, if_pos h, abs_mul, abs_mul]
        have h1 := hMκ (∑ i, x i) ⟨sum_Ici_nonneg hx, h.2⟩; rw [Real.norm_eq_abs] at h1
        have h2 := wS_abs_le (Tk k m) w hx (by linarith [h.2])
        have h3 := hCφ _ (sum_nonneg_of_Ici hx (Tk k m))
        have := mul_le_mul (mul_le_mul (h1.trans (le_abs_self _)) h2 (abs_nonneg _) (abs_nonneg _))
          (h3.trans (le_abs_self _)) (abs_nonneg _) (by positivity)
        exact this
      · rw [simF, if_neg h]; simp; positivity
    · have h : (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 / 2 := by
        by_contra h; exact hne (by rw [simF, if_neg h]; ring)
      have : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)
      linarith [h.2]
  rw [Lam, setIntegral_Ici_append _ hInt]
  have hin : ∀ y ∈ Ici (0 : Fin k → ℝ), ∫ z in Ici (0 : Fin m → ℝ),
      simF κ (Fin.append y z) * wS (Tk k m) w (Fin.append y z) * φ (∑ i ∈ Tk k m, Fin.append y z i) =
      φ (∑ i, y i) * Psi κ m w (∑ i, y i) := by
    intro y hy
    rw [Psi, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun z hz => ?_
    have hyz := (append_mem_Ici y z).mpr ⟨hy, hz⟩
    have hpos : ∀ i, 0 ≤ Fin.append y z i := (mem_Ici_iff _).mp hyz
    show simF κ (Fin.append y z) * wS (Tk k m) w (Fin.append y z) * φ (∑ i ∈ Tk k m, Fin.append y z i) = φ (∑ i, y i) * (kfun κ (∑ i, y i) (∑ i, z i) * wS ∅ w z)
    rw [sum_Tk, show (fun j => Fin.append y z (Fin.castAdd m j)) = y from funext fun j => Fin.append_left y z j]
    have hw' : wS (Tk k m) w (Fin.append y z) = wS (∅ : Finset (Fin m)) w z := by
      unfold wS
      rw [sum_Tk_compl, sum_Tk_compl k m (fun i => Fin.append y z i ^ 2), Finset.compl_empty]
      simp [Fin.append_right]
    have hF : simF κ (Fin.append y z) = kfun κ (∑ i, y i) (∑ i, z i) := by
      unfold simF kfun
      rw [sum_append]
      by_cases h : ∑ i, y i + ∑ i, z i ≤ 1 / 2
      · rw [if_pos ⟨hpos, h⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.2), if_neg h]
    rw [hw', hF]; ring
  rw [setIntegral_congr_fun measurableSet_Ici hin]
  have hPsi : ∀ s, 0 ≤ s → Psi κ m w s = if s ≤ 1 / 2 then pe (simpPsi κ m w) s else 0 := by
    intro s hs
    split_ifs with h
    · exact Psi_eq κ hκ m w hw hs h
    · exact Psi_zero_of_gt κ m w (not_le.mp h)
  cases k with
  | zero =>
    rw [setIntegral_Ici_fin0]
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hPsi 0 le_rfl, if_pos (by norm_num)]
    show _ = ((peval (simpPsi κ (0 + m) w) 0 : ℚ) : ℝ) * φ 0
    rw [Nat.zero_add, peval_cast]; push_cast; ring
  | succ k' =>
    obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
      (pe_continuous (simpPsi κ m w)).continuousOn
    set G : ℝ → ℝ := fun s => if 0 ≤ s then φ s * (if s ≤ 1 / 2 then pe (simpPsi κ m w) s else 0) else 0 with hG
    have hGm : Measurable G :=
      Measurable.ite measurableSet_Ici (hφ.meas.mul (Measurable.ite measurableSet_Iic
        (pe_continuous _).measurable measurable_const)) measurable_const
    have hGb : ∃ C, ∀ y, |G y| ≤ C := by
      refine ⟨|Cφ| * |Mp|, fun y => ?_⟩
      simp only [hG]
      split_ifs with h1 h2
      · rw [abs_mul]
        have := hMp y ⟨h1, h2⟩; rw [Real.norm_eq_abs] at this
        exact mul_le_mul ((hCφ y h1).trans (le_abs_self _)) (this.trans (le_abs_self _)) (abs_nonneg _)
          (abs_nonneg _)
      · simp; positivity
      · simp; positivity
    have hGs : ∃ R, ∀ y, R < y → G y = 0 := ⟨1 / 2, fun y hy => by
      simp only [hG]; rw [if_pos (by linarith), if_neg (not_le.mpr hy), mul_zero]⟩
    have hD := Raw.dirichlet_sum k' (fun _ => 0) G hGm hGb hGs
    simp only [pow_zero, Finset.prod_const_one, one_mul, Nat.factorial_zero, Nat.cast_one,
      Finset.sum_const_zero, zero_add] at hD
    rw [setIntegral_congr_fun measurableSet_Ici (g := fun y => G (∑ i, y i)) (fun y hy => by
      simp only [hG, if_pos (sum_Ici_nonneg hy)]; rw [hPsi _ (sum_Ici_nonneg hy)]), hD]
    show _ = ((1 : ℚ) : ℝ) * ∫ t in Ici 0, pf [(1 / 2, pmul (pmono k' (1 / ((Nat.factorial k' : ℕ) : ℚ)))
      (simpPsi κ (k' + 1 + m - (k' + 1)) w))] t * φ t
    rw [show k' + 1 + m - (k' + 1) = m by omega, Rat.cast_one, one_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun s hs => ?_
    have hs0 : (0:ℝ) ≤ s := hs
    simp only [hG, if_pos hs0, pf_cons, pf_nil, add_zero, pc]
    by_cases h : s ≤ 1 / 2
    · rw [if_pos h, if_pos ⟨hs0, by push_cast; linarith⟩, pe_pmul, pe_pmono]
      push_cast; ring
    · rw [if_neg h, if_neg (fun h' => h (by push_cast at h'; linarith [h'.2])), hφ.supp s (not_le.mp h)]
      ring
theorem blockOK_A (κ : List ℚ) (hκ : κ.length ≤ 2) (n : ℕ) : BlockOK (LD.A n κ) (simF κ (n := n)) := by
  refine ⟨fun S w hw φ hφ => ?_, fun k w s ρ h => ?_, fun k w s r1 r2 h => by cases k <;> simp [bdata] at h⟩
  · have hk : S.card ≤ n := by simpa using Finset.card_le_univ S
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    set k := S.card with hkdef
    have key : ∀ (n' : ℕ) (hn : n' = k + m) (S' : Finset (Fin n')), S'.card = k →
        Lam (simF κ) S' w φ = bval (bdata (LD.A n' κ) k w) φ := by
      intro n' hn S' hS'
      subst hn
      rw [lam_congr_card (simF κ) (simF_perm κ) S' (Tk k m) (by rw [hS', card_Tk]), lam_Tk κ hκ k m w hw φ hφ]
    exact key n hm S rfl
  · cases k with
    | zero => simp [bdata] at h
    | succ k =>
      simp only [bdata, BD.r.injEq] at h
      rw [← h.2]
      intro x hx
      rw [List.mem_singleton] at hx
      rw [hx]; norm_num
end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSBlockA2
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
