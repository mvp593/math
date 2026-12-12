/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part62e
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomDSLetters
open MeasureTheory Set
noncomputable section
namespace Distinct67.WPF.MD
open Raw
theorem one_eq_single : (1 : Kern) = Kern.single 0 (fun _ => 1) := by
  ext r u
  rw [Kern.one_f]
  simp only [Kern.single]
  by_cases h : r = 0
  · rw [if_pos h, dif_pos h]
  · rw [if_neg h, dif_neg h]
theorem letterOK_E : LetterOK LD.E (fun _ : Fin 0 → ℝ => (1 : ℝ)) where
  deg := rfl
  block := blockOK_E
  meas := measurable_const
  bdd := ⟨1, fun _ => by simp⟩
  supp := fun x _ => ⟨fun i => Fin.elim0 i, by simp [Finset.univ_eq_empty]⟩
theorem letterOK_half (p : List ℚ) (σ : ℝ → ℝ) (hσ : ∀ t, σ t = pe p t) :
    LetterOK (LD.J [(1 / 2, p)]) (fun u : Fin 1 → ℝ => onHalf σ (u 0)) where
  deg := rfl
  block := by
    refine blockOK_J [(1 / 2, p)] (fun x hx => ?_) (fun x hx => ?_) (onHalf σ) (fun t ht => ?_)
    · rw [List.mem_singleton] at hx; rw [hx]; norm_num
    · rw [List.mem_singleton] at hx; rw [hx]; norm_num
    · simp only [pf_cons, pf_nil, add_zero, pc, onHalf, hσ]
      by_cases h : t ≤ 1 / 2
      · rw [if_pos ⟨ht, h⟩, if_pos ⟨ht.le, by norm_num; linarith⟩]
      · rw [if_neg (fun h' => h h'.2), if_neg (fun h' => h (by norm_num at h'; linarith [h'.2]))]
  meas := by
    have : Measurable (onHalf σ) := by
      unfold onHalf
      refine Measurable.ite (measurableSet_Ioi.inter measurableSet_Iic) ?_ measurable_const
      rw [show σ = pe p from funext hσ]; exact (pe_continuous p).measurable
    exact this.comp (measurable_pi_apply 0)
  bdd := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
      (pe_continuous p).continuousOn
    refine ⟨max M 0, fun u => ?_⟩
    simp only [onHalf]
    split_ifs with h
    · have := hM (u 0) ⟨h.1.le, h.2⟩; rw [Real.norm_eq_abs, ← hσ] at this; exact this.trans (le_max_left _ _)
    · simp
  supp := by
    intro u hu
    simp only [onHalf] at hu
    split_ifs at hu with h
    · refine ⟨fun i => ?_, ?_⟩
      · rw [Subsingleton.elim i 0]; exact h.1.le
      · simp only [Fin.sum_univ_one]; linarith [h.2]
    · exact absurd rfl hu
theorem letterOK_simplex (d : ℕ) (κ : List ℚ) (hκ : κ.length ≤ 2) (K : (Fin d → ℝ) → ℝ)
    (hK : ∀ u, K u = pe κ (∑ i, u i)) : LetterOK (LD.A d κ) (onSimplex K) := by
  have e : onSimplex K = simF κ := by
    funext u; simp only [onSimplex, simF, hK]
  rw [e]
  refine ⟨rfl, blockOK_A κ hκ d, simF_measurable κ d, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
      (pe_continuous κ).continuousOn
    refine ⟨max M 0, fun u => ?_⟩
    simp only [simF]
    split_ifs with h
    · have := hM (∑ i, u i) ⟨Finset.sum_nonneg fun i _ => h.1 i, h.2⟩
      rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
    · simp
  · intro u hu
    simp only [simF] at hu
    split_ifs at hu with h
    · exact ⟨h.1, by linarith [h.2]⟩
    · exact absurd rfl hu
theorem letter_ok (i : ℕ) (hi : i < 8) :
    ∃ n, ∃ F : (Fin n → ℝ) → ℝ, (letterOf i).kern = Kern.single n F ∧ LetterOK (ldOf kq i) F := by
  interval_cases i
  · exact ⟨1, _, rfl, letterOK_half [1] _ fun t => by simp [pe_cons]⟩
  · exact ⟨1, _, rfl, letterOK_half [0, 1] _ fun t => by simp [pe_cons]⟩
  · exact ⟨1, _, rfl, letterOK_half [1, 2 / 3, -4 / 3] _ fun t => by simp [pe_cons]; ring⟩
  · exact ⟨1, _, rfl, letterOK_half [0, 0, 0, 1] _ fun t => by simp [pe_cons]; ring⟩
  · exact ⟨2, _, rfl, letterOK_simplex 2 [1] (by norm_num) _ fun u => by simp [pe_cons]⟩
  · exact ⟨3, _, rfl, letterOK_simplex 3 [1] (by norm_num) _ fun u => by simp [pe_cons]⟩
  · exact ⟨2, _, rfl, letterOK_simplex 2 [0, 1 / 2] (by norm_num) _ fun u => by
      simp [pe_cons, Fin.sum_univ_two]; ring⟩
  · exact ⟨3, _, rfl, letterOK_simplex 3 [0, 1 / 3] (by norm_num) _ fun u => by
      simp [pe_cons, Fin.sum_univ_three]; ring⟩
end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSLetters
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
