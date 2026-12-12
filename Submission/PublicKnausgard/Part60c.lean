/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part60b
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomAS6
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MA
open Distinct67 Distinct67.WPF Distinct67.WPF.Raw Distinct67.WPF.B16
def AD : Mom.AData := ⟨Mom.fw, Mom.tps, Mom.kers, Mom.tblI, Mom.tblJ⟩
theorem fw_ok : FwOK Mom.fw := by
  have h1 : Mom.fw.length = 33 := by decide +kernel
  have h2 : ∀ m, m < 33 → Mom.fw.getD m 0 * (m.factorial : ℤ) = (Nat.factorial 32 : ℤ) := by decide +kernel
  refine ⟨h1, fun m hm => ?_⟩
  exact_mod_cast h2 m hm
theorem jfun_BM (c : ℕ) : BM (jfun c) := by
  have hreg := letterOf_regular c
  cases h : letterOf c with
  | J σ len =>
    have hj : jfun c = σ := by simp only [jfun, h]
    rw [h] at hreg
    obtain ⟨-, -, hF, -⟩ := hreg
    rw [hj]
    refine ⟨?_, ?_⟩
    · have e : σ = (fun u : Fin 1 → ℝ => σ (u 0)) ∘ (fun x => fun _ => x) := rfl
      rw [e]
      exact hF.meas.comp (Measurable.of_eval fun _ => measurable_id)
    · obtain ⟨C, hC⟩ := hF.bdd
      exact ⟨C, fun x => hC (fun _ => x)⟩
  | A d K len =>
    have hj : jfun c = fun _ => 0 := by simp only [jfun, h]
    rw [hj]
    exact ⟨measurable_const, 0, fun x => by simp⟩
theorem jfun_supp (c : ℕ) (x : ℝ) (hx : jfun c x ≠ 0) : 0 ≤ x ∧ x ≤ 1 := by
  have hreg := letterOf_regular c
  cases h : letterOf c with
  | J σ len =>
    have hj : jfun c = σ := by simp only [jfun, h]
    rw [h] at hreg
    obtain ⟨-, hl, -, hs⟩ := hreg
    rw [hj] at hx
    exact ⟨(hs x hx).1, (hs x hx).2.trans hl⟩
  | A d K len =>
    have hj : jfun c = fun _ => 0 := by simp only [jfun, h]
    rw [hj] at hx
    exact absurd rfl hx
theorem evalP_toPoly (p : List ℤ) (t : ℝ) : MJ.evalP p t = (toPoly p).eval t := by
  induction p with
  | nil => simp [MJ.evalP_nil]
  | cons a p ih => rw [MJ.evalP_cons, ih, toPoly_cons]; simp
def JLq (c : ℕ) : Prop := JL c ∨ c = 27
theorem jfun_tp' (c : ℕ) (hc : JLq c) (u : ℝ) (h0 : 0 < u) (h1 : u ≤ 1 / 2) :
    jfun c u = (pfScale c : ℝ) * tpEval (Mom.tps.getD (pfIdx c) []) (20 * u) := by
  rcases hc with hc | rfl
  · exact jfun_tp c hc u h0 h1
  · rw [MJ.jfun_pv (i := 27) ⟨Or.inr (by norm_num), by norm_num⟩ h0]
    rw [show pfIdx 27 = 23 from rfl, show Mom.pfs.getD 23 [] = [(20, MJ.kL)] by decide +kernel,
      show Mom.tps.getD 23 [] = [(0, MJ.kL)] by decide +kernel]
    simp only [MJ.pv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Set.indicator_apply,
      Set.mem_Iic, tpEval_cons, tpEval_nil]
    rw [if_pos (by push_cast; linarith), if_pos (by push_cast; linarith), evalP_toPoly]
    simp
theorem JLq_J (c : ℕ) (hc : JLq c) : (c < 4 ∨ 8 ≤ c) ∧ c < 28 := by
  rcases hc with (h | ⟨h1, h2⟩) | rfl <;> omega
theorem wkern_single (a : ℕ) : wkern [a] = (letterOf a).kern := by
  rw [wkern_cons, wkern_nil, mul_one]
theorem wkern_pair (f a : ℕ) (hf : f < 4) : wkern [f, a] = jk (jfun f) * (letterOf a).kern := by
  rw [wkern_cons, wkern_single, letterOf_kern_J (by omega)]
theorem wkern_C (C : List ℕ) (hC : ∀ c ∈ C, JLq c) : wkern C = jprod (C.map jfun) := by
  refine wkern_J ?_
  unfold isJ
  rw [List.all_eq_true]
  intro c hc
  have := JLq_J c (hC c hc)
  simp only [decide_eq_true_eq]
  omega
theorem hg2 (c₁ c₂ : ℕ) (h₁ : JLq c₁) (h₂ : JLq c₂) :
    ∀ (i : Fin 2) (u : ℝ), 0 < u → u ≤ 1 / 2 → (![jfun c₁, jfun c₂] : Fin 2 → ℝ → ℝ) i u =
      (![(pfScale c₁ : ℝ), pfScale c₂] : Fin 2 → ℝ) i *
        tpEval (Mom.tps.getD ([pfIdx c₁, pfIdx c₂].getD i 0) []) (20 * u) := by
  intro i u h0 h1
  fin_cases i
  · exact jfun_tp' c₁ h₁ u h0 h1
  · exact jfun_tp' c₂ h₂ u h0 h1
theorem hg2one (c : ℕ) (h : JLq c) :
    ∀ (i : Fin 2) (u : ℝ), 0 < u → u ≤ 1 / 2 → (![jfun c, fun _ => 1] : Fin 2 → ℝ → ℝ) i u =
      (![(pfScale c : ℝ), 1] : Fin 2 → ℝ) i * tpEval (Mom.tps.getD ([pfIdx c, 24].getD i 0) []) (20 * u) := by
  intro i u h0 h1
  fin_cases i
  · exact jfun_tp' c h u h0 h1
  · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
    rw [show [pfIdx c, 24].getD 1 0 = 24 from rfl, tps_one _ (by linarith)]
theorem hg3one (c₁ c₂ : ℕ) (h₁ : JLq c₁) (h₂ : JLq c₂) :
    ∀ (i : Fin 3) (u : ℝ), 0 < u → u ≤ 1 / 2 → (![jfun c₁, jfun c₂, fun _ => 1] : Fin 3 → ℝ → ℝ) i u =
      (![(pfScale c₁ : ℝ), pfScale c₂, 1] : Fin 3 → ℝ) i *
        tpEval (Mom.tps.getD ([pfIdx c₁, pfIdx c₂, 24].getD i 0) []) (20 * u) := by
  intro i u h0 h1
  fin_cases i
  · exact jfun_tp' c₁ h₁ u h0 h1
  · exact jfun_tp' c₂ h₂ u h0 h1
  · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, one_mul]
    rw [show [pfIdx c₁, pfIdx c₂, 24].getD 2 0 = 24 from rfl, tps_one _ (by linarith)]
def KForm {d : ℕ} (K' : (Fin d → ℝ) → ℝ) (s : ℝ) (κ : ℕ) : Prop :=
  ∀ u : Fin d → ℝ, (∀ i, 0 ≤ u i) → K' u = if ∑ i, u i ≤ 1 / 2 then s * kEval (Mom.kers.getD κ []) (fun i => 20 * u i) else 0
theorem Bu2 (K' : (Fin 2 → ℝ) → ℝ) (s : ℝ) (κ : ℕ) (hK : KForm K' s κ) (c₁ c₂ : ℕ) (h₁ : JLq c₁) (h₂ : JLq c₂)
    (hok : BFok Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂]) :
    ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (K' u * (jfun c₁ (u 0) * jfun c₂ (u 1))) =
      s * (pfScale c₁ * pfScale c₂) * ((400 : ℝ) ^ 2)⁻¹ *
        ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  have h : Bu (n := 2) K' ![jfun c₁, jfun c₂] = s * (∏ i : Fin 2, (![(pfScale c₁ : ℝ), pfScale c₂] : Fin 2 → ℝ) i) *
      ((400 : ℝ) ^ 2)⁻¹ * ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂] : ℝ) /
        (Nat.factorial 32 : ℝ)) :=
    Bu_eq fw_ok Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂] 1 rfl hok K' s hK
      ![jfun c₁, jfun c₂] ![(pfScale c₁ : ℝ), pfScale c₂] (hg2 c₁ c₂ h₁ h₂)
  simp only [Bu, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
  exact h
theorem Bu2one (K' : (Fin 2 → ℝ) → ℝ) (s : ℝ) (κ : ℕ) (hK : KForm K' s κ) (c : ℕ) (h : JLq c)
    (hok : BFok Mom.tps (Mom.kers.getD κ []) [pfIdx c, 24]) :
    ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (K' u * jfun c (u 0)) =
      s * pfScale c * ((400 : ℝ) ^ 2)⁻¹ *
        ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c, 24] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  have h : Bu (n := 2) K' ![jfun c, fun _ => 1] = s * (∏ i : Fin 2, (![(pfScale c : ℝ), 1] : Fin 2 → ℝ) i) *
      ((400 : ℝ) ^ 2)⁻¹ * ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c, 24] : ℝ) /
        (Nat.factorial 32 : ℝ)) :=
    Bu_eq fw_ok Mom.tps (Mom.kers.getD κ []) [pfIdx c, 24] 1 rfl hok K' s hK
      ![jfun c, fun _ => 1] ![(pfScale c : ℝ), 1] (hg2one c h)
  simp only [Bu, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h ⊢
  exact h
theorem Bu3one (K' : (Fin 3 → ℝ) → ℝ) (s : ℝ) (κ : ℕ) (hK : KForm K' s κ) (c₁ c₂ : ℕ) (h₁ : JLq c₁)
    (h₂ : JLq c₂) (hok : BFok Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, 24]) :
    ∫ u in Set.Ici (0 : Fin 3 → ℝ), (∏ i, u i) * (K' u * (jfun c₁ (u 0) * jfun c₂ (u 1))) =
      s * (pfScale c₁ * pfScale c₂) * ((400 : ℝ) ^ 3)⁻¹ *
        ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, 24] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  have h : Bu (n := 3) K' ![jfun c₁, jfun c₂, fun _ => 1] =
      s * (∏ i : Fin 3, (![(pfScale c₁ : ℝ), pfScale c₂, 1] : Fin 3 → ℝ) i) *
      ((400 : ℝ) ^ 3)⁻¹ * ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, 24] : ℝ) /
        (Nat.factorial 32 : ℝ)) :=
    Bu_eq fw_ok Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, 24] 2 rfl hok K' s hK
      ![jfun c₁, jfun c₂, fun _ => 1] ![(pfScale c₁ : ℝ), pfScale c₂, 1] (hg3one c₁ c₂ h₁ h₂)
  simp only [Bu, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_one] at h ⊢
  exact h
theorem hg3 (c₁ c₂ c₃ : ℕ) (h₁ : JLq c₁) (h₂ : JLq c₂) (h₃ : JLq c₃) :
    ∀ (i : Fin 3) (u : ℝ), 0 < u → u ≤ 1 / 2 → (![jfun c₁, jfun c₂, jfun c₃] : Fin 3 → ℝ → ℝ) i u =
      (![(pfScale c₁ : ℝ), pfScale c₂, pfScale c₃] : Fin 3 → ℝ) i *
        tpEval (Mom.tps.getD ([pfIdx c₁, pfIdx c₂, pfIdx c₃].getD i 0) []) (20 * u) := by
  intro i u h0 h1
  fin_cases i
  · exact jfun_tp' c₁ h₁ u h0 h1
  · exact jfun_tp' c₂ h₂ u h0 h1
  · exact jfun_tp' c₃ h₃ u h0 h1
theorem Bu3 (K' : (Fin 3 → ℝ) → ℝ) (s : ℝ) (κ : ℕ) (hK : KForm K' s κ) (c₁ c₂ c₃ : ℕ)
    (h₁ : JLq c₁) (h₂ : JLq c₂) (h₃ : JLq c₃)
    (hok : BFok Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, pfIdx c₃]) :
    ∫ u in Set.Ici (0 : Fin 3 → ℝ), (∏ i, u i) * (K' u * (jfun c₁ (u 0) * jfun c₂ (u 1) * jfun c₃ (u 2))) =
      s * (pfScale c₁ * pfScale c₂ * pfScale c₃) * ((400 : ℝ) ^ 3)⁻¹ *
        ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, pfIdx c₃] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  have h : Bu (n := 3) K' ![jfun c₁, jfun c₂, jfun c₃] =
      s * (∏ i : Fin 3, (![(pfScale c₁ : ℝ), pfScale c₂, pfScale c₃] : Fin 3 → ℝ) i) *
      ((400 : ℝ) ^ 3)⁻¹ * ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, pfIdx c₃] : ℝ) /
        (Nat.factorial 32 : ℝ)) :=
    Bu_eq fw_ok Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, pfIdx c₃] 2 rfl hok K' s hK
      ![jfun c₁, jfun c₂, jfun c₃] ![(pfScale c₁ : ℝ), pfScale c₂, pfScale c₃] (hg3 c₁ c₂ c₃ h₁ h₂ h₃)
  simp only [Bu, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_assoc] at h ⊢
  simpa only [mul_assoc] using h
end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS6
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
