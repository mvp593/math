/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part60c
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomAS7
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MA
open Distinct67 Distinct67.WPF Distinct67.WPF.Raw Distinct67.WPF.B16
theorem kern_4 : (letterOf 4).kern = Kern.single 2 (onSimplex fun _ => (1 : ℝ)) := rfl
theorem kern_5 : (letterOf 5).kern = Kern.single 3 (onSimplex fun _ => (1 : ℝ)) := rfl
theorem kern_6 : (letterOf 6).kern = Kern.single 2 (onSimplex fun u : Fin 2 → ℝ => (u 0 + u 1) / 2) := rfl
theorem kern_7 : (letterOf 7).kern = Kern.single 3 (onSimplex fun u : Fin 3 → ℝ => (u 0 + u 1 + u 2) / 3) := rfl
theorem simplex2 (a : ℕ) (ha : a = 4 ∨ a = 6) : ∃ K' : (Fin 2 → ℝ) → ℝ, (letterOf a).kern = Kern.single 2 K' ∧
    KForm K' (scK a) (kIdx a) := by
  rcases ha with rfl | rfl
  · exact ⟨_, kern_4, kerS⟩
  · exact ⟨_, kern_6, kerV⟩
theorem simplex3 (a : ℕ) (ha : a = 5 ∨ a = 7) : ∃ K' : (Fin 3 → ℝ) → ℝ, (letterOf a).kern = Kern.single 3 K' ∧
    KForm K' (scK a) (kIdx a) := by
  rcases ha with rfl | rfl
  · exact ⟨_, kern_5, kerT⟩
  · exact ⟨_, kern_7, kerA⟩
theorem lgetL_eq (l : List (List ℤ)) (k : ℕ) : Mom.lgetL l k = l.getD k [] := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k
theorem lgetI_eq (l : List ℤ) (k : ℕ) : Mom.lgetI l k = l.getD k 0 := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k
theorem pairA_A0 (a p₁ p₂ : ℕ) (ha : a = 4 ∨ a = 6) :
    Mom.pairA AD (kIdx a, []) [p₁, p₂] = Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂] := by
  rcases ha with rfl | rfl <;> rfl
theorem pairA_B0 (a p : ℕ) (ha : a = 4 ∨ a = 6) :
    Mom.pairA AD (kIdx a, []) [p] = -Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p, 24] := by
  rcases ha with rfl | rfl <;> rfl
theorem pairA_B0' (a p₁ p₂ : ℕ) (ha : a = 5 ∨ a = 7) :
    Mom.pairA AD (kIdx a, []) [p₁, p₂] = -Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂, 24] := by
  rcases ha with rfl | rfl <;> rfl
theorem pairA_B1 (a f p₁ p₂ : ℕ) (ha : a = 4 ∨ a = 6) :
    Mom.pairA AD (kIdx a, [f]) [p₁, p₂] =
      -(Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₂, 24] * (Mom.tblI.getD f []).getD p₁ 0 +
        Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, 24] * (Mom.tblI.getD f []).getD p₂ 0 +
        Mom.tblJ.getD f 0 * Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂]) := by
  have h : ∀ κ, (κ = 0 ∨ κ = 1) → Mom.pairA AD (κ, [f]) [p₁, p₂] =
      -((Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₂, 24] * Mom.lgetI (Mom.lgetL Mom.tblI f) p₁ +
        (Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, 24] * Mom.lgetI (Mom.lgetL Mom.tblI f) p₂ + 0)) +
        Mom.lgetI Mom.tblJ f * Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, p₂]) := by
    rintro κ (rfl | rfl) <;> rfl
  rw [h (kIdx a) (by rcases ha with rfl | rfl <;> simp [kIdx]), lgetK_eq, lgetL_eq, lgetI_eq, lgetI_eq, lgetI_eq]
  ring
theorem pair_A0 (a c₁ c₂ : ℕ) (ha : a = 4 ∨ a = 6) (h₁ : JLq c₁) (h₂ : JLq c₂)
    (hok : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂]) :
    pairing (wkern [a]) (wkern [c₁, c₂]) = (scK a : ℝ) * (pfScale c₁ * pfScale c₂) * ((400 : ℝ) ^ 2)⁻¹ *
      ((Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  obtain ⟨K', hk, hK⟩ := simplex2 a ha
  have hreg : (Kern.single 2 K').Regular := by rw [← hk, ← wkern_single]; exact wkern_regular _
  rw [wkern_single, hk, wkern_C [c₁, c₂] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_nil,
    pairing_22 hreg (concSingle 2 K') _ _ (jfun_BM c₁) (jfun_BM c₂), pairA_A0 a _ _ ha]
  simp only [single_f_self]
  exact Bu2 K' _ _ hK c₁ c₂ h₁ h₂ hok
theorem pair_B0 (a c : ℕ) (ha : a = 4 ∨ a = 6) (h : JLq c)
    (hok : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c, 24]) :
    pairing (wkern [a]) (wkern [c]) = (scK a : ℝ) * pfScale c * ((400 : ℝ) ^ 2)⁻¹ *
      ((Mom.pairA AD (kIdx a, []) [pfIdx c] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  obtain ⟨K', hk, hK⟩ := simplex2 a ha
  rw [wkern_single, hk, wkern_C [c] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c' (rfl | h') <;> first | assumption | exact absurd h' id),
    List.map_cons, List.map_nil, pairing_21 (concSingle 2 K'), pairA_B0 a _ ha]
  simp only [single_f_self]
  rw [Bu2one K' _ _ hK c h hok]
  push_cast
  ring
theorem pair_B0' (a c₁ c₂ : ℕ) (ha : a = 5 ∨ a = 7) (h₁ : JLq c₁) (h₂ : JLq c₂)
    (hok : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂, 24]) :
    pairing (wkern [a]) (wkern [c₁, c₂]) = (scK a : ℝ) * (pfScale c₁ * pfScale c₂) * ((400 : ℝ) ^ 3)⁻¹ *
      ((Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  obtain ⟨K', hk, hK⟩ := simplex3 a ha
  have hreg : (Kern.single 3 K').Regular := by rw [← hk, ← wkern_single]; exact wkern_regular _
  rw [wkern_single, hk, wkern_C [c₁, c₂] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_nil,
    pairing_32 hreg (concSingle 3 K') _ _ (jfun_BM c₁) (jfun_BM c₂), pairA_B0' a _ _ ha]
  simp only [single_f_self]
  rw [Bu3one K' _ _ hK c₁ c₂ h₁ h₂ hok]
  push_cast
  ring
theorem B1_terms (K' : (Fin 2 → ℝ) → ℝ) (hK : FnRegular K') (φ τ₁ τ₂ : ℝ → ℝ) (hφ : BM φ) (h₁ : BM τ₁)
    (h₂ : BM τ₂) (hφs : ∀ x, φ x ≠ 0 → 0 ≤ x ∧ x ≤ 1) :
    ∫ w in Set.Ici (0 : Fin 3 → ℝ), (∏ i, w i) *
        ((∑ k : Fin 3, φ (w k) * K' (fun j => w (k.succAbove j))) * (τ₁ (w 0) * τ₂ (w 1))) =
      (∫ x in Set.Ici (0 : ℝ), x * (φ x * τ₁ x)) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K' v * τ₂ (v 0))) +
        (∫ x in Set.Ici (0 : ℝ), x * (φ x * τ₂ x)) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K' v * τ₁ (v 0))) +
        (∫ x in Set.Ici (0 : ℝ), x * φ x) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1)))) := by
  obtain ⟨mφ, Cφ, hCφ⟩ := hφ
  obtain ⟨m₁, C₁, hC₁⟩ := h₁
  obtain ⟨m₂, C₂, hC₂⟩ := h₂
  obtain ⟨CK, hCK⟩ := hK.bdd
  obtain ⟨RK, hRK⟩ := hK.supp
  have hint : ∀ k : Fin 3, IntegrableOn (fun w : Fin 3 → ℝ => (∏ i, w i) *
      (φ (w k) * K' (fun j => w (k.succAbove j)) * (τ₁ (w 0) * τ₂ (w 1)))) (Set.Ici 0) := by
    intro k
    refine integrableOn_prod_mul (C := Cφ * CK * (C₁ * C₂)) (R := max 1 RK) ?_ (fun w => ?_) (fun w hw => ?_)
    · exact ((mφ.comp (measurable_pi_apply k)).mul (hK.meas.comp (Measurable.of_eval
        fun j => measurable_pi_apply _))).mul ((m₁.comp (measurable_pi_apply 0)).mul
          (m₂.comp (measurable_pi_apply 1)))
    · rw [abs_mul, abs_mul, abs_mul]
      have h0 : 0 ≤ Cφ := (abs_nonneg _).trans (hCφ 0)
      have h1 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
      have h2 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
      have h3 : 0 ≤ CK := (abs_nonneg _).trans (hCK (fun _ => 0))
      exact mul_le_mul (mul_le_mul (hCφ _) (hCK _) (abs_nonneg _) h0)
        (mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) h1) (by positivity) (mul_nonneg h0 h3)
    · intro i
      have hφ0 : φ (w k) ≠ 0 := fun h => hw (by rw [h]; ring)
      have hK0 : K' (fun j => w (k.succAbove j)) ≠ 0 := fun h => hw (by rw [h]; ring)
      rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
      · exact ⟨(hφs _ hφ0).1, (hφs _ hφ0).2.trans (le_max_left _ _)⟩
      · exact ⟨(hRK _ hK0 j).1, (hRK _ hK0 j).2.trans (le_max_right _ _)⟩
  have e : ∀ w : Fin 3 → ℝ, (∏ i, w i) * ((∑ k : Fin 3, φ (w k) * K' (fun j => w (k.succAbove j))) *
      (τ₁ (w 0) * τ₂ (w 1))) = ∑ k : Fin 3, (∏ i, w i) *
        (φ (w k) * K' (fun j => w (k.succAbove j)) * (τ₁ (w 0) * τ₂ (w 1))) := by
    intro w; rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_finset_sum _ fun k _ => hint k,
    Fin.sum_univ_three]
  have e0 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (φ (w 0) * K' (fun j => w ((0 : Fin 3).succAbove j)) *
      (τ₁ (w 0) * τ₂ (w 1))) = (w 0 * (φ (w 0) * τ₁ (w 0))) *
        ((fun v : Fin 2 → ℝ => (∏ i, v i) * (K' v * τ₂ (v 0))) (fun j => w ((0 : Fin 3).succAbove j))) := by
    intro w
    simp only [Fin.prod_univ_three, Fin.prod_univ_two]
    simp [Fin.succAbove]
    ring
  have e1 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (φ (w 1) * K' (fun j => w ((1 : Fin 3).succAbove j)) *
      (τ₁ (w 0) * τ₂ (w 1))) = (w 1 * (φ (w 1) * τ₂ (w 1))) *
        ((fun v : Fin 2 → ℝ => (∏ i, v i) * (K' v * τ₁ (v 0))) (fun j => w ((1 : Fin 3).succAbove j))) := by
    intro w
    simp only [Fin.prod_univ_three, Fin.prod_univ_two]
    simp [Fin.succAbove]
    ring
  have e2 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (φ (w 2) * K' (fun j => w ((2 : Fin 3).succAbove j)) *
      (τ₁ (w 0) * τ₂ (w 1))) = (w 2 * φ (w 2)) *
        ((fun v : Fin 2 → ℝ => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1))))
          (fun j => w ((2 : Fin 3).succAbove j))) := by
    intro w
    simp only [Fin.prod_univ_three, Fin.prod_univ_two]
    simp [Fin.succAbove]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e0), integral_congr_ae (Filter.Eventually.of_forall e1),
    integral_congr_ae (Filter.Eventually.of_forall e2)]
  rw [split_var 0 (fun x => x * (φ x * τ₁ x)) (fun v => (∏ i, v i) * (K' v * τ₂ (v 0))),
    split_var 1 (fun x => x * (φ x * τ₂ x)) (fun v => (∏ i, v i) * (K' v * τ₁ (v 0))),
    split_var 2 (fun x => x * φ x) (fun v => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1))))]
theorem pair_B1 (f a c₁ c₂ : ℕ) (hf : f < 4) (ha : a = 4 ∨ a = 6) (h₁ : JLq c₁) (h₂ : JLq c₂)
    (hok1 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, 24])
    (hok2 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₂, 24])
    (hok : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂]) :
    pairing (wkern [f, a]) (wkern [c₁, c₂]) =
      (scK a : ℝ) * (pfScale f * (pfScale c₁ * pfScale c₂)) * ((400 : ℝ) ^ 3)⁻¹ *
        ((Mom.pairA AD (kIdx a, [f]) [pfIdx c₁, pfIdx c₂] : ℝ) / ((Nat.factorial 32 : ℝ) * LCq)) := by
  obtain ⟨K', hk, hK⟩ := simplex2 a ha
  have hKr : FnRegular K' := by
    have h := (wkern_regular [a]).reg 2
    rw [wkern_single, hk] at h
    have e : (Kern.single 2 K').f 2 = K' := funext (single_f_self 2 K')
    rwa [e] at h
  have hreg := wkern_regular [f, a]
  have hconc : Conc (wkern [f, a]) 3 := by
    have h := wkern_conc [f, a]
    have hd : wdeg [f, a] = 3 := by
      rcases ha with rfl | rfl <;> interval_cases f <;> rfl
    rwa [hd] at h
  have hfJ : (f < 4 ∨ 8 ≤ f) ∧ f < 28 := ⟨Or.inl hf, by omega⟩
  rw [wkern_C [c₁, c₂] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_nil,
    pairing_32 hreg hconc _ _ (jfun_BM c₁) (jfun_BM c₂)]
  rw [wkern_pair f a hf, hk]
  simp only [mul_jk_f, single_f_self]
  rw [B1_terms K' hKr (jfun f) _ _ (jfun_BM f) (jfun_BM c₁) (jfun_BM c₂) (jfun_supp f)]
  have hI1 : ∀ c, JLq c → ∫ x in Set.Ici (0 : ℝ), x * (jfun f x * jfun c x) = I1 f c := fun c _ => rfl
  rw [hI1 c₁ h₁, hI1 c₂ h₂, show (∫ x in Set.Ici (0 : ℝ), x * jfun f x) = M1 f from rfl,
    I1_eq hfJ (JLq_J c₁ h₁), I1_eq hfJ (JLq_J c₂ h₂), M1_eq hfJ, Bu2one K' _ _ hK c₂ h₂ hok2,
    Bu2one K' _ _ hK c₁ h₁ hok1, Bu2 K' _ _ hK c₁ c₂ h₁ h₂ hok, pairA_B1 a f _ _ ha]
  have hpf : pfIdx f = f := by unfold pfIdx; rw [if_pos hf]
  rw [hpf]
  have hF : (Nat.factorial 32 : ℝ) ≠ 0 := by positivity
  have hL : (LCq : ℝ) ≠ 0 := by unfold LCq; norm_num
  push_cast
  field_simp
theorem pairA_C0 (a p₁ p₂ p₃ : ℕ) (ha : a = 4 ∨ a = 6) :
    Mom.pairA AD (kIdx a, []) [p₁, p₂, p₃] =
      -(Mom.tblJ.getD p₁ 0 * Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₂, p₃] +
        Mom.tblJ.getD p₂ 0 * Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₃] +
        Mom.tblJ.getD p₃ 0 * Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂]) := by
  have h : ∀ κ, (κ = 0 ∨ κ = 1) → Mom.pairA AD (κ, []) [p₁, p₂, p₃] =
      -(Mom.lgetI Mom.tblJ p₁ * Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₂, p₃] +
        (Mom.lgetI Mom.tblJ p₂ * Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, p₃] +
        (Mom.lgetI Mom.tblJ p₃ * Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, p₂] + 0))) := by
    rintro κ (rfl | rfl) <;> rfl
  rw [h (kIdx a) (by rcases ha with rfl | rfl <;> simp [kIdx]), lgetK_eq, lgetI_eq, lgetI_eq, lgetI_eq]; ring
theorem pairA_A0' (a p₁ p₂ p₃ : ℕ) (ha : a = 5 ∨ a = 7) :
    Mom.pairA AD (kIdx a, []) [p₁, p₂, p₃] =
      Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂, p₃] := by
  rcases ha with rfl | rfl <;> rfl
theorem pairA_A1 (a f p₁ p₂ p₃ : ℕ) (ha : a = 4 ∨ a = 6) :
    Mom.pairA AD (kIdx a, [f]) [p₁, p₂, p₃] =
      Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₂, p₃] * (Mom.tblI.getD f []).getD p₁ 0 +
      Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₃] * (Mom.tblI.getD f []).getD p₂ 0 +
      Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂] * (Mom.tblI.getD f []).getD p₃ 0 := by
  have h : ∀ κ, (κ = 0 ∨ κ = 1) → Mom.pairA AD (κ, [f]) [p₁, p₂, p₃] =
      Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₂, p₃] * Mom.lgetI (Mom.lgetL Mom.tblI f) p₁ +
      (Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, p₃] * Mom.lgetI (Mom.lgetL Mom.tblI f) p₂ +
      (Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, p₂] * Mom.lgetI (Mom.lgetL Mom.tblI f) p₃ + 0)) := by
    rintro κ (rfl | rfl) <;> rfl
  rw [h (kIdx a) (by rcases ha with rfl | rfl <;> simp [kIdx]), lgetK_eq, lgetL_eq, lgetI_eq, lgetI_eq, lgetI_eq]; ring
theorem pairA_B1' (a f p₁ p₂ p₃ : ℕ) (ha : a = 5 ∨ a = 7) :
    Mom.pairA AD (kIdx a, [f]) [p₁, p₂, p₃] =
      -(Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₂, p₃, 24] * (Mom.tblI.getD f []).getD p₁ 0 +
        Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₃, 24] * (Mom.tblI.getD f []).getD p₂ 0 +
        Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂, 24] * (Mom.tblI.getD f []).getD p₃ 0 +
        Mom.tblJ.getD f 0 * Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂, p₃]) := by
  have h : ∀ κ, (κ = 2 ∨ κ = 3) → Mom.pairA AD (κ, [f]) [p₁, p₂, p₃] =
      -((Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₂, p₃, 24] * Mom.lgetI (Mom.lgetL Mom.tblI f) p₁ +
        (Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, p₃, 24] * Mom.lgetI (Mom.lgetL Mom.tblI f) p₂ +
        (Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, p₂, 24] * Mom.lgetI (Mom.lgetL Mom.tblI f) p₃ + 0))) +
        Mom.lgetI Mom.tblJ f * Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, p₂, p₃]) := by
    rintro κ (rfl | rfl) <;> rfl
  rw [h (kIdx a) (by rcases ha with rfl | rfl <;> simp [kIdx]), lgetK_eq, lgetL_eq, lgetI_eq, lgetI_eq, lgetI_eq, lgetI_eq]
  ring
theorem pair_C0 (a c₁ c₂ c₃ : ℕ) (ha : a = 4 ∨ a = 6) (h₁ : JLq c₁) (h₂ : JLq c₂) (h₃ : JLq c₃)
    (hok23 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₂, pfIdx c₃])
    (hok13 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₃])
    (hok12 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂]) :
    pairing (wkern [a]) (wkern [c₁, c₂, c₃]) =
      (scK a : ℝ) * (pfScale c₁ * pfScale c₂ * pfScale c₃) * ((400 : ℝ) ^ 3)⁻¹ *
        ((Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂, pfIdx c₃] : ℝ) / ((Nat.factorial 32 : ℝ) * LCq)) := by
  obtain ⟨K', hk, hK⟩ := simplex2 a ha
  have hreg : (Kern.single 2 K').Regular := by rw [← hk, ← wkern_single]; exact wkern_regular _
  rw [wkern_single, hk, wkern_C [c₁, c₂, c₃] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    pairing_23 hreg (concSingle 2 K') _ _ _ (jfun_BM c₁) (jfun_BM c₂) (jfun_BM c₃) (jfun_supp c₁) (jfun_supp c₂) (jfun_supp c₃),
    pairA_C0 a _ _ _ ha]
  simp only [single_f_self]
  have hM : ∀ c, ∫ x in Set.Ici (0 : ℝ), x * jfun c x = M1 c := fun _ => rfl
  rw [hM c₁, hM c₂, hM c₃, M1_eq (JLq_J c₁ h₁), M1_eq (JLq_J c₂ h₂), M1_eq (JLq_J c₃ h₃),
    Bu2 K' _ _ hK c₂ c₃ h₂ h₃ hok23, Bu2 K' _ _ hK c₁ c₃ h₁ h₃ hok13, Bu2 K' _ _ hK c₁ c₂ h₁ h₂ hok12]
  have hF : (Nat.factorial 32 : ℝ) ≠ 0 := by positivity
  have hL : (LCq : ℝ) ≠ 0 := by unfold LCq; norm_num
  push_cast; field_simp
theorem pair_A0' (a c₁ c₂ c₃ : ℕ) (ha : a = 5 ∨ a = 7) (h₁ : JLq c₁) (h₂ : JLq c₂) (h₃ : JLq c₃)
    (hok : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂, pfIdx c₃]) :
    pairing (wkern [a]) (wkern [c₁, c₂, c₃]) =
      (scK a : ℝ) * (pfScale c₁ * pfScale c₂ * pfScale c₃) * ((400 : ℝ) ^ 3)⁻¹ *
        ((Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂, pfIdx c₃] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  obtain ⟨K', hk, hK⟩ := simplex3 a ha
  have hreg : (Kern.single 3 K').Regular := by rw [← hk, ← wkern_single]; exact wkern_regular _
  rw [wkern_single, hk, wkern_C [c₁, c₂, c₃] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    pairing_33 hreg (concSingle 3 K') _ _ _ (jfun_BM c₁) (jfun_BM c₂) (jfun_BM c₃), pairA_A0' a _ _ _ ha]
  simp only [single_f_self]
  exact Bu3 K' _ _ hK c₁ c₂ c₃ h₁ h₂ h₃ hok
theorem A1_terms (K' : (Fin 2 → ℝ) → ℝ) (hK : FnRegular K') (φ τ₁ τ₂ τ₃ : ℝ → ℝ)
    (hφ : BM φ) (h₁ : BM τ₁) (h₂ : BM τ₂) (h₃ : BM τ₃) (hφs : ∀ x, φ x ≠ 0 → 0 ≤ x ∧ x ≤ 1) :
    ∫ w in Set.Ici (0 : Fin 3 → ℝ), (∏ i, w i) *
        ((∑ k : Fin 3, φ (w k) * K' (fun j => w (k.succAbove j))) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (∫ x in Set.Ici (0 : ℝ), x * (φ x * τ₁ x)) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K' v * (τ₂ (v 0) * τ₃ (v 1)))) +
        (∫ x in Set.Ici (0 : ℝ), x * (φ x * τ₂ x)) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₃ (v 1)))) +
        (∫ x in Set.Ici (0 : ℝ), x * (φ x * τ₃ x)) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1)))) := by
  obtain ⟨mφ, Cφ, hCφ⟩ := hφ; obtain ⟨m₁, C₁, hC₁⟩ := h₁; obtain ⟨m₂, C₂, hC₂⟩ := h₂; obtain ⟨m₃, C₃, hC₃⟩ := h₃
  obtain ⟨CK, hCK⟩ := hK.bdd; obtain ⟨RK, hRK⟩ := hK.supp
  have hint : ∀ k : Fin 3, IntegrableOn (fun w : Fin 3 → ℝ => (∏ i, w i) *
      (φ (w k) * K' (fun j => w (k.succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) (Set.Ici 0) := by
    intro k
    refine integrableOn_prod_mul (C := Cφ * CK * (C₁ * C₂ * C₃)) (R := max 1 RK) ?_ (fun w => ?_) (fun w hw => ?_)
    · exact ((mφ.comp (measurable_pi_apply k)).mul (hK.meas.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply _))).mul
        (((m₁.comp (measurable_pi_apply 0)).mul (m₂.comp (measurable_pi_apply 1))).mul (m₃.comp (measurable_pi_apply 2)))
    · rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have h0 : 0 ≤ Cφ := (abs_nonneg _).trans (hCφ 0); have h1' : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
      have h2' : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0); have h3' : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
      have hK0 : 0 ≤ CK := (abs_nonneg _).trans (hCK (fun _ => 0))
      exact mul_le_mul (mul_le_mul (hCφ _) (hCK _) (abs_nonneg _) h0)
        (mul_le_mul (mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) h1') (hC₃ _) (abs_nonneg _) (mul_nonneg h1' h2'))
        (by positivity) (mul_nonneg h0 hK0)
    · intro i
      have hφ0 : φ (w k) ≠ 0 := fun h => hw (by rw [h]; ring)
      have hK0 : K' (fun j => w (k.succAbove j)) ≠ 0 := fun h => hw (by rw [h]; ring)
      rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
      · exact ⟨(hφs _ hφ0).1, (hφs _ hφ0).2.trans (le_max_left _ _)⟩
      · exact ⟨(hRK _ hK0 j).1, (hRK _ hK0 j).2.trans (le_max_right _ _)⟩
  have e : ∀ w : Fin 3 → ℝ, (∏ i, w i) * ((∑ k : Fin 3, φ (w k) * K' (fun j => w (k.succAbove j))) *
      (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) = ∑ k : Fin 3, (∏ i, w i) *
        (φ (w k) * K' (fun j => w (k.succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) := by
    intro w; rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_finset_sum _ fun k _ => hint k, Fin.sum_univ_three]
  have e0 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (φ (w 0) * K' (fun j => w ((0 : Fin 3).succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (w 0 * (φ (w 0) * τ₁ (w 0))) * ((fun v : Fin 2 → ℝ => (∏ i, v i) * (K' v * (τ₂ (v 0) * τ₃ (v 1)))) (fun j => w ((0 : Fin 3).succAbove j))) := by
    intro w; simp only [Fin.prod_univ_three, Fin.prod_univ_two]; simp [Fin.succAbove]; ring
  have e1 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (φ (w 1) * K' (fun j => w ((1 : Fin 3).succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (w 1 * (φ (w 1) * τ₂ (w 1))) * ((fun v : Fin 2 → ℝ => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₃ (v 1)))) (fun j => w ((1 : Fin 3).succAbove j))) := by
    intro w; simp only [Fin.prod_univ_three, Fin.prod_univ_two]; simp [Fin.succAbove]; ring
  have e2 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (φ (w 2) * K' (fun j => w ((2 : Fin 3).succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (w 2 * (φ (w 2) * τ₃ (w 2))) * ((fun v : Fin 2 → ℝ => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1)))) (fun j => w ((2 : Fin 3).succAbove j))) := by
    intro w; simp only [Fin.prod_univ_three, Fin.prod_univ_two]; simp [Fin.succAbove]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e0), integral_congr_ae (Filter.Eventually.of_forall e1),
    integral_congr_ae (Filter.Eventually.of_forall e2),
    split_var (n := 2) (0 : Fin 3) (fun x => x * (φ x * τ₁ x)) (fun v => (∏ i, v i) * (K' v * (τ₂ (v 0) * τ₃ (v 1)))),
    split_var (n := 2) (1 : Fin 3) (fun x => x * (φ x * τ₂ x)) (fun v => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₃ (v 1)))),
    split_var (n := 2) (2 : Fin 3) (fun x => x * (φ x * τ₃ x)) (fun v => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1))))]
theorem pair_A1 (f a c₁ c₂ c₃ : ℕ) (hf : f < 4) (ha : a = 4 ∨ a = 6) (h₁ : JLq c₁) (h₂ : JLq c₂) (h₃ : JLq c₃)
    (hok23 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₂, pfIdx c₃])
    (hok13 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₃])
    (hok12 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂]) :
    pairing (wkern [f, a]) (wkern [c₁, c₂, c₃]) =
      (scK a : ℝ) * (pfScale f * (pfScale c₁ * pfScale c₂ * pfScale c₃)) * ((400 : ℝ) ^ 3)⁻¹ *
        ((Mom.pairA AD (kIdx a, [f]) [pfIdx c₁, pfIdx c₂, pfIdx c₃] : ℝ) / ((Nat.factorial 32 : ℝ) * LCq)) := by
  obtain ⟨K', hk, hK⟩ := simplex2 a ha
  have hKr : FnRegular K' := by
    have h := (wkern_regular [a]).reg 2; rw [wkern_single, hk] at h
    have e : (Kern.single 2 K').f 2 = K' := funext (single_f_self 2 K'); rwa [e] at h
  have hconc : Conc (wkern [f, a]) 3 := by
    have h := wkern_conc [f, a]; have hd : wdeg [f, a] = 3 := by rcases ha with rfl | rfl <;> interval_cases f <;> rfl
    rwa [hd] at h
  have hfJ : (f < 4 ∨ 8 ≤ f) ∧ f < 28 := ⟨Or.inl hf, by omega⟩
  rw [wkern_C [c₁, c₂, c₃] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    pairing_33 (wkern_regular [f, a]) hconc _ _ _ (jfun_BM c₁) (jfun_BM c₂) (jfun_BM c₃),
    wkern_pair f a hf, hk]
  simp only [mul_jk_f, single_f_self]
  rw [A1_terms K' hKr (jfun f) _ _ _ (jfun_BM f) (jfun_BM c₁) (jfun_BM c₂) (jfun_BM c₃) (jfun_supp f)]
  have hI1 : ∀ c, ∫ x in Set.Ici (0 : ℝ), x * (jfun f x * jfun c x) = I1 f c := fun _ => rfl
  rw [hI1 c₁, hI1 c₂, hI1 c₃, I1_eq hfJ (JLq_J c₁ h₁), I1_eq hfJ (JLq_J c₂ h₂), I1_eq hfJ (JLq_J c₃ h₃),
    Bu2 K' _ _ hK c₂ c₃ h₂ h₃ hok23, Bu2 K' _ _ hK c₁ c₃ h₁ h₃ hok13, Bu2 K' _ _ hK c₁ c₂ h₁ h₂ hok12,
    pairA_A1 a f _ _ _ ha, show pfIdx f = f by unfold pfIdx; rw [if_pos hf]]
  have hF : (Nat.factorial 32 : ℝ) ≠ 0 := by positivity
  have hL : (LCq : ℝ) ≠ 0 := by unfold LCq; norm_num
  push_cast; field_simp
theorem B1'_terms (K' : (Fin 3 → ℝ) → ℝ) (hK : FnRegular K') (φ τ₁ τ₂ τ₃ : ℝ → ℝ)
    (hφ : BM φ) (h₁ : BM τ₁) (h₂ : BM τ₂) (h₃ : BM τ₃) (hφs : ∀ x, φ x ≠ 0 → 0 ≤ x ∧ x ≤ 1) :
    ∫ w in Set.Ici (0 : Fin 4 → ℝ), (∏ i, w i) *
        ((∑ k : Fin 4, φ (w k) * K' (fun j => w (k.succAbove j))) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (∫ x in Set.Ici (0 : ℝ), x * (φ x * τ₁ x)) *
          (∫ v in Set.Ici (0 : Fin 3 → ℝ), (∏ i, v i) * (K' v * (τ₂ (v 0) * τ₃ (v 1)))) +
        (∫ x in Set.Ici (0 : ℝ), x * (φ x * τ₂ x)) *
          (∫ v in Set.Ici (0 : Fin 3 → ℝ), (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₃ (v 1)))) +
        (∫ x in Set.Ici (0 : ℝ), x * (φ x * τ₃ x)) *
          (∫ v in Set.Ici (0 : Fin 3 → ℝ), (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1)))) +
        (∫ x in Set.Ici (0 : ℝ), x * φ x) *
          (∫ v in Set.Ici (0 : Fin 3 → ℝ), (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1) * τ₃ (v 2)))) := by
  obtain ⟨mφ, Cφ, hCφ⟩ := hφ; obtain ⟨m₁, C₁, hC₁⟩ := h₁; obtain ⟨m₂, C₂, hC₂⟩ := h₂; obtain ⟨m₃, C₃, hC₃⟩ := h₃
  obtain ⟨CK, hCK⟩ := hK.bdd; obtain ⟨RK, hRK⟩ := hK.supp
  have hint : ∀ k : Fin 4, IntegrableOn (fun w : Fin 4 → ℝ => (∏ i, w i) *
      (φ (w k) * K' (fun j => w (k.succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) (Set.Ici 0) := by
    intro k
    refine integrableOn_prod_mul (C := Cφ * CK * (C₁ * C₂ * C₃)) (R := max 1 RK) ?_ (fun w => ?_) (fun w hw => ?_)
    · exact ((mφ.comp (measurable_pi_apply k)).mul (hK.meas.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply _))).mul
        (((m₁.comp (measurable_pi_apply 0)).mul (m₂.comp (measurable_pi_apply 1))).mul (m₃.comp (measurable_pi_apply 2)))
    · rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have h0 : 0 ≤ Cφ := (abs_nonneg _).trans (hCφ 0); have h1' : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
      have h2' : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0); have h3' : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
      have hK0 : 0 ≤ CK := (abs_nonneg _).trans (hCK (fun _ => 0))
      exact mul_le_mul (mul_le_mul (hCφ _) (hCK _) (abs_nonneg _) h0)
        (mul_le_mul (mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) h1') (hC₃ _) (abs_nonneg _) (mul_nonneg h1' h2'))
        (by positivity) (mul_nonneg h0 hK0)
    · intro i
      have hφ0 : φ (w k) ≠ 0 := fun h => hw (by rw [h]; ring)
      have hK0 : K' (fun j => w (k.succAbove j)) ≠ 0 := fun h => hw (by rw [h]; ring)
      rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
      · exact ⟨(hφs _ hφ0).1, (hφs _ hφ0).2.trans (le_max_left _ _)⟩
      · exact ⟨(hRK _ hK0 j).1, (hRK _ hK0 j).2.trans (le_max_right _ _)⟩
  have e : ∀ w : Fin 4 → ℝ, (∏ i, w i) * ((∑ k : Fin 4, φ (w k) * K' (fun j => w (k.succAbove j))) *
      (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) = ∑ k : Fin 4, (∏ i, w i) *
        (φ (w k) * K' (fun j => w (k.succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) := by
    intro w; rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_finset_sum _ fun k _ => hint k, Fin.sum_univ_four]
  have e0 : ∀ w : Fin 4 → ℝ, (∏ i, w i) * (φ (w 0) * K' (fun j => w ((0 : Fin 4).succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (w 0 * (φ (w 0) * τ₁ (w 0))) * ((fun v : Fin 3 → ℝ => (∏ i, v i) * (K' v * (τ₂ (v 0) * τ₃ (v 1)))) (fun j => w ((0 : Fin 4).succAbove j))) := by
    intro w; simp only [Fin.prod_univ_four, Fin.prod_univ_three]; simp [Fin.succAbove]; ring
  have e1 : ∀ w : Fin 4 → ℝ, (∏ i, w i) * (φ (w 1) * K' (fun j => w ((1 : Fin 4).succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (w 1 * (φ (w 1) * τ₂ (w 1))) * ((fun v : Fin 3 → ℝ => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₃ (v 1)))) (fun j => w ((1 : Fin 4).succAbove j))) := by
    intro w; simp only [Fin.prod_univ_four, Fin.prod_univ_three]; simp [Fin.succAbove]; ring
  have e2 : ∀ w : Fin 4 → ℝ, (∏ i, w i) * (φ (w 2) * K' (fun j => w ((2 : Fin 4).succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (w 2 * (φ (w 2) * τ₃ (w 2))) * ((fun v : Fin 3 → ℝ => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1)))) (fun j => w ((2 : Fin 4).succAbove j))) := by
    intro w; simp only [Fin.prod_univ_four, Fin.prod_univ_three]; simp [Fin.succAbove]; ring
  have e3 : ∀ w : Fin 4 → ℝ, (∏ i, w i) * (φ (w 3) * K' (fun j => w ((3 : Fin 4).succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (w 3 * φ (w 3)) * ((fun v : Fin 3 → ℝ => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1) * τ₃ (v 2)))) (fun j => w ((3 : Fin 4).succAbove j))) := by
    intro w; simp only [Fin.prod_univ_four, Fin.prod_univ_three]; simp [Fin.succAbove]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e0), integral_congr_ae (Filter.Eventually.of_forall e1),
    integral_congr_ae (Filter.Eventually.of_forall e2), integral_congr_ae (Filter.Eventually.of_forall e3),
    split_var (n := 3) (0 : Fin 4) (fun x => x * (φ x * τ₁ x)) (fun v => (∏ i, v i) * (K' v * (τ₂ (v 0) * τ₃ (v 1)))),
    split_var (n := 3) (1 : Fin 4) (fun x => x * (φ x * τ₂ x)) (fun v => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₃ (v 1)))),
    split_var (n := 3) (2 : Fin 4) (fun x => x * (φ x * τ₃ x)) (fun v => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1)))),
    split_var (n := 3) (3 : Fin 4) (fun x => x * φ x) (fun v => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1) * τ₃ (v 2))))]
theorem pair_B1' (f a c₁ c₂ c₃ : ℕ) (hf : f < 4) (ha : a = 5 ∨ a = 7) (h₁ : JLq c₁) (h₂ : JLq c₂) (h₃ : JLq c₃)
    (hok23 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₂, pfIdx c₃, 24])
    (hok13 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₃, 24])
    (hok12 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂, 24])
    (hok : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂, pfIdx c₃]) :
    pairing (wkern [f, a]) (wkern [c₁, c₂, c₃]) =
      (scK a : ℝ) * (pfScale f * (pfScale c₁ * pfScale c₂ * pfScale c₃)) * ((400 : ℝ) ^ 4)⁻¹ *
        ((Mom.pairA AD (kIdx a, [f]) [pfIdx c₁, pfIdx c₂, pfIdx c₃] : ℝ) / ((Nat.factorial 32 : ℝ) * LCq)) := by
  obtain ⟨K', hk, hK⟩ := simplex3 a ha
  have hKr : FnRegular K' := by
    have h := (wkern_regular [a]).reg 3; rw [wkern_single, hk] at h
    have e : (Kern.single 3 K').f 3 = K' := funext (single_f_self 3 K'); rwa [e] at h
  have hconc : Conc (wkern [f, a]) 4 := by
    have h := wkern_conc [f, a]; have hd : wdeg [f, a] = 4 := by rcases ha with rfl | rfl <;> interval_cases f <;> rfl
    rwa [hd] at h
  have hfJ : (f < 4 ∨ 8 ≤ f) ∧ f < 28 := ⟨Or.inl hf, by omega⟩
  rw [wkern_C [c₁, c₂, c₃] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    pairing_43 (wkern_regular [f, a]) hconc _ _ _ (jfun_BM c₁) (jfun_BM c₂) (jfun_BM c₃),
    wkern_pair f a hf, hk]
  simp only [mul_jk_f, single_f_self]
  rw [B1'_terms K' hKr (jfun f) _ _ _ (jfun_BM f) (jfun_BM c₁) (jfun_BM c₂) (jfun_BM c₃) (jfun_supp f)]
  have hI1 : ∀ c, ∫ x in Set.Ici (0 : ℝ), x * (jfun f x * jfun c x) = I1 f c := fun _ => rfl
  rw [hI1 c₁, hI1 c₂, hI1 c₃, show (∫ x in Set.Ici (0 : ℝ), x * jfun f x) = M1 f from rfl,
    I1_eq hfJ (JLq_J c₁ h₁), I1_eq hfJ (JLq_J c₂ h₂), I1_eq hfJ (JLq_J c₃ h₃), M1_eq hfJ,
    Bu3one K' _ _ hK c₂ c₃ h₂ h₃ hok23, Bu3one K' _ _ hK c₁ c₃ h₁ h₃ hok13,
    Bu3one K' _ _ hK c₁ c₂ h₁ h₂ hok12, Bu3 K' _ _ hK c₁ c₂ c₃ h₁ h₂ h₃ hok,
    pairA_B1' a f _ _ _ ha, show pfIdx f = f by unfold pfIdx; rw [if_pos hf]]
  have hF : (Nat.factorial 32 : ℝ) ≠ 0 := by positivity
  have hL : (LCq : ℝ) ≠ 0 := by unfold LCq; norm_num
  push_cast; field_simp
theorem B2_terms (K₁ K₂ : (Fin 2 → ℝ) → ℝ) (hK₁ : FnRegular K₁) (hK₂ : FnRegular K₂)
    (τ₁ τ₂ τ₃ : ℝ → ℝ) (h₁ : BM τ₁) (h₂ : BM τ₂) (h₃ : BM τ₃) :
    ∫ w in Set.Ici (0 : Fin 4 → ℝ), (∏ i, w i) *
        ((Kern.single 2 K₁ * Kern.single 2 K₂).f 4 w * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (K₁ u * (τ₁ (u 0) * τ₂ (u 1)))) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K₂ v * τ₃ (v 0))) +
        (∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (K₁ u * (τ₁ (u 0) * τ₃ (u 1)))) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K₂ v * τ₂ (v 0))) +
        (∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (K₁ u * τ₁ (u 0))) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K₂ v * (τ₂ (v 0) * τ₃ (v 1)))) +
        (∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (K₁ u * (τ₂ (u 0) * τ₃ (u 1)))) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K₂ v * τ₁ (v 0))) +
        (∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (K₁ u * τ₂ (u 0))) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K₂ v * (τ₁ (v 0) * τ₃ (v 1)))) +
        (∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (K₁ u * τ₃ (u 0))) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K₂ v * (τ₁ (v 0) * τ₂ (v 1)))) := by
  obtain ⟨m₁, C₁, hC₁⟩ := h₁; obtain ⟨m₂, C₂, hC₂⟩ := h₂; obtain ⟨m₃, C₃, hC₃⟩ := h₃
  obtain ⟨CK₁, hCK₁⟩ := hK₁.bdd; obtain ⟨RK₁, hRK₁⟩ := hK₁.supp
  obtain ⟨CK₂, hCK₂⟩ := hK₂.bdd; obtain ⟨RK₂, hRK₂⟩ := hK₂.supp
  have hI : ∀ π : Equiv.Perm (Fin 4), IntegrableOn (fun w : Fin 4 → ℝ => (∏ i, w i) *
      (K₁ ![w (π 0), w (π 1)] * K₂ ![w (π 2), w (π 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) (Set.Ici 0) := by
    intro π
    have hmK1 : Measurable fun w : Fin 4 → ℝ => K₁ ![w (π 0), w (π 1)] :=
      hK₁.meas.comp (measurable_pi_iff.mpr fun i : Fin 2 => by fin_cases i <;> exact measurable_pi_apply _)
    have hmK2 : Measurable fun w : Fin 4 → ℝ => K₂ ![w (π 2), w (π 3)] :=
      hK₂.meas.comp (measurable_pi_iff.mpr fun i : Fin 2 => by fin_cases i <;> exact measurable_pi_apply _)
    refine integrableOn_prod_mul (C := CK₁ * CK₂ * (C₁ * C₂ * C₃)) (R := max RK₁ RK₂)
      ((hmK1.mul hmK2).mul (((m₁.comp (measurable_pi_apply 0)).mul (m₂.comp (measurable_pi_apply 1))).mul
        (m₃.comp (measurable_pi_apply 2)))) (fun w => ?_) (fun w hw i => ?_)
    · rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have h01 : 0 ≤ CK₁ := (abs_nonneg _).trans (hCK₁ (fun _ => 0))
      have h02 : 0 ≤ CK₂ := (abs_nonneg _).trans (hCK₂ (fun _ => 0))
      have hc1 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0); have hc2 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
      exact mul_le_mul (mul_le_mul (hCK₁ _) (hCK₂ _) (abs_nonneg _) h01)
        (mul_le_mul (mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) hc1) (hC₃ _) (abs_nonneg _) (mul_nonneg hc1 hc2))
        (by positivity) (mul_nonneg h01 h02)
    · have hk1 : K₁ ![w (π 0), w (π 1)] ≠ 0 := fun h => hw (by rw [h]; ring)
      have hk2 : K₂ ![w (π 2), w (π 3)] ≠ 0 := fun h => hw (by rw [h]; ring)
      have hpi : π (π.symm i) = i := π.apply_symm_apply i
      have : ∃ j : Fin 4, π j = i := ⟨π.symm i, hpi⟩
      rcases this with ⟨j, rfl⟩
      fin_cases j
      · exact ⟨(hRK₁ _ hk1 0).1, (hRK₁ _ hk1 0).2.trans (le_max_left _ _)⟩
      · exact ⟨(hRK₁ _ hk1 1).1, (hRK₁ _ hk1 1).2.trans (le_max_left _ _)⟩
      · exact ⟨(hRK₂ _ hk2 0).1, (hRK₂ _ hk2 0).2.trans (le_max_right _ _)⟩
      · exact ⟨(hRK₂ _ hk2 1).1, (hRK₂ _ hk2 1).2.trans (le_max_right _ _)⟩
  have hterm : ∀ (π : Equiv.Perm (Fin 4)) (G H : (Fin 2 → ℝ) → ℝ),
      (∀ w : Fin 4 → ℝ, (∏ i, w i) * (K₁ ![w (π 0), w (π 1)] * K₂ ![w (π 2), w (π 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
        G ![w (π 0), w (π 1)] * H ![w (π 2), w (π 3)]) →
      ∫ w in Set.Ici (0 : Fin 4 → ℝ), (∏ i, w i) *
        (K₁ ![w (π 0), w (π 1)] * K₂ ![w (π 2), w (π 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
        (∫ u in Set.Ici (0 : Fin 2 → ℝ), G u) * ∫ v in Set.Ici (0 : Fin 2 → ℝ), H v := by
    intro π G H heq
    rw [integral_congr_ae (Filter.Eventually.of_forall heq), ← split_pair22 G H,
      ← setIntegral_Ici_comp_perm (fun w : Fin 4 → ℝ => G ![w 0, w 1] * H ![w 2, w 3]) π]
  set p01 : Equiv.Perm (Fin 4) := 1
  set p02 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  set p03 : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 2 3
  set p12 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 0 1
  set p13 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3
  set p23 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hp01 : p01 0 = 0 ∧ p01 1 = 1 ∧ p01 2 = 2 ∧ p01 3 = 3 := by decide
  have hp02 : p02 0 = 0 ∧ p02 1 = 2 ∧ p02 2 = 1 ∧ p02 3 = 3 := by decide
  have hp03 : p03 0 = 0 ∧ p03 1 = 3 ∧ p03 2 = 1 ∧ p03 3 = 2 := by decide
  have hp12 : p12 0 = 1 ∧ p12 1 = 2 ∧ p12 2 = 0 ∧ p12 3 = 3 := by decide
  have hp13 : p13 0 = 1 ∧ p13 1 = 3 ∧ p13 2 = 0 ∧ p13 3 = 2 := by decide
  have hp23 : p23 0 = 2 ∧ p23 1 = 3 ∧ p23 2 = 0 ∧ p23 3 = 1 := by decide
  have eall : ∀ w : Fin 4 → ℝ, (∏ i, w i) * ((Kern.single 2 K₁ * Kern.single 2 K₂).f 4 w * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (∏ i, w i) * (K₁ ![w (p01 0), w (p01 1)] * K₂ ![w (p01 2), w (p01 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) +
        (∏ i, w i) * (K₁ ![w (p02 0), w (p02 1)] * K₂ ![w (p02 2), w (p02 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) +
        (∏ i, w i) * (K₁ ![w (p03 0), w (p03 1)] * K₂ ![w (p03 2), w (p03 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) +
        (∏ i, w i) * (K₁ ![w (p12 0), w (p12 1)] * K₂ ![w (p12 2), w (p12 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) +
        (∏ i, w i) * (K₁ ![w (p13 0), w (p13 1)] * K₂ ![w (p13 2), w (p13 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) +
        (∏ i, w i) * (K₁ ![w (p23 0), w (p23 1)] * K₂ ![w (p23 2), w (p23 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) := by
    intro w
    rw [mul_single2_f, hp01.1, hp01.2.1, hp01.2.2.1, hp01.2.2.2,
      hp02.1, hp02.2.1, hp02.2.2.1, hp02.2.2.2,
      hp03.1, hp03.2.1, hp03.2.2.1, hp03.2.2.2,
      hp12.1, hp12.2.1, hp12.2.2.1, hp12.2.2.2,
      hp13.1, hp13.2.1, hp13.2.2.1, hp13.2.2.2,
      hp23.1, hp23.2.1, hp23.2.2.1, hp23.2.2.2]
    ring
  have h12 : IntegrableOn (fun w : Fin 4 → ℝ =>
      (∏ i, w i) * (K₁ ![w (p01 0), w (p01 1)] * K₂ ![w (p01 2), w (p01 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) +
      (∏ i, w i) * (K₁ ![w (p02 0), w (p02 1)] * K₂ ![w (p02 2), w (p02 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) (Set.Ici 0) :=
    (hI p01).add (hI p02)
  have h13 : IntegrableOn (fun w : Fin 4 → ℝ =>
      ((∏ i, w i) * (K₁ ![w (p01 0), w (p01 1)] * K₂ ![w (p01 2), w (p01 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) +
       (∏ i, w i) * (K₁ ![w (p02 0), w (p02 1)] * K₂ ![w (p02 2), w (p02 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) +
      (∏ i, w i) * (K₁ ![w (p03 0), w (p03 1)] * K₂ ![w (p03 2), w (p03 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) (Set.Ici 0) :=
    h12.add (hI p03)
  have h14 : IntegrableOn (fun w : Fin 4 → ℝ =>
      (((∏ i, w i) * (K₁ ![w (p01 0), w (p01 1)] * K₂ ![w (p01 2), w (p01 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) +
        (∏ i, w i) * (K₁ ![w (p02 0), w (p02 1)] * K₂ ![w (p02 2), w (p02 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) +
       (∏ i, w i) * (K₁ ![w (p03 0), w (p03 1)] * K₂ ![w (p03 2), w (p03 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) +
      (∏ i, w i) * (K₁ ![w (p12 0), w (p12 1)] * K₂ ![w (p12 2), w (p12 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) (Set.Ici 0) :=
    h13.add (hI p12)
  have h15 : IntegrableOn (fun w : Fin 4 → ℝ =>
      ((((∏ i, w i) * (K₁ ![w (p01 0), w (p01 1)] * K₂ ![w (p01 2), w (p01 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) +
         (∏ i, w i) * (K₁ ![w (p02 0), w (p02 1)] * K₂ ![w (p02 2), w (p02 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) +
        (∏ i, w i) * (K₁ ![w (p03 0), w (p03 1)] * K₂ ![w (p03 2), w (p03 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) +
       (∏ i, w i) * (K₁ ![w (p12 0), w (p12 1)] * K₂ ![w (p12 2), w (p12 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) +
      (∏ i, w i) * (K₁ ![w (p13 0), w (p13 1)] * K₂ ![w (p13 2), w (p13 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) (Set.Ici 0) :=
    h14.add (hI p13)
  rw [integral_congr_ae (Filter.Eventually.of_forall eall),
    integral_add h15 (hI p23), integral_add h14 (hI p13), integral_add h13 (hI p12),
    integral_add h12 (hI p03), integral_add (hI p01) (hI p02),
    hterm p01 (fun u => (∏ i, u i) * (K₁ u * (τ₁ (u 0) * τ₂ (u 1)))) (fun v => (∏ i, v i) * (K₂ v * τ₃ (v 0)))
      (fun w => by rw [hp01.1, hp01.2.1, hp01.2.2.1, hp01.2.2.2]; simp [Fin.prod_univ_four, Fin.prod_univ_two]; ring),
    hterm p02 (fun u => (∏ i, u i) * (K₁ u * (τ₁ (u 0) * τ₃ (u 1)))) (fun v => (∏ i, v i) * (K₂ v * τ₂ (v 0)))
      (fun w => by rw [hp02.1, hp02.2.1, hp02.2.2.1, hp02.2.2.2]; simp [Fin.prod_univ_four, Fin.prod_univ_two]; ring),
    hterm p03 (fun u => (∏ i, u i) * (K₁ u * τ₁ (u 0))) (fun v => (∏ i, v i) * (K₂ v * (τ₂ (v 0) * τ₃ (v 1))))
      (fun w => by rw [hp03.1, hp03.2.1, hp03.2.2.1, hp03.2.2.2]; simp [Fin.prod_univ_four, Fin.prod_univ_two]; ring),
    hterm p12 (fun u => (∏ i, u i) * (K₁ u * (τ₂ (u 0) * τ₃ (u 1)))) (fun v => (∏ i, v i) * (K₂ v * τ₁ (v 0)))
      (fun w => by rw [hp12.1, hp12.2.1, hp12.2.2.1, hp12.2.2.2]; simp [Fin.prod_univ_four, Fin.prod_univ_two]; ring),
    hterm p13 (fun u => (∏ i, u i) * (K₁ u * τ₂ (u 0))) (fun v => (∏ i, v i) * (K₂ v * (τ₁ (v 0) * τ₃ (v 1))))
      (fun w => by rw [hp13.1, hp13.2.1, hp13.2.2.1, hp13.2.2.2]; simp [Fin.prod_univ_four, Fin.prod_univ_two]; ring),
    hterm p23 (fun u => (∏ i, u i) * (K₁ u * τ₃ (u 0))) (fun v => (∏ i, v i) * (K₂ v * (τ₁ (v 0) * τ₂ (v 1))))
      (fun w => by rw [hp23.1, hp23.2.1, hp23.2.2.1, hp23.2.2.2]; simp [Fin.prod_univ_four, Fin.prod_univ_two]; ring)]
def pairAA2 (a₁ a₂ p₁ p₂ p₃ : ℕ) : ℤ :=
  let K₁ := Mom.lgetK Mom.kers (kIdx a₁)
  let K₂ := Mom.lgetK Mom.kers (kIdx a₂)
  (-1) * (Mom.BF Mom.fw Mom.tps K₁ [p₁, p₂] * Mom.BF Mom.fw Mom.tps K₂ [p₃, 24] +
    Mom.BF Mom.fw Mom.tps K₁ [p₁, p₃] * Mom.BF Mom.fw Mom.tps K₂ [p₂, 24] +
    Mom.BF Mom.fw Mom.tps K₁ [p₁, 24] * Mom.BF Mom.fw Mom.tps K₂ [p₂, p₃] +
    Mom.BF Mom.fw Mom.tps K₁ [p₂, p₃] * Mom.BF Mom.fw Mom.tps K₂ [p₁, 24] +
    Mom.BF Mom.fw Mom.tps K₁ [p₂, 24] * Mom.BF Mom.fw Mom.tps K₂ [p₁, p₃] +
    Mom.BF Mom.fw Mom.tps K₁ [p₃, 24] * Mom.BF Mom.fw Mom.tps K₂ [p₁, p₂])
theorem pair_B2 (a₁ a₂ c₁ c₂ c₃ : ℕ) (ha₁ : a₁ = 4 ∨ a₁ = 6) (ha₂ : a₂ = 4 ∨ a₂ = 6)
    (h₁ : JLq c₁) (h₂ : JLq c₂) (h₃ : JLq c₃)
    (h1_12 : BFok Mom.tps (Mom.kers.getD (kIdx a₁) []) [pfIdx c₁, pfIdx c₂])
    (h1_13 : BFok Mom.tps (Mom.kers.getD (kIdx a₁) []) [pfIdx c₁, pfIdx c₃])
    (h1_23 : BFok Mom.tps (Mom.kers.getD (kIdx a₁) []) [pfIdx c₂, pfIdx c₃])
    (h1_1 : BFok Mom.tps (Mom.kers.getD (kIdx a₁) []) [pfIdx c₁, 24])
    (h1_2 : BFok Mom.tps (Mom.kers.getD (kIdx a₁) []) [pfIdx c₂, 24])
    (h1_3 : BFok Mom.tps (Mom.kers.getD (kIdx a₁) []) [pfIdx c₃, 24])
    (h2_12 : BFok Mom.tps (Mom.kers.getD (kIdx a₂) []) [pfIdx c₁, pfIdx c₂])
    (h2_13 : BFok Mom.tps (Mom.kers.getD (kIdx a₂) []) [pfIdx c₁, pfIdx c₃])
    (h2_23 : BFok Mom.tps (Mom.kers.getD (kIdx a₂) []) [pfIdx c₂, pfIdx c₃])
    (h2_1 : BFok Mom.tps (Mom.kers.getD (kIdx a₂) []) [pfIdx c₁, 24])
    (h2_2 : BFok Mom.tps (Mom.kers.getD (kIdx a₂) []) [pfIdx c₂, 24])
    (h2_3 : BFok Mom.tps (Mom.kers.getD (kIdx a₂) []) [pfIdx c₃, 24]) :
    pairing (wkern [a₁, a₂]) (wkern [c₁, c₂, c₃]) =
      ((scK a₁ : ℝ) * scK a₂) * (pfScale c₁ * pfScale c₂ * pfScale c₃) * ((400 : ℝ) ^ 4)⁻¹ *
        ((pairAA2 a₁ a₂ (pfIdx c₁) (pfIdx c₂) (pfIdx c₃) : ℝ) / ((Nat.factorial 32 : ℝ) ^ 2)) := by
  obtain ⟨K₁, hk₁, hK₁⟩ := simplex2 a₁ ha₁
  obtain ⟨K₂, hk₂, hK₂⟩ := simplex2 a₂ ha₂
  have hKr₁ : FnRegular K₁ := by
    have h := (wkern_regular [a₁]).reg 2; rw [wkern_single, hk₁] at h
    have e : (Kern.single 2 K₁).f 2 = K₁ := funext (single_f_self 2 K₁); rwa [e] at h
  have hKr₂ : FnRegular K₂ := by
    have h := (wkern_regular [a₂]).reg 2; rw [wkern_single, hk₂] at h
    have e : (Kern.single 2 K₂).f 2 = K₂ := funext (single_f_self 2 K₂); rwa [e] at h
  have hconc : Conc (wkern [a₁, a₂]) 4 := by
    have h := wkern_conc [a₁, a₂]; have hd : wdeg [a₁, a₂] = 4 := by rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl <;> rfl
    rwa [hd] at h
  rw [wkern_C [c₁, c₂, c₃] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    pairing_43 (wkern_regular [a₁, a₂]) hconc _ _ _ (jfun_BM c₁) (jfun_BM c₂) (jfun_BM c₃),
    wkern_cons, wkern_single, hk₁, hk₂,
    B2_terms K₁ K₂ hKr₁ hKr₂ _ _ _ (jfun_BM c₁) (jfun_BM c₂) (jfun_BM c₃),
    Bu2 K₁ _ _ hK₁ c₁ c₂ h₁ h₂ h1_12, Bu2one K₂ _ _ hK₂ c₃ h₃ h2_3,
    Bu2 K₁ _ _ hK₁ c₁ c₃ h₁ h₃ h1_13, Bu2one K₂ _ _ hK₂ c₂ h₂ h2_2,
    Bu2one K₁ _ _ hK₁ c₁ h₁ h1_1, Bu2 K₂ _ _ hK₂ c₂ c₃ h₂ h₃ h2_23,
    Bu2 K₁ _ _ hK₁ c₂ c₃ h₂ h₃ h1_23, Bu2one K₂ _ _ hK₂ c₁ h₁ h2_1,
    Bu2one K₁ _ _ hK₁ c₂ h₂ h1_2, Bu2 K₂ _ _ hK₂ c₁ c₃ h₁ h₃ h2_13,
    Bu2one K₁ _ _ hK₁ c₃ h₃ h1_3, Bu2 K₂ _ _ hK₂ c₁ c₂ h₁ h₂ h2_12]
  unfold pairAA2
  rw [lgetK_eq, lgetK_eq]
  have hF : (Nat.factorial 32 : ℝ) ≠ 0 := by positivity
  push_cast; field_simp
end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS7
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
