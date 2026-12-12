/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part60d
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomAS8
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MA
open Distinct67 Distinct67.WPF Distinct67.WPF.Raw Distinct67.WPF.B16
def lgetW (l : List (List ℕ)) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun a _ ih k => Nat.casesOn (motive := fun _ => List ℕ) k a (fun k' => ih k')) l
def lgetR (l : List (List (ℤ × ℕ))) : ℕ → List (ℤ × ℕ) :=
  List.rec (motive := fun _ => ℕ → List (ℤ × ℕ)) (fun _ => [])
    (fun a _ ih k => Nat.casesOn (motive := fun _ => List (ℤ × ℕ)) k a (fun k' => ih k')) l
def lgetE (l : List (ℤ × ℕ)) : ℕ → ℤ × ℕ :=
  List.rec (motive := fun _ => ℕ → ℤ × ℕ) (fun _ => (0, 0))
    (fun a _ ih k => Nat.casesOn (motive := fun _ => ℤ × ℕ) k a (fun k' => ih k')) l
theorem lgetW_eq (l : List (List ℕ)) (k : ℕ) : lgetW l k = l.getD k [] := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k
theorem lgetR_eq (l : List (List (ℤ × ℕ))) (k : ℕ) : lgetR l k = l.getD k [] := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k
theorem lgetE_eq (l : List (ℤ × ℕ)) (k : ℕ) : lgetE l k = l.getD k (0, 0) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k
def pfD (c : ℕ) : ℕ :=
  if c = 0 then 1 else if c = 1 then 20 else if c = 2 then 300 else if c = 3 then 8000
  else if c = 27 then 45622886400000000000000000000000000000000000 else 1
def scKd (a : ℕ) : ℕ := if a = 4 ∨ a = 5 then 1 else if a = 6 then 40 else 60
theorem pfScale_eq (c : ℕ) : (pfScale c : ℝ) = 1 / (pfD c : ℝ) := by
  unfold pfScale pfD
  split_ifs <;> norm_num
theorem scK_eq (a : ℕ) : (scK a : ℝ) = 1 / (scKd a : ℝ) := by
  unfold scK scKd
  split_ifs <;> norm_num
theorem pfD_pos (c : ℕ) : 0 < pfD c := by unfold pfD; split_ifs <;> positivity
theorem scKd_pos (a : ℕ) : 0 < scKd a := by unfold scKd; split_ifs <;> norm_num
def LCn : ℕ := 3099044504245996706400
def oDenN : ℕ := 13700538167568005568682565353810787200927734375 * 2 ^ 61
theorem oDen_eq : oDen = oDenN := by decide +kernel
def JLqB (c : ℕ) : Bool := decide (c < 4 ∨ (8 ≤ c ∧ c < 27) ∨ c = 27)
theorem JLqB_sound {c : ℕ} (h : JLqB c = true) : JLq c := by
  unfold JLqB at h
  rw [decide_eq_true_eq] at h
  rcases h with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
def BFokB (K : List (List ℕ × ℤ)) (G : List ℕ) : Bool :=
  K.all fun m => decide (m.1.length = G.length ∧ 1 + degBound (Mom.factors Mom.tps m.1 G) + G.length ≤ 33)
theorem BFokB_sound {K : List (List ℕ × ℤ)} {G : List ℕ} (h : BFokB K G = true) : BFok Mom.tps K G := by
  unfold BFokB at h
  rw [List.all_eq_true] at h
  intro m hm
  exact of_decide_eq_true (h m hm)
def cmpB (x : ℤ × ℕ) (S k ℓ : ℕ) (V : ℤ) : Bool :=
  decide (x.1 * 2 ^ x.2 * ((S * 400 ^ k * Nat.factorial 32 * LCn ^ ℓ : ℕ) : ℤ) = (oDenN : ℤ) * V)
theorem cmpB_sound {x : ℤ × ℕ} {S k ℓ : ℕ} {V : ℤ} (hS : 0 < S) (h : cmpB x S k ℓ V = true) :
    ev x oDen = (V : ℝ) / ((S : ℝ) * 400 ^ k * (Nat.factorial 32 : ℝ) * (LCn : ℝ) ^ ℓ) := by
  unfold cmpB at h
  have h' := of_decide_eq_true h
  have hR : ((x.1 * 2 ^ x.2 * ((S * 400 ^ k * Nat.factorial 32 * LCn ^ ℓ : ℕ) : ℤ) : ℤ) : ℝ) =
      (((oDenN : ℤ) * V : ℤ) : ℝ) := by rw [h']
  push_cast at hR
  unfold ev
  rw [oDen_eq]
  have h1 : (oDenN : ℝ) ≠ 0 := by unfold oDenN; positivity
  have h2 : (S : ℝ) * 400 ^ k * (Nat.factorial 32 : ℝ) * (LCn : ℝ) ^ ℓ ≠ 0 := by
    have : (0 : ℝ) < S := by exact_mod_cast hS
    unfold LCn; positivity
  rw [div_eq_div_iff h1 h2]
  linarith
def cmpB2 (x : ℤ × ℕ) (S k : ℕ) (V : ℤ) : Bool :=
  decide (x.1 * 2 ^ x.2 * ((S * 400 ^ k * Nat.factorial 32 ^ 2 : ℕ) : ℤ) = (oDenN : ℤ) * V)
theorem cmpB2_sound {x : ℤ × ℕ} {S k : ℕ} {V : ℤ} (hS : 0 < S) (h : cmpB2 x S k V = true) :
    ev x oDen = (V : ℝ) / ((S : ℝ) * 400 ^ k * (Nat.factorial 32 : ℝ) ^ 2) := by
  unfold cmpB2 at h
  have h' := of_decide_eq_true h
  have hR : ((x.1 * 2 ^ x.2 * ((S * 400 ^ k * Nat.factorial 32 ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) =
      (((oDenN : ℤ) * V : ℤ) : ℝ) := by rw [h']
  push_cast at hR
  unfold ev
  rw [oDen_eq]
  have h1 : (oDenN : ℝ) ≠ 0 := by unfold oDenN; positivity
  have h2 : (S : ℝ) * 400 ^ k * (Nat.factorial 32 : ℝ) ^ 2 ≠ 0 := by
    have : (0 : ℝ) < S := by exact_mod_cast hS
    positivity
  rw [div_eq_div_iff h1 h2]
  linarith
def farB (W C : List ℕ) (x : ℤ × ℕ) : Bool :=
  decide ((wdeg W + 2 ≤ wdeg C ∨ wdeg C + 2 ≤ wdeg W) ∧ x.1 = 0)
theorem farB_sound {W C : List ℕ} {x : ℤ × ℕ} (h : farB W C x = true) :
    ev x oDen = pairing (wkern W) (wkern C) := by
  unfold farB at h
  obtain ⟨hd, hx⟩ := of_decide_eq_true h
  rw [pairing_conc_far (wkern_conc W) (wkern_conc C) hd]
  simp [ev, hx]
def chkWC (W C : List ℕ) (x : ℤ × ℕ) : Bool :=
  match W, C with
  | [a], [c] =>
    if (a = 4 ∨ a = 6) ∧ JLqB c = true then
      BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c, 24] &&
        cmpB x (scKd a * pfD c) 2 0 (Mom.pairA AD (kIdx a, []) [pfIdx c])
    else farB W C x
  | [a], [c₁, c₂] =>
    if (a = 4 ∨ a = 6) ∧ JLqB c₁ = true ∧ JLqB c₂ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₁, pfIdx c₂] &&
        cmpB x (scKd a * (pfD c₁ * pfD c₂)) 2 0 (Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂])
    else if (a = 5 ∨ a = 7) ∧ JLqB c₁ = true ∧ JLqB c₂ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₁, pfIdx c₂, 24] &&
        cmpB x (scKd a * (pfD c₁ * pfD c₂)) 3 0 (Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂])
    else farB W C x
  | [f, a], [c₁, c₂] =>
    if f < 4 ∧ (a = 4 ∨ a = 6) ∧ JLqB c₁ = true ∧ JLqB c₂ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₁, 24] && BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₂, 24] &&
        BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₁, pfIdx c₂] &&
        cmpB x (scKd a * (pfD f * (pfD c₁ * pfD c₂))) 3 1 (Mom.pairA AD (kIdx a, [f]) [pfIdx c₁, pfIdx c₂])
    else farB W C x
  | [a], [c₁, c₂, c₃] =>
    if (a = 4 ∨ a = 6) ∧ JLqB c₁ = true ∧ JLqB c₂ = true ∧ JLqB c₃ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₂, pfIdx c₃] &&
        BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₁, pfIdx c₃] &&
        BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₁, pfIdx c₂] &&
        cmpB x (scKd a * (pfD c₁ * pfD c₂ * pfD c₃)) 3 1 (Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂, pfIdx c₃])
    else if (a = 5 ∨ a = 7) ∧ JLqB c₁ = true ∧ JLqB c₂ = true ∧ JLqB c₃ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₁, pfIdx c₂, pfIdx c₃] &&
        cmpB x (scKd a * (pfD c₁ * pfD c₂ * pfD c₃)) 3 0 (Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂, pfIdx c₃])
    else farB W C x
  | [u, v], [c₁, c₂, c₃] =>
    if u < 4 ∧ (v = 4 ∨ v = 6) ∧ JLqB c₁ = true ∧ JLqB c₂ = true ∧ JLqB c₃ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₂, pfIdx c₃] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₁, pfIdx c₃] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₁, pfIdx c₂] &&
        cmpB x (scKd v * (pfD u * (pfD c₁ * pfD c₂ * pfD c₃))) 3 1 (Mom.pairA AD (kIdx v, [u]) [pfIdx c₁, pfIdx c₂, pfIdx c₃])
    else if u < 4 ∧ (v = 5 ∨ v = 7) ∧ JLqB c₁ = true ∧ JLqB c₂ = true ∧ JLqB c₃ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₂, pfIdx c₃, 24] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₁, pfIdx c₃, 24] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₁, pfIdx c₂, 24] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₁, pfIdx c₂, pfIdx c₃] &&
        cmpB x (scKd v * (pfD u * (pfD c₁ * pfD c₂ * pfD c₃))) 4 1 (Mom.pairA AD (kIdx v, [u]) [pfIdx c₁, pfIdx c₂, pfIdx c₃])
    else if (u = 4 ∨ u = 6) ∧ (v = 4 ∨ v = 6) ∧ JLqB c₁ = true ∧ JLqB c₂ = true ∧ JLqB c₃ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx u)) [pfIdx c₁, pfIdx c₂] &&
        BFokB (Mom.lgetK Mom.kers (kIdx u)) [pfIdx c₁, pfIdx c₃] &&
        BFokB (Mom.lgetK Mom.kers (kIdx u)) [pfIdx c₂, pfIdx c₃] &&
        BFokB (Mom.lgetK Mom.kers (kIdx u)) [pfIdx c₁, 24] &&
        BFokB (Mom.lgetK Mom.kers (kIdx u)) [pfIdx c₂, 24] &&
        BFokB (Mom.lgetK Mom.kers (kIdx u)) [pfIdx c₃, 24] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₁, pfIdx c₂] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₁, pfIdx c₃] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₂, pfIdx c₃] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₁, 24] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₂, 24] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₃, 24] &&
        cmpB2 x (scKd u * scKd v * (pfD c₁ * pfD c₂ * pfD c₃)) 4 (pairAA2 u v (pfIdx c₁) (pfIdx c₂) (pfIdx c₃))
    else farB W C x
  | _, _ => farB W C x
theorem pfIdx_f {f : ℕ} (hf : f < 4) : pfIdx f = f := by unfold pfIdx; rw [if_pos hf]
theorem chkWC_sound (W C : List ℕ) (x : ℤ × ℕ) (h : chkWC W C x = true) :
    ev x oDen = pairing (wkern W) (wkern C) := by
  have hF : (0 : ℝ) < (Nat.factorial 32 : ℝ) := by positivity
  unfold chkWC at h
  split at h
  ·
    rename_i a c
    split_ifs at h with hs
    · obtain ⟨ha, hc⟩ := hs
      rw [Bool.and_eq_true] at h
      obtain ⟨hb, hm⟩ := h
      rw [lgetK_eq] at hb
      rw [cmpB_sound (Nat.mul_pos (scKd_pos a) (pfD_pos c)) hm,
        pair_B0 a c ha (JLqB_sound hc) (BFokB_sound hb), scK_eq, pfScale_eq]
      have := pfD_pos c; have := scKd_pos a
      push_cast
      field_simp
    · exact farB_sound h
  ·
    rename_i a c₁ c₂
    split_ifs at h with hs hs'
    · obtain ⟨ha, hc₁, hc₂⟩ := hs
      rw [Bool.and_eq_true] at h
      obtain ⟨hb, hm⟩ := h
      rw [lgetK_eq] at hb
      rw [cmpB_sound (Nat.mul_pos (scKd_pos a) (Nat.mul_pos (pfD_pos c₁) (pfD_pos c₂))) hm,
        pair_A0 a c₁ c₂ ha (JLqB_sound hc₁) (JLqB_sound hc₂) (BFokB_sound hb), scK_eq, pfScale_eq, pfScale_eq]
      have := pfD_pos c₁; have := pfD_pos c₂; have := scKd_pos a
      push_cast
      field_simp
    · obtain ⟨ha, hc₁, hc₂⟩ := hs'
      rw [Bool.and_eq_true] at h
      obtain ⟨hb, hm⟩ := h
      rw [lgetK_eq] at hb
      rw [cmpB_sound (Nat.mul_pos (scKd_pos a) (Nat.mul_pos (pfD_pos c₁) (pfD_pos c₂))) hm,
        pair_B0' a c₁ c₂ ha (JLqB_sound hc₁) (JLqB_sound hc₂) (BFokB_sound hb), scK_eq, pfScale_eq, pfScale_eq]
      have := pfD_pos c₁; have := pfD_pos c₂; have := scKd_pos a
      push_cast
      field_simp
    · exact farB_sound h
  ·
    rename_i f a c₁ c₂
    split_ifs at h with hs
    · obtain ⟨hf, ha, hc₁, hc₂⟩ := hs
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hb₁, hb₂⟩, hb⟩, hm⟩ := h
      rw [lgetK_eq] at hb₁ hb₂ hb
      rw [cmpB_sound (Nat.mul_pos (scKd_pos a) (Nat.mul_pos (pfD_pos f) (Nat.mul_pos (pfD_pos c₁)
        (pfD_pos c₂)))) hm, pair_B1 f a c₁ c₂ hf ha (JLqB_sound hc₁) (JLqB_sound hc₂) (BFokB_sound hb₁)
        (BFokB_sound hb₂) (BFokB_sound hb), scK_eq, pfScale_eq, pfScale_eq, pfScale_eq]
      have := pfD_pos c₁; have := pfD_pos c₂; have := pfD_pos f; have := scKd_pos a
      have hL : (LCq : ℝ) = (LCn : ℝ) := by unfold LCq LCn; norm_num
      rw [hL]
      have : (0 : ℝ) < LCn := by unfold LCn; norm_num
      push_cast
      field_simp
    · exact farB_sound h
  ·
    rename_i a c₁ c₂ c₃
    split_ifs at h with hs hs'
    · obtain ⟨ha, hc₁, hc₂, hc₃⟩ := hs
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hb23, hb13⟩, hb12⟩, hm⟩ := h
      rw [lgetK_eq] at hb23 hb13 hb12
      rw [cmpB_sound (Nat.mul_pos (scKd_pos a) (Nat.mul_pos (Nat.mul_pos (pfD_pos c₁) (pfD_pos c₂)) (pfD_pos c₃))) hm,
        pair_C0 a c₁ c₂ c₃ ha (JLqB_sound hc₁) (JLqB_sound hc₂) (JLqB_sound hc₃)
          (BFokB_sound hb23) (BFokB_sound hb13) (BFokB_sound hb12),
        scK_eq, pfScale_eq, pfScale_eq, pfScale_eq]
      have := pfD_pos c₁; have := pfD_pos c₂; have := pfD_pos c₃; have := scKd_pos a
      have hL : (LCq : ℝ) = (LCn : ℝ) := by unfold LCq LCn; norm_num
      rw [hL]; have : (0 : ℝ) < LCn := by unfold LCn; norm_num
      push_cast; field_simp
    · obtain ⟨ha, hc₁, hc₂, hc₃⟩ := hs'
      rw [Bool.and_eq_true] at h
      obtain ⟨hb, hm⟩ := h
      rw [lgetK_eq] at hb
      rw [cmpB_sound (Nat.mul_pos (scKd_pos a) (Nat.mul_pos (Nat.mul_pos (pfD_pos c₁) (pfD_pos c₂)) (pfD_pos c₃))) hm,
        pair_A0' a c₁ c₂ c₃ ha (JLqB_sound hc₁) (JLqB_sound hc₂) (JLqB_sound hc₃) (BFokB_sound hb),
        scK_eq, pfScale_eq, pfScale_eq, pfScale_eq]
      have := pfD_pos c₁; have := pfD_pos c₂; have := pfD_pos c₃; have := scKd_pos a
      push_cast; field_simp
    · exact farB_sound h
  ·
    rename_i u v c₁ c₂ c₃
    split_ifs at h with hs1 hs2 hs3
    · obtain ⟨hu, hv, hc₁, hc₂, hc₃⟩ := hs1
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hb23, hb13⟩, hb12⟩, hm⟩ := h
      rw [lgetK_eq] at hb23 hb13 hb12
      rw [cmpB_sound (Nat.mul_pos (scKd_pos v) (Nat.mul_pos (pfD_pos u) (Nat.mul_pos (Nat.mul_pos (pfD_pos c₁) (pfD_pos c₂)) (pfD_pos c₃)))) hm,
        pair_A1 u v c₁ c₂ c₃ hu hv (JLqB_sound hc₁) (JLqB_sound hc₂) (JLqB_sound hc₃)
          (BFokB_sound hb23) (BFokB_sound hb13) (BFokB_sound hb12),
        scK_eq, pfScale_eq, pfScale_eq, pfScale_eq, pfScale_eq]
      have := pfD_pos u; have := pfD_pos c₁; have := pfD_pos c₂; have := pfD_pos c₃; have := scKd_pos v
      have hL : (LCq : ℝ) = (LCn : ℝ) := by unfold LCq LCn; norm_num
      rw [hL]; have : (0 : ℝ) < LCn := by unfold LCn; norm_num
      push_cast; field_simp
    · obtain ⟨hu, hv, hc₁, hc₂, hc₃⟩ := hs2
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨hb23, hb13⟩, hb12⟩, hb⟩, hm⟩ := h
      rw [lgetK_eq] at hb23 hb13 hb12 hb
      rw [cmpB_sound (Nat.mul_pos (scKd_pos v) (Nat.mul_pos (pfD_pos u) (Nat.mul_pos (Nat.mul_pos (pfD_pos c₁) (pfD_pos c₂)) (pfD_pos c₃)))) hm,
        pair_B1' u v c₁ c₂ c₃ hu hv (JLqB_sound hc₁) (JLqB_sound hc₂) (JLqB_sound hc₃)
          (BFokB_sound hb23) (BFokB_sound hb13) (BFokB_sound hb12) (BFokB_sound hb),
        scK_eq, pfScale_eq, pfScale_eq, pfScale_eq, pfScale_eq]
      have := pfD_pos u; have := pfD_pos c₁; have := pfD_pos c₂; have := pfD_pos c₃; have := scKd_pos v
      have hL : (LCq : ℝ) = (LCn : ℝ) := by unfold LCq LCn; norm_num
      rw [hL]; have : (0 : ℝ) < LCn := by unfold LCn; norm_num
      push_cast; field_simp
    · obtain ⟨hu, hv, hc₁, hc₂, hc₃⟩ := hs3
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1_12, h1_13⟩, h1_23⟩, h1_1⟩, h1_2⟩, h1_3⟩, h2_12⟩, h2_13⟩, h2_23⟩, h2_1⟩, h2_2⟩, h2_3⟩, hm⟩ := h
      rw [lgetK_eq] at h1_12 h1_13 h1_23 h1_1 h1_2 h1_3 h2_12 h2_13 h2_23 h2_1 h2_2 h2_3
      rw [cmpB2_sound (Nat.mul_pos (Nat.mul_pos (scKd_pos u) (scKd_pos v)) (Nat.mul_pos (Nat.mul_pos (pfD_pos c₁) (pfD_pos c₂)) (pfD_pos c₃))) hm,
        pair_B2 u v c₁ c₂ c₃ hu hv (JLqB_sound hc₁) (JLqB_sound hc₂) (JLqB_sound hc₃)
          (BFokB_sound h1_12) (BFokB_sound h1_13) (BFokB_sound h1_23) (BFokB_sound h1_1) (BFokB_sound h1_2) (BFokB_sound h1_3)
          (BFokB_sound h2_12) (BFokB_sound h2_13) (BFokB_sound h2_23) (BFokB_sound h2_1) (BFokB_sound h2_2) (BFokB_sound h2_3),
        scK_eq, scK_eq, pfScale_eq, pfScale_eq, pfScale_eq]
      have := pfD_pos c₁; have := pfD_pos c₂; have := pfD_pos c₃; have := scKd_pos u; have := scKd_pos v
      push_cast; field_simp
    · exact farB_sound h
  · exact farB_sound h
def pairChk (i j : ℕ) : Bool :=
  cond (isJ (lgetW rawW i) == isJ (lgetW rawW j)) true
    (cond (isJ (lgetW rawW i)) (chkWC (lgetW rawW j) (lgetW rawW i) (lgetE (lgetR oTab i) (j - i)))
      (chkWC (lgetW rawW i) (lgetW rawW j) (lgetE (lgetR oTab i) (j - i))))
theorem pairChk_sound (i j : ℕ) (h : pairChk i j = true) (hP : isJ (word i) ≠ isJ (word j)) :
    oVal i j = pairing (wkern (word i)) (wkern (word j)) := by
  unfold pairChk at h
  rw [lgetW_eq, lgetW_eq, lgetR_eq, lgetE_eq] at h
  unfold oVal
  have hne : (isJ (word i) == isJ (word j)) = false := by
    rw [beq_eq_false_iff_ne]; exact hP
  unfold word at hne hP ⊢
  rw [hne, cond_false] at h
  cases hi : isJ (rawW.getD i []) with
  | true =>
    rw [hi, cond_true] at h
    rw [chkWC_sound _ _ _ h, pairing_comm]
  | false =>
    rw [hi, cond_false] at h
    exact chkWC_sound _ _ _ h
end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS8
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
