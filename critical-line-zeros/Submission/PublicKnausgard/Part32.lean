/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part31
import Lean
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
  if c = 0 then 1 else if c = 1 then 16 else if c = 2 then 192 else if c = 3 then 4096
  else if c = 23 then 679833984375 * 2 ^ 100 else 1

def scKd (a : ℕ) : ℕ := if a = 4 ∨ a = 5 then 1 else if a = 6 then 32 else 48

theorem pfScale_eq (c : ℕ) : (pfScale c : ℝ) = 1 / (pfD c : ℝ) := by
  unfold pfScale pfD
  split_ifs <;> norm_num

theorem scK_eq (a : ℕ) : (scK a : ℝ) = 1 / (scKd a : ℝ) := by
  unfold scK scKd
  split_ifs <;> norm_num

theorem pfD_pos (c : ℕ) : 0 < pfD c := by unfold pfD; split_ifs <;> positivity

theorem scKd_pos (a : ℕ) : 0 < scKd a := by unfold scKd; split_ifs <;> norm_num

def LCn : ℕ := 3099044504245996706400

def oDenN : ℕ := 44339677498752435207366943359375 * 2 ^ 118

theorem oDen_eq : oDen = oDenN := by decide +kernel

def JLqB (c : ℕ) : Bool := decide (c < 4 ∨ (8 ≤ c ∧ c < 23) ∨ c = 23)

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
  decide (x.1 * 2 ^ x.2 * ((S * 256 ^ k * Nat.factorial 32 * LCn ^ ℓ : ℕ) : ℤ) = (oDenN : ℤ) * V)

theorem cmpB_sound {x : ℤ × ℕ} {S k ℓ : ℕ} {V : ℤ} (hS : 0 < S) (h : cmpB x S k ℓ V = true) :
    ev x oDen = (V : ℝ) / ((S : ℝ) * 256 ^ k * (Nat.factorial 32 : ℝ) * (LCn : ℝ) ^ ℓ) := by
  unfold cmpB at h
  have h' := of_decide_eq_true h
  have hR : ((x.1 * 2 ^ x.2 * ((S * 256 ^ k * Nat.factorial 32 * LCn ^ ℓ : ℕ) : ℤ) : ℤ) : ℝ) =
      (((oDenN : ℤ) * V : ℤ) : ℝ) := by rw [h']
  push_cast at hR
  unfold ev
  rw [oDen_eq]
  have h1 : (oDenN : ℝ) ≠ 0 := by unfold oDenN; positivity
  have h2 : (S : ℝ) * 256 ^ k * (Nat.factorial 32 : ℝ) * (LCn : ℝ) ^ ℓ ≠ 0 := by
    have : (0 : ℝ) < S := by exact_mod_cast hS
    unfold LCn; positivity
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
      BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c, 20] &&
        cmpB x (scKd a * pfD c) 2 0 (Mom.pairA AD (kIdx a, []) [pfIdx c])
    else farB W C x
  | [a], [c₁, c₂] =>
    if (a = 4 ∨ a = 6) ∧ JLqB c₁ = true ∧ JLqB c₂ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₁, pfIdx c₂] &&
        cmpB x (scKd a * (pfD c₁ * pfD c₂)) 2 0 (Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂])
    else if (a = 5 ∨ a = 7) ∧ JLqB c₁ = true ∧ JLqB c₂ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₁, pfIdx c₂, 20] &&
        cmpB x (scKd a * (pfD c₁ * pfD c₂)) 3 0 (Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂])
    else farB W C x
  | [f, a], [c₁, c₂] =>
    if f < 4 ∧ (a = 4 ∨ a = 6) ∧ JLqB c₁ = true ∧ JLqB c₂ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₁, 20] && BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₂, 20] &&
        BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₁, pfIdx c₂] &&
        cmpB x (scKd a * (pfD f * (pfD c₁ * pfD c₂))) 3 1 (Mom.pairA AD (kIdx a, [f]) [pfIdx c₁, pfIdx c₂])
    else farB W C x
  | _, _ => farB W C x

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

section Src_Distinct67_WPF_MomASChk1

namespace Distinct67.WPF.MA

theorem ajChk1 : ∀ i, i < 20 → ∀ j, j < 89 → i ≤ j → pairChk i j = true := by decide +kernel

end Distinct67.WPF.MA
end Src_Distinct67_WPF_MomASChk1

section Src_Distinct67_WPF_MomASChk2

namespace Distinct67.WPF.MA

theorem ajChk2 : ∀ i, i < 15 → ∀ j, j < 89 → i + 20 ≤ j → pairChk (i + 20) j = true := by decide +kernel

end Distinct67.WPF.MA
end Src_Distinct67_WPF_MomASChk2

section Src_Distinct67_WPF_MomASChk3

namespace Distinct67.WPF.MA

theorem ajChk3 : ∀ i, i < 25 → ∀ j, j < 89 → i + 35 ≤ j → pairChk (i + 35) j = true := by decide +kernel

end Distinct67.WPF.MA
end Src_Distinct67_WPF_MomASChk3

section Src_Distinct67_WPF_MomASChk4

namespace Distinct67.WPF.MA

theorem ajChk4 : ∀ i, i < 29 → ∀ j, j < 89 → i + 60 ≤ j → pairChk (i + 60) j = true := by decide +kernel

end Distinct67.WPF.MA
end Src_Distinct67_WPF_MomASChk4

section Src_Distinct67_WPF_MomASChk

namespace Distinct67.WPF.MA

theorem ajChk : ∀ i, i < 89 → ∀ j, j < 89 → i ≤ j → pairChk i j = true := by
  intro i hi j hj hij
  by_cases h1 : i < 20
  · exact ajChk1 i h1 j hj (by omega)
  by_cases h2 : i < 35
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 20 := ⟨i - 20, by omega⟩
    exact ajChk2 k (by omega) j hj hij
  by_cases h3 : i < 60
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 35 := ⟨i - 35, by omega⟩
    exact ajChk3 k (by omega) j hj hij
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 60 := ⟨i - 60, by omega⟩
    exact ajChk4 k (by omega) j hj hij

end Distinct67.WPF.MA
end Src_Distinct67_WPF_MomASChk

section Src_Distinct67_WPF_MomASound

namespace Distinct67.WPF.Raw

theorem aj_slice : PairSlice fun a b => isJ a ≠ isJ b := by
  intro i j hij hj hP
  exact MA.pairChk_sound i j (MA.ajChk i (by omega) j hj hij) hP

end Distinct67.WPF.Raw
end Src_Distinct67_WPF_MomASound

section Src_Distinct67_WPF_MomAASInt

open MeasureTheory

noncomputable section

namespace Distinct67.WPF.MAA

open Distinct67.WPF.Raw (setIntegral_Ici_comp_perm setIntegral_Ici_prod)

theorem split0 {n : ℕ} (F : (Fin (n + 1) → ℝ) → ℝ) (hF : IntegrableOn F (Set.Ici 0)) :
    ∫ t in Set.Ici (0 : Fin (n + 1) → ℝ), F t =
      ∫ x in Set.Ici (0 : ℝ), ∫ y in Set.Ici (0 : Fin n → ℝ), F (Fin.cons x y) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hpre : e.symm ⁻¹' (Set.Ici (0 : Fin (n + 1) → ℝ)) = Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ) := by
    ext ⟨x, y⟩
    simp [e, MeasurableEquiv.piFinSuccAbove, Pi.le_def, Fin.forall_fin_succ]
  have h1 := hmp.setIntegral_preimage_emb e.symm.measurableEmbedding F (Set.Ici 0)
  rw [← h1, hpre]
  have hint : IntegrableOn (F ∘ e.symm) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ)) (volume.prod volume) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF
  rw [Measure.volume_eq_prod, setIntegral_prod (fun z => F (e.symm z)) hint]
  have he : ∀ x y, e.symm (x, y) = Fin.cons x y := fun x y => by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [e, MeasurableEquiv.piFinSuccAbove]
  simp only [he]

theorem splitLast {n : ℕ} (F : (Fin (n + 1) → ℝ) → ℝ) (hF : IntegrableOn F (Set.Ici 0)) :
    ∫ t in Set.Ici (0 : Fin (n + 1) → ℝ), F t =
      ∫ y in Set.Ici (0 : Fin n → ℝ), ∫ x in Set.Ici (0 : ℝ), F (Fin.snoc y x) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have he : ∀ x y, e.symm (x, y) = Fin.snoc y x := fun x y => by
    simp [e, MeasurableEquiv.piFinSuccAbove]
    rfl
  have hpre : e.symm ⁻¹' (Set.Ici (0 : Fin (n + 1) → ℝ)) = Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, he, Set.mem_Ici, Set.mem_prod, Pi.le_def, Pi.zero_apply]
    constructor
    · intro h
      refine ⟨by simpa using h (Fin.last n), fun i => by simpa using h (Fin.castSucc i)⟩
    · rintro ⟨h1, h2⟩ i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using h1
      · simpa using h2 j
  have h1 := hmp.setIntegral_preimage_emb e.symm.measurableEmbedding F (Set.Ici 0)
  rw [← h1, hpre]
  have hint : IntegrableOn (F ∘ e.symm) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ)) (volume.prod volume) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF
  rw [Measure.volume_eq_prod]
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  rw [← Measure.prod_restrict, integral_prod_symm (fun z => F (e.symm z)) hint]
  simp only [he]

theorem splitAt' {n : ℕ} (i : Fin (n + 1)) (F : (Fin (n + 1) → ℝ) → ℝ) (hF : IntegrableOn F (Set.Ici 0)) :
    ∫ t in Set.Ici (0 : Fin (n + 1) → ℝ), F t =
      ∫ y in Set.Ici (0 : Fin n → ℝ), ∫ x in Set.Ici (0 : ℝ), F (Fin.insertNth i x y) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have he : ∀ x y, e.symm (x, y) = Fin.insertNth i x y := fun x y => rfl
  have hpre : e.symm ⁻¹' (Set.Ici (0 : Fin (n + 1) → ℝ)) = Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, he, Set.mem_Ici, Set.mem_prod, Pi.le_def, Pi.zero_apply]
    rw [Fin.forall_iff_succAbove i]
    simp
  have h1 := hmp.setIntegral_preimage_emb e.symm.measurableEmbedding F (Set.Ici 0)
  rw [← h1, hpre]
  have hint : IntegrableOn (F ∘ e.symm) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ)) (volume.prod volume) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF
  rw [Measure.volume_eq_prod]
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  rw [← Measure.prod_restrict, integral_prod_symm (fun z => F (e.symm z)) hint]
  simp only [he]

theorem integrableOn_box {n : ℕ} {G : (Fin n → ℝ) → ℝ} (hG : Measurable G) {C R : ℝ}
    (hbd : ∀ x, (∀ i, 0 ≤ x i ∧ x i ≤ R) → |G x| ≤ C)
    (hsupp : ∀ x, (∀ i, 0 ≤ x i) → G x ≠ 0 → ∀ i, x i ≤ R) : IntegrableOn G (Set.Ici 0) := by
  have h := integrableOn_Ici_of_bdd (G := (Set.Ici (0 : Fin n → ℝ)).indicator G) (C := C) (R := R)
    ((hG.indicator measurableSet_Ici).aestronglyMeasurable)
    (fun x hx => by
      have hx0 : x ∈ Set.Ici (0 : Fin n → ℝ) := fun i => (hx i).1
      rw [Set.indicator_of_mem hx0]
      exact hbd x hx)
    (fun x hx i => by
      have hx0 : x ∈ Set.Ici (0 : Fin n → ℝ) := by
        by_contra h
        exact hx (Set.indicator_of_notMem h G)
      rw [Set.indicator_of_mem hx0] at hx
      exact ⟨hx0 i, hsupp x hx0 hx i⟩)
  exact h.congr_fun (fun x hx => Set.indicator_of_mem hx G) measurableSet_Ici

def ind (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

theorem ind_nonneg (p : Prop) [Decidable p] : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num

theorem ind_le_one (p : Prop) [Decidable p] : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num

theorem abs_ind_le (p : Prop) [Decidable p] : |ind p| ≤ 1 := by
  rw [abs_of_nonneg (ind_nonneg p)]; exact ind_le_one p

theorem measurable_ind_le {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => ind (f x ≤ g x) :=
  Measurable.ite (measurableSet_le hf hg) measurable_const measurable_const

theorem measurable_ind_lt {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => ind (f x < g x) :=
  Measurable.ite (measurableSet_lt hf hg) measurable_const measurable_const

theorem int_ind_le (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∫ t in Set.Ici (0 : ℝ), f t * ind (t ≤ L) = ∫ t in (0 : ℝ)..L, f t := by
  have h : ∀ t, f t * ind (t ≤ L) = (Set.Iic L).indicator f t := fun t => by
    unfold ind; by_cases ht : t ≤ L <;> simp [ht, Set.indicator]
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Iic, Set.Ici_inter_Iic, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hL]

theorem int_ind_lt (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∫ t in Set.Ici (0 : ℝ), f t * ind (t < L) = ∫ t in (0 : ℝ)..L, f t := by
  have h : ∀ t, f t * ind (t < L) = (Set.Iio L).indicator f t := fun t => by
    unfold ind; by_cases ht : t < L <;> simp [ht, Set.indicator]
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Iio, Set.Ici_inter_Iio, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hL]

theorem int_ind_neg (f : ℝ → ℝ) {L : ℝ} (hL : L < 0) :
    ∫ t in Set.Ici (0 : ℝ), f t * ind (t ≤ L) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have : ¬ t ≤ L := by simp only [Set.mem_Ici] at ht; linarith
  simp [ind, this]

theorem int_ind_nonpos (f : ℝ → ℝ) {L : ℝ} (hL : L ≤ 0) :
    ∫ t in Set.Ici (0 : ℝ), f t * ind (t < L) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have : ¬ t < L := by simp only [Set.mem_Ici] at ht; linarith
  simp [ind, this]

theorem beta_int (b : ℕ) : ∀ (a : ℕ) {θ : ℝ}, 0 ≤ θ →
    ∫ x in (0 : ℝ)..θ, x ^ a * (θ - x) ^ b =
      (a.factorial : ℝ) * b.factorial * θ ^ (a + b + 1) / (a + b + 1).factorial := by
  induction b with
  | zero =>
    intro a θ _
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [Nat.factorial_succ]
    push_cast
    have : ((a : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (a.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  | succ b ih =>
    intro a θ hθ
    have h1 : ∀ x : ℝ, x ^ a * (θ - x) ^ (b + 1) = θ * (x ^ a * (θ - x) ^ b) - x ^ (a + 1) * (θ - x) ^ b :=
      fun x => by ring
    simp_rw [h1]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, ih a hθ, ih (a + 1) hθ]
    · rw [show a + 1 + b + 1 = a + (b + 1) + 1 by ring, show a + b + 1 = a + (b + 1) by ring]
      rw [Nat.factorial_succ (a + (b + 1)), Nat.factorial_succ a, Nat.factorial_succ b]
      have e1 : a + (b + 1) = (a + b) + 1 := by ring
      rw [e1, Nat.factorial_succ (a + b)]
      push_cast
      have h2 : (a.factorial : ℝ) ≠ 0 := by positivity
      have h3 : (b.factorial : ℝ) ≠ 0 := by positivity
      have h4 : ((a + b).factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _).const_mul θ
    · exact Continuous.intervalIntegrable (by fun_prop) _ _

def nw : ℕ → ℝ → ℝ
  | 0, t => ind (t ≤ 1)
  | e + 1, t => t ^ e / (e.factorial : ℝ)

def sv (E : ℕ) (t : ℝ) : ℝ := if E = 0 then 0 else t

theorem sv_nonneg (E : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ sv E t := by unfold sv; split_ifs <;> linarith

theorem measurable_nw (E : ℕ) : Measurable (nw E) := by
  cases E with
  | zero => exact measurable_ind_le measurable_id measurable_const
  | succ e =>
    show Measurable fun t : ℝ => t ^ e / (e.factorial : ℝ)
    exact Continuous.measurable (by fun_prop)

theorem measurable_sv (E : ℕ) : Measurable (sv E) := by
  unfold sv
  split_ifs
  · exact measurable_const
  · exact measurable_id

theorem abs_nw_le (E : ℕ) {t B : ℝ} (hB : 1 ≤ B) (ht0 : 0 ≤ t) (ht : t ≤ B) : |nw E t| ≤ B ^ E := by
  cases E with
  | zero => simpa [nw] using abs_ind_le (t ≤ 1)
  | succ e =>
    simp only [nw]
    rw [abs_div, abs_of_nonneg (pow_nonneg ht0 e), Nat.abs_cast]
    have h1 : (1 : ℝ) ≤ e.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero e)
    calc t ^ e / (e.factorial : ℝ) ≤ t ^ e := div_le_self (pow_nonneg ht0 e) h1
      _ ≤ B ^ e := pow_le_pow_left₀ ht0 ht e
      _ ≤ B ^ (e + 1) := pow_le_pow_right₀ hB (Nat.le_succ e)

theorem nw_zero_supp {t : ℝ} (h : nw 0 t ≠ 0) : t ≤ 1 := by
  by_contra h'
  exact h (by simp [nw, ind, h'])

theorem integrableOn_nw {n : ℕ} (E : Fin n → ℕ) {G : (Fin n → ℝ) → ℝ} (hG : Measurable G) {C B : ℝ} (hB : 1 ≤ B)
    (hC : ∀ x, (∀ i, 0 ≤ x i) → |G x| ≤ C)
    (hsupp : ∀ x, (∀ i, 0 ≤ x i) → G x ≠ 0 → ∀ i, E i ≠ 0 → x i ≤ B) :
    IntegrableOn (fun x => (∏ i, nw (E i) (x i)) * G x) (Set.Ici 0) := by
  refine integrableOn_box ((Finset.measurable_prod _ fun i _ =>
    (measurable_nw (E i)).comp (measurable_pi_apply i)).mul hG) (C := (∏ i, B ^ (E i)) * C) (R := B)
    (fun x hx => ?_) (fun x hx hne i => ?_)
  · rw [abs_mul, Finset.abs_prod]
    exact mul_le_mul (Finset.prod_le_prod (fun i _ => abs_nonneg _)
      fun i _ => abs_nw_le (E i) hB (hx i).1 (hx i).2) (hC x fun i => (hx i).1) (abs_nonneg _)
      (Finset.prod_nonneg fun i _ => pow_nonneg (by linarith) _)
  · have hG0 : G x ≠ 0 := right_ne_zero_of_mul hne
    have hP : (∏ i, nw (E i) (x i)) ≠ 0 := left_ne_zero_of_mul hne
    by_cases hE : E i = 0
    · have h1 : nw (E i) (x i) ≠ 0 := (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ _)
      rw [hE] at h1
      exact (nw_zero_supp h1).trans hB
    · exact hsupp x hx hG0 i hE

theorem int_nw_le (E : ℕ) (L : ℝ) :
    ∫ t in Set.Ici (0 : ℝ), nw E t * ind (sv E t ≤ L) = if 0 ≤ L then L ^ E / (E.factorial : ℝ) else 0 := by
  cases E with
  | zero =>
    simp only [nw, sv, if_true, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    by_cases hL : 0 ≤ L
    · simp only [ind, hL, if_true, mul_one]
      have := int_ind_le (fun _ => (1 : ℝ)) (L := 1) zero_le_one
      simp only [one_mul] at this
      rw [show (fun t : ℝ => if t ≤ 1 then (1 : ℝ) else 0) = fun t => ind (t ≤ 1) from rfl, this]
      simp
    · simp [ind, hL]
  | succ e =>
    simp only [nw, sv, Nat.succ_ne_zero, if_false]
    by_cases hL : 0 ≤ L
    · rw [if_pos hL, int_ind_le _ hL, intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
      push_cast
      have h2 : (e.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · rw [if_neg hL, int_ind_neg _ (lt_of_not_ge hL)]

theorem int_nw_lt (E : ℕ) (L : ℝ) :
    ∫ t in Set.Ici (0 : ℝ), nw E t * ind (sv E t < L) = if 0 < L then L ^ E / (E.factorial : ℝ) else 0 := by
  cases E with
  | zero =>
    simp only [nw, sv, if_true, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    by_cases hL : 0 < L
    · simp only [ind, hL, if_true, mul_one]
      have := int_ind_le (fun _ => (1 : ℝ)) (L := 1) zero_le_one
      simp only [one_mul] at this
      rw [show (fun t : ℝ => if t ≤ 1 then (1 : ℝ) else 0) = fun t => ind (t ≤ 1) from rfl, this]
      simp
    · simp [ind, hL]
  | succ e =>
    simp only [nw, sv, Nat.succ_ne_zero, if_false]
    by_cases hL : 0 < L
    · rw [if_pos hL, int_ind_lt _ hL.le, intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
      push_cast
      have h2 : (e.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · rw [if_neg hL, int_ind_nonpos _ (le_of_not_gt hL)]

def rel (st : Bool) (a b : ℝ) : ℝ := if st then ind (a < b) else ind (a ≤ b)

theorem measurable_rel (st : Bool) {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => rel st (f x) (g x) := by
  cases st
  · exact measurable_ind_le hf hg
  · exact measurable_ind_lt hf hg

theorem abs_rel_le (st : Bool) (a b : ℝ) : |rel st a b| ≤ 1 := by
  cases st
  · exact abs_ind_le _
  · exact abs_ind_le _

def rgI (θ : ℝ) (st : Bool) (E : Fin 4 → ℕ) (t : Fin 4 → ℝ) : ℝ :=
  (∏ k, nw (E k) (t k)) * (rel st (sv (E 1) (t 1)) (sv (E 0) (t 0)) *
    ind (sv (E 2) (t 2) ≤ θ - sv (E 0) (t 0)) * ind (sv (E 3) (t 3) ≤ θ - sv (E 0) (t 0)))

def RG (θ : ℝ) (st : Bool) (E : Fin 4 → ℕ) : ℝ := ∫ t in Set.Ici (0 : Fin 4 → ℝ), rgI θ st E t

theorem sv_of_ne {E : ℕ} (h : E ≠ 0) (t : ℝ) : sv E t = t := by simp [sv, h]

theorem rgI_integrable (θ : ℝ) (st : Bool) (E : Fin 4 → ℕ) : IntegrableOn (rgI θ st E) (Set.Ici 0) := by
  have hm : ∀ i : Fin 4, Measurable fun t : Fin 4 → ℝ => sv (E i) (t i) :=
    fun i => (measurable_sv _).comp (measurable_pi_apply i)
  refine integrableOn_nw E (G := fun t => rel st (sv (E 1) (t 1)) (sv (E 0) (t 0)) *
    ind (sv (E 2) (t 2) ≤ θ - sv (E 0) (t 0)) * ind (sv (E 3) (t 3) ≤ θ - sv (E 0) (t 0)))
    (((measurable_rel st (hm 1) (hm 0)).mul (measurable_ind_le (hm 2) (measurable_const.sub (hm 0)))).mul
      (measurable_ind_le (hm 3) (measurable_const.sub (hm 0)))) (C := 1) (B := max 1 θ) (le_max_left _ _)
    (fun x _ => ?_) (fun x hx hne i hi => ?_)
  · rw [abs_mul, abs_mul]
    have ha := abs_rel_le st (sv (E 1) (x 1)) (sv (E 0) (x 0))
    have hb := abs_ind_le (sv (E 2) (x 2) ≤ θ - sv (E 0) (x 0))
    have hc := abs_ind_le (sv (E 3) (x 3) ≤ θ - sv (E 0) (x 0))
    have := mul_le_mul (mul_le_mul ha hb (abs_nonneg _) zero_le_one) hc (abs_nonneg _) (by norm_num)
    simpa using this
  · have h1 : rel st (sv (E 1) (x 1)) (sv (E 0) (x 0)) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have h2 : ind (sv (E 2) (x 2) ≤ θ - sv (E 0) (x 0)) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have h3 : ind (sv (E 3) (x 3) ≤ θ - sv (E 0) (x 0)) ≠ 0 := right_ne_zero_of_mul hne
    have g1 : sv (E 1) (x 1) ≤ sv (E 0) (x 0) := by
      cases st
      · by_contra h; exact h1 (by simp [rel, ind, h])
      · by_contra h
        have h' : ¬ sv (E 1) (x 1) < sv (E 0) (x 0) := fun h' => h h'.le
        exact h1 (by simp [rel, ind, h'])
    have g2 : sv (E 2) (x 2) ≤ θ - sv (E 0) (x 0) := by by_contra h; exact h2 (by simp [ind, h])
    have g3 : sv (E 3) (x 3) ≤ θ - sv (E 0) (x 0) := by by_contra h; exact h3 (by simp [ind, h])
    have p0 := sv_nonneg (E 0) (hx 0)
    have p1 := sv_nonneg (E 1) (hx 1)
    have p2 := sv_nonneg (E 2) (hx 2)
    have p3 := sv_nonneg (E 3) (hx 3)
    rw [← sv_of_ne hi (x i)]
    refine le_trans ?_ (le_max_right 1 θ)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

theorem int_ind_one : ∫ x in Set.Ici (0 : ℝ), ind (x ≤ 1) = 1 := by
  have := int_ind_le (fun _ => (1 : ℝ)) (L := 1) zero_le_one
  simp only [one_mul] at this
  rw [this]; simp

theorem choose_real (a b : ℕ) : (((a + b).choose b : ℕ) : ℝ) = (a + b).factorial / (a.factorial * b.factorial) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial a b
  have h1 : (a.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (b.factorial : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero h1 h2)]
  rw [show (a + b).choose b * a.factorial * b.factorial = (a + b).choose b * (a.factorial * b.factorial) by ring] at h
  exact_mod_cast h

theorem choose_real' (a b : ℕ) : (((a + b).choose a : ℕ) : ℝ) = (a + b).factorial / (a.factorial * b.factorial) := by
  rw [Nat.choose_symm_add, choose_real a b]

theorem RG_eq (θ : ℝ) (hθ : 0 ≤ θ) (st : Bool) (E : Fin 4 → ℕ) :
    RG θ st E = (if E 0 = 0 then (if st then 0 else (if E 1 = 0 then 1 else 0)) else
        (((E 0 - 1 + E 1).choose (E 1) : ℕ) : ℝ)) * (((E 2 + E 3).choose (E 2) : ℕ) : ℝ) *
      θ ^ (E 0 + E 1 + E 2 + E 3) / ((E 0 + E 1 + E 2 + E 3).factorial : ℝ) := by
  rw [RG, split0 _ (rgI_integrable θ st E)]

  have hin : ∀ x : ℝ, ∫ y in Set.Ici (0 : Fin 3 → ℝ), rgI θ st E (Fin.cons x y) =
      nw (E 0) x * ((∫ t in Set.Ici (0 : ℝ), nw (E 1) t * rel st (sv (E 1) t) (sv (E 0) x)) *
        ((∫ t in Set.Ici (0 : ℝ), nw (E 2) t * ind (sv (E 2) t ≤ θ - sv (E 0) x)) *
          (∫ t in Set.Ici (0 : ℝ), nw (E 3) t * ind (sv (E 3) t ≤ θ - sv (E 0) x)))) := by
    intro x
    have hp : ∀ y : Fin 3 → ℝ, rgI θ st E (Fin.cons x y) = nw (E 0) x * ∏ i : Fin 3,
        (![fun t => nw (E 1) t * rel st (sv (E 1) t) (sv (E 0) x),
          fun t => nw (E 2) t * ind (sv (E 2) t ≤ θ - sv (E 0) x),
          fun t => nw (E 3) t * ind (sv (E 3) t ≤ θ - sv (E 0) x)] : Fin 3 → ℝ → ℝ) i (y i) := by
      intro y
      have c2 : (Fin.cons x y : Fin 4 → ℝ) 2 = y 1 := rfl
      have c3 : (Fin.cons x y : Fin 4 → ℝ) 3 = y 2 := rfl
      simp only [rgI, Fin.prod_univ_four, Fin.prod_univ_three]
      simp [c2, c3]
      ring
    simp_rw [hp]
    rw [integral_const_mul, setIntegral_Ici_prod]
    simp only [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  simp_rw [hin]
  have hrel : ∀ x : ℝ, 0 ≤ x → (∫ t in Set.Ici (0 : ℝ), nw (E 1) t * rel st (sv (E 1) t) (sv (E 0) x)) =
      if st then (if 0 < sv (E 0) x then sv (E 0) x ^ (E 1) / ((E 1).factorial : ℝ) else 0)
      else sv (E 0) x ^ (E 1) / ((E 1).factorial : ℝ) := by
    intro x hx
    cases st
    · simp only [rel, Bool.false_eq_true, if_false]
      rw [int_nw_le, if_pos (sv_nonneg _ hx)]
    · simp only [rel, if_true]
      rw [int_nw_lt]
  simp only [int_nw_le]
  rcases Nat.eq_zero_or_pos (E 0) with h0 | h0
  ·
    have hsv : ∀ x, sv (E 0) x = 0 := fun x => by simp [sv, h0]
    rw [setIntegral_congr_fun measurableSet_Ici (g := fun x => ind (x ≤ 1) *
      ((if st then 0 else 0 ^ (E 1) / ((E 1).factorial : ℝ)) * ((θ ^ (E 2) / ((E 2).factorial : ℝ)) *
        (θ ^ (E 3) / ((E 3).factorial : ℝ))))) (fun x hx => by
      simp only
      rw [hrel x hx, hsv x, h0]
      simp only [nw, sub_zero, if_pos hθ]
      cases st <;> simp)]
    rw [integral_mul_const, int_ind_one, one_mul, if_pos h0, h0]
    simp only [zero_add]
    cases st
    · simp only [Bool.false_eq_true, if_false]
      rcases Nat.eq_zero_or_pos (E 1) with h1 | h1
      · rw [if_pos h1, h1, zero_add, choose_real']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_add]
        have h2 : ((E 2).factorial : ℝ) ≠ 0 := by positivity
        have h3 : ((E 3).factorial : ℝ) ≠ 0 := by positivity
        have h4 : ((E 2 + E 3).factorial : ℝ) ≠ 0 := by positivity
        field_simp
      · rw [if_neg h1.ne', zero_pow h1.ne']
        simp
    · simp
  ·
    obtain ⟨e, he⟩ : ∃ e, E 0 = e + 1 := ⟨E 0 - 1, by omega⟩
    have hsv : ∀ x, sv (E 0) x = x := fun x => by simp [sv, he]
    rw [integral_Ici_eq_integral_Ioi]
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x => (x ^ (e + E 1) * (θ - x) ^ (E 2 + E 3) /
        ((e.factorial : ℝ) * (E 1).factorial * (E 2).factorial * (E 3).factorial)) * ind (x ≤ θ)) (fun x hx => by
      simp only [Set.mem_Ioi] at hx
      simp only
      rw [hrel x hx.le, hsv x, he]
      simp only [nw]
      have hx' : (0 : ℝ) < x := hx
      by_cases hxt : x ≤ θ
      · have : 0 ≤ θ - x := by linarith
        rw [if_pos this, if_pos this]
        simp only [ind, hxt, if_true, mul_one]
        cases st <;> simp only [Bool.false_eq_true, if_false, if_true, if_pos hx'] <;> ring
      · have : ¬ 0 ≤ θ - x := by linarith
        rw [if_neg this, if_neg this]
        simp [ind, hxt])]
    rw [← integral_Ici_eq_integral_Ioi, int_ind_le _ hθ, intervalIntegral.integral_div, beta_int _ _ hθ]
    rw [if_neg (by omega), he, show e + 1 - 1 + E 1 = e + E 1 by omega]
    rw [show e + 1 + E 1 + E 2 + E 3 = e + E 1 + (E 2 + E 3) + 1 by ring]
    rw [choose_real e (E 1), choose_real' (E 2) (E 3)]
    have h1 : (e.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((E 1).factorial : ℝ) ≠ 0 := by positivity
    have h3 : ((E 2).factorial : ℝ) ≠ 0 := by positivity
    have h4 : ((E 3).factorial : ℝ) ≠ 0 := by positivity
    have h5 : ((e + E 1 + (E 2 + E 3) + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp

def chi (θ : ℝ) (s : Fin 4 → ℝ) : ℝ := ind (s 2 + s 0 ≤ θ ∧ s 1 + s 3 ≤ θ ∧ s 2 + s 1 ≤ θ ∧ s 0 + s 3 ≤ θ)

def MQ (θ : ℝ) (E : Fin 4 → ℕ) : ℝ :=
  ∫ t in Set.Ici (0 : Fin 4 → ℝ), (∏ k, nw (E k) (t k)) * chi θ (fun k => sv (E k) (t k))

theorem chi_split (θ : ℝ) (s : Fin 4 → ℝ) :
    chi θ s = ind (s 1 ≤ s 0) * ind (s 2 ≤ θ - s 0) * ind (s 3 ≤ θ - s 0) +
      ind (s 0 < s 1) * ind (s 2 ≤ θ - s 1) * ind (s 3 ≤ θ - s 1) := by
  unfold chi ind
  by_cases h : s 1 ≤ s 0
  · have h' : ¬ s 0 < s 1 := not_lt.mpr h
    simp only [h, h', if_true, if_false, mul_zero, add_zero, one_mul]
    by_cases h2 : s 2 ≤ θ - s 0
    · by_cases h3 : s 3 ≤ θ - s 0
      · rw [if_pos ⟨by linarith, by linarith, by linarith, by linarith⟩, if_pos h2, if_pos h3]; norm_num
      · rw [if_neg (fun hh => h3 (by linarith [hh.2.2.2])), if_neg h3]; norm_num
    · rw [if_neg (fun hh => h2 (by linarith [hh.1])), if_neg h2]; norm_num
  · have h' : s 0 < s 1 := lt_of_not_ge h
    simp only [h, h', if_true, if_false, zero_mul, zero_add, one_mul]
    by_cases h2 : s 2 ≤ θ - s 1
    · by_cases h3 : s 3 ≤ θ - s 1
      · rw [if_pos ⟨by linarith, by linarith, by linarith, by linarith⟩, if_pos h2, if_pos h3]; norm_num
      · rw [if_neg (fun hh => h3 (by linarith [hh.2.1])), if_neg h3]; norm_num
    · rw [if_neg (fun hh => h2 (by linarith [hh.2.2.1])), if_neg h2]; norm_num

theorem choose_pascal (a b : ℕ) :
    (if a = 0 then (if b = 0 then 1 else 0) else (a - 1 + b).choose b) +
      (if b = 0 then 0 else (b - 1 + a).choose a) = (a + b).choose a := by
  rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos b with hb | hb
  · simp [ha, hb]
  · obtain ⟨f, rfl⟩ : ∃ f, b = f + 1 := ⟨b - 1, by omega⟩
    simp [ha]
  · obtain ⟨e, rfl⟩ : ∃ e, a = e + 1 := ⟨a - 1, by omega⟩
    simp [hb]
  · obtain ⟨e, rfl⟩ : ∃ e, a = e + 1 := ⟨a - 1, by omega⟩
    obtain ⟨f, rfl⟩ : ∃ f, b = f + 1 := ⟨b - 1, by omega⟩
    have h1 : e + 1 - 1 + (f + 1) = e + f + 1 := by omega
    have h2 : f + 1 - 1 + (e + 1) = e + f + 1 := by omega
    have h3 : e + 1 + (f + 1) = (e + f + 1) + 1 := by omega
    have key : (e + f + 1).choose (f + 1) = (e + f + 1).choose e := by
      have := Nat.choose_symm_add (a := e) (b := f + 1)
      rw [show e + (f + 1) = e + f + 1 by ring] at this
      exact this.symm
    simp only [Nat.succ_ne_zero, if_false, h1, h2]
    rw [h3, Nat.choose_succ_succ (e + f + 1) e, key]

theorem choose_pascal_real (a b : ℕ) :
    (if a = 0 then (if b = 0 then (1 : ℝ) else 0) else (((a - 1 + b).choose b : ℕ) : ℝ)) +
      (if b = 0 then (0 : ℝ) else (((b - 1 + a).choose a : ℕ) : ℝ)) = (((a + b).choose a : ℕ) : ℝ) := by
  rw [← choose_pascal a b]
  push_cast
  split_ifs <;> simp

theorem MQ_integrable (θ : ℝ) (E : Fin 4 → ℕ) :
    IntegrableOn (fun t : Fin 4 → ℝ => (∏ k, nw (E k) (t k)) * chi θ (fun k => sv (E k) (t k))) (Set.Ici 0) := by
  have hm : ∀ i : Fin 4, Measurable fun t : Fin 4 → ℝ => sv (E i) (t i) :=
    fun i => (measurable_sv _).comp (measurable_pi_apply i)
  refine integrableOn_nw E (G := fun t => chi θ (fun k => sv (E k) (t k)))
    (Measurable.ite (((measurableSet_le ((hm 2).add (hm 0)) measurable_const).inter
      ((measurableSet_le ((hm 1).add (hm 3)) measurable_const).inter
      ((measurableSet_le ((hm 2).add (hm 1)) measurable_const).inter
      (measurableSet_le ((hm 0).add (hm 3)) measurable_const))))) measurable_const measurable_const)
    (C := 1) (B := max 1 θ) (le_max_left _ _) (fun x _ => abs_ind_le _) (fun x hx hne i hi => ?_)
  have hc : sv (E 2) (x 2) + sv (E 0) (x 0) ≤ θ ∧ sv (E 1) (x 1) + sv (E 3) (x 3) ≤ θ ∧
      sv (E 2) (x 2) + sv (E 1) (x 1) ≤ θ ∧ sv (E 0) (x 0) + sv (E 3) (x 3) ≤ θ := by
    by_contra h; exact hne (by simp [chi, ind, h])
  have p0 := sv_nonneg (E 0) (hx 0)
  have p1 := sv_nonneg (E 1) (hx 1)
  have p2 := sv_nonneg (E 2) (hx 2)
  have p3 := sv_nonneg (E 3) (hx 3)
  obtain ⟨c1, c2, c3, c4⟩ := hc
  rw [← sv_of_ne hi (x i)]
  refine le_trans ?_ (le_max_right 1 θ)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

local instance : DecidableEq (Fin 4) := instDecidableEqFin 4

theorem MQ_eq (θ : ℝ) (hθ : 0 ≤ θ) (E : Fin 4 → ℕ) :
    MQ θ E = (((E 2 + E 3).choose (E 2) * (E 0 + E 1).choose (E 0) : ℕ) : ℝ) * θ ^ (E 0 + E 1 + E 2 + E 3) /
      ((E 0 + E 1 + E 2 + E 3).factorial : ℝ) := by
  set π : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have q0 : π 0 = 1 := by simp [π]
  have q1 : π 1 = 0 := by simp [π]
  have q2 : π 2 = 2 := by
    rw [show π = Equiv.swap (0 : Fin 4) 1 from rfl]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have q3 : π 3 = 3 := by
    rw [show π = Equiv.swap (0 : Fin 4) 1 from rfl]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  set Bf : (Fin 4 → ℝ) → ℝ := fun t => (∏ k, nw (E k) (t k)) *
      (ind (sv (E 0) (t 0) < sv (E 1) (t 1)) * ind (sv (E 2) (t 2) ≤ θ - sv (E 1) (t 1)) *
        ind (sv (E 3) (t 3) ≤ θ - sv (E 1) (t 1))) with hBf
  have hB : ∫ t in Set.Ici (0 : Fin 4 → ℝ), Bf t = RG θ true (E ∘ π) := by
    rw [RG, ← setIntegral_Ici_comp_perm Bf π]
    congr 1
    ext t
    simp only [hBf, rgI, Fin.prod_univ_four, Function.comp, rel, if_true, q0, q1, q2, q3]
    ring
  have hsplit : ∀ t : Fin 4 → ℝ, (∏ k, nw (E k) (t k)) * chi θ (fun k => sv (E k) (t k)) =
      rgI θ false E t + Bf t := by
    intro t
    rw [chi_split]
    simp only [rgI, hBf, rel, Bool.false_eq_true, if_false]
    ring
  have hA := rgI_integrable θ false E
  have hBi : IntegrableOn Bf (Set.Ici 0) := by
    refine ((MQ_integrable θ E).sub hA).congr_fun (fun t _ => ?_) measurableSet_Ici
    simp only [Pi.sub_apply]
    rw [hsplit]
    ring
  rw [MQ]
  simp_rw [hsplit]
  rw [integral_add hA hBi, hB, ← RG, RG_eq θ hθ false E, RG_eq θ hθ true (E ∘ π)]
  simp only [Function.comp, q0, q1, q2, q3, Bool.false_eq_true, if_false, if_true]
  rw [show E 1 + E 0 + E 2 + E 3 = E 0 + E 1 + E 2 + E 3 by ring]
  have hp := choose_pascal_real (E 0) (E 1)
  push_cast
  rw [← hp]
  ring

end Distinct67.WPF.MAA
end
end Src_Distinct67_WPF_MomAASInt

section Src_Distinct67_WPF_MomAASDir

open MeasureTheory

noncomputable section

namespace Distinct67.WPF.MAA

open Distinct67.WPF.Raw (setIntegral_Ici_comp_perm setIntegral_Ici_prod dirichlet_sum)

def ce (m : ℕ) : ℕ := if m = 0 then 0 else 2 * m

structure Nice {K : ℕ} (Φ : (Fin K → ℝ) → ℝ) : Prop where
  meas : Measurable Φ
  bdd : ∃ C, ∀ s, (∀ k, 0 ≤ s k) → |Φ s| ≤ C
  supp : ∃ R, ∀ s, (∀ k, 0 ≤ s k) → Φ s ≠ 0 → ∀ k, s k ≤ R

def Dop {K : ℕ} (m : Fin K → ℕ) (Φ : (Fin K → ℝ) → ℝ) : ℝ :=
  ∫ t in Set.Ici (0 : Fin K → ℝ), (∏ k, nw (ce (m k)) (t k)) * Φ (fun k => sv (ce (m k)) (t k))

theorem measurable_svv {K : ℕ} (E : Fin K → ℕ) : Measurable fun t : Fin K → ℝ => fun k => sv (E k) (t k) :=
  Measurable.of_eval fun k => (measurable_sv _).comp (measurable_pi_apply k)

theorem dop_integrable {K : ℕ} (m : Fin K → ℕ) {Φ : (Fin K → ℝ) → ℝ} (hΦ : Nice Φ) :
    IntegrableOn (fun t : Fin K → ℝ => (∏ k, nw (ce (m k)) (t k)) * Φ (fun k => sv (ce (m k)) (t k)))
      (Set.Ici 0) := by
  obtain ⟨C, hC⟩ := hΦ.bdd
  obtain ⟨R, hR⟩ := hΦ.supp
  refine integrableOn_nw (fun k => ce (m k)) (G := fun t => Φ (fun k => sv (ce (m k)) (t k)))
    (hΦ.meas.comp (measurable_svv _)) (C := C) (B := max 1 R) (le_max_left _ _)
    (fun x hx => hC _ fun k => sv_nonneg _ (hx k)) (fun x hx hne k hk => ?_)
  have := hR _ (fun k => sv_nonneg _ (hx k)) hne k
  rw [sv_of_ne hk] at this
  exact this.trans (le_max_right _ _)

theorem conv1 (φ : ℝ → ℝ) (hφ : Measurable φ) {C R : ℝ} (hC : ∀ z, 0 ≤ z → |φ z| ≤ C)
    (hR : ∀ z, 0 ≤ z → φ z ≠ 0 → z ≤ R) (a : ℕ) :
    ∫ x in Set.Ici (0 : ℝ), x ^ a * ∫ v in Set.Ici (0 : ℝ), v * φ (x + v) =
      (a.factorial : ℝ) / ((a + 2).factorial : ℝ) * ∫ y in Set.Ici (0 : ℝ), y ^ (a + 2) * φ y := by
  set φ' : ℝ → ℝ := fun z => if 0 ≤ z then φ z else 0 with hφ'
  have hm' : Measurable φ' := Measurable.ite measurableSet_Ici hφ measurable_const
  have hb' : ∃ C, ∀ y, |φ' y| ≤ C := ⟨max C 0, fun y => by
    simp only [hφ']; split_ifs with h
    · exact (hC y h).trans (le_max_left _ _)
    · simp⟩
  have hs' : ∃ R', ∀ y, R' < y → φ' y = 0 := ⟨max R 0, fun y hy => by
    simp only [hφ']
    split_ifs with h
    · by_contra hne
      have := hR y h hne
      linarith [le_max_left R 0]
    · rfl⟩
  have hD : ∫ v in Set.Ici (0 : Fin 2 → ℝ), (v 0 ^ a * v 1 ^ 1) * φ' (v 0 + v 1) =
      (a.factorial : ℝ) / ((a + 2).factorial : ℝ) * ∫ y in Set.Ici (0 : ℝ), y ^ (a + 1 + 1) * φ' y := by
    have h := dirichlet_sum 1 ![a, 1] φ' hm' hb' hs'
    have e1 : (∑ i, ![a, 1] i) + 1 = a + 1 + 1 := by simp [Fin.sum_univ_succ]
    have e2 : (∏ i, ((![a, 1] i).factorial : ℝ)) = a.factorial := by simp [Fin.prod_univ_succ]
    rw [e1, e2] at h
    rw [show a + 2 = a + 1 + 1 by ring, ← h]
    congr 1
    funext v
    simp [Fin.sum_univ_succ, Fin.prod_univ_succ]

  have hint : IntegrableOn (fun v : Fin 2 → ℝ => (v 0 ^ a * v 1 ^ 1) * φ' (v 0 + v 1)) (Set.Ici 0) := by
    obtain ⟨C', hC'⟩ := hb'
    refine integrableOn_box ((((measurable_pi_apply 0).pow_const a).mul ((measurable_pi_apply 1).pow_const 1)).mul
      (hm'.comp ((measurable_pi_apply 0).add (measurable_pi_apply 1)))) (C := (max R 0) ^ a * (max R 0) ^ 1 * C')
      (R := max R 0) (fun x hx => ?_) (fun x hx hne i => ?_)
    · rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (hx 0).1, abs_of_nonneg (hx 1).1]
      have h0 : 0 ≤ (max R 0) := le_max_right _ _
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (hx 0).1 (hx 0).2 a) (pow_le_pow_left₀ (hx 1).1 (hx 1).2 1)
        (pow_nonneg (hx 1).1 _) (pow_nonneg h0 _)) (hC' _) (abs_nonneg _) (by positivity)
    · have h1 : φ' (x 0 + x 1) ≠ 0 := right_ne_zero_of_mul hne
      have h2 : x 0 + x 1 ≤ max R 0 := by
        by_contra h
        exact h1 (by
          simp only [hφ']
          split_ifs with h3
          · by_contra h4
            have := hR _ h3 h4
            exact h (by linarith [le_max_left R 0])
          · rfl)
      have := hx 0; have := hx 1
      fin_cases i
      · show x 0 ≤ max R 0; linarith
      · show x 1 ≤ max R 0; linarith
  rw [split0 _ hint] at hD
  have hin : ∀ x : ℝ, ∫ y in Set.Ici (0 : Fin 1 → ℝ), ((Fin.cons x y : Fin 2 → ℝ) 0 ^ a *
      (Fin.cons x y : Fin 2 → ℝ) 1 ^ 1) * φ' ((Fin.cons x y : Fin 2 → ℝ) 0 + (Fin.cons x y : Fin 2 → ℝ) 1) =
      x ^ a * ∫ v in Set.Ici (0 : ℝ), v * φ' (x + v) := by
    intro x
    have := setIntegral_Ici_prod (r := 1) (fun _ v => v * φ' (x + v))
    simp only [Fin.prod_univ_one] at this
    rw [← this, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ => ?_
    simp only [Fin.cons_zero, Fin.cons_one, pow_one]
    ring
  simp_rw [hin] at hD

  have e1 : ∫ x in Set.Ici (0 : ℝ), x ^ a * ∫ v in Set.Ici (0 : ℝ), v * φ' (x + v) =
      ∫ x in Set.Ici (0 : ℝ), x ^ a * ∫ v in Set.Ici (0 : ℝ), v * φ (x + v) := by
    refine setIntegral_congr_fun measurableSet_Ici fun x hx => ?_
    congr 1
    refine setIntegral_congr_fun measurableSet_Ici fun v hv => ?_
    simp only [hφ', Set.mem_Ici] at hx hv ⊢
    rw [if_pos (by linarith)]
  have e2 : ∫ y in Set.Ici (0 : ℝ), y ^ (a + 1 + 1) * φ' y = ∫ y in Set.Ici (0 : ℝ), y ^ (a + 2) * φ y := by
    refine setIntegral_congr_fun measurableSet_Ici fun y hy => ?_
    simp only [hφ', Set.mem_Ici] at hy ⊢
    rw [if_pos hy]
  rw [e1, e2] at hD
  rw [hD]

theorem step1 (φ : ℝ → ℝ) (hφ : Measurable φ) {C R : ℝ} (hC : ∀ z, 0 ≤ z → |φ z| ≤ C)
    (hR : ∀ z, 0 ≤ z → φ z ≠ 0 → z ≤ R) (n : ℕ) :
    ∫ x in Set.Ici (0 : ℝ), nw (ce n) x * ∫ v in Set.Ici (0 : ℝ), v * φ (sv (ce n) x + v) =
      ∫ x in Set.Ici (0 : ℝ), nw (ce (n + 1)) x * φ (sv (ce (n + 1)) x) := by
  cases n with
  | zero =>
    simp only [ce, if_true, nw, sv, zero_add, Nat.succ_ne_zero, if_false, mul_one]
    rw [integral_mul_const, int_ind_one, one_mul]
    simp
  | succ n =>
    have h1 : ce (n + 1) = (2 * n + 1) + 1 := by simp [ce]; ring
    have h2 : ce (n + 1 + 1) = (2 * n + 3) + 1 := by simp [ce]; ring
    rw [h1, h2]
    simp only [nw, sv, Nat.succ_ne_zero, if_false]
    have hc := conv1 φ hφ hC hR (2 * n + 1)
    simp_rw [div_mul_eq_mul_div, integral_div, hc]
    rw [show 2 * n + 1 + 2 = 2 * n + 3 by ring]
    have : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp

def addAt {K : ℕ} (s : Fin K → ℝ) (k0 : Fin K) (v : ℝ) : Fin K → ℝ := fun k => s k + if k0 = k then v else 0

def psi {K : ℕ} (Φ : (Fin K → ℝ) → ℝ) (k0 : Fin K) (s : Fin K → ℝ) : ℝ :=
  ∫ v in Set.Ici (0 : ℝ), v * Φ (addAt s k0 v)

theorem measurable_addAt {K : ℕ} (k0 : Fin K) :
    Measurable fun p : (Fin K → ℝ) × ℝ => addAt p.1 k0 p.2 := by
  refine Measurable.of_eval fun k => ?_
  by_cases h : k0 = k
  · simp only [addAt, h, if_true]
    exact ((measurable_pi_apply k).comp measurable_fst).add measurable_snd
  · simp only [addAt, h, if_false, add_zero]
    exact (measurable_pi_apply k).comp measurable_fst

theorem addAt_nonneg {K : ℕ} {s : Fin K → ℝ} (hs : ∀ k, 0 ≤ s k) (k0 : Fin K) {v : ℝ} (hv : 0 ≤ v) (k : Fin K) :
    0 ≤ addAt s k0 v k := by
  unfold addAt; split_ifs <;> linarith [hs k]

theorem le_addAt {K : ℕ} (s : Fin K → ℝ) (k0 : Fin K) {v : ℝ} (hv : 0 ≤ v) (k : Fin K) : s k ≤ addAt s k0 v k := by
  unfold addAt; split_ifs <;> linarith

theorem psi_nice {K : ℕ} {Φ : (Fin K → ℝ) → ℝ} (hΦ : Nice Φ) (k0 : Fin K) : Nice (psi Φ k0) := by
  obtain ⟨C, hC⟩ := hΦ.bdd
  obtain ⟨R, hR⟩ := hΦ.supp
  have hzero : ∀ s : Fin K → ℝ, (∀ k, 0 ≤ s k) → ∀ v, 0 ≤ v → max R 0 < v → v * Φ (addAt s k0 v) = 0 := by
    intro s hs v hv hvR
    by_contra hne
    have h1 := hR _ (fun k => addAt_nonneg hs k0 hv k) (right_ne_zero_of_mul hne) k0
    simp only [addAt, if_true] at h1
    linarith [hs k0, le_max_left R 0]
  refine ⟨?_, ⟨max R 0 * max C 0 * max R 0, fun s hs => ?_⟩, ⟨R, fun s hs hne k => ?_⟩⟩
  · have hm : Measurable fun p : (Fin K → ℝ) × ℝ => p.2 * Φ (addAt p.1 k0 p.2) :=
      measurable_snd.mul (hΦ.meas.comp (measurable_addAt k0))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ici (0 : ℝ)))).measurable
  · unfold psi
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Icc (0 : ℝ) (max R 0)) measurableSet_Ici
      Set.Icc_subset_Ici_self (fun v hv => by
        obtain ⟨hv1, hv2⟩ := hv
        simp only [Set.mem_Ici] at hv1
        simp only [Set.mem_Icc, not_and, not_le] at hv2
        exact hzero s hs v hv1 (hv2 hv1))]
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : ℝ) (max R 0))
      (f := fun v => v * Φ (addAt s k0 v)) (C := max R 0 * max C 0) measure_Icc_lt_top (fun v hv => by
        obtain ⟨hv1, hv2⟩ := hv
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hv1]
        exact mul_le_mul hv2 ((hC _ fun k => addAt_nonneg hs k0 hv1 k).trans (le_max_left _ _)) (abs_nonneg _)
          (le_max_right _ _))
    rw [Real.norm_eq_abs, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [le_max_right R 0]),
      sub_zero] at h
    exact h
  · have : ∃ v, 0 ≤ v ∧ v * Φ (addAt s k0 v) ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (setIntegral_eq_zero_of_forall_eq_zero fun v hv => h v hv)
    obtain ⟨v, hv, hne'⟩ := this
    exact (le_addAt s k0 hv k).trans (hR _ (fun k => addAt_nonneg hs k0 hv k) (right_ne_zero_of_mul hne') k)

theorem insertNth_sv {K : ℕ} (E : Fin (K + 1) → ℕ) (k0 : Fin (K + 1)) (x : ℝ) (y : Fin K → ℝ) :
    (fun k => sv (E k) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) =
      (Fin.insertNth k0 (sv (E k0) x) (fun j => sv (E (k0.succAbove j)) (y j)) : Fin (K + 1) → ℝ) := by
  funext k
  refine Fin.succAboveCases k0 ?_ (fun j => ?_) k
  · simp [Fin.insertNth_apply_same]
  · simp [Fin.insertNth_apply_succAbove]

theorem addAt_insertNth {K : ℕ} (k0 : Fin (K + 1)) (a : ℝ) (b : Fin K → ℝ) (v : ℝ) :
    addAt (Fin.insertNth k0 a b) k0 v = Fin.insertNth k0 (a + v) b := by
  funext k
  refine Fin.succAboveCases k0 ?_ (fun j => ?_) k
  · simp [addAt, Fin.insertNth_apply_same]
  · simp [addAt, Fin.insertNth_apply_succAbove, (Fin.succAbove_ne k0 j).symm]

theorem measurable_insertNth {K : ℕ} (k0 : Fin (K + 1)) (b : Fin K → ℝ) :
    Measurable fun z : ℝ => (Fin.insertNth k0 z b : Fin (K + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) k0).symm.measurable.comp
    (measurable_id.prodMk measurable_const)

theorem insertNth_nonneg {K : ℕ} (k0 : Fin (K + 1)) {z : ℝ} (hz : 0 ≤ z) {b : Fin K → ℝ} (hb : ∀ j, 0 ≤ b j)
    (k : Fin (K + 1)) : 0 ≤ (Fin.insertNth k0 z b : Fin (K + 1) → ℝ) k := by
  refine Fin.succAboveCases k0 ?_ (fun j => ?_) k
  · simpa [Fin.insertNth_apply_same] using hz
  · simpa [Fin.insertNth_apply_succAbove] using hb j

theorem dop_step {K : ℕ} (m : Fin (K + 1) → ℕ) {Φ : (Fin (K + 1) → ℝ) → ℝ} (hΦ : Nice Φ) (k0 : Fin (K + 1)) :
    Dop m (psi Φ k0) = Dop (fun k => m k + if k0 = k then 1 else 0) Φ := by
  set m' : Fin (K + 1) → ℕ := fun k => m k + if k0 = k then 1 else 0 with hm'
  have hm0 : m' k0 = m k0 + 1 := by simp [hm']
  have hmj : ∀ j, m' (k0.succAbove j) = m (k0.succAbove j) := fun j => by
    simp [hm', (Fin.succAbove_ne k0 j).symm]
  obtain ⟨C, hC⟩ := hΦ.bdd
  obtain ⟨R, hR⟩ := hΦ.supp
  rw [Dop, Dop, splitAt' k0 _ (dop_integrable m (psi_nice hΦ k0)), splitAt' k0 _ (dop_integrable m' hΦ)]
  refine setIntegral_congr_fun measurableSet_Ici fun y hy => ?_
  simp only [Set.mem_Ici] at hy
  set b : Fin K → ℝ := fun j => sv (ce (m (k0.succAbove j))) (y j) with hb
  have hb0 : ∀ j, 0 ≤ b j := fun j => sv_nonneg _ (hy j)
  set P : ℝ := ∏ j, nw (ce (m (k0.succAbove j))) (y j) with hP
  have hφ : Measurable fun z => Φ (Fin.insertNth k0 z b) := hΦ.meas.comp (measurable_insertNth k0 b)
  have hstep := step1 (fun z => Φ (Fin.insertNth k0 z b)) hφ (C := C) (R := R)
    (fun z hz => hC _ (insertNth_nonneg k0 hz hb0)) (fun z hz hne => by
      have := hR _ (insertNth_nonneg k0 hz hb0) hne k0
      simpa [Fin.insertNth_apply_same] using this) (m k0)
  have e1 : ∀ x, (∏ k, nw (ce (m k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) *
      psi Φ k0 (fun k => sv (ce (m k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) =
      P * (nw (ce (m k0)) x * ∫ v in Set.Ici (0 : ℝ), v * Φ (Fin.insertNth k0 (sv (ce (m k0)) x + v) b)) := by
    intro x
    rw [Fin.prod_univ_succAbove _ k0, insertNth_sv (fun k => ce (m k)) k0]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, psi, addAt_insertNth]
    ring
  have e2 : ∀ x, (∏ k, nw (ce (m' k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) *
      Φ (fun k => sv (ce (m' k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) =
      P * (nw (ce (m k0 + 1)) x * Φ (Fin.insertNth k0 (sv (ce (m k0 + 1)) x) b)) := by
    intro x
    rw [Fin.prod_univ_succAbove _ k0, insertNth_sv (fun k => ce (m' k)) k0]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hm0, hmj]
    ring
  calc (∫ x in Set.Ici (0 : ℝ), (∏ k, nw (ce (m k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) *
        psi Φ k0 (fun k => sv (ce (m k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)))
      = ∫ x in Set.Ici (0 : ℝ), P * (nw (ce (m k0)) x *
          ∫ v in Set.Ici (0 : ℝ), v * Φ (Fin.insertNth k0 (sv (ce (m k0)) x + v) b)) := by
        congr 1; funext x; exact e1 x
    _ = P * ∫ x in Set.Ici (0 : ℝ), nw (ce (m k0 + 1)) x * Φ (Fin.insertNth k0 (sv (ce (m k0 + 1)) x) b) := by
        rw [integral_const_mul, hstep]
    _ = ∫ x in Set.Ici (0 : ℝ), (∏ k, nw (ce (m' k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) *
          Φ (fun k => sv (ce (m' k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) := by
        rw [← integral_const_mul]; congr 1; funext x; exact (e2 x).symm

def cellSum {r K : ℕ} (c : Fin r → Fin K) (u : Fin r → ℝ) : Fin K → ℝ := fun k => ∑ i, if c i = k then u i else 0

def cellSize {r K : ℕ} (c : Fin r → Fin K) : Fin K → ℕ := fun k => ∑ i, if c i = k then 1 else 0

theorem cellSum_nonneg {r K : ℕ} (c : Fin r → Fin K) {u : Fin r → ℝ} (hu : ∀ i, 0 ≤ u i) (k : Fin K) :
    0 ≤ cellSum c u k :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hu i]

theorem le_cellSum {r K : ℕ} (c : Fin r → Fin K) {u : Fin r → ℝ} (hu : ∀ i, 0 ≤ u i) (i : Fin r) :
    u i ≤ cellSum c u (c i) := by
  unfold cellSum
  have := Finset.single_le_sum (f := fun j => if c j = c i then u j else 0) (fun j _ => by
    split_ifs <;> simp [hu j]) (Finset.mem_univ i)
  simpa using this

theorem measurable_cellSum {r K : ℕ} (c : Fin r → Fin K) : Measurable (cellSum c) := by
  refine Measurable.of_eval fun k => Finset.measurable_sum _ fun i _ => ?_
  by_cases h : c i = k
  · simp only [h, if_true]; exact measurable_pi_apply i
  · simp only [h, if_false]; exact measurable_const

theorem mcd_integrable {r K : ℕ} (c : Fin r → Fin K) {Φ : (Fin K → ℝ) → ℝ} (hΦ : Nice Φ) :
    IntegrableOn (fun u : Fin r → ℝ => (∏ i, u i) * Φ (cellSum c u)) (Set.Ici 0) := by
  obtain ⟨C, hC⟩ := hΦ.bdd
  obtain ⟨R, hR⟩ := hΦ.supp
  refine integrableOn_box ((Finset.measurable_prod _ fun i _ => measurable_pi_apply i).mul
    (hΦ.meas.comp (measurable_cellSum c))) (C := (max R 0) ^ r * C) (R := max R 0) (fun x hx => ?_)
    (fun x hx hne i => ?_)
  · rw [abs_mul, Finset.abs_prod]
    have h1 : ∏ i, |x i| ≤ (max R 0) ^ r := by
      calc ∏ i, |x i| ≤ ∏ _i : Fin r, max R 0 :=
            Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by rw [abs_of_nonneg (hx i).1]; exact (hx i).2
        _ = (max R 0) ^ r := by simp [Finset.prod_const]
    exact mul_le_mul h1 (hC _ (cellSum_nonneg c fun i => (hx i).1)) (abs_nonneg _)
      (pow_nonneg (le_max_right _ _) _)
  · exact (le_cellSum c hx i).trans ((hR _ (cellSum_nonneg c hx) (right_ne_zero_of_mul hne) (c i)).trans
      (le_max_left _ _))

theorem cellSum_snoc {r K : ℕ} (c : Fin (r + 1) → Fin K) (u : Fin r → ℝ) (v : ℝ) :
    cellSum c (Fin.snoc u v) = addAt (cellSum (fun i => c (Fin.castSucc i)) u) (c (Fin.last r)) v := by
  funext k
  simp only [cellSum, addAt, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

theorem cellSize_succ {r K : ℕ} (c : Fin (r + 1) → Fin K) :
    cellSize c = fun k => cellSize (fun i => c (Fin.castSucc i)) k + if c (Fin.last r) = k then 1 else 0 := by
  funext k
  simp only [cellSize, Fin.sum_univ_castSucc]

theorem Dop_zero {K : ℕ} (Φ : (Fin K → ℝ) → ℝ) : Dop (fun _ => 0) Φ = Φ 0 := by
  have h1 : ∀ t : Fin K → ℝ, (∏ k, nw (ce 0) (t k)) * Φ (fun k => sv (ce 0) (t k)) =
      Φ 0 * ∏ k, (fun _ (x : ℝ) => ind (x ≤ 1)) k (t k) := fun t => by
    have : (fun k => sv (ce 0) (t k)) = 0 := by funext k; simp [ce, sv]
    rw [this]; simp [ce, nw]; ring
  rw [Dop]
  simp_rw [h1]
  rw [integral_const_mul, setIntegral_Ici_prod (fun _ x => ind (x ≤ 1))]
  simp [int_ind_one]

theorem mcd {K : ℕ} : ∀ (r : ℕ) (c : Fin r → Fin K) (Φ : (Fin K → ℝ) → ℝ), Nice Φ →
    ∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) * Φ (cellSum c u) = Dop (cellSize c) Φ := by
  intro r
  induction r with
  | zero =>
    intro c Φ _
    have hc : cellSize c = fun _ => 0 := by funext k; simp [cellSize]
    have hs : ∀ u : Fin 0 → ℝ, cellSum c u = 0 := fun u => by funext k; simp [cellSum]
    rw [hc, Dop_zero]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, hs]
    have := setIntegral_Ici_prod (r := 0) (fun _ _ => (1 : ℝ))
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at this
    rw [integral_const, smul_eq_mul]
    have h2 : (volume.restrict (Set.Ici (0 : Fin 0 → ℝ))).real Set.univ = 1 := by
      have h3 := integral_const (μ := volume.restrict (Set.Ici (0 : Fin 0 → ℝ))) (1 : ℝ)
      rw [smul_eq_mul, mul_one] at h3
      rw [← h3, this]
    rw [h2, one_mul]
  | succ r ih =>
    intro c Φ hΦ
    cases K with
    | zero => exact (c 0).elim0
    | succ K =>
      rw [splitLast _ (mcd_integrable c hΦ)]
      have h1 : ∀ u : Fin r → ℝ, ∫ v in Set.Ici (0 : ℝ), (∏ i, (Fin.snoc u v : Fin (r + 1) → ℝ) i) *
          Φ (cellSum c (Fin.snoc u v)) = (∏ i, u i) * psi Φ (c (Fin.last r)) (cellSum (fun i => c (Fin.castSucc i)) u) := by
        intro u
        simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, cellSum_snoc, psi]
        rw [← integral_const_mul]
        congr 1
        funext v
        ring
      simp_rw [h1]
      rw [ih _ _ (psi_nice hΦ _), dop_step _ hΦ, cellSize_succ]

end Distinct67.WPF.MAA
end
end Src_Distinct67_WPF_MomAASDir

section Src_Distinct67_WPF_MomAASKer

open MeasureTheory

noncomputable section

namespace Distinct67.WPF.MAA

open Distinct67.WPF.Raw (setIntegral_Ici_comp_perm setIntegral_Ici_prod)

def sk (d : ℕ) (f : ℝ → ℝ) : Kern := Kern.single d (fun v => f (∑ i, v i))

structure N1 (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ C, ∀ y, 0 ≤ y → |f y| ≤ C
  supp : ∃ R, ∀ y, 0 ≤ y → f y ≠ 0 → y ≤ R

theorem sum_cast_fin {n m : ℕ} (h : m = n) (g : Fin n → ℝ) : ∑ i : Fin m, g (Fin.cast h i) = ∑ i, g i := by
  subst h; simp

theorem sum_restrict {r : ℕ} (u : Fin r → ℝ) (S : Finset (Fin r)) :
    ∑ i : Fin S.card, Kern.restrict u S i = ∑ x ∈ S, u x := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S rfl]
  rw [Finset.sum_map]
  rfl

theorem sk_f_restrict (d : ℕ) (f : ℝ → ℝ) {r : ℕ} (u : Fin r → ℝ) (S : Finset (Fin r)) :
    (sk d f).f S.card (Kern.restrict u S) = if S.card = d then f (∑ x ∈ S, u x) else 0 := by
  unfold sk Kern.single
  simp only
  split_ifs with h
  · congr 1
    rw [← sum_restrict u S]
    exact sum_cast_fin h.symm _
  · rfl

theorem skk_f (d1 d2 : ℕ) (f1 f2 : ℝ → ℝ) (r : ℕ) (u : Fin r → ℝ) :
    (sk d1 f1 * sk d2 f2).f r u = ∑ S : Finset (Fin r),
      if S.card = d1 ∧ Sᶜ.card = d2 then f1 (∑ x ∈ S, u x) * f2 (∑ x ∈ Sᶜ, u x) else 0 := by
  rw [Kern.mul_f]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [sk_f_restrict, sk_f_restrict]
  by_cases h1 : S.card = d1 <;> by_cases h2 : Sᶜ.card = d2 <;> simp [h1, h2]

theorem card_filter_inter {r : ℕ} (S : Finset (Fin r)) {c j : ℕ} (hj : j ≤ c) :
    (Finset.univ.filter fun T : Finset (Fin r) => T.card = c ∧ (S ∩ T).card = j).card =
      S.card.choose j * (r - S.card).choose (c - j) := by
  rw [← Finset.card_powersetCard j S, show r - S.card = Sᶜ.card by simp [Finset.card_compl],
    ← Finset.card_powersetCard (c - j) Sᶜ, ← Finset.card_product]
  refine Finset.card_bij' (fun T _ => (S ∩ T, Sᶜ ∩ T)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    simp only [Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_left, hT.2⟩, ⟨Finset.inter_subset_left, ?_⟩⟩
    have h1 := Finset.card_inter_add_card_sdiff T S
    have h2 : Sᶜ ∩ T = T \ S := by ext x; simp [and_comm]
    have h3 : (T ∩ S).card = j := by rw [Finset.inter_comm]; exact hT.2
    rw [h2]
    omega
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
    obtain ⟨⟨hA, hAc⟩, ⟨hB, hBc⟩⟩ := hp
    have hdisj : Disjoint p.1 p.2 := Finset.disjoint_of_subset_left hA
      (Finset.disjoint_of_subset_right hB disjoint_compl_right)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rw [Finset.card_union_of_disjoint hdisj]; omega, ?_⟩
    have : S ∩ (p.1 ∪ p.2) = p.1 := by
      ext x
      constructor
      · intro hx
        simp only [Finset.mem_inter, Finset.mem_union] at hx
        rcases hx.2 with h | h
        · exact h
        · exact absurd hx.1 (Finset.mem_compl.mp (hB h))
      · intro hx
        exact Finset.mem_inter.mpr ⟨hA hx, Finset.mem_union_left _ hx⟩
    rw [this, hAc]
  · intro T _
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
    obtain ⟨⟨hA, _⟩, ⟨hB, _⟩⟩ := hp
    refine Prod.ext ?_ ?_
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxS, h | h⟩
        · exact h
        · exact absurd hxS (Finset.mem_compl.mp (hB h))
      · intro hx; exact ⟨hA hx, Or.inl hx⟩
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxS, h | h⟩
        · exact absurd (hA h) (Finset.mem_compl.mp hxS)
        · exact h
      · intro hx; exact ⟨hB hx, Or.inr hx⟩

def mj (d1 d2 d3 j : ℕ) : Fin 4 → ℕ := ![d1 - j, d3 - j, j, d2 + j - d3]

def cellOf {r : ℕ} (S T : Finset (Fin r)) (i : Fin r) : Fin 4 :=
  if i ∈ S then (if i ∈ T then 2 else 0) else (if i ∈ T then 1 else 3)

theorem cellSize_card {r K : ℕ} (c : Fin r → Fin K) (k : Fin K) :
    cellSize c k = (Finset.univ.filter fun i => c i = k).card := by
  simp [cellSize, Finset.sum_boole]

theorem cellSize_cellOf {r : ℕ} (S T : Finset (Fin r)) :
    cellSize (cellOf S T) = ![(S \ T).card, (T \ S).card, (S ∩ T).card, (S ∪ T)ᶜ.card] := by
  funext k
  rw [cellSize_card]
  fin_cases k
  · show _ = (S \ T).card
    congr 1; ext i; rw [Finset.mem_filter]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [cellOf, hS, hT, Fin.ext_iff, Fin.val_natCast]
  · show _ = (T \ S).card
    congr 1; ext i; rw [Finset.mem_filter]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [cellOf, hS, hT, Fin.ext_iff, Fin.val_natCast]
  · show _ = (S ∩ T).card
    congr 1; ext i; rw [Finset.mem_filter]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [cellOf, hS, hT, Fin.ext_iff, Fin.val_natCast]
  · show _ = (S ∪ T)ᶜ.card
    congr 1; ext i; rw [Finset.mem_filter]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [cellOf, hS, hT, Fin.ext_iff, Fin.val_natCast]

theorem cellSize_eq_mj {r : ℕ} {S T : Finset (Fin r)} {d1 d2 d3 : ℕ} (hS : S.card = d1) (hT : T.card = d3)
    (hr : d1 + d2 = r) : cellSize (cellOf S T) = mj d1 d2 d3 (S ∩ T).card := by
  rw [cellSize_cellOf]
  have h1 := Finset.card_inter_add_card_sdiff S T
  have h2 := Finset.card_inter_add_card_sdiff T S
  have h3 := Finset.card_union_add_card_inter S T
  have h4 : (S ∪ T)ᶜ.card = r - (S ∪ T).card := by rw [Finset.card_compl, Fintype.card_fin]
  have h5 : (S ∪ T).card ≤ r := by simpa using Finset.card_le_univ (S ∪ T)
  rw [Finset.inter_comm T S] at h2
  funext k
  fin_cases k
  · show (S \ T).card = d1 - (S ∩ T).card; omega
  · show (T \ S).card = d3 - (S ∩ T).card; omega
  · show (S ∩ T).card = (S ∩ T).card; rfl
  · show (S ∪ T)ᶜ.card = d2 + (S ∩ T).card - d3; omega

theorem count_T {r : ℕ} (S : Finset (Fin r)) {d1 d2 d3 d4 : ℕ} (hS : S.card = d1) (hr : d1 + d2 = r)
    (hr' : d3 + d4 = r) (H : (Fin 4 → ℕ) → ℝ) :
    ∑ T : Finset (Fin r), (if T.card = d3 ∧ Tᶜ.card = d4 then H (cellSize (cellOf S T)) else 0) =
      ∑ j ∈ Finset.range (d1 + 1),
        (if j ≤ d3 then ((d1.choose j * d2.choose (d3 - j) : ℕ) : ℝ) else 0) * H (mj d1 d2 d3 j) := by
  have h1 : ∀ T : Finset (Fin r), (if T.card = d3 ∧ Tᶜ.card = d4 then H (cellSize (cellOf S T)) else 0) =
      ∑ j ∈ Finset.range (d1 + 1), (if T.card = d3 ∧ (S ∩ T).card = j then (1 : ℝ) else 0) * H (mj d1 d2 d3 j) := by
    intro T
    have hle : (S ∩ T).card < d1 + 1 := by
      have := Finset.card_le_card (Finset.inter_subset_left : S ∩ T ⊆ S); omega
    have hc : Tᶜ.card = r - T.card := by simp [Finset.card_compl]
    have hTr : T.card ≤ r := by simpa using Finset.card_le_univ T
    by_cases hT : T.card = d3
    · have hT' : Tᶜ.card = d4 := by omega
      simp only [hT, hT', and_self, if_true, true_and]
      rw [cellSize_eq_mj hS hT hr]
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp [hle]
    · have hT' : ¬ (T.card = d3 ∧ Tᶜ.card = d4) := fun h => hT h.1
      simp [hT', hT]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, Finset.sum_boole]
  congr 1
  split_ifs with hj
  · rw [card_filter_inter S hj, hS, show r - d1 = d2 by omega]
  · simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro T - ⟨hT, hST⟩
    have := Finset.card_le_card (Finset.inter_subset_right : S ∩ T ⊆ T)
    omega

theorem count_pairs {r : ℕ} {d1 d2 d3 d4 : ℕ} (hr : d1 + d2 = r) (hr' : d3 + d4 = r) (H : (Fin 4 → ℕ) → ℝ) :
    ∑ S : Finset (Fin r), (if S.card = d1 ∧ Sᶜ.card = d2 then
      ∑ T : Finset (Fin r), (if T.card = d3 ∧ Tᶜ.card = d4 then H (cellSize (cellOf S T)) else 0) else 0) =
      (r.choose d1 : ℝ) * ∑ j ∈ Finset.range (d1 + 1),
        (if j ≤ d3 then ((d1.choose j * d2.choose (d3 - j) : ℕ) : ℝ) else 0) * H (mj d1 d2 d3 j) := by
  have h1 : ∀ S : Finset (Fin r), (if S.card = d1 ∧ Sᶜ.card = d2 then
      ∑ T : Finset (Fin r), (if T.card = d3 ∧ Tᶜ.card = d4 then H (cellSize (cellOf S T)) else 0) else 0) =
      (if S.card = d1 then (1 : ℝ) else 0) * ∑ j ∈ Finset.range (d1 + 1),
        (if j ≤ d3 then ((d1.choose j * d2.choose (d3 - j) : ℕ) : ℝ) else 0) * H (mj d1 d2 d3 j) := by
    intro S
    have hc : Sᶜ.card = r - S.card := by simp [Finset.card_compl]
    by_cases hS : S.card = d1
    · have hS' : Sᶜ.card = d2 := by omega
      simp only [hS, hS', and_self, if_true, one_mul]
      exact count_T S hS hr hr' H
    · have hS' : ¬ (S.card = d1 ∧ Sᶜ.card = d2) := fun h => hS h.1
      simp [hS', hS]
  simp_rw [h1]
  rw [← Finset.sum_mul, Finset.sum_boole]
  congr 1
  have : (Finset.univ.filter fun S : Finset (Fin r) => S.card = d1) = Finset.powersetCard d1 Finset.univ := by
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

def Phi (f1 f2 f3 f4 : ℝ → ℝ) (s : Fin 4 → ℝ) : ℝ := f1 (s 2 + s 0) * f2 (s 1 + s 3) * f3 (s 2 + s 1) * f4 (s 0 + s 3)

theorem Phi_nice {f1 f2 f3 f4 : ℝ → ℝ} (h1 : N1 f1) (h2 : N1 f2) (h3 : N1 f3) (h4 : N1 f4) :
    Nice (Phi f1 f2 f3 f4) := by
  obtain ⟨C1, hC1⟩ := h1.bdd; obtain ⟨C2, hC2⟩ := h2.bdd; obtain ⟨C3, hC3⟩ := h3.bdd; obtain ⟨C4, hC4⟩ := h4.bdd
  obtain ⟨R1, hR1⟩ := h1.supp; obtain ⟨R2, hR2⟩ := h2.supp
  refine ⟨?_, ⟨C1 * C2 * C3 * C4, fun s hs => ?_⟩, ⟨max R1 R2, fun s hs hne k => ?_⟩⟩
  · unfold Phi
    have m := fun i : Fin 4 => measurable_pi_apply (X := fun _ : Fin 4 => ℝ) i
    exact (((h1.meas.comp ((m 2).add (m 0))).mul (h2.meas.comp ((m 1).add (m 3)))).mul
      (h3.meas.comp ((m 2).add (m 1)))).mul (h4.meas.comp ((m 0).add (m 3)))
  · have p0 := hs 0; have p1 := hs 1; have p2 := hs 2; have p3 := hs 3
    unfold Phi
    rw [abs_mul, abs_mul, abs_mul]
    have a1 := hC1 (s 2 + s 0) (by linarith); have a2 := hC2 (s 1 + s 3) (by linarith)
    have a3 := hC3 (s 2 + s 1) (by linarith); have a4 := hC4 (s 0 + s 3) (by linarith)
    have b1 := (abs_nonneg _).trans a1; have b2 := (abs_nonneg _).trans a2; have b3 := (abs_nonneg _).trans a3
    exact mul_le_mul (mul_le_mul (mul_le_mul a1 a2 (abs_nonneg _) b1) a3 (abs_nonneg _) (mul_nonneg b1 b2)) a4
      (abs_nonneg _) (mul_nonneg (mul_nonneg b1 b2) b3)
  · have p0 := hs 0; have p1 := hs 1; have p2 := hs 2; have p3 := hs 3
    unfold Phi at hne
    have q1 : f1 (s 2 + s 0) ≠ 0 := fun h => hne (by simp [h])
    have q2 : f2 (s 1 + s 3) ≠ 0 := fun h => hne (by simp [h])
    have r1 := hR1 _ (by linarith) q1
    have r2 := hR2 _ (by linarith) q2
    have := le_max_left R1 R2; have := le_max_right R1 R2
    fin_cases k
    · show s 0 ≤ max R1 R2; linarith
    · show s 1 ≤ max R1 R2; linarith
    · show s 2 ≤ max R1 R2; linarith
    · show s 3 ≤ max R1 R2; linarith

theorem sum_ite_mem' {r : ℕ} (S : Finset (Fin r)) (u : Fin r → ℝ) :
    ∑ x ∈ S, u x = ∑ i, if i ∈ S then u i else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext; simp

theorem sums_cells {r : ℕ} (S T : Finset (Fin r)) (u : Fin r → ℝ) :
    ∑ x ∈ S, u x = cellSum (cellOf S T) u 2 + cellSum (cellOf S T) u 0 ∧
    ∑ x ∈ Sᶜ, u x = cellSum (cellOf S T) u 1 + cellSum (cellOf S T) u 3 ∧
    ∑ x ∈ T, u x = cellSum (cellOf S T) u 2 + cellSum (cellOf S T) u 1 ∧
    ∑ x ∈ Tᶜ, u x = cellSum (cellOf S T) u 0 + cellSum (cellOf S T) u 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [sum_ite_mem'] <;> unfold cellSum <;> rw [← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl fun i _ => ?_ <;>
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [cellOf, hS, hT, Fin.ext_iff, Fin.val_natCast]

theorem diag_int {f1 f2 f3 f4 : ℝ → ℝ} (h1 : N1 f1) (h2 : N1 f2) (h3 : N1 f3) (h4 : N1 f4) {r d1 d2 d3 d4 : ℕ}
    (hr : d1 + d2 = r) (hr' : d3 + d4 = r) :
    ∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) * ((sk d1 f1 * sk d2 f2).f r u * (sk d3 f3 * sk d4 f4).f r u) =
      (r.choose d1 : ℝ) * ∑ j ∈ Finset.range (d1 + 1),
        (if j ≤ d3 then ((d1.choose j * d2.choose (d3 - j) : ℕ) : ℝ) else 0) *
          Dop (mj d1 d2 d3 j) (Phi f1 f2 f3 f4) := by
  have hN := Phi_nice h1 h2 h3 h4
  have hpt : ∀ u : Fin r → ℝ, (∏ i, u i) * ((sk d1 f1 * sk d2 f2).f r u * (sk d3 f3 * sk d4 f4).f r u) =
      ∑ S : Finset (Fin r), (if S.card = d1 ∧ Sᶜ.card = d2 then ∑ T : Finset (Fin r),
        (if T.card = d3 ∧ Tᶜ.card = d4 then (∏ i, u i) * Phi f1 f2 f3 f4 (cellSum (cellOf S T) u) else 0)
        else 0) := by
    intro u
    rw [skk_f, skk_f, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with hS
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs with hT
      · obtain ⟨e1, e2, e3, e4⟩ := sums_cells S T u
        rw [e1, e2, e3, e4, Phi]
        ring
      · simp
    · simp
  simp_rw [hpt]
  have hint : ∀ S T : Finset (Fin r),
      Integrable (fun u => (∏ i, u i) * Phi f1 f2 f3 f4 (cellSum (cellOf S T) u))
        (volume.restrict (Set.Ici 0)) := fun S T => mcd_integrable (cellOf S T) hN
  rw [integral_finsetSum _ (fun S _ => by
    split_ifs
    · exact integrable_finsetSum _ fun T _ => by split_ifs; exacts [hint S T, integrable_zero _ _ _]
    · exact integrable_zero _ _ _)]
  have h2 : ∀ S : Finset (Fin r), ∫ u in Set.Ici (0 : Fin r → ℝ), (if S.card = d1 ∧ Sᶜ.card = d2 then
      ∑ T : Finset (Fin r), (if T.card = d3 ∧ Tᶜ.card = d4 then
        (∏ i, u i) * Phi f1 f2 f3 f4 (cellSum (cellOf S T) u) else 0) else 0) =
      (if S.card = d1 ∧ Sᶜ.card = d2 then ∑ T : Finset (Fin r),
        (if T.card = d3 ∧ Tᶜ.card = d4 then Dop (cellSize (cellOf S T)) (Phi f1 f2 f3 f4) else 0) else 0) := by
    intro S
    split_ifs
    · rw [integral_finsetSum _ (fun T _ => by split_ifs; exacts [hint S T, integrable_zero _ _ _])]
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs
      · exact mcd r (cellOf S T) _ hN
      · simp
    · simp
  simp_rw [h2]
  exact count_pairs hr hr' (fun m => Dop m (Phi f1 f2 f3 f4))

theorem integrableOn_Ici_1d {g : ℝ → ℝ} (hg : Measurable g) {C R : ℝ} (hC : ∀ v, 0 ≤ v → |g v| ≤ C)
    (hR : ∀ v, 0 ≤ v → g v ≠ 0 → v ≤ R) : IntegrableOn g (Set.Ici 0) := by
  have h1 : IntegrableOn g (Set.Icc 0 (max R 0)) :=
    Measure.integrableOn_of_bounded measure_Icc_lt_top.ne hg.aestronglyMeasurable (M := C)
      (ae_restrict_of_forall_mem measurableSet_Icc fun v hv => by rw [Real.norm_eq_abs]; exact hC v hv.1)
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ici fun v hv => ?_
  obtain ⟨hv1, hv2⟩ := hv
  simp only [Set.mem_Ici] at hv1
  by_contra h
  exact hv2 ⟨hv1, (hR v hv1 h).trans (le_max_left _ _)⟩

theorem measurable_skk (d1 d2 : ℕ) {f1 f2 : ℝ → ℝ} (h1 : Measurable f1) (h2 : Measurable f2) (r : ℕ) :
    Measurable fun u : Fin r → ℝ => (sk d1 f1 * sk d2 f2).f r u := by
  simp_rw [skk_f]
  refine Finset.measurable_sum _ fun S _ => ?_
  split_ifs
  · exact (h1.comp (Finset.measurable_sum _ fun x _ => measurable_pi_apply x)).mul
      (h2.comp (Finset.measurable_sum _ fun x _ => measurable_pi_apply x))
  · exact measurable_const

theorem skk_bdd (d1 d2 : ℕ) {f1 f2 : ℝ → ℝ} (h1 : N1 f1) (h2 : N1 f2) (r : ℕ) :
    ∃ C, ∀ u : Fin r → ℝ, (∀ i, 0 ≤ u i) → |(sk d1 f1 * sk d2 f2).f r u| ≤ C := by
  obtain ⟨C1, hC1⟩ := h1.bdd
  obtain ⟨C2, hC2⟩ := h2.bdd
  refine ⟨∑ _S : Finset (Fin r), |C1| * |C2|, fun u hu => ?_⟩
  rw [skk_f]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  split_ifs
  · rw [abs_mul]
    exact mul_le_mul ((hC1 _ (Finset.sum_nonneg fun x _ => hu x)).trans (le_abs_self _))
      ((hC2 _ (Finset.sum_nonneg fun x _ => hu x)).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
  · simp only [abs_zero]; positivity

theorem skk_supp (d1 d2 : ℕ) {f1 f2 : ℝ → ℝ} (h1 : N1 f1) (h2 : N1 f2) (r : ℕ) :
    ∃ R, ∀ u : Fin r → ℝ, (∀ i, 0 ≤ u i) → (sk d1 f1 * sk d2 f2).f r u ≠ 0 → ∀ i, u i ≤ R := by
  obtain ⟨R1, hR1⟩ := h1.supp
  obtain ⟨R2, hR2⟩ := h2.supp
  refine ⟨max R1 R2, fun u hu hne i => ?_⟩
  rw [skk_f] at hne
  obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hS
  · have q1 : f1 (∑ x ∈ S, u x) ≠ 0 := left_ne_zero_of_mul hS
    have q2 : f2 (∑ x ∈ Sᶜ, u x) ≠ 0 := right_ne_zero_of_mul hS
    have r1 := hR1 _ (Finset.sum_nonneg fun x _ => hu x) q1
    have r2 := hR2 _ (Finset.sum_nonneg fun x _ => hu x) q2
    by_cases hi : i ∈ S
    · exact (Finset.single_le_sum (fun x _ => hu x) hi).trans (r1.trans (le_max_left _ _))
    · exact (Finset.single_le_sum (fun x _ => hu x) (Finset.mem_compl.mpr hi)).trans (r2.trans (le_max_right _ _))
  · exact absurd rfl hS

theorem pair_integrable {f1 f2 f3 f4 : ℝ → ℝ} (h1 : N1 f1) (h2 : N1 f2) (h3 : N1 f3) (h4 : N1 f4)
    (d1 d2 d3 d4 r : ℕ) :
    IntegrableOn (fun u : Fin r → ℝ => (∏ i, u i) * ((sk d1 f1 * sk d2 f2).f r u * (sk d3 f3 * sk d4 f4).f r u))
      (Set.Ici 0) := by
  obtain ⟨CA, hCA⟩ := skk_bdd d1 d2 h1 h2 r
  obtain ⟨CC, hCC⟩ := skk_bdd d3 d4 h3 h4 r
  obtain ⟨RA, hRA⟩ := skk_supp d1 d2 h1 h2 r
  refine integrableOn_box ((Finset.measurable_prod _ fun i _ => measurable_pi_apply i).mul
    ((measurable_skk d1 d2 h1.meas h2.meas r).mul (measurable_skk d3 d4 h3.meas h4.meas r)))
    (C := (max RA 0) ^ r * (CA * CC)) (R := max RA 0) (fun x hx => ?_) (fun x hx hne i => ?_)
  · rw [abs_mul, Finset.abs_prod, abs_mul]
    have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).1
    have e1 : ∏ i, |x i| ≤ (max RA 0) ^ r := by
      calc ∏ i, |x i| ≤ ∏ _i : Fin r, max RA 0 :=
            Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by rw [abs_of_nonneg (hx i).1]; exact (hx i).2
        _ = (max RA 0) ^ r := by simp [Finset.prod_const]
    exact mul_le_mul e1 (mul_le_mul (hCA x hx0) (hCC x hx0) (abs_nonneg _) ((abs_nonneg _).trans (hCA x hx0)))
      (by positivity) (pow_nonneg (le_max_right _ _) _)
  · exact (hRA x hx (left_ne_zero_of_mul (right_ne_zero_of_mul hne)) i).trans (le_max_left _ _)

def Hf (f : ℝ → ℝ) (R : ℝ) : ℝ := ∫ v in Set.Ici (0 : ℝ), v * f (R + v)

def skm (d : ℕ) (g : ℝ → ℝ) : Kern := if d = 0 then 0 else sk (d - 1) g

theorem Hf_N1 {f : ℝ → ℝ} (hf : N1 f) : N1 (Hf f) := by
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨R, hR⟩ := hf.supp
  have hzero : ∀ y, 0 ≤ y → ∀ v, 0 ≤ v → max R 0 < v → v * f (y + v) = 0 := by
    intro y hy v hv hvR
    by_contra hne
    have := hR _ (by linarith) (right_ne_zero_of_mul hne)
    linarith [le_max_left R 0]
  refine ⟨?_, ⟨max R 0 * max C 0 * max R 0, fun y hy => ?_⟩, ⟨R, fun y hy hne => ?_⟩⟩
  · have hm : Measurable fun p : ℝ × ℝ => p.2 * f (p.1 + p.2) :=
      measurable_snd.mul (hf.meas.comp (measurable_fst.add measurable_snd))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ici (0 : ℝ)))).measurable
  · unfold Hf
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Icc (0 : ℝ) (max R 0)) measurableSet_Ici
      Set.Icc_subset_Ici_self (fun v hv => by
        obtain ⟨hv1, hv2⟩ := hv
        simp only [Set.mem_Ici] at hv1
        simp only [Set.mem_Icc, not_and, not_le] at hv2
        exact hzero y hy v hv1 (hv2 hv1))]
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : ℝ) (max R 0))
      (f := fun v => v * f (y + v)) (C := max R 0 * max C 0) measure_Icc_lt_top (fun v hv => by
        obtain ⟨hv1, hv2⟩ := hv
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hv1]
        exact mul_le_mul hv2 ((hC _ (by linarith)).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
    rw [Real.norm_eq_abs, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [le_max_right R 0]),
      sub_zero] at h
    exact h
  · have : ∃ v, 0 ≤ v ∧ v * f (y + v) ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (setIntegral_eq_zero_of_forall_eq_zero fun v hv => h v hv)
    obtain ⟨v, hv, hne'⟩ := this
    have := hR _ (by linarith) (right_ne_zero_of_mul hne')
    linarith

theorem sum_finset_succ {β : Type*} [AddCommMonoid β] (r : ℕ) (F : Finset (Fin (r + 1)) → β) :
    ∑ S : Finset (Fin (r + 1)), F S =
      ∑ S : Finset (Fin r), (F (S.map Fin.castSuccEmb) + F (insert (Fin.last r) (S.map Fin.castSuccEmb))) := by
  have hu : (Finset.univ : Finset (Fin (r + 1))) = insert (Fin.last r) (Finset.univ.map Fin.castSuccEmb) := by
    rw [Fin.univ_castSuccEmb, Finset.cons_eq_insert]
  have hn : Fin.last r ∉ Finset.univ.map Fin.castSuccEmb := by simp
  have hre : ∀ G : Finset (Fin (r + 1)) → β, ∑ S ∈ (Finset.univ.map Fin.castSuccEmb).powerset, G S =
      ∑ S : Finset (Fin r), G (S.map Fin.castSuccEmb) := by
    intro G
    symm
    refine Finset.sum_nbij' (fun S => S.map Fin.castSuccEmb) (fun S => Finset.univ.filter fun i => Fin.castSucc i ∈ S)
      ?_ ?_ ?_ ?_ ?_
    · intro S _
      exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ _))
    · intro S _; exact Finset.mem_univ _
    · intro S _
      ext x
      simp
    · intro S hS
      rw [Finset.mem_powerset] at hS
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy
        obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp (hS hy)
        exact ⟨x, hy, rfl⟩
    · intro S _; rfl
  rw [← Finset.powerset_univ, hu, Finset.sum_powerset_insert hn, hre, hre, ← Finset.sum_add_distrib]

theorem sums_map {r : ℕ} (S : Finset (Fin r)) (u : Fin r → ℝ) (v : ℝ) :
    ∑ x ∈ S.map Fin.castSuccEmb, (Fin.snoc u v : Fin (r + 1) → ℝ) x = ∑ x ∈ S, u x ∧
    ∑ x ∈ (S.map Fin.castSuccEmb)ᶜ, (Fin.snoc u v : Fin (r + 1) → ℝ) x = ∑ x ∈ Sᶜ, u x + v ∧
    ∑ x ∈ insert (Fin.last r) (S.map Fin.castSuccEmb), (Fin.snoc u v : Fin (r + 1) → ℝ) x = ∑ x ∈ S, u x + v ∧
    ∑ x ∈ (insert (Fin.last r) (S.map Fin.castSuccEmb))ᶜ, (Fin.snoc u v : Fin (r + 1) → ℝ) x = ∑ x ∈ Sᶜ, u x := by
  have hn : Fin.last r ∉ S.map Fin.castSuccEmb := by simp
  have e1 : ∑ x ∈ S.map Fin.castSuccEmb, (Fin.snoc u v : Fin (r + 1) → ℝ) x = ∑ x ∈ S, u x := by
    rw [Finset.sum_map]; simp
  have e3 : ∑ x ∈ insert (Fin.last r) (S.map Fin.castSuccEmb), (Fin.snoc u v : Fin (r + 1) → ℝ) x =
      ∑ x ∈ S, u x + v := by
    rw [Finset.sum_insert hn, e1]; simp; ring
  have tot : ∑ x, (Fin.snoc u v : Fin (r + 1) → ℝ) x = ∑ x, u x + v := by
    rw [Fin.sum_univ_castSucc]; simp
  have c1 := Finset.sum_compl_add_sum (S.map Fin.castSuccEmb) (Fin.snoc u v : Fin (r + 1) → ℝ)
  have c2 := Finset.sum_compl_add_sum (insert (Fin.last r) (S.map Fin.castSuccEmb)) (Fin.snoc u v : Fin (r + 1) → ℝ)
  have c3 := Finset.sum_compl_add_sum S u
  refine ⟨e1, ?_, e3, ?_⟩ <;> linarith

theorem cards_map {r : ℕ} (S : Finset (Fin r)) :
    (S.map Fin.castSuccEmb).card = S.card ∧ (S.map Fin.castSuccEmb)ᶜ.card = Sᶜ.card + 1 ∧
    (insert (Fin.last r) (S.map Fin.castSuccEmb)).card = S.card + 1 ∧
    (insert (Fin.last r) (S.map Fin.castSuccEmb))ᶜ.card = Sᶜ.card := by
  have hn : Fin.last r ∉ S.map Fin.castSuccEmb := by simp
  have h1 : (S.map Fin.castSuccEmb).card = S.card := Finset.card_map _
  have h2 : (insert (Fin.last r) (S.map Fin.castSuccEmb)).card = S.card + 1 := by
    rw [Finset.card_insert_of_notMem hn, h1]
  have h3 : S.card ≤ r := by simpa using Finset.card_le_univ S
  refine ⟨h1, ?_, h2, ?_⟩
  · rw [Finset.card_compl, Finset.card_compl, h1]; simp; omega
  · rw [Finset.card_compl, Finset.card_compl, h2]; simp

theorem skm_right (d1 d2 : ℕ) (f1 g : ℝ → ℝ) (r : ℕ) (u : Fin r → ℝ) :
    (sk d1 f1 * skm d2 g).f r u = ∑ S : Finset (Fin r),
      if S.card = d1 ∧ Sᶜ.card + 1 = d2 then f1 (∑ x ∈ S, u x) * g (∑ x ∈ Sᶜ, u x) else 0 := by
  unfold skm
  split_ifs with hd
  · rw [mul_zero, Kern.zero_f]
    symm
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [if_neg (by omega)]
  · rw [skk_f]
    refine Finset.sum_congr rfl fun S _ => ?_
    have : (S.card = d1 ∧ Sᶜ.card = d2 - 1) ↔ (S.card = d1 ∧ Sᶜ.card + 1 = d2) := by omega
    simp only [this]

theorem skm_left (d1 d2 : ℕ) (g f2 : ℝ → ℝ) (r : ℕ) (u : Fin r → ℝ) :
    (skm d1 g * sk d2 f2).f r u = ∑ S : Finset (Fin r),
      if S.card + 1 = d1 ∧ Sᶜ.card = d2 then g (∑ x ∈ S, u x) * f2 (∑ x ∈ Sᶜ, u x) else 0 := by
  unfold skm
  split_ifs with hd
  · rw [zero_mul, Kern.zero_f]
    symm
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [if_neg (by omega)]
  · rw [skk_f]
    refine Finset.sum_congr rfl fun S _ => ?_
    have : (S.card = d1 - 1 ∧ Sᶜ.card = d2) ↔ (S.card + 1 = d1 ∧ Sᶜ.card = d2) := by omega
    simp only [this]

theorem flat {f1 f2 : ℝ → ℝ} (h1 : N1 f1) (h2 : N1 f2) (d1 d2 r : ℕ) (u : Fin r → ℝ) (hu : ∀ i, 0 ≤ u i) :
    ∫ v in Set.Ici (0 : ℝ), v * (sk d1 f1 * sk d2 f2).f (r + 1) (Fin.snoc u v) =
      (sk d1 f1 * skm d2 (Hf f2)).f r u + (skm d1 (Hf f1) * sk d2 f2).f r u := by
  obtain ⟨C1, hC1⟩ := h1.bdd; obtain ⟨C2, hC2⟩ := h2.bdd
  obtain ⟨R1, hR1⟩ := h1.supp; obtain ⟨R2, hR2⟩ := h2.supp
  have hint : ∀ (f : ℝ → ℝ), N1 f → ∀ b, 0 ≤ b → ∀ c : ℝ, IntegrableOn (fun v => v * (c * f (b + v))) (Set.Ici 0) := by
    intro f hf b hb c
    obtain ⟨C, hC⟩ := hf.bdd; obtain ⟨R, hR⟩ := hf.supp
    refine integrableOn_Ici_1d (measurable_id.mul (measurable_const.mul (hf.meas.comp (measurable_const.add
      measurable_id)))) (C := max R 0 * (|c| * C)) (R := R) (fun v hv => ?_) (fun v hv hne => ?_)
    · have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
      have hM : 0 ≤ max R 0 * (|c| * C) := mul_nonneg (le_max_right _ _) (mul_nonneg (abs_nonneg _) hC0)
      by_cases hfv : f (b + v) = 0
      · simp [hfv]; exact hM
      · have := hR _ (by linarith) hfv
        rw [abs_mul, abs_mul, abs_of_nonneg hv]
        exact mul_le_mul (by linarith [le_max_left R 0]) (mul_le_mul_of_nonneg_left (hC _ (by linarith))
          (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_max_right _ _)
    · have := hR _ (by linarith) (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
      linarith
  have hpt : ∀ v : ℝ, v * (sk d1 f1 * sk d2 f2).f (r + 1) (Fin.snoc u v) = ∑ S : Finset (Fin r),
      ((if S.card = d1 ∧ Sᶜ.card + 1 = d2 then v * (f1 (∑ x ∈ S, u x) * f2 (∑ x ∈ Sᶜ, u x + v)) else 0) +
       (if S.card + 1 = d1 ∧ Sᶜ.card = d2 then v * (f2 (∑ x ∈ Sᶜ, u x) * f1 (∑ x ∈ S, u x + v)) else 0)) := by
    intro v
    rw [skk_f, sum_finset_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    obtain ⟨e1, e2, e3, e4⟩ := sums_map S u v
    obtain ⟨k1, k2, k3, k4⟩ := cards_map S
    rw [e1, e2, e3, e4, k1, k2, k3, k4, mul_add]
    congr 1
    · split_ifs <;> ring
    · split_ifs <;> ring
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun S _ => by
    refine Integrable.add ?_ ?_
    · split_ifs
      · exact hint f2 h2 _ (Finset.sum_nonneg fun x _ => hu x) (f1 (∑ x ∈ S, u x))
      · exact integrable_zero _ _ _
    · split_ifs
      · exact hint f1 h1 _ (Finset.sum_nonneg fun x _ => hu x) (f2 (∑ x ∈ Sᶜ, u x))
      · exact integrable_zero _ _ _)]
  rw [skm_right, skm_left, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hb1 : 0 ≤ ∑ x ∈ Sᶜ, u x := Finset.sum_nonneg fun x _ => hu x
  have hb2 : 0 ≤ ∑ x ∈ S, u x := Finset.sum_nonneg fun x _ => hu x
  have i1 : Integrable (fun v => if S.card = d1 ∧ Sᶜ.card + 1 = d2 then
      v * (f1 (∑ x ∈ S, u x) * f2 (∑ x ∈ Sᶜ, u x + v)) else 0) (volume.restrict (Set.Ici 0)) := by
    split_ifs
    · exact (hint f2 h2 _ hb1 (f1 (∑ x ∈ S, u x)))
    · exact integrable_zero _ _ _
  have i2 : Integrable (fun v => if S.card + 1 = d1 ∧ Sᶜ.card = d2 then
      v * (f2 (∑ x ∈ Sᶜ, u x) * f1 (∑ x ∈ S, u x + v)) else 0) (volume.restrict (Set.Ici 0)) := by
    split_ifs
    · exact (hint f1 h1 _ hb2 (f2 (∑ x ∈ Sᶜ, u x)))
    · exact integrable_zero _ _ _
  rw [integral_add i1 i2]
  congr 1
  · split_ifs
    · rw [Hf, ← integral_const_mul]
      congr 1; funext v; ring
    · simp
  · split_ifs
    · rw [Hf, ← integral_mul_const]
      congr 1; funext v; ring
    · simp

theorem pair_integrable_skm_right {f1 g f3 f4 : ℝ → ℝ} (h1 : N1 f1) (hg : N1 g) (h3 : N1 f3) (h4 : N1 f4)
    (d1 d2 d3 d4 r : ℕ) :
    IntegrableOn (fun u : Fin r → ℝ => (∏ i, u i) * ((sk d1 f1 * skm d2 g).f r u * (sk d3 f3 * sk d4 f4).f r u))
      (Set.Ici 0) := by
  unfold skm
  split_ifs
  · simp only [mul_zero, Kern.zero_f, zero_mul]; exact integrableOn_zero
  · exact pair_integrable h1 hg h3 h4 _ _ _ _ r

theorem pair_integrable_skm_left {g f2 f3 f4 : ℝ → ℝ} (hg : N1 g) (h2 : N1 f2) (h3 : N1 f3) (h4 : N1 f4)
    (d1 d2 d3 d4 r : ℕ) :
    IntegrableOn (fun u : Fin r → ℝ => (∏ i, u i) * ((skm d1 g * sk d2 f2).f r u * (sk d3 f3 * sk d4 f4).f r u))
      (Set.Ici 0) := by
  unfold skm
  split_ifs
  · simp only [zero_mul, Kern.zero_f, mul_zero]; exact integrableOn_zero
  · exact pair_integrable hg h2 h3 h4 _ _ _ _ r

theorem off_int {f1 f2 f3 f4 : ℝ → ℝ} (h1 : N1 f1) (h2 : N1 f2) (h3 : N1 f3) (h4 : N1 f4) (d1 d2 d3 d4 r : ℕ) :
    ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), (∏ i, w i) *
        ((sk d1 f1 * sk d2 f2).f (r + 1) w * (sk d3 f3 * sk d4 f4).f r (Fin.init w)) =
      (∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) *
        ((sk d1 f1 * skm d2 (Hf f2)).f r u * (sk d3 f3 * sk d4 f4).f r u)) +
      ∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) *
        ((skm d1 (Hf f1) * sk d2 f2).f r u * (sk d3 f3 * sk d4 f4).f r u) := by
  obtain ⟨CA, hCA⟩ := skk_bdd d1 d2 h1 h2 (r + 1)
  obtain ⟨CC, hCC⟩ := skk_bdd d3 d4 h3 h4 r
  obtain ⟨RA, hRA⟩ := skk_supp d1 d2 h1 h2 (r + 1)
  have hint : IntegrableOn (fun w : Fin (r + 1) → ℝ => (∏ i, w i) *
      ((sk d1 f1 * sk d2 f2).f (r + 1) w * (sk d3 f3 * sk d4 f4).f r (Fin.init w))) (Set.Ici 0) := by
    refine integrableOn_box ((Finset.measurable_prod _ fun i _ => measurable_pi_apply i).mul
      ((measurable_skk d1 d2 h1.meas h2.meas (r + 1)).mul
        ((measurable_skk d3 d4 h3.meas h4.meas r).comp (measurable_init r))))
      (C := (max RA 0) ^ (r + 1) * (CA * CC)) (R := max RA 0) (fun x hx => ?_) (fun x hx hne i => ?_)
    · rw [abs_mul, Finset.abs_prod, abs_mul]
      have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).1
      have e1 : ∏ i, |x i| ≤ (max RA 0) ^ (r + 1) := by
        calc ∏ i, |x i| ≤ ∏ _i : Fin (r + 1), max RA 0 :=
              Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
                rw [abs_of_nonneg (hx i).1]; exact (hx i).2
          _ = (max RA 0) ^ (r + 1) := by simp [Finset.prod_const]
      exact mul_le_mul e1 (mul_le_mul (hCA x hx0) (hCC _ fun i => hx0 _) (abs_nonneg _)
        ((abs_nonneg _).trans (hCA x hx0))) (by positivity) (pow_nonneg (le_max_right _ _) _)
    · exact (hRA x hx (left_ne_zero_of_mul (right_ne_zero_of_mul hne)) i).trans (le_max_left _ _)
  rw [splitLast _ hint]
  rw [← integral_add (pair_integrable_skm_right h1 (Hf_N1 h2) h3 h4 d1 d2 d3 d4 r)
    (pair_integrable_skm_left (Hf_N1 h1) h2 h3 h4 d1 d2 d3 d4 r)]
  refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
  simp only [Set.mem_Ici] at hu
  have hu' : ∀ i, 0 ≤ u i := fun i => hu i
  have e : ∀ v : ℝ, (∏ i, (Fin.snoc u v : Fin (r + 1) → ℝ) i) *
      ((sk d1 f1 * sk d2 f2).f (r + 1) (Fin.snoc u v) *
        (sk d3 f3 * sk d4 f4).f r (Fin.init (Fin.snoc u v : Fin (r + 1) → ℝ))) =
      ((∏ i, u i) * (sk d3 f3 * sk d4 f4).f r u) * (v * (sk d1 f1 * sk d2 f2).f (r + 1) (Fin.snoc u v)) := by
    intro v
    simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc]
    ring
  simp_rw [e]
  rw [integral_const_mul, flat h1 h2 d1 d2 r u hu']
  ring

end Distinct67.WPF.MAA
end
end Src_Distinct67_WPF_MomAASKer

section Src_Distinct67_WPF_MomAA

namespace Distinct67.WPF.MAA

def mask64 : Nat := 18446744073709551615

noncomputable def fct (FT m : Nat) : Nat := Nat.land (Nat.shiftRight FT (Nat.mul 64 m)) mask64

noncomputable def cbN (FT n k : Nat) : Nat :=
  cond (Nat.ble k n) (Nat.div (fct FT n) (Nat.mul (fct FT k) (fct FT (Nat.sub n k)))) 0

abbrev Ex4 := Nat × Nat × Nat × Nat

abbrev Mono4 := Ex4 × Int

def eadd (a b : Ex4) : Ex4 :=
  (Nat.add a.1 b.1, Nat.add a.2.1 b.2.1, Nat.add a.2.2.1 b.2.2.1, Nat.add a.2.2.2 b.2.2.2)

def esum (a : Ex4) : Nat := Nat.add (Nat.add a.1 a.2.1) (Nat.add a.2.2.1 a.2.2.2)

noncomputable def lapp (p q : List Mono4) : List Mono4 :=
  List.rec (motive := fun _ => List Mono4) q (fun a _ ih => a :: ih) p

noncomputable def pmulM (a : Mono4) (q : List Mono4) : List Mono4 :=
  List.rec (motive := fun _ => List Mono4) [] (fun b _ ih => (eadd a.1 b.1, Int.mul a.2 b.2) :: ih) q

noncomputable def pmul (p q : List Mono4) : List Mono4 :=
  List.rec (motive := fun _ => List Mono4) [] (fun a _ ih => lapp (pmulM a q) ih) p

def izero (c : Int) : Bool := Int.casesOn (motive := fun _ => Bool) c (fun m => Nat.beq m 0) (fun _ => false)

noncomputable def lpoly (ua ub : Ex4) (cs : List Int) : List Mono4 :=
  List.rec (motive := fun _ => List Mono4) []
    (fun c _ ih => lapp (cond (izero c) [] [((0, 0, 0, 0), c)]) (pmul [(ua, 1), (ub, 1)] ih)) cs

def ux0 : Ex4 := (1, 0, 0, 0)
def ux1 : Ex4 := (0, 1, 0, 0)
def ux2 : Ex4 := (0, 0, 1, 0)
def ux3 : Ex4 := (0, 0, 0, 1)

noncomputable def qpoly (c1 c2 c3 c4 : List Int) : List Mono4 :=
  pmul (pmul (pmul (lpoly ux2 ux0 c1) (lpoly ux1 ux3 c2)) (lpoly ux2 ux1 c3)) (lpoly ux0 ux3 c4)

def ceN (m E : Nat) : Nat := cond (Nat.beq m 0) 0 (Nat.add (Nat.mul 2 m) E)

noncomputable def cfN (FT m E : Nat) : Nat :=
  cond (Nat.beq m 0) (cond (Nat.beq E 0) 1 0)
    (Nat.div (fct FT (Nat.add (Nat.sub (Nat.mul 2 m) 1) E)) (fct FT (Nat.sub (Nat.mul 2 m) 1)))

noncomputable def monoV (FT : Nat) (m : Ex4) (a : Mono4) : Int :=
  Int.mul a.2 (Int.ofNat (Nat.mul
    (Nat.mul (Nat.mul (cfN FT m.1 a.1.1) (cfN FT m.2.1 a.1.2.1))
      (Nat.mul (cfN FT m.2.2.1 a.1.2.2.1) (cfN FT m.2.2.2 a.1.2.2.2)))
    (Nat.mul (Nat.mul (cbN FT (Nat.add (ceN m.2.2.1 a.1.2.2.1) (ceN m.2.2.2 a.1.2.2.2)) (ceN m.2.2.1 a.1.2.2.1))
        (cbN FT (Nat.add (ceN m.1 a.1.1) (ceN m.2.1 a.1.2.1)) (ceN m.1 a.1.1)))
      (Nat.div (fct FT 18) (fct FT (Nat.add (Nat.add (ceN m.1 a.1.1) (ceN m.2.1 a.1.2.1))
        (Nat.add (ceN m.2.2.1 a.1.2.2.1) (ceN m.2.2.2 a.1.2.2.2))))))))

noncomputable def sumV (FT : Nat) (m : Ex4) (Q : List Mono4) : Int :=
  List.rec (motive := fun _ => Int) 0 (fun a _ ih => Int.add (monoV FT m a) ih) Q

noncomputable def qOK (r : Nat) (Q : List Mono4) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => Nat.ble (Nat.add (Nat.mul 2 r) (esum a.1)) 18 && ih) Q

abbrev LD := Nat × List Int × Nat

def mjN (d1 d2 d3 j : Nat) : Ex4 := (Nat.sub d1 j, Nat.sub d3 j, j, Nat.sub (Nat.add d2 j) d3)

noncomputable def evalJ (FT d1 d2 d3 : Nat) (Q : List Mono4) : Int :=
  Nat.rec (motive := fun _ => Int) 0
    (fun j ih => Int.add ih (cond (Nat.ble j d3)
      (Int.mul (Int.ofNat (Nat.mul (cbN FT d1 j) (cbN FT d2 (Nat.sub d3 j)))) (sumV FT (mjN d1 d2 d3 j) Q)) 0))
    (Nat.succ d1)

noncomputable def diagQ (FT : Nat) (W1 W2 V1 V2 : LD) (Q : List Mono4) : Int × Nat × Bool :=
  (evalJ FT W1.1 W2.1 V1.1 Q,
    Nat.mul (Nat.mul (Nat.mul (fct FT W1.1) (fct FT W2.1)) (Nat.mul (Nat.pow 4 (Nat.add W1.1 W2.1)) (fct FT 18)))
      (Nat.mul (Nat.mul W1.2.2 W2.2.2) (Nat.mul V1.2.2 V2.2.2)),
    Nat.ble (Nat.add W1.1 W2.1) 9 && qOK (Nat.add W1.1 W2.1) Q)

noncomputable def diagR (FT : Nat) (W1 W2 V1 V2 : LD) : Int × Nat × Bool :=
  diagQ FT W1 W2 V1 V2 (qpoly W1.2.1 W2.2.1 V1.2.1 V2.2.1)

noncomputable def lgetLD (L : List LD) (k : Nat) : LD :=
  List.rec (motive := fun _ => Nat → LD) (fun _ => (0, [1], 1))
    (fun a _ ih k => Nat.casesOn (motive := fun _ => LD) k a (fun k' => ih k')) L k

def radd (x y : Int × Nat × Bool) : Int × Nat × Bool :=
  (Int.add (Int.mul x.1 (Int.ofNat y.2.1)) (Int.mul y.1 (Int.ofNat x.2.1)), Nat.mul x.2.1 y.2.1, x.2.2 && y.2.2)

def rneg (x : Int × Nat × Bool) : Int × Nat × Bool := (Int.neg x.1, x.2.1, x.2.2)

noncomputable def offR (FT : Nat) (lets flats : List LD) (a1 a2 c1 c2 : Nat) : Int × Nat × Bool :=
  rneg (radd
    (cond (Nat.beq (lgetLD lets a2).1 0) (0, 1, true)
      (diagR FT (lgetLD lets a1) (lgetLD flats a2) (lgetLD lets c1) (lgetLD lets c2)))
    (cond (Nat.beq (lgetLD lets a1).1 0) (0, 1, true)
      (diagR FT (lgetLD flats a1) (lgetLD lets a2) (lgetLD lets c1) (lgetLD lets c2))))

noncomputable def pairR (FT : Nat) (lets flats : List LD) (a1 a2 c1 c2 : Nat) : Int × Nat × Bool :=
  let r := Nat.add (lgetLD lets a1).1 (lgetLD lets a2).1
  let s := Nat.add (lgetLD lets c1).1 (lgetLD lets c2).1
  cond (Nat.beq r s) (diagR FT (lgetLD lets a1) (lgetLD lets a2) (lgetLD lets c1) (lgetLD lets c2))
    (cond (Nat.beq r (Nat.succ s)) (offR FT lets flats a1 a2 c1 c2)
      (cond (Nat.beq s (Nat.succ r)) (offR FT lets flats c1 c2 a1 a2) (0, 1, true)))

def wordIdx (w : List Nat) : Option (Nat × Nat) :=
  match w with
  | [a] => if a < 8 then some (0, a + 1) else none
  | [a, b] => if a < 8 ∧ b < 8 then some (a + 1, b + 1) else none
  | _ => none

def isJb (w : List Nat) : Bool := w.all fun i => decide (i % 24 < 4 ∨ 8 ≤ i % 24)

noncomputable def pairOK (FT : Nat) (lets flats : List LD) (D : Nat) (w w' : List Nat) (e : Int × Nat) : Bool :=
  match wordIdx w, wordIdx w' with
  | some p, some p' =>
    let v := pairR FT lets flats p.1 p.2 p'.1 p'.2
    v.2.2 && (!(Nat.beq v.2.1 0) && decide (e.1 * (2 ^ e.2 : Nat) * (v.2.1 : Int) = v.1 * (D : Int)))
  | _, _ => false

noncomputable def hdE (l : List (Int × Nat)) : Int × Nat :=
  List.casesOn (motive := fun _ => Int × Nat) l (0, 0) (fun a _ => a)

noncomputable def tlE (l : List (Int × Nat)) : List (Int × Nat) :=
  List.casesOn (motive := fun _ => List (Int × Nat)) l [] (fun _ t => t)

noncomputable def hdR (l : List (List (Int × Nat))) : List (Int × Nat) :=
  List.casesOn (motive := fun _ => List (Int × Nat)) l [] (fun a _ => a)

noncomputable def tlR (l : List (List (Int × Nat))) : List (List (Int × Nat)) :=
  List.casesOn (motive := fun _ => List (List (Int × Nat))) l [] (fun _ t => t)

noncomputable def rowOK (FT : Nat) (lets flats : List LD) (D : Nat) (w : List Nat) (ws : List (List Nat))
    (row : List (Int × Nat)) : Bool :=
  List.rec (motive := fun _ => List (Int × Nat) → Bool) (fun _ => true)
    (fun w' _ ih row => (isJb w || isJb w' || pairOK FT lets flats D w w' (hdE row)) && ih (tlE row)) ws row

noncomputable def tabOK (FT : Nat) (lets flats : List LD) (D : Nat) (ws : List (List Nat))
    (rows : List (List (Int × Nat))) : Bool :=
  List.rec (motive := fun _ => List (List (Int × Nat)) → Bool) (fun _ => true)
    (fun w ws' ih rows => rowOK FT lets flats D w (w :: ws') (hdR rows) && ih (tlR rows)) ws rows

end Distinct67.WPF.MAA
end Src_Distinct67_WPF_MomAA

section Src_Distinct67_WPF_MomAAData

namespace Distinct67.WPF.MAA

noncomputable def factT : Nat := (nat_lit 391648101058386107590020612926182049786634919810161806367368976261184356210724221411888700951387278239776380793987345980185762679706801198670995939013646497718090952518703115040582798919031076331158779035798896303639689346100493947221965348681137541421011029304804106136197201527474026089418459335881816556842109705666123153826863926492911478646601956617091022849)

noncomputable def lets : List LD := [((nat_lit 0), [(Int.ofNat (nat_lit 1))], (nat_lit 1)), ((nat_lit 1), [(Int.ofNat (nat_lit 1))], (nat_lit 1)), ((nat_lit 1), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))], (nat_lit 2)), ((nat_lit 1), [(Int.ofNat (nat_lit 3)), (Int.ofNat (nat_lit 1)), (Int.negSucc (nat_lit 0))], (nat_lit 3)), ((nat_lit 1), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))], (nat_lit 8)), ((nat_lit 2), [(Int.ofNat (nat_lit 1))], (nat_lit 1)), ((nat_lit 3), [(Int.ofNat (nat_lit 1))], (nat_lit 1)), ((nat_lit 2), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))], (nat_lit 4)), ((nat_lit 3), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))], (nat_lit 6))]

noncomputable def flats : List LD := [((nat_lit 0), [], (nat_lit 1)), ((nat_lit 0), [(Int.ofNat (nat_lit 1))], (nat_lit 8)), ((nat_lit 0), [(Int.ofNat (nat_lit 1))], (nat_lit 24)), ((nat_lit 0), [(Int.ofNat (nat_lit 19))], (nat_lit 144)), ((nat_lit 0), [(Int.ofNat (nat_lit 1))], (nat_lit 160)), ((nat_lit 1), [(Int.ofNat (nat_lit 1)), (Int.negSucc (nat_lit 1)), (Int.ofNat (nat_lit 1))], (nat_lit 8)), ((nat_lit 2), [(Int.ofNat (nat_lit 1)), (Int.negSucc (nat_lit 1)), (Int.ofNat (nat_lit 1))], (nat_lit 8)), ((nat_lit 1), [(Int.ofNat (nat_lit 2)), (Int.negSucc (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))], (nat_lit 96)), ((nat_lit 2), [(Int.ofNat (nat_lit 2)), (Int.negSucc (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))], (nat_lit 144))]

end Distinct67.WPF.MAA
end Src_Distinct67_WPF_MomAAData

section Src_Distinct67_WPF_MomAASPoly

open MeasureTheory

noncomputable section

namespace Distinct67.WPF.MAA

def hev (cs : List ℤ) (x : ℝ) : ℝ := List.foldr (fun c acc => (c : ℝ) + x * acc) 0 cs

theorem hev_nil (x : ℝ) : hev [] x = 0 := rfl

theorem hev_cons (c : ℤ) (cs : List ℤ) (x : ℝ) : hev (c :: cs) x = c + x * hev cs x := rfl

theorem continuous_hev (cs : List ℤ) : Continuous (hev cs) := by
  induction cs with
  | nil => exact continuous_const
  | cons c cs ih =>
    show Continuous fun x => (c : ℝ) + x * hev cs x
    exact continuous_const.add (continuous_id.mul ih)

def fLD (L : LD) (y : ℝ) : ℝ := if y ≤ 1 / 2 then hev L.2.1 (2 * y) / L.2.2 else 0

theorem fLD_N1 (L : LD) : N1 (fLD L) := by
  have hc : Continuous fun y => hev L.2.1 (2 * y) / L.2.2 :=
    ((continuous_hev _).comp (continuous_const.mul continuous_id)).div_const _
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨Measurable.ite measurableSet_Iic hc.measurable measurable_const, ⟨max C 0, fun y hy => ?_⟩,
    ⟨1 / 2, fun y _ hne => ?_⟩⟩
  · unfold fLD
    split_ifs with h
    · have := hC y ⟨hy, h⟩
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    · simp
  · by_contra h
    exact hne (by rw [fLD, if_neg h])

def mev (a : Mono4) (x : Fin 4 → ℝ) : ℝ :=
  (a.2 : ℝ) * (x 0 ^ a.1.1 * x 1 ^ a.1.2.1 * x 2 ^ a.1.2.2.1 * x 3 ^ a.1.2.2.2)

def pev (p : List Mono4) (x : Fin 4 → ℝ) : ℝ := (p.map fun a => mev a x).sum

theorem pev_nil (x : Fin 4 → ℝ) : pev [] x = 0 := rfl

theorem pev_cons (a : Mono4) (p : List Mono4) (x : Fin 4 → ℝ) : pev (a :: p) x = mev a x + pev p x := by
  simp [pev]

theorem pev_lapp (p q : List Mono4) (x : Fin 4 → ℝ) : pev (lapp p q) x = pev p x + pev q x := by
  induction p with
  | nil => simp [lapp, pev_nil]
  | cons a p ih =>
    show pev (a :: lapp p q) x = _
    rw [pev_cons, pev_cons, ih]; ring

theorem mev_eadd (a b : Mono4) (x : Fin 4 → ℝ) : mev (eadd a.1 b.1, Int.mul a.2 b.2) x = mev a x * mev b x := by
  simp only [mev, eadd, Nat.add_eq, Int.mul_def]
  push_cast
  ring

theorem pev_pmulM (a : Mono4) (q : List Mono4) (x : Fin 4 → ℝ) : pev (pmulM a q) x = mev a x * pev q x := by
  induction q with
  | nil => simp [pmulM, pev_nil]
  | cons b q ih =>
    show pev ((eadd a.1 b.1, Int.mul a.2 b.2) :: pmulM a q) x = _
    rw [pev_cons, pev_cons, ih, mev_eadd]; ring

theorem pev_pmul (p q : List Mono4) (x : Fin 4 → ℝ) : pev (pmul p q) x = pev p x * pev q x := by
  induction p with
  | nil => simp [pmul, pev_nil]
  | cons a p ih =>
    show pev (lapp (pmulM a q) (pmul p q)) x = _
    rw [pev_lapp, pev_pmulM, ih, pev_cons]; ring

theorem izero_iff (c : ℤ) : izero c = true ↔ c = 0 := by
  cases c with
  | ofNat m => simp [izero, Nat.beq_eq_true_eq]
  | negSucc m => simp [izero]

theorem pev_lpoly (ua ub : Ex4) (cs : List ℤ) (x : Fin 4 → ℝ) :
    pev (lpoly ua ub cs) x = hev cs (mev (ua, 1) x + mev (ub, 1) x) := by
  induction cs with
  | nil => simp [lpoly, pev_nil, hev_nil]
  | cons c cs ih =>
    show pev (lapp (cond (izero c) [] [((0, 0, 0, 0), c)]) (pmul [(ua, 1), (ub, 1)] (lpoly ua ub cs))) x = _
    rw [pev_lapp, pev_pmul, ih, hev_cons, pev_cons, pev_cons, pev_nil]
    have h1 : pev (cond (izero c) [] [((0, 0, 0, 0), c)]) x = c := by
      cases h : izero c
      · simp [pev, mev]
      · rw [(izero_iff c).mp h]; simp [pev_nil]
    rw [h1]
    ring

theorem pev_qpoly (c1 c2 c3 c4 : List ℤ) (x : Fin 4 → ℝ) :
    pev (qpoly c1 c2 c3 c4) x =
      hev c1 (x 2 + x 0) * hev c2 (x 1 + x 3) * hev c3 (x 2 + x 1) * hev c4 (x 0 + x 3) := by
  simp only [qpoly, pev_pmul, pev_lpoly, mev, ux0, ux1, ux2, ux3]
  simp

theorem ind_and (p q : Prop) [Decidable p] [Decidable q] : ind (p ∧ q) = ind p * ind q := by
  unfold ind; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem fLD_eq (L : LD) (y : ℝ) : fLD L y = ind (y ≤ 1 / 2) * (hev L.2.1 (2 * y) / L.2.2) := by
  unfold fLD ind; split_ifs <;> simp

theorem Phi_fLD (L1 L2 L3 L4 : LD) (s : Fin 4 → ℝ) :
    Phi (fLD L1) (fLD L2) (fLD L3) (fLD L4) s = chi (1 / 2) s *
      (pev (qpoly L1.2.1 L2.2.1 L3.2.1 L4.2.1) (fun k => 2 * s k) /
        ((L1.2.2 : ℝ) * L2.2.2 * L3.2.2 * L4.2.2)) := by
  rw [Phi, chi, fLD_eq, fLD_eq, fLD_eq, fLD_eq, pev_qpoly, ind_and, ind_and, ind_and]
  simp only [mul_add]
  by_cases h1 : (L1.2.2 : ℝ) = 0
  · simp [h1]
  by_cases h2 : (L2.2.2 : ℝ) = 0
  · simp [h2]
  by_cases h3 : (L3.2.2 : ℝ) = 0
  · simp [h3]
  by_cases h4 : (L4.2.2 : ℝ) = 0
  · simp [h4]
  field_simp

def mq (E : Ex4) (s : Fin 4 → ℝ) : ℝ := chi (1 / 2) s * (s 0 ^ E.1 * s 1 ^ E.2.1 * s 2 ^ E.2.2.1 * s 3 ^ E.2.2.2)

theorem measurable_chi (θ : ℝ) : Measurable (chi θ) := by
  have m := fun i : Fin 4 => measurable_pi_apply (X := fun _ : Fin 4 => ℝ) i
  exact Measurable.ite (((measurableSet_le ((m 2).add (m 0)) measurable_const).inter
      ((measurableSet_le ((m 1).add (m 3)) measurable_const).inter
      ((measurableSet_le ((m 2).add (m 1)) measurable_const).inter
      (measurableSet_le ((m 0).add (m 3)) measurable_const))))) measurable_const measurable_const

theorem mq_nice (E : Ex4) : Nice (mq E) := by
  have m := fun i : Fin 4 => measurable_pi_apply (X := fun _ : Fin 4 => ℝ) i
  have hc : ∀ s : Fin 4 → ℝ, (∀ k, 0 ≤ s k) → chi (1 / 2) s ≠ 0 → ∀ k, s k ≤ 1 / 2 := by
    intro s hs hne k
    have h : s 2 + s 0 ≤ 1 / 2 ∧ s 1 + s 3 ≤ 1 / 2 ∧ s 2 + s 1 ≤ 1 / 2 ∧ s 0 + s 3 ≤ 1 / 2 := by
      by_contra h; exact hne (by rw [chi, ind, if_neg h])
    have p0 := hs 0; have p1 := hs 1; have p2 := hs 2; have p3 := hs 3
    obtain ⟨c1, c2, c3, c4⟩ := h
    fin_cases k
    · show s 0 ≤ 1 / 2; linarith
    · show s 1 ≤ 1 / 2; linarith
    · show s 2 ≤ 1 / 2; linarith
    · show s 3 ≤ 1 / 2; linarith
  refine ⟨(measurable_chi _).mul (by fun_prop), ⟨1, fun s hs => ?_⟩, ⟨1 / 2, fun s hs hne k => ?_⟩⟩
  · unfold mq
    by_cases h : chi (1 / 2) s = 0
    · rw [h, zero_mul, abs_zero]; norm_num
    · have hk := hc s hs h
      have b : ∀ (k : Fin 4) (e : ℕ), |s k ^ e| ≤ 1 := fun k e => by
        rw [abs_pow, abs_of_nonneg (hs k)]
        exact pow_le_one₀ (hs k) (by linarith [hk k])
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have h1 := abs_ind_le (s 2 + s 0 ≤ 1 / 2 ∧ s 1 + s 3 ≤ 1 / 2 ∧ s 2 + s 1 ≤ 1 / 2 ∧ s 0 + s 3 ≤ 1 / 2)
      have := mul_le_mul (mul_le_mul (mul_le_mul (b 0 E.1) (b 1 E.2.1) (abs_nonneg _) zero_le_one)
        (b 2 E.2.2.1) (abs_nonneg _) (by norm_num)) (b 3 E.2.2.2) (abs_nonneg _) (by norm_num)
      simp only [mul_one] at this
      calc _ ≤ 1 * 1 := mul_le_mul h1 this (by positivity) zero_le_one
        _ = 1 := by norm_num
  · exact hc s hs (left_ne_zero_of_mul hne) k

theorem chi_pev (Q : List Mono4) (s : Fin 4 → ℝ) :
    chi (1 / 2) s * pev Q (fun k => 2 * s k) = (Q.map fun a => (a.2 : ℝ) * 2 ^ esum a.1 * mq a.1 s).sum := by
  induction Q with
  | nil => simp [pev_nil]
  | cons a Q ih =>
    rw [pev_cons, mul_add, ih, List.map_cons, List.sum_cons]
    congr 1
    simp only [mev, mq, esum, Nat.add_eq]
    ring

theorem Dop_list (m : Fin 4 → ℕ) (Q : List Mono4) :
    IntegrableOn (fun t : Fin 4 → ℝ => (∏ k, nw (ce (m k)) (t k)) *
        (Q.map fun a => (a.2 : ℝ) * 2 ^ esum a.1 * mq a.1 (fun k => sv (ce (m k)) (t k))).sum) (Set.Ici 0) ∧
      Dop m (fun s => (Q.map fun a => (a.2 : ℝ) * 2 ^ esum a.1 * mq a.1 s).sum) =
        (Q.map fun a => (a.2 : ℝ) * 2 ^ esum a.1 * Dop m (mq a.1)).sum := by
  induction Q with
  | nil => simp [Dop, integrableOn_zero]
  | cons a Q ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have ha := (dop_integrable m (mq_nice a.1)).const_mul ((a.2 : ℝ) * 2 ^ esum a.1)
    have e : ∀ t : Fin 4 → ℝ, (∏ k, nw (ce (m k)) (t k)) *
        ((a :: Q).map fun a => (a.2 : ℝ) * 2 ^ esum a.1 * mq a.1 (fun k => sv (ce (m k)) (t k))).sum =
        (a.2 : ℝ) * 2 ^ esum a.1 * ((∏ k, nw (ce (m k)) (t k)) * mq a.1 (fun k => sv (ce (m k)) (t k))) +
        (∏ k, nw (ce (m k)) (t k)) *
          (Q.map fun a => (a.2 : ℝ) * 2 ^ esum a.1 * mq a.1 (fun k => sv (ce (m k)) (t k))).sum := by
      intro t; simp only [List.map_cons, List.sum_cons]; ring
    refine ⟨?_, ?_⟩
    · simp_rw [e]; exact ha.add ih1
    · rw [Dop]
      simp_rw [e]
      rw [integral_add ha ih1, integral_const_mul]
      simp only [List.map_cons, List.sum_cons]
      rw [← ih2]
      rfl

def eP (m : Fin 4 → ℕ) (E : Ex4) : Fin 4 → ℕ :=
  ![ceN (m 0) E.1, ceN (m 1) E.2.1, ceN (m 2) E.2.2.1, ceN (m 3) E.2.2.2]

def cfR (m E : ℕ) : ℝ :=
  if m = 0 then (if E = 0 then 1 else 0) else ((2 * m - 1 + E).factorial : ℝ) / ((2 * m - 1).factorial : ℝ)

theorem ceN_zero (E : ℕ) : ceN 0 E = 0 := rfl

theorem ceN_succ (n E : ℕ) : ceN (n + 1) E = 2 * (n + 1) + E := rfl

theorem cell_id (m E : ℕ) (t : ℝ) :
    nw (ce m) t * sv (ce m) t ^ E = cfR m E * nw (ceN m E) t ∧ sv (ce m) t = sv (ceN m E) t := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    have hc : ce 0 = 0 := rfl
    rw [hc, ceN_zero]
    refine ⟨?_, rfl⟩
    simp only [sv, cfR, if_true]
    rcases Nat.eq_zero_or_pos E with hE | hE
    · subst hE; simp
    · simp [hE.ne', zero_pow hE.ne']
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have h1 : ce (n + 1) = (2 * n + 1) + 1 := by simp [ce]; ring
    have h2 : ceN (n + 1) E = (2 * n + 1 + E) + 1 := by rw [ceN_succ]; ring
    rw [h1, h2, sv_of_ne (Nat.succ_ne_zero _), sv_of_ne (Nat.succ_ne_zero _)]
    refine ⟨?_, rfl⟩
    simp only [nw, cfR, Nat.succ_ne_zero, if_false]
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    have a1 : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
    have a2 : ((2 * n + 1 + E).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

theorem Dop_mono (m : Fin 4 → ℕ) (E : Ex4) :
    Dop m (mq E) = cfR (m 0) E.1 * cfR (m 1) E.2.1 * cfR (m 2) E.2.2.1 * cfR (m 3) E.2.2.2 * MQ (1 / 2) (eP m E) := by
  rw [Dop, MQ, ← integral_const_mul]
  congr 1
  funext t
  obtain ⟨a0, b0⟩ := cell_id (m 0) E.1 (t 0)
  obtain ⟨a1, b1⟩ := cell_id (m 1) E.2.1 (t 1)
  obtain ⟨a2, b2⟩ := cell_id (m 2) E.2.2.1 (t 2)
  obtain ⟨a3, b3⟩ := cell_id (m 3) E.2.2.2 (t 3)
  have hs : (fun k => sv (ce (m k)) (t k)) = fun k => sv (eP m E k) (t k) := by
    funext k
    fin_cases k
    · exact b0
    · exact b1
    · exact b2
    · exact b3
  have e0 : eP m E 0 = ceN (m 0) E.1 := rfl
  have e1 : eP m E 1 = ceN (m 1) E.2.1 := rfl
  have e2 : eP m E 2 = ceN (m 2) E.2.2.1 := rfl
  have e3 : eP m E 3 = ceN (m 3) E.2.2.2 := rfl
  simp only [mq]
  rw [hs, Fin.prod_univ_four, Fin.prod_univ_four, e0, e1, e2, e3]
  set X := chi (1 / 2) (fun k => sv (eP m E k) (t k))
  calc _ = (nw (ce (m 0)) (t 0) * sv (ce (m 0)) (t 0) ^ E.1) * (nw (ce (m 1)) (t 1) * sv (ce (m 1)) (t 1) ^ E.2.1) *
        (nw (ce (m 2)) (t 2) * sv (ce (m 2)) (t 2) ^ E.2.2.1) *
        (nw (ce (m 3)) (t 3) * sv (ce (m 3)) (t 3) ^ E.2.2.2) * X := by ring
    _ = _ := by rw [a0, a1, a2, a3]; ring

theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem imul (a b : ℤ) : Int.mul a b = a * b := rfl
theorem iadd (a b : ℤ) : Int.add a b = a + b := rfl
theorem beq_zero (E : ℕ) : Nat.beq E 0 = decide (E = 0) := by cases E <;> rfl

def FTok (FT : ℕ) : Prop := ∀ m, m ≤ 18 → fct FT m = m.factorial

theorem cbN_eq {FT : ℕ} (h : FTok FT) {n k : ℕ} (hn : n ≤ 18) (hk : k ≤ 18) : cbN FT n k = n.choose k := by
  unfold cbN
  simp only [nsub, ndiv, nmul]
  rcases le_or_gt k n with hkn | hkn
  · rw [show Nat.ble k n = true from Nat.ble_eq.mpr hkn, cond_true, h n hn, h k hk, h (n - k) (by omega),
      Nat.choose_eq_factorial_div_factorial hkn]
  · have hb : Nat.ble k n = false := by
      cases h' : Nat.ble k n
      · rfl
      · exact absurd (Nat.ble_eq.mp h') (by omega)
    rw [hb, cond_false, Nat.choose_eq_zero_of_lt hkn]

theorem cfN_eq {FT : ℕ} (h : FTok FT) (m E : ℕ) (hb : 2 * m + E ≤ 19) : (cfN FT m E : ℝ) = cfR m E := by
  unfold cfN cfR
  simp only [nsub, ndiv, nmul, nadd, beq_zero]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    by_cases hE : E = 0 <;> simp [hE]
  · simp only [hm.ne', decide_false, cond_false, if_false]
    rw [h _ (by omega), h _ (by omega)]
    rw [Nat.cast_div (Nat.factorial_dvd_factorial (by omega)) (by positivity)]

def toF (m : Ex4) : Fin 4 → ℕ := ![m.1, m.2.1, m.2.2.1, m.2.2.2]

theorem ceN_le (m E : ℕ) : ceN m E ≤ 2 * m + E := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp [ceN_zero]
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [ceN_succ]

theorem monoV_eq {FT : ℕ} (hFT : FTok FT) (m : Ex4) (a : Mono4) {r : ℕ}
    (hr : m.1 + m.2.1 + m.2.2.1 + m.2.2.2 = r) (hb : 2 * r + esum a.1 ≤ 18) :
    (a.2 : ℝ) * 2 ^ esum a.1 * Dop (toF m) (mq a.1) = (monoV FT m a : ℝ) / (4 ^ r * (Nat.factorial 18 : ℝ)) := by
  obtain ⟨m0, m1, m2, m3⟩ := m
  obtain ⟨⟨E0, E1, E2, E3⟩, c⟩ := a
  simp only at hr hb ⊢
  simp only [esum, nadd] at hb ⊢
  have l0 := ceN_le m0 E0; have l1 := ceN_le m1 E1; have l2 := ceN_le m2 E2; have l3 := ceN_le m3 E3
  have q0 : (cfN FT m0 E0 : ℝ) = cfR m0 E0 := cfN_eq hFT m0 E0 (by omega)
  have q1 : (cfN FT m1 E1 : ℝ) = cfR m1 E1 := cfN_eq hFT m1 E1 (by omega)
  have q2 : (cfN FT m2 E2 : ℝ) = cfR m2 E2 := cfN_eq hFT m2 E2 (by omega)
  have q3 : (cfN FT m3 E3 : ℝ) = cfR m3 E3 := cfN_eq hFT m3 E3 (by omega)
  have hn : ceN m0 E0 + ceN m1 E1 + (ceN m2 E2 + ceN m3 E3) ≤ 18 := by omega
  have c1 : cbN FT (ceN m2 E2 + ceN m3 E3) (ceN m2 E2) = (ceN m2 E2 + ceN m3 E3).choose (ceN m2 E2) :=
    cbN_eq hFT (by omega) (by omega)
  have c2 : cbN FT (ceN m0 E0 + ceN m1 E1) (ceN m0 E0) = (ceN m0 E0 + ceN m1 E1).choose (ceN m0 E0) :=
    cbN_eq hFT (by omega) (by omega)
  have f18 : fct FT 18 / fct FT (ceN m0 E0 + ceN m1 E1 + (ceN m2 E2 + ceN m3 E3)) =
      Nat.factorial 18 / (ceN m0 E0 + ceN m1 E1 + (ceN m2 E2 + ceN m3 E3)).factorial := by
    rw [hFT 18 le_rfl, hFT _ hn]
  have hd : (((Nat.factorial 18 / (ceN m0 E0 + ceN m1 E1 + (ceN m2 E2 + ceN m3 E3)).factorial : ℕ)) : ℝ) =
      (Nat.factorial 18 : ℝ) / ((ceN m0 E0 + ceN m1 E1 + (ceN m2 E2 + ceN m3 E3)).factorial : ℝ) :=
    Nat.cast_div (Nat.factorial_dvd_factorial hn) (by positivity)
  rw [Dop_mono, MQ_eq _ (by norm_num)]
  simp only [toF, eP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [monoV, nmul, nadd, ndiv, imul, Int.ofNat_eq_natCast]
  rw [c1, c2, f18]
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  rw [q0, q1, q2, q3, hd]
  set e0 := ceN m0 E0; set e1 := ceN m1 E1; set e2 := ceN m2 E2; set e3 := ceN m3 E3

  by_cases g : (m0 ≠ 0 ∨ E0 = 0) ∧ (m1 ≠ 0 ∨ E1 = 0) ∧ (m2 ≠ 0 ∨ E2 = 0) ∧ (m3 ≠ 0 ∨ E3 = 0)
  · have hc : ∀ (mm EE : ℕ), (mm ≠ 0 ∨ EE = 0) → ceN mm EE = 2 * mm + EE := by
      intro mm EE h
      rcases Nat.eq_zero_or_pos mm with hm | hm
      · subst hm; rcases h with h | h
        · exact absurd rfl h
        · subst h; rfl
      · obtain ⟨n, rfl⟩ : ∃ n, mm = n + 1 := ⟨mm - 1, by omega⟩
        rw [ceN_succ]
    obtain ⟨g0, g1, g2, g3⟩ := g
    have hs : e0 + e1 + e2 + e3 = 2 * r + (E0 + E1 + (E2 + E3)) := by
      rw [show e0 = 2 * m0 + E0 from hc _ _ g0, show e1 = 2 * m1 + E1 from hc _ _ g1,
        show e2 = 2 * m2 + E2 from hc _ _ g2, show e3 = 2 * m3 + E3 from hc _ _ g3]
      omega
    rw [show e0 + e1 + (e2 + e3) = e0 + e1 + e2 + e3 by ring, hs, pow_add (1 / 2 : ℝ), pow_mul]
    have h18 : (Nat.factorial 18 : ℝ) ≠ 0 := by positivity
    have hf : ((2 * r + (E0 + E1 + (E2 + E3))).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (E0 + E1 + (E2 + E3)) * (1 / 2) ^ (E0 + E1 + (E2 + E3)) = 1 := by
      rw [← mul_pow]; norm_num
    have h4 : ((1 / 2 : ℝ) ^ 2) ^ r = 1 / 4 ^ r := by
      rw [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num, div_pow, one_pow]
    rw [h4]
    calc _ = (c : ℝ) * (2 ^ (E0 + E1 + (E2 + E3)) * (1 / 2) ^ (E0 + E1 + (E2 + E3))) *
          (cfR m0 E0 * cfR m1 E1 * cfR m2 E2 * cfR m3 E3 * (((e2 + e3).choose e2 : ℕ) : ℝ) *
            (((e0 + e1).choose e0 : ℕ) : ℝ) / 4 ^ r / ((2 * r + (E0 + E1 + (E2 + E3))).factorial : ℝ)) := by ring
      _ = _ := by rw [h2]; field_simp
  · have z : cfR m0 E0 * cfR m1 E1 * cfR m2 E2 * cfR m3 E3 = 0 := by
      have hz : ∀ (mm EE : ℕ), ¬ (mm ≠ 0 ∨ EE = 0) → cfR mm EE = 0 := by
        intro mm EE h
        push Not at h
        simp [cfR, h.1, h.2]
      simp only [not_and_or] at g
      rcases g with g | g | g | g
      · rw [hz _ _ g]; ring
      · rw [hz _ _ g]; ring
      · rw [hz _ _ g]; ring
      · rw [hz _ _ g]; ring
    have z' : cfR m0 E0 * cfR m1 E1 * (cfR m2 E2 * cfR m3 E3) = 0 := by rw [← z]; ring
    rw [z']
    simp only [zero_mul, mul_zero, zero_div]
    rw [show cfR m0 E0 * cfR m1 E1 * cfR m2 E2 * cfR m3 E3 = 0 from z]
    ring

theorem qOK_iff (r : ℕ) (Q : List Mono4) : qOK r Q = true ↔ ∀ a ∈ Q, 2 * r + esum a.1 ≤ 18 := by
  induction Q with
  | nil => simp [qOK]
  | cons a Q ih =>
    show (Nat.ble (Nat.add (Nat.mul 2 r) (esum a.1)) 18 && qOK r Q) = true ↔ _
    rw [Bool.and_eq_true, ih, nadd, nmul, Nat.ble_eq]
    simp

theorem sumV_eq {FT : ℕ} (hFT : FTok FT) (m : Ex4) {r : ℕ} (hr : m.1 + m.2.1 + m.2.2.1 + m.2.2.2 = r)
    (Q : List Mono4) (hQ : qOK r Q = true) :
    (Q.map fun a => (a.2 : ℝ) * 2 ^ esum a.1 * Dop (toF m) (mq a.1)).sum =
      (sumV FT m Q : ℝ) / (4 ^ r * (Nat.factorial 18 : ℝ)) := by
  rw [qOK_iff] at hQ
  induction Q with
  | nil => simp [sumV]
  | cons a Q ih =>
    rw [List.map_cons, List.sum_cons, ih (fun b hb => hQ b (List.mem_cons_of_mem _ hb)),
      monoV_eq hFT m a hr (hQ a List.mem_cons_self)]
    show _ = ((Int.add (monoV FT m a) (sumV FT m Q) : ℤ) : ℝ) / _
    rw [iadd]
    push_cast
    ring

theorem Dop_const_mul {K : ℕ} (m : Fin K → ℕ) (c : ℝ) (Φ : (Fin K → ℝ) → ℝ) :
    Dop m (fun s => c * Φ s) = c * Dop m Φ := by
  unfold Dop
  rw [← integral_const_mul]
  congr 1; funext t; ring

theorem Dop_Phi {FT : ℕ} (hFT : FTok FT) (m : Ex4) {r : ℕ} (hr : m.1 + m.2.1 + m.2.2.1 + m.2.2.2 = r)
    (L1 L2 L3 L4 : LD) (hQ : qOK r (qpoly L1.2.1 L2.2.1 L3.2.1 L4.2.1) = true) :
    Dop (toF m) (Phi (fLD L1) (fLD L2) (fLD L3) (fLD L4)) =
      (sumV FT m (qpoly L1.2.1 L2.2.1 L3.2.1 L4.2.1) : ℝ) /
        (4 ^ r * (Nat.factorial 18 : ℝ) * ((L1.2.2 : ℝ) * L2.2.2 * L3.2.2 * L4.2.2)) := by
  set Q := qpoly L1.2.1 L2.2.1 L3.2.1 L4.2.1
  set D : ℝ := (L1.2.2 : ℝ) * L2.2.2 * L3.2.2 * L4.2.2
  have h1 : Phi (fLD L1) (fLD L2) (fLD L3) (fLD L4) =
      fun s => D⁻¹ * (Q.map fun a => (a.2 : ℝ) * 2 ^ esum a.1 * mq a.1 s).sum := by
    funext s
    rw [Phi_fLD, ← chi_pev]
    ring
  rw [h1, Dop_const_mul, (Dop_list (toF m) Q).2, sumV_eq hFT m hr Q hQ]
  ring

theorem nrec_sum (n : ℕ) (g : ℕ → ℤ) :
    (Nat.rec (motive := fun _ => ℤ) 0 (fun j ih => Int.add ih (g j)) n : ℤ) = ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem diag_sound {FT : ℕ} (hFT : FTok FT) (W1 W2 V1 V2 : LD) {r : ℕ} (hr : W1.1 + W2.1 = r)
    (hr' : V1.1 + V2.1 = r) (hok : (diagR FT W1 W2 V1 V2).2.2 = true) :
    ∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) * ((sk W1.1 (fLD W1) * sk W2.1 (fLD W2)).f r u *
      (sk V1.1 (fLD V1) * sk V2.1 (fLD V2)).f r u) =
      (r.factorial : ℝ) * ((diagR FT W1 W2 V1 V2).1 : ℝ) / ((diagR FT W1 W2 V1 V2).2.1 : ℝ) := by
  set Q := qpoly W1.2.1 W2.2.1 V1.2.1 V2.2.1 with hQdef
  have hok' : Nat.ble (W1.1 + W2.1) 9 = true ∧ qOK (W1.1 + W2.1) Q = true := by
    simpa [diagR, diagQ, nadd, Bool.and_eq_true] using hok
  have hr9 : r ≤ 9 := by rw [← hr]; exact Nat.ble_eq.mp hok'.1
  have hqok : qOK r Q = true := by rw [← hr]; exact hok'.2
  rw [diag_int (fLD_N1 W1) (fLD_N1 W2) (fLD_N1 V1) (fLD_N1 V2) hr hr']
  set D : ℝ := (W1.2.2 : ℝ) * W2.2.2 * V1.2.2 * V2.2.2
  have hterm : ∀ j ∈ Finset.range (W1.1 + 1),
      (if j ≤ V1.1 then (((W1.1.choose j * W2.1.choose (V1.1 - j) : ℕ)) : ℝ) else 0) *
        Dop (mj W1.1 W2.1 V1.1 j) (Phi (fLD W1) (fLD W2) (fLD V1) (fLD V2)) =
      (((if j ≤ V1.1 then (((cbN FT W1.1 j * cbN FT W2.1 (V1.1 - j) : ℕ) : ℤ) * sumV FT (mjN W1.1 W2.1 V1.1 j) Q)
        else 0 : ℤ)) : ℝ) / (4 ^ r * (Nat.factorial 18 : ℝ) * D) := by
    intro j hj
    rw [Finset.mem_range] at hj
    split_ifs with hj3
    · have c1 : cbN FT W1.1 j = W1.1.choose j := cbN_eq hFT (by omega) (by omega)
      have c2 : cbN FT W2.1 (V1.1 - j) = W2.1.choose (V1.1 - j) := cbN_eq hFT (by omega) (by omega)
      rw [c1, c2]
      by_cases hz : W2.1.choose (V1.1 - j) = 0
      · simp [hz]
      · have hle : V1.1 - j ≤ W2.1 := by
          by_contra h; exact hz (Nat.choose_eq_zero_of_lt (by omega))
        have hm : (mjN W1.1 W2.1 V1.1 j).1 + (mjN W1.1 W2.1 V1.1 j).2.1 + (mjN W1.1 W2.1 V1.1 j).2.2.1 +
            (mjN W1.1 W2.1 V1.1 j).2.2.2 = r := by
          simp only [mjN, nsub, nadd]; omega
        have e : mj W1.1 W2.1 V1.1 j = toF (mjN W1.1 W2.1 V1.1 j) := rfl
        rw [e, Dop_Phi hFT _ hm W1 W2 V1 V2 hqok]
        push_cast
        ring
    · simp
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j hj => by rw [hterm j hj], ← Finset.mul_sum,
    ← Finset.sum_div]
  rw [← Int.cast_sum]

  have hev : (diagR FT W1 W2 V1 V2).1 = ∑ j ∈ Finset.range (W1.1 + 1),
      (if j ≤ V1.1 then (((cbN FT W1.1 j * cbN FT W2.1 (V1.1 - j) : ℕ) : ℤ) * sumV FT (mjN W1.1 W2.1 V1.1 j) Q)
        else 0) := by
    show evalJ FT W1.1 W2.1 V1.1 Q = _
    unfold evalJ
    refine (nrec_sum (W1.1 + 1) _).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ≤ V1.1
    · simp [hj, Nat.ble_eq.mpr hj, imul, nmul, nsub]
    · have : Nat.ble j V1.1 = false := by
        cases h' : Nat.ble j V1.1
        · rfl
        · exact absurd (Nat.ble_eq.mp h') hj
      simp [hj, this]
  have hden : ((diagR FT W1 W2 V1 V2).2.1 : ℝ) =
      (W1.1.factorial : ℝ) * W2.1.factorial * (4 ^ r * (Nat.factorial 18 : ℝ)) * D := by
    show ((Nat.mul (Nat.mul (Nat.mul (fct FT W1.1) (fct FT W2.1)) (Nat.mul (Nat.pow 4 (Nat.add W1.1 W2.1))
      (fct FT 18))) (Nat.mul (Nat.mul W1.2.2 W2.2.2) (Nat.mul V1.2.2 V2.2.2)) : ℕ) : ℝ) = _
    simp only [nmul, nadd]
    rw [hFT _ (by omega), hFT _ (by omega), hFT 18 le_rfl, show Nat.pow 4 (W1.1 + W2.1) = 4 ^ r by rw [hr]; rfl]
    push_cast
    simp only [D]
    ring
  rw [hev, hden]
  have hc : ((r.choose W1.1 : ℕ) : ℝ) = (r.factorial : ℝ) / ((W1.1.factorial : ℝ) * W2.1.factorial) := by
    rw [← hr, choose_real']
  rw [hc]
  ring

end Distinct67.WPF.MAA
end
end Src_Distinct67_WPF_MomAASPoly

section Src_Distinct67_WPF_MomAASLet

open MeasureTheory

noncomputable section

namespace Distinct67.WPF.MAA

open Distinct67.WPF.Raw

def KEq (K L : Kern) : Prop := ∀ r (u : Fin r → ℝ), (∀ i, 0 < u i) → K.f r u = L.f r u

theorem KEq.mul {K K' L L' : Kern} (h1 : KEq K K') (h2 : KEq L L') : KEq (K * L) (K' * L') := by
  intro r u hu
  rw [Kern.mul_f, Kern.mul_f]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [h1 S.card (Kern.restrict u S) (fun i => hu _), h2 Sᶜ.card (Kern.restrict u Sᶜ) (fun i => hu _)]

theorem KEq.single {d : ℕ} {F G : (Fin d → ℝ) → ℝ} (h : ∀ v, (∀ i, 0 < v i) → F v = G v) :
    KEq (Kern.single d F) (Kern.single d G) := by
  intro r u hu
  unfold Kern.single
  simp only
  split_ifs with hr
  · exact h _ fun i => hu _
  · rfl

theorem KEq.refl (K : Kern) : KEq K K := fun _ _ _ => rfl

theorem setIntegral_KEq {r : ℕ} {A A' C C' : Kern} (hA : KEq A A') (hC : KEq C C') :
    ∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) * (A.f r u * C.f r u) =
      ∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) * (A'.f r u * C'.f r u) := by
  refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
  by_cases hpos : ∀ i, 0 < u i
  · rw [hA _ _ hpos, hC _ _ hpos]
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have : u i = 0 := le_antisymm hi (hu i)
    simp [Finset.prod_eq_zero (Finset.mem_univ i) this]

theorem setIntegral_KEq_succ {r : ℕ} {A A' C C' : Kern} (hA : KEq A A') (hC : KEq C C') :
    ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), (∏ i, w i) * (A.f (r + 1) w * C.f r (Fin.init w)) =
      ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), (∏ i, w i) * (A'.f (r + 1) w * C'.f r (Fin.init w)) := by
  refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
  by_cases hpos : ∀ i, 0 < u i
  · rw [hA _ _ hpos, hC r (Fin.init u) (fun i => hpos _)]
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have : u i = 0 := le_antisymm hi (hu i)
    simp [Finset.prod_eq_zero (Finset.mem_univ i) this]

def skL (L : LD) : Kern := sk L.1 (fLD L)

theorem one_KEq : KEq 1 (skL (lgetLD lets 0)) := by
  rw [show lgetLD lets 0 = (0, [1], 1) from rfl]
  intro r u _
  rw [Kern.one_f]
  show _ = (if h : r = 0 then _ else 0)
  split_ifs with hr
  · subst hr; simp [fLD, hev]
  · rfl

theorem onHalf_pos {σ : ℝ → ℝ} {x : ℝ} (hx : 0 < x) : onHalf σ x = if x ≤ 1 / 2 then σ x else 0 := by
  unfold onHalf; simp [hx]

theorem onSimplex_pos {d : ℕ} {K : (Fin d → ℝ) → ℝ} {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    onSimplex K v = if ∑ i, v i ≤ 1 / 2 then K v else 0 := by
  unfold onSimplex
  have : ∀ i, 0 ≤ v i := fun i => (hv i).le
  simp [this]

theorem letter_KEq (l : ℕ) (hl : l < 8) : KEq (letterOf l).kern (skL (lgetLD lets (l + 1))) := by
  interval_cases l
  · rw [show letterOf 0 = letterY from rfl, show lgetLD lets (0 + 1) = (1, [1], 1) from rfl]
    simp only [letterY, Letter.kern, skL, sk]
    refine KEq.single fun v hv => ?_
    rw [onHalf_pos (hv 0)]
    simp [fLD, hev]
  · rw [show letterOf 1 = letterX from rfl, show lgetLD lets (1 + 1) = (1, [0, 1], 2) from rfl]
    simp only [letterX, Letter.kern, skL, sk]
    refine KEq.single fun v hv => ?_
    rw [onHalf_pos (hv 0)]
    dsimp only [fLD]
    simp only [hev_cons, hev_nil, Fin.sum_univ_one]
    split_ifs <;> push_cast <;> ring
  · rw [show letterOf 2 = letterP from rfl, show lgetLD lets (2 + 1) = (1, [3, 1, -1], 3) from rfl]
    simp only [letterP, Letter.kern, skL, sk]
    refine KEq.single fun v hv => ?_
    rw [onHalf_pos (hv 0)]
    dsimp only [fLD]
    simp only [hev_cons, hev_nil, Fin.sum_univ_one]
    split_ifs <;> push_cast <;> ring
  · rw [show letterOf 3 = letterK from rfl, show lgetLD lets (3 + 1) = (1, [0, 0, 0, 1], 8) from rfl]
    simp only [letterK, Letter.kern, skL, sk]
    refine KEq.single fun v hv => ?_
    rw [onHalf_pos (hv 0)]
    dsimp only [fLD]
    simp only [hev_cons, hev_nil, Fin.sum_univ_one]
    split_ifs <;> push_cast <;> ring
  · rw [show letterOf 4 = letterS from rfl, show lgetLD lets (4 + 1) = (2, [1], 1) from rfl]
    simp only [letterS, Letter.kern, skL, sk]
    refine KEq.single fun v hv => ?_
    rw [onSimplex_pos hv]
    simp [fLD, hev]
  · rw [show letterOf 5 = letterT from rfl, show lgetLD lets (5 + 1) = (3, [1], 1) from rfl]
    simp only [letterT, Letter.kern, skL, sk]
    refine KEq.single fun v hv => ?_
    rw [onSimplex_pos hv]
    simp [fLD, hev]
  · rw [show letterOf 6 = letterV from rfl, show lgetLD lets (6 + 1) = (2, [0, 1], 4) from rfl]
    simp only [letterV, Letter.kern, skL, sk]
    refine KEq.single fun v hv => ?_
    rw [onSimplex_pos hv]
    dsimp only [fLD]
    simp only [hev_cons, hev_nil, Fin.sum_univ_two]
    split_ifs <;> push_cast <;> ring
  · rw [show letterOf 7 = letterA from rfl, show lgetLD lets (7 + 1) = (3, [0, 1], 6) from rfl]
    simp only [letterA, Letter.kern, skL, sk]
    refine KEq.single fun v hv => ?_
    rw [onSimplex_pos hv]
    dsimp only [fLD]
    simp only [hev_cons, hev_nil, Fin.sum_univ_three]
    split_ifs <;> push_cast <;> ring

theorem ldeg_eq (l : ℕ) (hl : l < 8) : ldeg l = (lgetLD lets (l + 1)).1 := by
  interval_cases l <;> rfl

theorem word_KEq (w : List ℕ) (p : ℕ × ℕ) (hw : wordIdx w = some p) :
    KEq (wkern w) (skL (lgetLD lets p.1) * skL (lgetLD lets p.2)) ∧
      wdeg w = (lgetLD lets p.1).1 + (lgetLD lets p.2).1 := by
  match w, hw with
  | [a], hw =>
    simp only [wordIdx] at hw
    split_ifs at hw with ha
    cases hw
    refine ⟨?_, ?_⟩
    · rw [wkern_cons, wkern_nil, mul_comm]
      exact KEq.mul one_KEq (letter_KEq a ha)
    · simp only [wdeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ldeg_eq a ha]
      rw [show lgetLD lets 0 = (0, [1], 1) from rfl]
      simp
  | [a, b], hw =>
    simp only [wordIdx] at hw
    split_ifs at hw with hab
    cases hw
    refine ⟨?_, ?_⟩
    · rw [wkern_cons, wkern_cons, wkern_nil, mul_one]
      exact KEq.mul (letter_KEq a hab.1) (letter_KEq b hab.2)
    · simp only [wdeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ldeg_eq a hab.1,
        ldeg_eq b hab.2]

theorem Hmono (k : ℕ) {R θ : ℝ} (_hR : 0 ≤ R) (hRθ : R ≤ θ) :
    ∫ v in Set.Ici (0 : ℝ), v * (R + v) ^ k * ind (v ≤ θ - R) =
      θ ^ (k + 2) / (k + 2) - R * θ ^ (k + 1) / (k + 1) + R ^ (k + 2) / ((k + 1) * (k + 2)) := by
  rw [int_ind_le _ (by linarith)]
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (θ - R), HasDerivAt
      (fun v => (R + v) ^ (k + 2) / (k + 2) - R * (R + v) ^ (k + 1) / (k + 1)) (x * (R + x) ^ k) x := by
    intro x _
    have h1 : HasDerivAt (fun v : ℝ => R + v) 1 x := (hasDerivAt_id x).const_add R
    have h2 : HasDerivAt (fun v => (R + v) ^ (k + 2) / (k + 2) - R * (R + v) ^ (k + 1) / (k + 1))
        (((k + 2 : ℕ) : ℝ) * (R + x) ^ (k + 1) * 1 / (k + 2) - R * (((k + 1 : ℕ) : ℝ) * (R + x) ^ k * 1) / (k + 1))
        x :=
      ((h1.pow (k + 2)).div_const _).sub (((h1.pow (k + 1)).const_mul R).div_const _)
    convert h2 using 1
    have a1 : (k : ℝ) + 2 ≠ 0 := by positivity
    have a2 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have a1 : (k : ℝ) + 2 ≠ 0 := by positivity
  have a2 : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [add_zero, add_sub_cancel]
  have e : R * R ^ (k + 1) = R ^ (k + 2) := by ring
  rw [e]
  have h3 : R ^ (k + 2) / ((k : ℝ) + 1) - R ^ (k + 2) / ((k : ℝ) + 2) =
      R ^ (k + 2) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    rw [div_sub_div _ _ a2 a1]; congr 1; ring
  linarith

theorem hev_sum (cs : List ℤ) (x : ℝ) : hev cs x = ∑ k ∈ Finset.range cs.length, (cs.getD k 0 : ℝ) * x ^ k := by
  induction cs with
  | nil => simp [hev_nil]
  | cons c cs ih =>
    rw [hev_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

theorem int_mono (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun v => v * (R + v) ^ k * ind (v ≤ 1 / 2 - R)) (Set.Ici 0) := by
  refine integrableOn_Ici_1d ((by fun_prop : Measurable fun v : ℝ => v * (R + v) ^ k).mul
    (measurable_ind_le measurable_id measurable_const)) (C := 1) (R := 1 / 2) (fun v hv => ?_) (fun v hv hne => ?_)
  · by_cases h : v ≤ 1 / 2 - R
    · simp only [ind, h, if_true, mul_one]
      rw [abs_mul, abs_pow, abs_of_nonneg hv, abs_of_nonneg (by linarith : 0 ≤ R + v)]
      calc v * (R + v) ^ k ≤ 1 * 1 ^ k :=
            mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) k) (by positivity) zero_le_one
        _ = 1 := by simp
    · rw [ind, if_neg h]; simp
  · by_contra h
    push Not at h
    have : ¬ v ≤ 1 / 2 - R := by linarith
    exact hne (by rw [ind, if_neg this, mul_zero])

def Hv (k : ℕ) (R : ℝ) : ℝ :=
  (1 / 2) ^ (k + 2) / (k + 2) - R * (1 / 2) ^ (k + 1) / (k + 1) + R ^ (k + 2) / ((k + 1) * (k + 2))

theorem Hf_fLD (L : LD) {R : ℝ} (hR : 0 ≤ R) (hR2 : R ≤ 1 / 2) :
    Hf (fLD L) R = (∑ k ∈ Finset.range L.2.1.length, (L.2.1.getD k 0 : ℝ) * 2 ^ k * Hv k R) / L.2.2 := by
  unfold Hf
  have hpt : ∀ v : ℝ, v * fLD L (R + v) = ∑ k ∈ Finset.range L.2.1.length,
      ((L.2.1.getD k 0 : ℝ) * 2 ^ k / L.2.2) * (v * (R + v) ^ k * ind (v ≤ 1 / 2 - R)) := by
    intro v
    rw [fLD_eq, hev_sum, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ind (R + v ≤ 1 / 2) = ind (v ≤ 1 / 2 - R) := by
      unfold ind; by_cases h : v ≤ 1 / 2 - R
      · rw [if_pos h, if_pos (by linarith)]
      · rw [if_neg h, if_neg (by intro h'; exact h (by linarith))]
    rw [this, mul_pow]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ => (int_mono k hR).const_mul _]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, Hmono k hR hR2, Hv]
  ring

theorem Hf_zero_of_gt (L : LD) {R : ℝ} (hR : 1 / 2 < R) : Hf (fLD L) R = 0 := by
  unfold Hf
  refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
  simp only [Set.mem_Ici] at hv
  have : ¬ R + v ≤ 1 / 2 := by linarith
  rw [fLD, if_neg this, mul_zero]

theorem fLD_zero_of_gt (L : LD) {R : ℝ} (hR : 1 / 2 < R) : fLD L R = 0 := by
  rw [fLD, if_neg (by linarith)]

theorem flat_ok (k : ℕ) (hk : k ≤ 8) (hd : (lgetLD lets k).1 ≠ 0) :
    (lgetLD flats k).1 = (lgetLD lets k).1 - 1 ∧ (lgetLD flats k).2.2 ≠ 0 ∧
      ∀ y, 0 ≤ y → ((lgetLD lets k).1 - 1 = 0 → y = 0) → fLD (lgetLD flats k) y = Hf (fLD (lgetLD lets k)) y := by
  interval_cases k
  · exact absurd rfl hd
  · rw [show lgetLD lets 1 = (1, [1], 1) from rfl, show lgetLD flats 1 = (0, [1], 8) from rfl]
    refine ⟨rfl, by norm_num, fun y _ h0 => ?_⟩
    rw [h0 rfl, Hf_fLD _ le_rfl (by norm_num)]
    simp [fLD, hev_cons, hev_nil, Hv, Finset.sum_range_succ]
    norm_num
  · rw [show lgetLD lets 2 = (1, [0, 1], 2) from rfl, show lgetLD flats 2 = (0, [1], 24) from rfl]
    refine ⟨rfl, by norm_num, fun y _ h0 => ?_⟩
    rw [h0 rfl, Hf_fLD _ le_rfl (by norm_num)]
    simp [fLD, hev_cons, hev_nil, Hv, Finset.sum_range_succ]
    norm_num
  · rw [show lgetLD lets 3 = (1, [3, 1, -1], 3) from rfl, show lgetLD flats 3 = (0, [19], 144) from rfl]
    refine ⟨rfl, by norm_num, fun y _ h0 => ?_⟩
    rw [h0 rfl, Hf_fLD _ le_rfl (by norm_num)]
    simp [fLD, hev_cons, hev_nil, Hv, Finset.sum_range_succ]
    norm_num
  · rw [show lgetLD lets 4 = (1, [0, 0, 0, 1], 8) from rfl, show lgetLD flats 4 = (0, [1], 160) from rfl]
    refine ⟨rfl, by norm_num, fun y _ h0 => ?_⟩
    rw [h0 rfl, Hf_fLD _ le_rfl (by norm_num)]
    simp [fLD, hev_cons, hev_nil, Hv, Finset.sum_range_succ]
    norm_num
  · rw [show lgetLD lets 5 = (2, [1], 1) from rfl, show lgetLD flats 5 = (1, [1, -2, 1], 8) from rfl]
    refine ⟨rfl, by norm_num, fun y hy _ => ?_⟩
    rcases le_or_gt y (1 / 2) with h | h
    · rw [Hf_fLD _ hy h]
      simp only [fLD, if_pos h]
      simp [hev_cons, hev_nil, Hv, Finset.sum_range_succ]
      ring
    · rw [Hf_zero_of_gt _ h, fLD_zero_of_gt _ h]
  · rw [show lgetLD lets 6 = (3, [1], 1) from rfl, show lgetLD flats 6 = (2, [1, -2, 1], 8) from rfl]
    refine ⟨rfl, by norm_num, fun y hy _ => ?_⟩
    rcases le_or_gt y (1 / 2) with h | h
    · rw [Hf_fLD _ hy h]
      simp only [fLD, if_pos h]
      simp [hev_cons, hev_nil, Hv, Finset.sum_range_succ]
      ring
    · rw [Hf_zero_of_gt _ h, fLD_zero_of_gt _ h]
  · rw [show lgetLD lets 7 = (2, [0, 1], 4) from rfl, show lgetLD flats 7 = (1, [2, -3, 0, 1], 96) from rfl]
    refine ⟨rfl, by norm_num, fun y hy _ => ?_⟩
    rcases le_or_gt y (1 / 2) with h | h
    · rw [Hf_fLD _ hy h]
      simp only [fLD, if_pos h]
      simp [hev_cons, hev_nil, Hv, Finset.sum_range_succ]
      ring
    · rw [Hf_zero_of_gt _ h, fLD_zero_of_gt _ h]
  · rw [show lgetLD lets 8 = (3, [0, 1], 6) from rfl, show lgetLD flats 8 = (2, [2, -3, 0, 1], 144) from rfl]
    refine ⟨rfl, by norm_num, fun y hy _ => ?_⟩
    rcases le_or_gt y (1 / 2) with h | h
    · rw [Hf_fLD _ hy h]
      simp only [fLD, if_pos h]
      simp [hev_cons, hev_nil, Hv, Finset.sum_range_succ]
      ring
    · rw [Hf_zero_of_gt _ h, fLD_zero_of_gt _ h]

theorem lets_den (k : ℕ) (hk : k ≤ 8) : (lgetLD lets k).2.2 ≠ 0 := by
  interval_cases k <;> simp [show lgetLD lets 0 = (0, [1], 1) from rfl, show lgetLD lets 1 = (1, [1], 1) from rfl,
    show lgetLD lets 2 = (1, [0, 1], 2) from rfl, show lgetLD lets 3 = (1, [3, 1, -1], 3) from rfl,
    show lgetLD lets 4 = (1, [0, 0, 0, 1], 8) from rfl, show lgetLD lets 5 = (2, [1], 1) from rfl,
    show lgetLD lets 6 = (3, [1], 1) from rfl, show lgetLD lets 7 = (2, [0, 1], 4) from rfl,
    show lgetLD lets 8 = (3, [0, 1], 6) from rfl]

theorem skk_congr_right (d1 d2 : ℕ) (f g g' : ℝ → ℝ) (hg : ∀ y, 0 ≤ y → (d2 = 0 → y = 0) → g y = g' y) (r : ℕ)
    (u : Fin r → ℝ) (hu : ∀ i, 0 ≤ u i) : (sk d1 f * sk d2 g).f r u = (sk d1 f * sk d2 g').f r u := by
  rw [skk_f, skk_f]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with h
  · rw [hg _ (Finset.sum_nonneg fun x _ => hu x) (fun hd => by
      rw [hd, Finset.card_eq_zero] at h; rw [h.2, Finset.sum_empty])]
  · rfl

theorem skk_congr_left (d1 d2 : ℕ) (f f' g : ℝ → ℝ) (hf : ∀ y, 0 ≤ y → (d1 = 0 → y = 0) → f y = f' y) (r : ℕ)
    (u : Fin r → ℝ) (hu : ∀ i, 0 ≤ u i) : (sk d1 f * sk d2 g).f r u = (sk d1 f' * sk d2 g).f r u := by
  rw [skk_f, skk_f]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with h
  · rw [hf _ (Finset.sum_nonneg fun x _ => hu x) (fun hd => by
      rw [hd, Finset.card_eq_zero] at h; rw [h.1, Finset.sum_empty])]
  · rfl

end Distinct67.WPF.MAA
end
end Src_Distinct67_WPF_MomAASLet

section Src_Distinct67_WPF_MomAASPair

open MeasureTheory

noncomputable section

namespace Distinct67.WPF.MAA

open Distinct67.WPF.Raw

theorem nbeq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by subst h; exact Nat.beq_refl a

theorem nbeq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

theorem ineg (a : ℤ) : Int.neg a = -a := rfl

theorem fct_pos {FT : ℕ} (hFT : FTok FT) {m : ℕ} (hm : m ≤ 18) : fct FT m ≠ 0 := by
  rw [hFT m hm]; exact Nat.factorial_ne_zero m

theorem diagR_den {FT : ℕ} (hFT : FTok FT) (W1 W2 V1 V2 : LD) (hok : (diagR FT W1 W2 V1 V2).2.2 = true)
    (h1 : W1.2.2 ≠ 0) (h2 : W2.2.2 ≠ 0) (h3 : V1.2.2 ≠ 0) (h4 : V2.2.2 ≠ 0) : (diagR FT W1 W2 V1 V2).2.1 ≠ 0 := by
  have hok' : Nat.ble (W1.1 + W2.1) 9 = true := by
    simp only [diagR, diagQ, nadd, Bool.and_eq_true] at hok; exact hok.1
  have h9 := Nat.ble_eq.mp hok'
  show Nat.mul (Nat.mul (Nat.mul (fct FT W1.1) (fct FT W2.1)) (Nat.mul (Nat.pow 4 (Nat.add W1.1 W2.1))
      (fct FT 18))) (Nat.mul (Nat.mul W1.2.2 W2.2.2) (Nat.mul V1.2.2 V2.2.2)) ≠ 0
  simp only [nmul, nadd]
  have := fct_pos hFT (m := W1.1) (by omega)
  have := fct_pos hFT (m := W2.1) (by omega)
  have := fct_pos hFT (m := 18) le_rfl
  have : Nat.pow 4 (W1.1 + W2.1) ≠ 0 := by show 4 ^ (W1.1 + W2.1) ≠ 0; positivity
  positivity

theorem diag_pair {FT : ℕ} (hFT : FTok FT) (L1 L2 L3 L4 : LD) {r : ℕ} (hr : L1.1 + L2.1 = r)
    (hr' : L3.1 + L4.1 = r) (hok : (diagR FT L1 L2 L3 L4).2.2 = true) :
    ∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) * ((skL L1 * skL L2).f r u * (skL L3 * skL L4).f r u) =
      (r.factorial : ℝ) * ((diagR FT L1 L2 L3 L4).1 : ℝ) / ((diagR FT L1 L2 L3 L4).2.1 : ℝ) :=
  diag_sound hFT L1 L2 L3 L4 hr hr' hok

theorem flat_part_right {FT : ℕ} (hFT : FTok FT) (a1 a2 c1 c2 : ℕ) (ha2 : a2 ≤ 8) {s : ℕ}
    (hs : (lgetLD lets c1).1 + (lgetLD lets c2).1 = s) (hr : (lgetLD lets a1).1 + (lgetLD lets a2).1 = s + 1)
    (hok : (cond (Nat.beq (lgetLD lets a2).1 0) ((0 : ℤ), 1, true)
      (diagR FT (lgetLD lets a1) (lgetLD flats a2) (lgetLD lets c1) (lgetLD lets c2))).2.2 = true) :
    ∫ u in Set.Ici (0 : Fin s → ℝ), (∏ i, u i) * ((sk (lgetLD lets a1).1 (fLD (lgetLD lets a1)) *
        skm (lgetLD lets a2).1 (Hf (fLD (lgetLD lets a2)))).f s u *
        (sk (lgetLD lets c1).1 (fLD (lgetLD lets c1)) * sk (lgetLD lets c2).1 (fLD (lgetLD lets c2))).f s u) =
      (s.factorial : ℝ) * ((cond (Nat.beq (lgetLD lets a2).1 0) ((0 : ℤ), 1, true)
        (diagR FT (lgetLD lets a1) (lgetLD flats a2) (lgetLD lets c1) (lgetLD lets c2))).1 : ℝ) /
        ((cond (Nat.beq (lgetLD lets a2).1 0) ((0 : ℤ), 1, true)
        (diagR FT (lgetLD lets a1) (lgetLD flats a2) (lgetLD lets c1) (lgetLD lets c2))).2.1 : ℝ) := by
  by_cases hd : (lgetLD lets a2).1 = 0
  · have hb : Nat.beq (lgetLD lets a2).1 0 = true := by rw [hd]; rfl
    simp only [hb, cond_true, skm, hd, if_true, mul_zero, Kern.zero_f, zero_mul, integral_zero]
    simp
  · have hb : Nat.beq (lgetLD lets a2).1 0 = false := by
      cases h' : (lgetLD lets a2).1 with
      | zero => exact absurd h' hd
      | succ n => rfl
    rw [hb, cond_false] at hok ⊢
    obtain ⟨e1, e2, e3⟩ := flat_ok a2 ha2 hd
    have hsk : skm (lgetLD lets a2).1 (Hf (fLD (lgetLD lets a2))) =
        sk (lgetLD flats a2).1 (Hf (fLD (lgetLD lets a2))) := by
      simp only [skm, hd, if_false, e1]
    rw [hsk, ← diag_sound hFT _ _ _ _ (by omega) hs hok]
    refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
    simp only [Set.mem_Ici] at hu
    rw [skk_congr_right _ _ _ _ (fLD (lgetLD flats a2)) (fun y hy h0 => (e3 y hy (by rw [← e1]; exact h0)).symm)
      s u fun i => hu i]

theorem flat_part_left {FT : ℕ} (hFT : FTok FT) (a1 a2 c1 c2 : ℕ) (ha1 : a1 ≤ 8) {s : ℕ}
    (hs : (lgetLD lets c1).1 + (lgetLD lets c2).1 = s) (hr : (lgetLD lets a1).1 + (lgetLD lets a2).1 = s + 1)
    (hok : (cond (Nat.beq (lgetLD lets a1).1 0) ((0 : ℤ), 1, true)
      (diagR FT (lgetLD flats a1) (lgetLD lets a2) (lgetLD lets c1) (lgetLD lets c2))).2.2 = true) :
    ∫ u in Set.Ici (0 : Fin s → ℝ), (∏ i, u i) * ((skm (lgetLD lets a1).1 (Hf (fLD (lgetLD lets a1))) *
        sk (lgetLD lets a2).1 (fLD (lgetLD lets a2))).f s u *
        (sk (lgetLD lets c1).1 (fLD (lgetLD lets c1)) * sk (lgetLD lets c2).1 (fLD (lgetLD lets c2))).f s u) =
      (s.factorial : ℝ) * ((cond (Nat.beq (lgetLD lets a1).1 0) ((0 : ℤ), 1, true)
        (diagR FT (lgetLD flats a1) (lgetLD lets a2) (lgetLD lets c1) (lgetLD lets c2))).1 : ℝ) /
        ((cond (Nat.beq (lgetLD lets a1).1 0) ((0 : ℤ), 1, true)
        (diagR FT (lgetLD flats a1) (lgetLD lets a2) (lgetLD lets c1) (lgetLD lets c2))).2.1 : ℝ) := by
  by_cases hd : (lgetLD lets a1).1 = 0
  · have hb : Nat.beq (lgetLD lets a1).1 0 = true := by rw [hd]; rfl
    simp only [hb, cond_true, skm, hd, if_true, zero_mul, Kern.zero_f, mul_zero, integral_zero]
    simp
  · have hb : Nat.beq (lgetLD lets a1).1 0 = false := by
      cases h' : (lgetLD lets a1).1 with
      | zero => exact absurd h' hd
      | succ n => rfl
    rw [hb, cond_false] at hok ⊢
    obtain ⟨e1, e2, e3⟩ := flat_ok a1 ha1 hd
    have hsk : skm (lgetLD lets a1).1 (Hf (fLD (lgetLD lets a1))) =
        sk (lgetLD flats a1).1 (Hf (fLD (lgetLD lets a1))) := by
      simp only [skm, hd, if_false, e1]
    rw [hsk, ← diag_sound hFT _ _ _ _ (by omega) hs hok]
    refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
    simp only [Set.mem_Ici] at hu
    rw [skk_congr_left _ _ _ (fLD (lgetLD flats a1)) _ (fun y hy h0 => (e3 y hy (by rw [← e1]; exact h0)).symm)
      s u fun i => hu i]

theorem cond_den {FT : ℕ} (hFT : FTok FT) (b : Bool) (W1 W2 V1 V2 : LD)
    (hok : (cond b ((0 : ℤ), 1, true) (diagR FT W1 W2 V1 V2)).2.2 = true)
    (h1 : W1.2.2 ≠ 0) (h2 : W2.2.2 ≠ 0) (h3 : V1.2.2 ≠ 0) (h4 : V2.2.2 ≠ 0) :
    ((cond b ((0 : ℤ), 1, true) (diagR FT W1 W2 V1 V2)).2.1 : ℝ) ≠ 0 := by
  cases b
  · exact Nat.cast_ne_zero.mpr (diagR_den hFT W1 W2 V1 V2 hok h1 h2 h3 h4)
  · simp

theorem off_sound {FT : ℕ} (hFT : FTok FT) (a1 a2 c1 c2 : ℕ) (ha1 : a1 ≤ 8) (ha2 : a2 ≤ 8) (hc1 : c1 ≤ 8)
    (hc2 : c2 ≤ 8) {s : ℕ} (hs : (lgetLD lets c1).1 + (lgetLD lets c2).1 = s)
    (hr : (lgetLD lets a1).1 + (lgetLD lets a2).1 = s + 1) (hok : (offR FT lets flats a1 a2 c1 c2).2.2 = true) :
    -(((s.factorial : ℝ))⁻¹ * ∫ w in Set.Ici (0 : Fin (s + 1) → ℝ), (∏ i, w i) *
      ((skL (lgetLD lets a1) * skL (lgetLD lets a2)).f (s + 1) w *
        (skL (lgetLD lets c1) * skL (lgetLD lets c2)).f s (Fin.init w))) =
      ((offR FT lets flats a1 a2 c1 c2).1 : ℝ) / ((offR FT lets flats a1 a2 c1 c2).2.1 : ℝ) := by
  set P1 := cond (Nat.beq (lgetLD lets a2).1 0) ((0 : ℤ), 1, true)
    (diagR FT (lgetLD lets a1) (lgetLD flats a2) (lgetLD lets c1) (lgetLD lets c2)) with hP1
  set P2 := cond (Nat.beq (lgetLD lets a1).1 0) ((0 : ℤ), 1, true)
    (diagR FT (lgetLD flats a1) (lgetLD lets a2) (lgetLD lets c1) (lgetLD lets c2)) with hP2
  have hoff : offR FT lets flats a1 a2 c1 c2 = rneg (radd P1 P2) := rfl
  rw [hoff] at hok ⊢
  have hok1 : P1.2.2 = true := by
    simp only [rneg, radd, Bool.and_eq_true] at hok; exact hok.1
  have hok2 : P2.2.2 = true := by
    simp only [rneg, radd, Bool.and_eq_true] at hok; exact hok.2

  have dF : ∀ k, k ≤ 8 → (lgetLD flats k).2.2 ≠ 0 := by
    intro k hk
    by_cases hd : (lgetLD lets k).1 = 0
    · interval_cases k <;> decide +kernel
    · exact (flat_ok k hk hd).2.1
  have hD1 : (P1.2.1 : ℝ) ≠ 0 := cond_den hFT _ _ _ _ _ hok1 (lets_den a1 ha1) (dF a2 ha2) (lets_den c1 hc1)
    (lets_den c2 hc2)
  have hD2 : (P2.2.1 : ℝ) ≠ 0 := cond_den hFT _ _ _ _ _ hok2 (dF a1 ha1) (lets_den a2 ha2) (lets_den c1 hc1)
    (lets_den c2 hc2)
  unfold skL
  rw [off_int (fLD_N1 _) (fLD_N1 _) (fLD_N1 _) (fLD_N1 _),
    flat_part_right hFT a1 a2 c1 c2 ha2 hs hr hok1, flat_part_left hFT a1 a2 c1 c2 ha1 hs hr hok2]
  rw [← hP1, ← hP2]
  simp only [rneg, radd, imul, iadd, ineg, nmul, Int.ofNat_eq_natCast]
  push_cast
  have hs0 : (s.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  try ring

theorem wordIdx_le {w : List ℕ} {p : ℕ × ℕ} (h : wordIdx w = some p) : p.1 ≤ 8 ∧ p.2 ≤ 8 := by
  match w, h with
  | [a], h =>
    simp only [wordIdx] at h
    split_ifs at h with ha
    cases h; exact ⟨by norm_num, by omega⟩
  | [a, b], h =>
    simp only [wordIdx] at h
    split_ifs at h with hab
    cases h; exact ⟨by omega, by omega⟩

theorem pair_sound {FT : ℕ} (hFT : FTok FT) (w w' : List ℕ) (p p' : ℕ × ℕ) (hw : wordIdx w = some p)
    (hw' : wordIdx w' = some p') (hok : (pairR FT lets flats p.1 p.2 p'.1 p'.2).2.2 = true) :
    pairing (wkern w) (wkern w') =
      ((pairR FT lets flats p.1 p.2 p'.1 p'.2).1 : ℝ) / ((pairR FT lets flats p.1 p.2 p'.1 p'.2).2.1 : ℝ) := by
  obtain ⟨hA, hdA⟩ := word_KEq w p hw
  obtain ⟨hC, hdC⟩ := word_KEq w' p' hw'
  obtain ⟨hp1, hp2⟩ := wordIdx_le hw
  obtain ⟨hq1, hq2⟩ := wordIdx_le hw'
  have cA := wkern_conc w
  have cC := wkern_conc w'
  rw [hdA] at cA
  rw [hdC] at cC
  set r := (lgetLD lets p.1).1 + (lgetLD lets p.2).1 with hr
  set s := (lgetLD lets p'.1).1 + (lgetLD lets p'.2).1 with hs
  have hpR : pairR FT lets flats p.1 p.2 p'.1 p'.2 = cond (Nat.beq r s)
      (diagR FT (lgetLD lets p.1) (lgetLD lets p.2) (lgetLD lets p'.1) (lgetLD lets p'.2))
      (cond (Nat.beq r (Nat.succ s)) (offR FT lets flats p.1 p.2 p'.1 p'.2)
        (cond (Nat.beq s (Nat.succ r)) (offR FT lets flats p'.1 p'.2 p.1 p.2) (0, 1, true))) := rfl
  rw [hpR] at hok ⊢
  by_cases h1 : r = s
  · rw [nbeq_true h1, cond_true] at hok ⊢
    rw [← h1] at cC
    rw [pairing_conc_eq cA cC, setIntegral_KEq hA hC, diag_pair hFT _ _ _ _ (r := r) hr.symm (by omega) hok]
    have : (r.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [nbeq_false h1, cond_false] at hok ⊢
    by_cases h2 : r = s + 1
    · rw [nbeq_true h2, cond_true] at hok ⊢
      rw [h2] at cA
      rw [pairing_conc_succ cA cC, setIntegral_KEq_succ hA hC]
      exact off_sound hFT _ _ _ _ hp1 hp2 hq1 hq2 rfl (by omega) hok
    · rw [nbeq_false h2, cond_false] at hok ⊢
      by_cases h3 : s = r + 1
      · rw [nbeq_true h3, cond_true] at hok ⊢
        rw [h3] at cC
        rw [pairing_comm, pairing_conc_succ cC cA, setIntegral_KEq_succ hC hA]
        exact off_sound hFT _ _ _ _ hq1 hq2 hp1 hp2 rfl (by omega) hok
      · rw [nbeq_false h3, cond_false]
        rw [pairing_conc_far cA cC (by omega)]
        simp

theorem pairOK_sound {FT : ℕ} (hFT : FTok FT) {D : ℕ} (hD : D ≠ 0) (w w' : List ℕ) (e : ℤ × ℕ)
    (h : pairOK FT lets flats D w w' e = true) : ev e D = pairing (wkern w) (wkern w') := by
  unfold pairOK at h
  rcases hw : wordIdx w with _ | p
  · rw [hw] at h; simp at h
  rcases hw' : wordIdx w' with _ | p'
  · rw [hw, hw'] at h; simp at h
  rw [hw, hw'] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨hok, hne, heq⟩ := h
  have hne' : (pairR FT lets flats p.1 p.2 p'.1 p'.2).2.1 ≠ 0 := by
    intro h0; rw [h0] at hne; exact absurd hne (by decide +kernel)
  rw [pair_sound hFT w w' p p' hw hw' hok, ev]
  have hR : ((e.1 : ℝ) * ((2 ^ e.2 : ℕ) : ℝ)) * ((pairR FT lets flats p.1 p.2 p'.1 p'.2).2.1 : ℝ) =
      ((pairR FT lets flats p.1 p.2 p'.1 p'.2).1 : ℝ) * (D : ℝ) := by exact_mod_cast heq
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hD) (Nat.cast_ne_zero.mpr hne')]
  push_cast at hR
  linarith

end Distinct67.WPF.MAA
end
end Src_Distinct67_WPF_MomAASPair

section Src_Distinct67_WPF_MomAASCheck

namespace Distinct67.WPF.MAA

open Distinct67.WPF.Raw

theorem factT_ok : ∀ m, m < 19 → fct factT m = m.factorial := by decide +kernel

theorem tab_check : tabOK factT lets flats oDen rawW oTab = true := by decide +kernel

theorem rawW_length : rawW.length = 89 := by decide +kernel

theorem oDen_ne : oDen ≠ 0 := by decide +kernel

end Distinct67.WPF.MAA
end Src_Distinct67_WPF_MomAASCheck

section Src_Distinct67_WPF_MomAASound

namespace Distinct67.WPF.MAA

open Distinct67.WPF.Raw

theorem hdE_eq (row : List (ℤ × ℕ)) : hdE row = row.getD 0 (0, 0) := by cases row <;> rfl

theorem tlE_getD (row : List (ℤ × ℕ)) (k : ℕ) : (tlE row).getD k (0, 0) = row.getD (k + 1) (0, 0) := by
  cases row <;> simp [tlE]

theorem hdR_eq (rows : List (List (ℤ × ℕ))) : hdR rows = rows.getD 0 [] := by cases rows <;> rfl

theorem tlR_getD (rows : List (List (ℤ × ℕ))) (k : ℕ) : (tlR rows).getD k [] = rows.getD (k + 1) [] := by
  cases rows <;> simp [tlR]

theorem rowOK_spec (FT : ℕ) (lets flats : List LD) (D : ℕ) (w : List ℕ) :
    ∀ (ws : List (List ℕ)) (row : List (ℤ × ℕ)), rowOK FT lets flats D w ws row = true →
      ∀ k, k < ws.length →
        (isJb w || isJb (ws.getD k []) || pairOK FT lets flats D w (ws.getD k []) (row.getD k (0, 0))) = true := by
  intro ws
  induction ws with
  | nil => intro row _ k hk; simp at hk
  | cons w' ws ih =>
    intro row h k hk
    have h' : ((isJb w || isJb w' || pairOK FT lets flats D w w' (hdE row)) &&
        rowOK FT lets flats D w ws (tlE row)) = true := h
    rw [Bool.and_eq_true] at h'
    cases k with
    | zero => simpa [hdE_eq] using h'.1
    | succ k =>
      have := ih (tlE row) h'.2 k (by simpa using hk)
      rw [tlE_getD] at this
      simpa using this

theorem tabOK_spec (FT : ℕ) (lets flats : List LD) (D : ℕ) :
    ∀ (ws : List (List ℕ)) (rows : List (List (ℤ × ℕ))), tabOK FT lets flats D ws rows = true →
      ∀ i k, i + k < ws.length →
        (isJb (ws.getD i []) || isJb (ws.getD (i + k) []) ||
          pairOK FT lets flats D (ws.getD i []) (ws.getD (i + k) []) ((rows.getD i []).getD k (0, 0))) = true := by
  intro ws
  induction ws with
  | nil => intro rows _ i k hk; simp at hk
  | cons w ws ih =>
    intro rows h i k hk
    have h' : (rowOK FT lets flats D w (w :: ws) (hdR rows) && tabOK FT lets flats D ws (tlR rows)) = true := h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero =>
      have := rowOK_spec FT lets flats D w (w :: ws) (hdR rows) h'.1 k (by simpa using hk)
      simpa [hdR_eq] using this
    | succ i =>
      have := ih (tlR rows) h'.2 i k (by simp at hk; omega)
      rw [tlR_getD] at this
      simpa [show i + 1 + k = (i + k) + 1 by ring] using this

end Distinct67.WPF.MAA

namespace Distinct67.WPF.Raw

open Distinct67.WPF.MAA

theorem aa_slice : PairSlice fun a b => isJ a = false ∧ isJ b = false := by
  intro i j hij hj hab
  obtain ⟨ha, hb⟩ := hab
  have h := tabOK_spec factT lets flats oDen rawW oTab tab_check i (j - i) (by rw [rawW_length]; omega)
  rw [show i + (j - i) = j by omega] at h
  have ha' : isJb (rawW.getD i []) = false := ha
  have hb' : isJb (rawW.getD j []) = false := hb
  rw [ha', hb', Bool.false_or, Bool.false_or] at h
  exact pairOK_sound (fun m hm => factT_ok m (by omega)) oDen_ne _ _ _ h

end Distinct67.WPF.Raw
end Src_Distinct67_WPF_MomAASound

section Src_Distinct67_WPF_MomDetA

namespace Distinct67.WPF.MD

def peval (p : List ℚ) (x : ℚ) : ℚ := List.rec (motive := fun _ => ℚ) 0 (fun a _ ih => a + x * ih) p

def padd (a : List ℚ) : List ℚ → List ℚ :=
  List.rec (motive := fun _ => List ℚ → List ℚ) (fun b => b)
    (fun x _ ih b => List.casesOn (motive := fun _ => List ℚ) b (x :: ih []) (fun y b' => (x + y) :: ih b')) a

def pscale (c : ℚ) (b : List ℚ) : List ℚ := List.rec (motive := fun _ => List ℚ) [] (fun y _ ih => c * y :: ih) b

def pmul (a b : List ℚ) : List ℚ :=
  List.rec (motive := fun _ => List ℚ) [] (fun c _ ih => padd (pscale c b) (0 :: ih)) a

def ppow (p : List ℚ) (n : ℕ) : List ℚ := Nat.rec (motive := fun _ => List ℚ) [1] (fun _ ih => pmul ih p) n

def pshift (p : List ℚ) (c : ℚ) : List ℚ :=
  List.rec (motive := fun _ => List ℚ) [] (fun a _ ih => padd [a] (pmul [c, 1] ih)) p

def pmono (k : ℕ) (c : ℚ) : List ℚ := Nat.rec (motive := fun _ => List ℚ) [c] (fun _ ih => 0 :: ih) k

def pintM (p : List ℚ) (m : ℕ) (c : ℚ) : ℚ :=
  List.rec (motive := fun _ => ℕ → ℚ) (fun _ => 0)
    (fun a _ ih m => a * c ^ (m + 1) / ((m : ℚ) + 1) + ih (m + 1)) p m

inductive LD where
  | E : LD
  | J : List (ℚ × List ℚ) → LD
  | A : ℕ → List ℚ → LD

def LD.deg : LD → ℕ
  | LD.E => 0
  | LD.J _ => 1
  | LD.A n _ => n

inductive BD where
  | a : ℚ → BD
  | r : ℚ → List (ℚ × List ℚ) → BD

def w0 (w : ℕ) : ℚ := Nat.casesOn (motive := fun _ => ℚ) w 1 fun w' => Nat.casesOn (motive := fun _ => ℚ) w' (1 / 2) fun _ => 0

def wJ (w : ℕ) : List ℚ :=
  Nat.casesOn (motive := fun _ => List ℚ) w [1] fun w' => Nat.casesOn (motive := fun _ => List ℚ) w' [1 / 2, -1, -1 / 2]
    fun _ => [0, 1]

def momJ (ps : List (ℚ × List ℚ)) (w : List ℚ) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0 (fun x _ ih => pintM (pmul x.2 w) 0 x.1 + ih) ps

def simpI (κ : List ℚ) (E : ℕ) : List ℚ :=
  let k0 := peval κ 0
  let k1 := peval κ 1 - peval κ 0
  padd (pscale (1 / ((E : ℚ) + 1)) (pmul [k0, k1] (ppow [1 / 2, -1] (E + 1))))
    (pscale (k1 / ((E : ℚ) + 2)) (ppow [1 / 2, -1] (E + 2)))

def simpPsi (κ : List ℚ) (m w : ℕ) : List ℚ :=
  Nat.casesOn (motive := fun _ => List ℚ) m (pscale (w0 w) κ) fun m' =>
    let c := 1 / ((Nat.factorial m' : ℕ) : ℚ)
    Nat.casesOn (motive := fun _ => List ℚ) w (pscale c (simpI κ m'))
      (fun w' => Nat.casesOn (motive := fun _ => List ℚ) w'
        (padd (pscale c (padd (padd (pscale (1 / 2) (simpI κ m')) (pscale (-1) (simpI κ (m' + 1))))
            (pscale (1 / 2) (simpI κ (m' + 2)))))
          (pscale (-(2 * ((m' : ℚ) + 1)) / ((Nat.factorial (m' + 2) : ℕ) : ℚ)) (simpI κ (m' + 2))))
        (fun _ => pscale c (simpI κ (m' + 1))))

def bdata (L : LD) (k w : ℕ) : BD :=
  LD.casesOn (motive := fun _ => BD) L (BD.a (w0 w))
    (fun ps => Nat.casesOn (motive := fun _ => BD) k (BD.a (momJ ps (wJ w))) (fun _ => BD.r (w0 w) ps))
    (fun n κ => Nat.casesOn (motive := fun _ => BD) k (BD.a (peval (simpPsi κ n w) 0))
      (fun k' => BD.r 1 [(1 / 2, pmul (pmono k' (1 / ((Nat.factorial k' : ℕ) : ℚ))) (simpPsi κ (n - (k' + 1)) w))]))

def borel (p : List ℚ) : List ℚ :=
  List.rec (motive := fun _ => ℕ → List ℚ) (fun _ => []) (fun a _ ih i => a * ((Nat.factorial i : ℕ) : ℚ) :: ih (i + 1)) p 0

def sumM (d : ℚ) (Q : List ℚ) (n : ℕ) (Mn : ℚ) : ℚ :=
  List.rec (motive := fun _ => ℕ → ℚ → ℚ) (fun _ _ => 0)
    (fun x _ ih n Mn => x * Mn + ih (n + 1) (Mn * d / ((n : ℚ) + 1))) Q n Mn

def Mq (j n : ℕ) (d : ℚ) : ℚ := (2 : ℚ) ^ j * ((Nat.factorial j : ℕ) : ℚ) * d ^ n / ((Nat.factorial n : ℕ) : ℚ)

def ge (gI : Bool) : ℕ := cond gI 1 0

def sumG (gI : Bool) (j : ℕ) (c : ℚ) (q : List ℚ) : ℚ :=
  if c < 1 / 2 then sumM (1 / 2 - c) (borel q) (j + 1 + ge gI) (Mq j (j + 1 + ge gI) (1 / 2 - c)) else 0

def g0q (gI : Bool) (j : ℕ) : ℚ := cond gI (1 / (2 * ((j : ℚ) + 1))) 1

def oneG (gI : Bool) (j : ℕ) (ρ : List (ℚ × List ℚ)) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0 (fun x _ ih => sumG gI j 0 x.2 - sumG gI j x.1 (pshift x.2 x.1) + ih) ρ

def convG (gI : Bool) (j : ℕ) (c : ℚ) (q1 q2 : List ℚ) : ℚ :=
  if c < 1 / 2 then
    sumM (1 / 2 - c) (pmul (borel q1) (borel q2)) (j + 2 + ge gI) (Mq j (j + 2 + ge gI) (1 / 2 - c))
  else 0

def pairG (gI : Bool) (j : ℕ) (x y : ℚ × List ℚ) : ℚ :=
  convG gI j 0 x.2 y.2 - convG gI j x.1 (pshift x.2 x.1) y.2 - convG gI j y.1 x.2 (pshift y.2 y.1) +
    convG gI j (x.1 + y.1) (pshift x.2 x.1) (pshift y.2 y.1)

def twoG (gI : Bool) (j : ℕ) (ρ1 ρ2 : List (ℚ × List ℚ)) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0
    (fun x _ ih => List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairG gI j x y + ih2) ρ2 + ih) ρ1

def tens (gI : Bool) (j : ℕ) (d1 d2 : BD) : ℚ :=
  BD.casesOn (motive := fun _ => ℚ) d1
    (fun a1 => BD.casesOn (motive := fun _ => ℚ) d2 (fun a2 => a1 * a2 * g0q gI j)
      (fun s2 r2 => a1 * s2 * oneG gI j r2))
    (fun s1 r1 => BD.casesOn (motive := fun _ => ℚ) d2 (fun a2 => a2 * s1 * oneG gI j r1)
      (fun s2 r2 => s1 * s2 * twoG gI j r1 r2))

def term7 (L1 L2 : LD) (j k1 k2 : ℕ) : ℚ :=
  tens false j (bdata L1 k1 1) (bdata L2 k2 0) + tens false j (bdata L1 k1 0) (bdata L2 k2 1)
    - 1 / 2 * tens false j (bdata L1 k1 0) (bdata L2 k2 0) + tens false j (bdata L1 k1 2) (bdata L2 k2 2)
    + tens true j (bdata L1 k1 0) (bdata L2 k2 0) - tens true j (bdata L1 k1 2) (bdata L2 k2 0)
    - tens true j (bdata L1 k1 0) (bdata L2 k2 2)

def sumN (N : ℕ) (F : ℕ → ℚ) : ℚ := Nat.rec (motive := fun _ => ℚ) 0 (fun k ih => ih + F k) N

def detQ (L1 L2 : LD) (j : ℕ) : ℚ :=
  (1 / ((Nat.factorial L1.deg * Nat.factorial L2.deg : ℕ) : ℚ)) *
    sumN (L1.deg + 1) fun k1 => sumN (L2.deg + 1) fun k2 =>
      (-1) ^ (k1 + k2) * ((Nat.choose L1.deg k1 * Nat.choose L2.deg k2 : ℕ) : ℚ) * term7 L1 L2 j k1 k2

def hatPcs (m : ℕ) : List (ℚ × List ℚ) :=
  Nat.casesOn (motive := fun _ => List (ℚ × List ℚ)) m [(1 / 16, [1, -16])] fun m' =>
    Nat.casesOn (motive := fun _ => List (ℚ × List ℚ)) m' [(1 / 16, [-2, 32]), (2 / 16, [2, -16])] fun _ =>
      [(((m : ℚ) - 1) / 16, [(m : ℚ) - 1, -16]), ((m : ℚ) / 16, [-2 * (m : ℚ), 32]), (((m : ℚ) + 1) / 16, [(m : ℚ) + 1, -16])]

def hnode (i : ℕ) : ℕ := if i < 7 then i else i + 1

def ldOf (kq : List ℚ) (i : ℕ) : LD :=
  if i = 0 then LD.J [(1 / 2, [1])] else if i = 1 then LD.J [(1 / 2, [0, 1])]
  else if i = 2 then LD.J [(1 / 2, [1, 2 / 3, -4 / 3])] else if i = 3 then LD.J [(1 / 2, [0, 0, 0, 1])]
  else if i = 4 then LD.A 2 [1] else if i = 5 then LD.A 3 [1] else if i = 6 then LD.A 2 [0, 1 / 2]
  else if i = 7 then LD.A 3 [0, 1 / 3] else if i < 23 then LD.J (hatPcs (hnode (i - 8))) else LD.J [(1, kq)]

def detW (kq : List ℚ) (w : List ℕ) (j : ℕ) : ℚ :=
  List.casesOn (motive := fun _ => ℚ) w (detQ LD.E LD.E j) fun a w' =>
    List.casesOn (motive := fun _ => ℚ) w' (detQ (ldOf kq a) LD.E j) fun b _ => detQ (ldOf kq a) (ldOf kq b) j

end Distinct67.WPF.MD
end Src_Distinct67_WPF_MomDetA

section Src_Distinct67_WPF_MomDetAData

namespace Distinct67.WPF.MD

def kq : List ℚ := [(701372126819953 / 696150000000000 : ℚ), (-(7576135681 / 10000000000 : ℚ)), (825003823 / 2500000000 : ℚ), (-(68352357913 / 3000000000 : ℚ)), (312376437789 / 1000000000 : ℚ), (-(62200119068723 / 25000000000 : ℚ)), (5772016083181 / 468750000 : ℚ), (-(694558790204367 / 17500000000 : ℚ)), (2673336622957 / 31250000 : ℚ), (-(223797552836657 / 1800000000 : ℚ)), (4708821807547 / 39062500 : ℚ), (-(188095996962287 / 2500000000 : ℚ)), (17577014 / 625 : ℚ), (-(1785800299891 / 325000000 : ℚ)), (0 : ℚ), (3124566215657 / 3750000000 : ℚ), (0 : ℚ), (-(12996672066863 / 17000000000 : ℚ)), (0 : ℚ), (7041435687 / 12500000 : ℚ), (0 : ℚ), (-(185983428059 / 656250000 : ℚ)), (0 : ℚ), (33461831 / 390625 : ℚ), (0 : ℚ), (-(114250591 / 9765625 : ℚ))]

end Distinct67.WPF.MD
end Src_Distinct67_WPF_MomDetAData

section Src_Distinct67_WPF_MomDSPoly

open MeasureTheory

noncomputable section

namespace Distinct67.WPF.MD

def lsum : List ℚ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | a :: Q, h => (a : ℝ) * h 0 + lsum Q (fun i => h (i + 1))

@[simp] theorem lsum_nil (h : ℕ → ℝ) : lsum [] h = 0 := rfl

@[simp] theorem lsum_cons (a : ℚ) (Q : List ℚ) (h : ℕ → ℝ) :
    lsum (a :: Q) h = (a : ℝ) * h 0 + lsum Q (fun i => h (i + 1)) := rfl

theorem lsum_add_fun (Q : List ℚ) (h k : ℕ → ℝ) : lsum Q (fun i => h i + k i) = lsum Q h + lsum Q k := by
  induction Q generalizing h k with
  | nil => simp
  | cons a Q ih => simp only [lsum_cons, ih]; ring

theorem lsum_smul_fun (Q : List ℚ) (c : ℝ) (h : ℕ → ℝ) : lsum Q (fun i => c * h i) = c * lsum Q h := by
  induction Q generalizing h with
  | nil => simp
  | cons a Q ih => simp only [lsum_cons, ih]; ring

theorem lsum_zero_fun (Q : List ℚ) : lsum Q (fun _ => 0) = 0 := by
  have := lsum_smul_fun Q 0 (fun _ => 0)
  simpa using this

theorem lsum_congr (Q : List ℚ) {h k : ℕ → ℝ} (hk : ∀ i, h i = k i) : lsum Q h = lsum Q k := by
  rw [show h = k from funext hk]

theorem lsum_padd (a b : List ℚ) (h : ℕ → ℝ) : lsum (padd a b) h = lsum a h + lsum b h := by
  induction a generalizing b h with
  | nil => simp [padd]
  | cons x a ih =>
    cases b with
    | nil =>
      have e : padd (x :: a) [] = x :: padd a [] := rfl
      rw [e, lsum_cons, lsum_cons, ih]; simp
    | cons y b =>
      have e : padd (x :: a) (y :: b) = (x + y) :: padd a b := rfl
      rw [e, lsum_cons, lsum_cons, lsum_cons, ih]; push_cast; ring

theorem lsum_pscale (c : ℚ) (b : List ℚ) (h : ℕ → ℝ) : lsum (pscale c b) h = (c : ℝ) * lsum b h := by
  induction b generalizing h with
  | nil => simp [pscale]
  | cons y b ih =>
    have e : pscale c (y :: b) = c * y :: pscale c b := rfl
    rw [e, lsum_cons, lsum_cons, ih]; push_cast; ring

theorem lsum_pmul (a b : List ℚ) (h : ℕ → ℝ) :
    lsum (pmul a b) h = lsum a (fun i => lsum b (fun k => h (i + k))) := by
  induction a generalizing h with
  | nil => simp [pmul]
  | cons c a ih =>
    have e : pmul (c :: a) b = padd (pscale c b) (0 :: pmul a b) := rfl
    rw [e, lsum_padd, lsum_pscale, lsum_cons, ih, lsum_cons]
    simp only [Rat.cast_zero, zero_mul, zero_add]
    congr 1
    refine lsum_congr a fun i => lsum_congr b fun k => ?_
    congr 1; ring

def pe (p : List ℚ) (x : ℝ) : ℝ := lsum p (fun i => x ^ i)

@[simp] theorem pe_nil (x : ℝ) : pe [] x = 0 := rfl

theorem pe_cons (a : ℚ) (p : List ℚ) (x : ℝ) : pe (a :: p) x = a + x * pe p x := by
  unfold pe
  rw [lsum_cons, pow_zero, mul_one, ← lsum_smul_fun]
  congr 1
  exact lsum_congr p fun i => by ring

theorem pe_padd (a b : List ℚ) (x : ℝ) : pe (padd a b) x = pe a x + pe b x := lsum_padd a b _

theorem pe_pscale (c : ℚ) (b : List ℚ) (x : ℝ) : pe (pscale c b) x = c * pe b x := lsum_pscale c b _

theorem pe_pmul (a b : List ℚ) (x : ℝ) : pe (pmul a b) x = pe a x * pe b x := by
  unfold pe
  rw [lsum_pmul]
  have h1 : ∀ i, lsum b (fun k => x ^ (i + k)) = (lsum b fun k => x ^ k) * x ^ i := fun i => by
    rw [mul_comm, ← lsum_smul_fun]; exact lsum_congr b fun k => by ring
  rw [lsum_congr a h1, lsum_smul_fun, mul_comm]

theorem pe_ppow (p : List ℚ) (n : ℕ) (x : ℝ) : pe (ppow p n) x = pe p x ^ n := by
  induction n with
  | zero => simp [ppow, pe]
  | succ n ih =>
    have e : ppow p (n + 1) = pmul (ppow p n) p := rfl
    rw [e, pe_pmul, ih, pow_succ]

theorem pe_pshift (p : List ℚ) (c : ℚ) (x : ℝ) : pe (pshift p c) x = pe p (x + c) := by
  induction p with
  | nil => simp [pshift]
  | cons a p ih =>
    have e : pshift (a :: p) c = padd [a] (pmul [c, 1] (pshift p c)) := rfl
    rw [e, pe_padd, pe_pmul, ih]
    simp only [pe_cons, pe_nil]
    push_cast; ring

theorem pe_pmono (k : ℕ) (c : ℚ) (x : ℝ) : pe (pmono k c) x = c * x ^ k := by
  induction k with
  | zero => simp [pmono, pe]
  | succ k ih =>
    have e : pmono (k + 1) c = 0 :: pmono k c := rfl
    rw [e, pe_cons, ih]; push_cast; ring

theorem peval_cast (p : List ℚ) (q : ℚ) : ((peval p q : ℚ) : ℝ) = pe p q := by
  induction p with
  | nil => simp [peval]
  | cons a p ih =>
    have e : peval (a :: p) q = a + q * peval p q := rfl
    rw [e, pe_cons]; push_cast; rw [ih]

theorem lsum_borel_aux (p : List ℚ) (m : ℕ) (h : ℕ → ℝ) :
    lsum ((List.rec (motive := fun _ => ℕ → List ℚ) (fun _ => [])
      (fun a _ ih i => a * ((Nat.factorial i : ℕ) : ℚ) :: ih (i + 1)) p) m) h =
      lsum p (fun i => ((Nat.factorial (m + i) : ℕ) : ℝ) * h i) := by
  induction p generalizing m h with
  | nil => rfl
  | cons a p ih =>
    show lsum (a * ((Nat.factorial m : ℕ) : ℚ) :: _) h = _
    rw [lsum_cons, lsum_cons, ih]
    push_cast
    congr 1
    · ring
    · exact lsum_congr p fun i => by rw [show m + 1 + i = m + (i + 1) by ring]

theorem lsum_borel (p : List ℚ) (h : ℕ → ℝ) :
    lsum (borel p) h = lsum p (fun i => ((Nat.factorial i : ℕ) : ℝ) * h i) := by
  rw [borel, lsum_borel_aux]
  exact lsum_congr p fun i => by rw [zero_add]

theorem sumM_eq (d : ℚ) (C : ℚ) (Q : List ℚ) (n : ℕ) :
    ((sumM d Q n (C * d ^ n / ((Nat.factorial n : ℕ) : ℚ)) : ℚ) : ℝ) =
      lsum Q (fun i => (C : ℝ) * (d : ℝ) ^ (n + i) / ((Nat.factorial (n + i) : ℕ) : ℝ)) := by
  induction Q generalizing n with
  | nil => show ((0 : ℚ) : ℝ) = 0; simp
  | cons x Q ih =>
    have e : sumM d (x :: Q) n (C * d ^ n / ((Nat.factorial n : ℕ) : ℚ)) =
        x * (C * d ^ n / ((Nat.factorial n : ℕ) : ℚ)) +
          sumM d Q (n + 1) (C * d ^ n / ((Nat.factorial n : ℕ) : ℚ) * d / ((n : ℚ) + 1)) := rfl
    have e2 : C * d ^ n / ((Nat.factorial n : ℕ) : ℚ) * d / ((n : ℚ) + 1) =
        C * d ^ (n + 1) / ((Nat.factorial (n + 1) : ℕ) : ℚ) := by
      rw [Nat.factorial_succ]; push_cast
      have : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp; ring
    rw [e, e2]
    push_cast
    rw [ih, lsum_cons]
    simp only [add_zero]
    congr 1
    exact lsum_congr Q fun i => by rw [show n + 1 + i = n + (i + 1) by ring]

theorem pe_continuous (p : List ℚ) : Continuous (pe p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    have e : pe (a :: p) = fun x => (a : ℝ) + x * pe p x := funext fun x => pe_cons a p x
    rw [e]; exact continuous_const.add (continuous_id.mul ih)

theorem intervalIntegrable_pe (p : List ℚ) (m : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x => x ^ m * pe p x) volume a b :=
  ((continuous_pow m).mul (pe_continuous p)).intervalIntegrable a b

theorem pintM_eq (p : List ℚ) (m : ℕ) (c : ℚ) :
    ((pintM p m c : ℚ) : ℝ) = ∫ x in (0 : ℝ)..c, x ^ m * pe p x := by
  induction p generalizing m with
  | nil => simp [pintM]
  | cons a p ih =>
    have e : pintM (a :: p) m c = a * c ^ (m + 1) / ((m : ℚ) + 1) + pintM p (m + 1) c := rfl
    have e2 : (fun x : ℝ => x ^ m * pe (a :: p) x) = fun x => (a : ℝ) * x ^ m + x ^ (m + 1) * pe p x := by
      funext x; rw [pe_cons]; ring
    rw [e, e2, intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow, ← ih]
    · push_cast; ring
    · exact ((continuous_pow m).const_mul _).intervalIntegrable _ _
    · exact intervalIntegrable_pe p (m + 1) 0 c

end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSPoly

section Src_Distinct67_WPF_MomDSComb

open MeasureTheory Set

noncomputable section

namespace Distinct67.WPF.MD

theorem intOn_Ici_of_bdd {F : ℝ → ℝ} (hm : Measurable F) {R C : ℝ}
    (hb : ∀ t, 0 ≤ t → t ≤ R → |F t| ≤ C) (hs : ∀ t, R < t → F t = 0) : IntegrableOn F (Ici 0) := by
  have h1 : IntegrableOn F (Icc 0 R) := by
    refine IntegrableOn.of_bound measure_Icc_lt_top hm.aestronglyMeasurable C ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]; exact hb t ht.1 ht.2
  have h2 : IntegrableOn F (Ioi R) :=
    (integrableOn_zero).congr_fun (fun t ht => (hs t ht).symm) measurableSet_Ioi
  refine (h1.union h2).mono_set fun t ht => ?_
  by_cases h : t ≤ R
  · exact Or.inl ⟨ht, h⟩
  · exact Or.inr (not_le.mp h)

theorem intervalIntegrable_of_intOn {F : ℝ → ℝ} (hF : IntegrableOn F (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable F volume a b := by
  refine ⟨hF.mono_set fun t ht => ?_, hF.mono_set fun t ht => ?_⟩
  · exact le_trans ha (le_of_lt ht.1)
  · exact le_trans hb (le_of_lt ht.1)

theorem setIntegral_Ici_eq_interval {F : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hs : ∀ t, R < t → F t = 0) :
    ∫ t in Ici 0, F t = ∫ t in (0:ℝ)..R, F t := by
  rw [integral_Ici_eq_integral_Ioi, intervalIntegral.integral_of_le hR]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self ?_
  intro t ⟨ht1, ht2⟩
  simp only [mem_Ioi, mem_Ioc, not_and, not_le] at ht1 ht2
  exact hs t (ht2 ht1)

def hp (N : ℕ) (x : ℝ) : ℝ := if x ≤ 1 / 2 then (1 / 2 - x) ^ N else 0

theorem hp_measurable (N : ℕ) : Measurable (hp N) :=
  Measurable.ite measurableSet_Iic (by fun_prop) measurable_const

theorem hp_abs_le {N : ℕ} {x : ℝ} (hx : 0 ≤ x) : |hp N x| ≤ 1 := by
  unfold hp; split_ifs with h
  · rw [abs_of_nonneg (pow_nonneg (by linarith) _)]; exact pow_le_one₀ (by linarith) (by linarith)
  · simp

theorem hp_zero_of_gt {N : ℕ} {x : ℝ} (hx : 1 / 2 < x) : hp N x = 0 := by
  unfold hp; rw [if_neg (not_le.mpr hx)]

theorem hp_succ_of_ge {N : ℕ} {x : ℝ} (hx : 1 / 2 ≤ x) : hp (N + 1) x = 0 := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h]; simp [hp]
  · exact hp_zero_of_gt h

def beta (a N : ℕ) : ℝ := (a.factorial : ℝ) * N.factorial / (a + N + 1).factorial

theorem int_pow_hp (a N : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ z in Ici 0, z ^ a * hp N (z + c) = beta a N * hp (a + N + 1) c := by
  by_cases h : c ≤ 1 / 2
  · rw [setIntegral_Ici_eq_interval (R := 1 / 2 - c) (by linarith)
      (fun t ht => by rw [hp_zero_of_gt (by linarith), mul_zero])]
    have e : ∫ z in (0:ℝ)..(1 / 2 - c), z ^ a * hp N (z + c) =
        ∫ z in (0:ℝ)..(1 / 2 - c), z ^ a * (1 / 2 - c - z) ^ N := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le (by linarith)] at hz
      simp only [hp, if_pos (show z + c ≤ 1 / 2 by linarith [hz.2])]
      congr 2; ring
    rw [e, MA.beta_nat, beta, hp, if_pos h]
  · push Not at h
    rw [hp, if_neg (not_le.mpr h), mul_zero]
    rw [setIntegral_Ici_eq_interval (R := 0) le_rfl (fun t ht => by rw [hp_zero_of_gt (by linarith), mul_zero])]
    simp

theorem intOn_cont_hp {G : ℝ → ℝ} (hG : Continuous G) (N : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun z => G z * hp N (z + c)) (Ici 0) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn hG.continuousOn
  refine intOn_Ici_of_bdd (hG.measurable.mul ((hp_measurable N).comp (measurable_id.add_const c)))
    (R := 1 / 2) (C := M) ?_ ?_
  · intro t ht0 ht1
    rw [abs_mul]
    have h1 := hM t ⟨ht0, ht1⟩
    rw [Real.norm_eq_abs] at h1
    have h2 := hp_abs_le (N := N) (show 0 ≤ t + c by linarith)
    calc |G t| * |hp N (t + c)| ≤ M * 1 := mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
      _ = M := mul_one M
  · intro t ht; rw [hp_zero_of_gt (by linarith), mul_zero]

theorem int_pe_hp_aux (q : List ℚ) (m N : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ z in Ici 0, z ^ m * pe q z * hp N (z + c) =
      lsum q (fun a => beta (a + m) N * hp (a + m + N + 1) c) := by
  induction q generalizing m with
  | nil => simp
  | cons x q ih =>
    have e : (fun z => z ^ m * pe (x :: q) z * hp N (z + c)) =
        fun z => (x : ℝ) * (z ^ m * hp N (z + c)) + z ^ (m + 1) * pe q z * hp N (z + c) := by
      funext z; rw [pe_cons]; ring
    rw [e, integral_add, integral_const_mul, int_pow_hp _ _ hc, ih (m + 1), lsum_cons]
    · simp only [zero_add]
      congr 1
      exact lsum_congr q fun i => by rw [show i + 1 + m = i + (m + 1) by ring]
    · exact (intOn_cont_hp (continuous_pow m) N hc).const_mul _
    · exact intOn_cont_hp ((continuous_pow (m + 1)).mul (pe_continuous q)) N hc

theorem int_pe_hp (q : List ℚ) (N : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ z in Ici 0, pe q z * hp N (z + c) = lsum q (fun a => beta a N * hp (a + N + 1) c) := by
  have := int_pe_hp_aux q 0 N hc
  simp only [pow_zero, one_mul, add_zero] at this
  exact this

def pc (c : ℚ) (p : List ℚ) (t : ℝ) : ℝ := if 0 ≤ t ∧ t ≤ (c : ℝ) then pe p t else 0

def pf : List (ℚ × List ℚ) → ℝ → ℝ
  | [], _ => 0
  | x :: ρ, t => pc x.1 x.2 t + pf ρ t

@[simp] theorem pf_nil (t : ℝ) : pf [] t = 0 := rfl

theorem pf_cons (x : ℚ × List ℚ) (ρ : List (ℚ × List ℚ)) (t : ℝ) : pf (x :: ρ) t = pc x.1 x.2 t + pf ρ t := rfl

theorem pc_measurable (c : ℚ) (p : List ℚ) : Measurable (pc c p) :=
  Measurable.ite (measurableSet_Ici.inter measurableSet_Iic) (pe_continuous p).measurable measurable_const

theorem pc_bdd (c : ℚ) (p : List ℚ) : ∃ M, ∀ t, |pc c p t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := c)).exists_bound_of_continuousOn
    (pe_continuous p).continuousOn
  refine ⟨max M 0, fun t => ?_⟩
  unfold pc; split_ifs with h
  · have := hM t h; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  · simp

theorem pf_measurable (ρ : List (ℚ × List ℚ)) : Measurable (pf ρ) := by
  induction ρ with
  | nil => exact measurable_const
  | cons x ρ ih =>
    have e : pf (x :: ρ) = fun t => pc x.1 x.2 t + pf ρ t := funext fun t => pf_cons x ρ t
    rw [e]; exact (pc_measurable _ _).add ih

theorem pf_bdd (ρ : List (ℚ × List ℚ)) : ∃ M, ∀ t, |pf ρ t| ≤ M := by
  induction ρ with
  | nil => exact ⟨0, fun t => by simp⟩
  | cons x ρ ih =>
    obtain ⟨M1, h1⟩ := pc_bdd x.1 x.2
    obtain ⟨M2, h2⟩ := ih
    exact ⟨M1 + M2, fun t => by rw [pf_cons]; exact (abs_add_le _ _).trans (add_le_add (h1 t) (h2 t))⟩

theorem intOn_pf_mul (ρ : List (ℚ × List ℚ)) {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ t, 0 ≤ t → |φ t| ≤ C) (hs : ∀ t, 1 / 2 < t → φ t = 0) :
    IntegrableOn (fun t => pf ρ t * φ t) (Ici 0) := by
  obtain ⟨M, hM⟩ := pf_bdd ρ
  refine intOn_Ici_of_bdd ((pf_measurable ρ).mul hφ) (R := 1 / 2) (C := M * C) (fun t ht _ => ?_)
    (fun t ht => by rw [hs t ht, mul_zero])
  rw [abs_mul]; exact mul_le_mul (hM t) (hC t ht) (abs_nonneg _) ((abs_nonneg _).trans (hM t))

theorem intOn_pc_mul (c : ℚ) (p : List ℚ) {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ t, 0 ≤ t → |φ t| ≤ C) (hs : ∀ t, 1 / 2 < t → φ t = 0) :
    IntegrableOn (fun t => pc c p t * φ t) (Ici 0) := by
  have := intOn_pf_mul [(c, p)] hφ hC hs
  simpa [pf_cons] using this

theorem hp_shift_bdd (N : ℕ) {s : ℝ} (hs : 0 ≤ s) : ∀ t, 0 ≤ t → |hp N (t + s)| ≤ 1 :=
  fun t ht => hp_abs_le (by linarith)

theorem hp_shift_supp (N : ℕ) {s : ℝ} (hs : 0 ≤ s) : ∀ t, 1 / 2 < t → hp N (t + s) = 0 :=
  fun t ht => hp_zero_of_gt (by linarith)

theorem hp_shift_meas (N : ℕ) (s : ℝ) : Measurable fun t => hp N (t + s) :=
  (hp_measurable N).comp (measurable_id.add_const s)

theorem int_pc_hp (c : ℚ) (p : List ℚ) (hc : 0 ≤ (c : ℝ)) (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in Ici 0, pc c p t * hp N (t + s) =
      lsum p (fun a => beta a N * hp (a + N + 1) s) -
        lsum (pshift p c) (fun a => beta a N * hp (a + N + 1) (s + c)) := by
  set R : ℝ := 1 / 2 + c with hR
  have hR0 : 0 ≤ R := by rw [hR]; linarith
  have hsupp : ∀ t, R < t → hp N (t + s) = 0 := fun t ht => hp_zero_of_gt (by rw [hR] at ht; linarith)
  have hI1 := intOn_pc_mul c p (hp_shift_meas N s) (hp_shift_bdd N hs) (hp_shift_supp N hs)
  have hI2 := intOn_cont_hp (pe_continuous p) N hs
  rw [setIntegral_Ici_eq_interval hR0 (fun t ht => by rw [hsupp t ht, mul_zero]),
    ← intervalIntegral.integral_add_adjacent_intervals (b := (c : ℝ))
      (intervalIntegrable_of_intOn hI1 le_rfl hc) (intervalIntegrable_of_intOn hI1 hc hR0)]
  have e1 : ∫ t in (0:ℝ)..c, pc c p t * hp N (t + s) = ∫ t in (0:ℝ)..c, pe p t * hp N (t + s) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hc] at ht
    rw [pc, if_pos (show 0 ≤ t ∧ t ≤ (c:ℝ) from ht)]
  have e2 : ∫ t in (c:ℝ)..R, pc c p t * hp N (t + s) = 0 := by
    rw [intervalIntegral.integral_of_le (by rw [hR]; linarith)]
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0:ℝ)) (fun t ht => by
      show pc c p t * hp N (t + s) = 0
      rw [pc, if_neg (fun h : 0 ≤ t ∧ t ≤ (c:ℝ) => (not_le.mpr ht.1) h.2), zero_mul])]
    simp
  have e3 : ∫ t in (0:ℝ)..c, pe p t * hp N (t + s) =
      (∫ t in (0:ℝ)..R, pe p t * hp N (t + s)) - ∫ t in (c:ℝ)..R, pe p t * hp N (t + s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (c : ℝ))
      (intervalIntegrable_of_intOn hI2 le_rfl hc) (intervalIntegrable_of_intOn hI2 hc hR0)]
    ring
  have e4 : ∫ t in (0:ℝ)..R, pe p t * hp N (t + s) = lsum p (fun a => beta a N * hp (a + N + 1) s) := by
    rw [← setIntegral_Ici_eq_interval hR0 (fun t ht => by rw [hsupp t ht, mul_zero]), int_pe_hp p N hs]
  have e5 : ∫ t in (c:ℝ)..R, pe p t * hp N (t + s) =
      lsum (pshift p c) (fun a => beta a N * hp (a + N + 1) (s + c)) := by
    have h := intervalIntegral.integral_comp_add_right (fun t => pe p t * hp N (t + s)) (a := 0) (b := R - c)
      (c : ℝ)
    simp only [zero_add, sub_add_cancel] at h
    rw [← h, ← int_pe_hp (pshift p c) N (show 0 ≤ s + c by linarith)]
    rw [setIntegral_Ici_eq_interval (R := R - c) (by rw [hR]; linarith)
      (fun t ht => by rw [hp_zero_of_gt (by rw [hR] at ht; linarith), mul_zero])]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [pe_pshift]
    congr 2; ring
  rw [e1, e2, e3, e4, e5, add_zero]

def oneHv (N : ℕ) (s : ℝ) : List (ℚ × List ℚ) → ℝ
  | [] => 0
  | x :: ρ => (lsum x.2 (fun a => beta a N * hp (a + N + 1) s) -
      lsum (pshift x.2 x.1) (fun a => beta a N * hp (a + N + 1) (s + x.1))) + oneHv N s ρ

def PcsOK (ρ : List (ℚ × List ℚ)) : Prop := ∀ x ∈ ρ, 0 ≤ (x.1 : ℝ)

theorem int_pf_hp (ρ : List (ℚ × List ℚ)) (hρ : PcsOK ρ) (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in Ici 0, pf ρ t * hp N (t + s) = oneHv N s ρ := by
  induction ρ with
  | nil => simp [oneHv]
  | cons x ρ ih =>
    have e : (fun t => pf (x :: ρ) t * hp N (t + s)) =
        fun t => pc x.1 x.2 t * hp N (t + s) + pf ρ t * hp N (t + s) := by
      funext t; rw [pf_cons]; ring
    rw [e, integral_add, int_pc_hp x.1 x.2 (hρ x (List.mem_cons_self ..)) N hs,
      ih (fun y hy => hρ y (List.mem_cons_of_mem _ hy))]
    · rfl
    · exact intOn_pc_mul _ _ (hp_shift_meas N s) (hp_shift_bdd N hs) (hp_shift_supp N hs)
    · exact intOn_pf_mul _ (hp_shift_meas N s) (hp_shift_bdd N hs) (hp_shift_supp N hs)

end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSComb

section Src_Distinct67_WPF_MomDSCombQ

open MeasureTheory Set

noncomputable section

namespace Distinct67.WPF.MD

def gN (gI : Bool) (j : ℕ) : ℕ := j + ge gI

def gK (gI : Bool) (j : ℕ) : ℝ := cond gI ((2:ℝ) ^ j / ((j:ℝ) + 1)) ((2:ℝ) ^ j)

def gfun (gI : Bool) (j : ℕ) (x : ℝ) : ℝ := gK gI j * hp (gN gI j) x

theorem gK_mul_fact (gI : Bool) (j : ℕ) : gK gI j * ((gN gI j).factorial : ℝ) = (2:ℝ) ^ j * (j.factorial : ℝ) := by
  cases gI
  · simp [gK, gN, ge]
  · simp only [gK, gN, ge, cond]
    rw [Nat.factorial_succ]; push_cast
    have : ((j:ℝ) + 1) ≠ 0 := by positivity
    field_simp

theorem lsum_sub_fun (Q : List ℚ) (h k : ℕ → ℝ) : lsum Q (fun i => h i - k i) = lsum Q h - lsum Q k := by
  have := lsum_add_fun Q h (fun i => -1 * k i)
  rw [lsum_smul_fun] at this
  rw [show (fun i => h i - k i) = fun i => h i + -1 * k i from funext fun i => by ring, this]; ring

theorem lsum_comm (p q : List ℚ) (H : ℕ → ℕ → ℝ) :
    lsum p (fun a => lsum q (fun b => H a b)) = lsum q (fun b => lsum p (fun a => H a b)) := by
  induction p generalizing H with
  | nil => simp [lsum_zero_fun]
  | cons x p ih =>
    simp only [lsum_cons]
    rw [ih, lsum_add_fun, lsum_smul_fun]

def labs : List ℚ → ℝ
  | [] => 0
  | a :: Q => |(a : ℝ)| + labs Q

theorem lsum_abs_le (Q : List ℚ) {h : ℕ → ℝ} {B : ℝ} (hB : ∀ i, |h i| ≤ B) : |lsum Q h| ≤ labs Q * B := by
  induction Q generalizing h with
  | nil => simp [labs]
  | cons a Q ih =>
    simp only [lsum_cons, labs]
    calc |(a : ℝ) * h 0 + lsum Q (fun i => h (i + 1))| ≤ |(a:ℝ)| * B + labs Q * B := by
          refine (abs_add_le _ _).trans (add_le_add ?_ (ih fun i => hB (i + 1)))
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB 0) (abs_nonneg _)
      _ = (|(a:ℝ)| + labs Q) * B := by ring

structure Adm (φ : ℝ → ℝ) : Prop where
  meas : Measurable φ
  bdd : ∃ C, ∀ t, 0 ≤ t → |φ t| ≤ C
  supp : ∀ t, 1 / 2 < t → φ t = 0

theorem Adm.add {φ ψ : ℝ → ℝ} (h1 : Adm φ) (h2 : Adm ψ) : Adm fun t => φ t + ψ t := by
  obtain ⟨C1, hC1⟩ := h1.bdd
  obtain ⟨C2, hC2⟩ := h2.bdd
  exact ⟨h1.meas.add h2.meas, ⟨C1 + C2, fun t ht => (abs_add_le _ _).trans (add_le_add (hC1 t ht) (hC2 t ht))⟩,
    fun t ht => by rw [h1.supp t ht, h2.supp t ht, add_zero]⟩

theorem Adm.const_mul {φ : ℝ → ℝ} (h : Adm φ) (c : ℝ) : Adm fun t => c * φ t := by
  obtain ⟨C, hC⟩ := h.bdd
  exact ⟨measurable_const.mul h.meas, ⟨|c| * C, fun t ht => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC t ht) (abs_nonneg _)⟩,
    fun t ht => by rw [h.supp t ht, mul_zero]⟩

theorem adm_hp (N : ℕ) {s : ℝ} (hs : 0 ≤ s) : Adm fun t => hp N (t + s) :=
  ⟨hp_shift_meas N s, ⟨1, hp_shift_bdd N hs⟩, hp_shift_supp N hs⟩

theorem adm_lsum (Q : List ℚ) {H : ℕ → ℝ → ℝ} (hH : ∀ b, Adm (H b)) {B : ℝ} (hB : ∀ b t, 0 ≤ t → |H b t| ≤ B) :
    Adm fun t => lsum Q (fun b => H b t) := by
  refine ⟨?_, ⟨labs Q * B, fun t ht => lsum_abs_le Q fun i => hB i t ht⟩, fun t ht => ?_⟩
  · induction Q generalizing H with
    | nil => exact measurable_const
    | cons a Q ih =>
      simp only [lsum_cons]
      exact (measurable_const.mul (hH 0).meas).add (ih (fun b => hH (b + 1)) (fun b t ht => hB (b + 1) t ht))
  · rw [lsum_congr Q (k := fun _ => 0) fun b => (hH b).supp t ht, lsum_zero_fun]

theorem intOn_pf_adm (ρ : List (ℚ × List ℚ)) {φ : ℝ → ℝ} (hφ : Adm φ) :
    IntegrableOn (fun t => pf ρ t * φ t) (Ici 0) := by
  obtain ⟨C, hC⟩ := hφ.bdd
  exact intOn_pf_mul ρ hφ.meas hC hφ.supp

theorem integral_pf_lsum (ρ : List (ℚ × List ℚ)) (Q : List ℚ) {H : ℕ → ℝ → ℝ} (hH : ∀ b, Adm (H b)) {B : ℝ}
    (hB : ∀ b t, 0 ≤ t → |H b t| ≤ B) :
    ∫ t in Ici 0, pf ρ t * lsum Q (fun b => H b t) = lsum Q (fun b => ∫ t in Ici 0, pf ρ t * H b t) := by
  induction Q generalizing H with
  | nil => simp
  | cons a Q ih =>
    simp only [lsum_cons]
    have e : (fun t => pf ρ t * ((a : ℝ) * H 0 t + lsum Q (fun b => H (b + 1) t))) =
        fun t => (a : ℝ) * (pf ρ t * H 0 t) + pf ρ t * lsum Q (fun b => H (b + 1) t) := by
      funext t; ring
    rw [e, integral_add, integral_const_mul, ih (fun b => hH (b + 1)) (fun b t ht => hB (b + 1) t ht)]
    · exact (intOn_pf_adm ρ (hH 0)).const_mul _
    · exact intOn_pf_adm ρ (adm_lsum Q (fun b => hH (b + 1)) (fun b t ht => hB (b + 1) t ht))

theorem half_cast_le {c : ℚ} (h : c ≤ 1 / 2) : (c : ℝ) ≤ 1 / 2 := by
  have h' : ((c : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr h
  rwa [show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num] at h'

theorem half_cast_ge {c : ℚ} (h : 1 / 2 ≤ c) : 1 / 2 ≤ (c : ℝ) := by
  have h' : ((1 / 2 : ℚ) : ℝ) ≤ ((c : ℚ) : ℝ) := Rat.cast_le.mpr h
  rwa [show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num] at h'

theorem sumG_eq (gI : Bool) (j : ℕ) (c : ℚ) (hc : 0 ≤ (c:ℝ)) (q : List ℚ) :
    ((sumG gI j c q : ℚ) : ℝ) = gK gI j * lsum q (fun a => beta a (gN gI j) * hp (a + gN gI j + 1) c) := by
  unfold sumG
  split_ifs with h
  · have hc2 : (c : ℝ) ≤ 1 / 2 := half_cast_le h.le
    rw [show Mq j (j + 1 + ge gI) (1 / 2 - c) =
        ((2:ℚ) ^ j * ((Nat.factorial j : ℕ) : ℚ)) * (1 / 2 - c) ^ (j + 1 + ge gI) /
          ((Nat.factorial (j + 1 + ge gI) : ℕ) : ℚ) from rfl, sumM_eq, lsum_borel, ← lsum_smul_fun]
    refine lsum_congr q fun i => ?_
    have hfact := gK_mul_fact gI j
    have e1 : j + 1 + ge gI + i = i + gN gI j + 1 := by simp only [gN]; ring
    rw [e1, hp, if_pos (by linarith), beta]
    push_cast
    rw [← hfact]
    have : ((i + gN gI j + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · have hc2 : 1 / 2 ≤ (c : ℝ) := half_cast_ge (not_lt.mp h)
    rw [lsum_congr q (k := fun _ => 0) fun a => by rw [hp_succ_of_ge hc2, mul_zero], lsum_zero_fun]
    simp

theorem oneG_eq (gI : Bool) (j : ℕ) (ρ : List (ℚ × List ℚ)) (hρ : PcsOK ρ) :
    ((oneG gI j ρ : ℚ) : ℝ) = gK gI j * oneHv (gN gI j) 0 ρ := by
  induction ρ with
  | nil => simp [oneG, oneHv]
  | cons x ρ ih =>
    have e : oneG gI j (x :: ρ) = sumG gI j 0 x.2 - sumG gI j x.1 (pshift x.2 x.1) + oneG gI j ρ := rfl
    rw [e]
    push_cast
    rw [ih (fun y hy => hρ y (List.mem_cons_of_mem _ hy)), sumG_eq gI j 0 (by simp),
      sumG_eq gI j x.1 (hρ x (List.mem_cons_self ..))]
    simp only [oneHv, zero_add, Rat.cast_zero]
    ring

theorem oneG_int (gI : Bool) (j : ℕ) (ρ : List (ℚ × List ℚ)) (hρ : PcsOK ρ) :
    ((oneG gI j ρ : ℚ) : ℝ) = ∫ t in Ici 0, pf ρ t * gfun gI j t := by
  rw [oneG_eq gI j ρ hρ, ← int_pf_hp ρ hρ (gN gI j) le_rfl, ← integral_const_mul]
  congr 1; funext t; simp only [gfun, add_zero]; ring

def kab (N a b : ℕ) : ℝ := beta b N * beta a (b + N + 1)

theorem convG_eq (gI : Bool) (j : ℕ) (c : ℚ) (hc : 0 ≤ (c:ℝ)) (q1 q2 : List ℚ) :
    ((convG gI j c q1 q2 : ℚ) : ℝ) = gK gI j *
      lsum q1 (fun a => lsum q2 (fun b => kab (gN gI j) a b * hp (a + b + gN gI j + 2) c)) := by
  unfold convG
  split_ifs with h
  · have hc2 : (c : ℝ) ≤ 1 / 2 := half_cast_le h.le
    rw [show Mq j (j + 2 + ge gI) (1 / 2 - c) =
        ((2:ℚ) ^ j * ((Nat.factorial j : ℕ) : ℚ)) * (1 / 2 - c) ^ (j + 2 + ge gI) /
          ((Nat.factorial (j + 2 + ge gI) : ℕ) : ℚ) from rfl, sumM_eq, lsum_pmul, lsum_borel, ← lsum_smul_fun]
    refine lsum_congr q1 fun a => ?_
    rw [lsum_borel, ← lsum_smul_fun, ← lsum_smul_fun]
    refine lsum_congr q2 fun b => ?_
    have hfact := gK_mul_fact gI j
    have e1 : j + 2 + ge gI + (a + b) = a + b + gN gI j + 2 := by simp only [gN]; ring
    rw [e1, hp, if_pos (by linarith), kab, beta, beta]
    push_cast
    rw [← hfact]
    have h1 : ((b + gN gI j + 1).factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((a + (b + gN gI j + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
    have e2 : a + (b + gN gI j + 1) + 1 = a + b + gN gI j + 2 := by ring
    rw [e2] at h2 ⊢
    field_simp
  · have hc2 : 1 / 2 ≤ (c : ℝ) := half_cast_ge (not_lt.mp h)
    rw [lsum_congr q1 (k := fun _ => 0) fun a => by
      rw [lsum_congr q2 (k := fun _ => 0) fun b => by rw [hp_succ_of_ge hc2, mul_zero], lsum_zero_fun],
      lsum_zero_fun]
    simp

def pairV (N : ℕ) (x y : ℚ × List ℚ) : ℝ :=
  let H := fun (C : ℝ) (q1 q2 : List ℚ) => lsum q1 (fun a => lsum q2 (fun b => kab N a b * hp (a + b + N + 2) C))
  H 0 x.2 y.2 - H x.1 (pshift x.2 x.1) y.2 - H y.1 x.2 (pshift y.2 y.1) + H (x.1 + y.1) (pshift x.2 x.1) (pshift y.2 y.1)

theorem pairG_eq (gI : Bool) (j : ℕ) (x y : ℚ × List ℚ) (hx : 0 ≤ (x.1:ℝ)) (hy : 0 ≤ (y.1:ℝ)) :
    ((pairG gI j x y : ℚ) : ℝ) = gK gI j * pairV (gN gI j) x y := by
  unfold pairG
  push_cast
  rw [convG_eq gI j 0 (by simp), convG_eq gI j x.1 hx, convG_eq gI j y.1 hy,
    convG_eq gI j (x.1 + y.1) (by push_cast; linarith)]
  simp only [pairV, Rat.cast_zero, Rat.cast_add]
  ring

def twoV (N : ℕ) (ρ1 ρ2 : List (ℚ × List ℚ)) : ℝ := (ρ1.map fun x => (ρ2.map fun y => pairV N x y).sum).sum

theorem rowG_eq (gI : Bool) (j : ℕ) (x : ℚ × List ℚ) (hx : 0 ≤ (x.1:ℝ)) (ρ2 : List (ℚ × List ℚ))
    (h2 : PcsOK ρ2) :
    ((List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairG gI j x y + ih2) ρ2 : ℚ) : ℝ) =
      gK gI j * (ρ2.map fun y => pairV (gN gI j) x y).sum := by
  induction ρ2 with
  | nil => simp
  | cons y ρ2 ih2 =>
    show ((pairG gI j x y + List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairG gI j x y + ih2) ρ2 : ℚ) : ℝ) = _
    push_cast
    rw [pairG_eq gI j x y hx (h2 y (List.mem_cons_self ..)), ih2 (fun z hz => h2 z (List.mem_cons_of_mem _ hz))]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem twoG_eq (gI : Bool) (j : ℕ) (ρ1 ρ2 : List (ℚ × List ℚ)) (h1 : PcsOK ρ1) (h2 : PcsOK ρ2) :
    ((twoG gI j ρ1 ρ2 : ℚ) : ℝ) = gK gI j * twoV (gN gI j) ρ1 ρ2 := by
  induction ρ1 with
  | nil => simp [twoG, twoV]
  | cons x ρ1 ih =>
    have e : twoG gI j (x :: ρ1) ρ2 =
        List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairG gI j x y + ih2) ρ2 + twoG gI j ρ1 ρ2 := rfl
    rw [e]; push_cast
    rw [ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy)), twoV, twoV, List.map_cons, List.sum_cons, mul_add,
      rowG_eq gI j x (h1 x (List.mem_cons_self ..)) ρ2 h2]

theorem inner_eq (gI : Bool) (j : ℕ) (ρ2 : List (ℚ × List ℚ)) (h2 : PcsOK ρ2) {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in Ici 0, pf ρ2 t * gfun gI j (s + t) = gK gI j * oneHv (gN gI j) s ρ2 := by
  rw [← int_pf_hp ρ2 h2 (gN gI j) hs, ← integral_const_mul]
  congr 1; funext t; simp only [gfun]; rw [add_comm s t]; ring

theorem beta_nonneg (a N : ℕ) : 0 ≤ beta a N := by unfold beta; positivity

theorem beta_le_one (a N : ℕ) : beta a N ≤ 1 := by
  unfold beta
  rw [div_le_one (by positivity)]
  have h1 := Nat.factorial_mul_factorial_dvd_factorial_add a N
  have h2 : (a + N).factorial ≤ (a + N + 1).factorial := Nat.factorial_le (Nat.le_succ _)
  have h3 := Nat.le_of_dvd (Nat.factorial_pos _) h1
  exact_mod_cast h3.trans h2

theorem hp_beta_bdd (N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ b t, 0 ≤ t → |beta b N * hp (b + N + 1) (t + C)| ≤ 1 := by
  intro b t ht
  rw [abs_mul, abs_of_nonneg (beta_nonneg b N)]
  exact mul_le_one₀ (beta_le_one b N) (abs_nonneg _) (hp_abs_le (by linarith))

theorem adm_beta_hp (N : ℕ) {C : ℝ} (hC : 0 ≤ C) (b : ℕ) : Adm fun t => beta b N * hp (b + N + 1) (t + C) :=
  (adm_hp _ hC).const_mul _

theorem int_pf_lsum_hp (ρ1 : List (ℚ × List ℚ)) (h1 : PcsOK ρ1) (q : List ℚ) (N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∫ s in Ici 0, pf ρ1 s * lsum q (fun b => beta b N * hp (b + N + 1) (s + C)) =
      lsum q (fun b => beta b N * oneHv (b + N + 1) C ρ1) := by
  rw [integral_pf_lsum ρ1 q (adm_beta_hp N hC) (hp_beta_bdd N hC)]
  refine lsum_congr q fun b => ?_
  rw [← int_pf_hp ρ1 h1 _ hC, ← integral_const_mul]
  congr 1; funext s; ring

theorem lsum_beta_oneHv (q : List ℚ) (N : ℕ) (C : ℝ) (x : ℚ × List ℚ) (ρ1 : List (ℚ × List ℚ)) :
    lsum q (fun b => beta b N * oneHv (b + N + 1) C (x :: ρ1)) =
      (lsum x.2 (fun a => lsum q (fun b => kab N a b * hp (a + b + N + 2) C)) -
        lsum (pshift x.2 x.1) (fun a => lsum q (fun b => kab N a b * hp (a + b + N + 2) (C + x.1)))) +
      lsum q (fun b => beta b N * oneHv (b + N + 1) C ρ1) := by
  simp only [oneHv, mul_add, mul_sub]
  rw [lsum_add_fun, lsum_sub_fun]
  congr 2
  · rw [lsum_comm]
    refine lsum_congr q fun b => ?_
    rw [← lsum_smul_fun]
    refine lsum_congr x.2 fun a => ?_
    rw [kab, show a + (b + N + 1) + 1 = a + b + N + 2 by ring]; ring
  · rw [lsum_comm]
    refine lsum_congr q fun b => ?_
    rw [← lsum_smul_fun]
    refine lsum_congr _ fun a => ?_
    rw [kab, show a + (b + N + 1) + 1 = a + b + N + 2 by ring]; ring

theorem col_eq (N : ℕ) (y : ℚ × List ℚ) (ρ1 : List (ℚ × List ℚ)) :
    (ρ1.map fun x => pairV N x y).sum =
      lsum y.2 (fun b => beta b N * oneHv (b + N + 1) 0 ρ1) -
        lsum (pshift y.2 y.1) (fun b => beta b N * oneHv (b + N + 1) y.1 ρ1) := by
  induction ρ1 with
  | nil => simp [oneHv, lsum_zero_fun]
  | cons x ρ1 ih =>
    rw [List.map_cons, List.sum_cons, ih, lsum_beta_oneHv, lsum_beta_oneHv]
    simp only [pairV, zero_add]
    rw [show ((y.1 : ℝ) + x.1) = ((x.1 : ℚ) : ℝ) + y.1 by ring]
    ring

theorem list_sum_comm {α β : Type*} (l1 : List α) (l2 : List β) (F : α → β → ℝ) :
    (l1.map fun x => (l2.map fun y => F x y).sum).sum = (l2.map fun y => (l1.map fun x => F x y).sum).sum := by
  induction l1 with
  | nil => simp
  | cons x l1 ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

theorem adm_lsum_hp (q : List ℚ) (N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    Adm fun s => lsum q (fun b => beta b N * hp (b + N + 1) (s + C)) :=
  adm_lsum q (fun b => adm_beta_hp N hC b) (hp_beta_bdd N hC)

theorem adm_oneHv (N : ℕ) (ρ : List (ℚ × List ℚ)) (hρ : PcsOK ρ) : Adm fun s => oneHv N s ρ := by
  induction ρ with
  | nil => exact ⟨measurable_const, ⟨0, fun t _ => by simp [oneHv]⟩, fun t _ => rfl⟩
  | cons x ρ ih =>
    have hA := adm_lsum_hp x.2 N (C := 0) le_rfl
    have hB := adm_lsum_hp (pshift x.2 x.1) N (hρ x (List.mem_cons_self ..))
    have := (hA.add (hB.const_mul (-1))).add (ih fun y hy => hρ y (List.mem_cons_of_mem _ hy))
    have e : (fun s => oneHv N s (x :: ρ)) = fun t =>
        (lsum x.2 (fun b => beta b N * hp (b + N + 1) (t + 0)) +
          -1 * lsum (pshift x.2 x.1) (fun b => beta b N * hp (b + N + 1) (t + x.1))) + oneHv N t ρ := by
      funext s; simp only [oneHv, add_zero]; ring
    rw [e]; exact this

theorem twoG_int (gI : Bool) (j : ℕ) (ρ1 ρ2 : List (ℚ × List ℚ)) (h1 : PcsOK ρ1) (h2 : PcsOK ρ2) :
    ((twoG gI j ρ1 ρ2 : ℚ) : ℝ) = ∫ s in Ici 0, pf ρ1 s * ∫ t in Ici 0, pf ρ2 t * gfun gI j (s + t) := by
  rw [setIntegral_congr_fun measurableSet_Ici (g := fun s => gK gI j * (pf ρ1 s * oneHv (gN gI j) s ρ2))
    (fun s hs => by simp only; rw [inner_eq gI j ρ2 h2 hs]; ring), integral_const_mul, twoG_eq gI j ρ1 ρ2 h1 h2]
  congr 1
  rw [twoV, list_sum_comm]
  induction ρ2 with
  | nil => simp [oneHv]
  | cons y ρ2 ih =>
    have h2' : PcsOK ρ2 := fun z hz => h2 z (List.mem_cons_of_mem _ hz)
    have hy : 0 ≤ (y.1 : ℝ) := h2 y (List.mem_cons_self ..)
    have e : (fun s => pf ρ1 s * oneHv (gN gI j) s (y :: ρ2)) = fun s =>
        (pf ρ1 s * lsum y.2 (fun b => beta b (gN gI j) * hp (b + gN gI j + 1) (s + 0)) -
          pf ρ1 s * lsum (pshift y.2 y.1) (fun b => beta b (gN gI j) * hp (b + gN gI j + 1) (s + y.1))) +
          pf ρ1 s * oneHv (gN gI j) s ρ2 := by
      funext s; simp only [oneHv, add_zero]; ring
    rw [e, integral_add, integral_sub, int_pf_lsum_hp ρ1 h1 _ _ le_rfl, int_pf_lsum_hp ρ1 h1 _ _ hy, ← ih h2',
      List.map_cons, List.sum_cons, col_eq]
    · exact intOn_pf_adm ρ1 (adm_lsum_hp _ _ le_rfl)
    · exact intOn_pf_adm ρ1 (adm_lsum_hp _ _ hy)
    · exact (intOn_pf_adm ρ1 (adm_lsum_hp _ _ le_rfl)).sub (intOn_pf_adm ρ1 (adm_lsum_hp _ _ hy))
    · exact intOn_pf_adm ρ1 (adm_oneHv _ ρ2 h2')

end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSCombQ

section Src_Distinct67_WPF_MomDSInt

open MeasureTheory Set

noncomputable section

namespace Distinct67.WPF.MD

def eA (d r : ℕ) : (Fin d → ℝ) × (Fin r → ℝ) ≃ᵐ (Fin (d + r) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin r => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (d + r) => ℝ) finSumFinEquiv)

theorem eA_apply (d r : ℕ) (x : (Fin d → ℝ) × (Fin r → ℝ)) : eA d r x = Fin.append x.1 x.2 := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    simp [eA, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  | right j =>
    simp [eA, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]

theorem eA_mp (d r : ℕ) : MeasurePreserving (eA d r) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin (d + r) => ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin d ⊕ Fin r => ℝ))

theorem integral_append {d r : ℕ} {F : (Fin (d + r) → ℝ) → ℝ} (hF : Integrable F) :
    Integrable (fun u : Fin d → ℝ => ∫ v : Fin r → ℝ, F (Fin.append u v)) ∧
      ∫ w, F w = ∫ u : Fin d → ℝ, ∫ v : Fin r → ℝ, F (Fin.append u v) := by
  have hmp := eA_mp d r
  have hFe : Integrable (F ∘ eA d r) ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin r → ℝ))) :=
    (hmp.integrable_comp_emb (eA d r).measurableEmbedding).mpr hF
  have hcomp : (F ∘ eA d r) = fun x => F (Fin.append x.1 x.2) := by
    funext x; simp only [Function.comp_apply, eA_apply]
  rw [hcomp] at hFe
  refine ⟨hFe.integral_prod_left, ?_⟩
  rw [← hmp.integral_comp' F]
  simp_rw [eA_apply]
  exact integral_prod (fun x : (Fin d → ℝ) × (Fin r → ℝ) => F (Fin.append x.1 x.2)) hFe

theorem append_mem_Ici {k m : ℕ} (y : Fin k → ℝ) (z : Fin m → ℝ) :
    Fin.append y z ∈ Ici (0 : Fin (k + m) → ℝ) ↔ y ∈ Ici 0 ∧ z ∈ Ici 0 := by
  simp only [mem_Ici, Pi.le_def, Pi.zero_apply]
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd m i), fun j => by simpa using h (Fin.natAdd k j)⟩
  · rintro ⟨h1, h2⟩ i
    induction i using Fin.addCases with
    | left i => simpa using h1 i
    | right j => simpa using h2 j

theorem setIntegral_Ici_append {k m : ℕ} (G : (Fin (k + m) → ℝ) → ℝ) (hG : IntegrableOn G (Ici 0)) :
    ∫ x in Ici 0, G x = ∫ y in Ici (0 : Fin k → ℝ), ∫ z in Ici (0 : Fin m → ℝ), G (Fin.append y z) := by
  rw [← integral_indicator measurableSet_Ici, (integral_append (hG.integrable_indicator measurableSet_Ici)).2,
    ← integral_indicator measurableSet_Ici]
  congr 1; funext y
  by_cases hy : y ∈ Ici (0 : Fin k → ℝ)
  · rw [indicator_of_mem hy, ← integral_indicator measurableSet_Ici]
    congr 1; funext z
    by_cases hz : z ∈ Ici (0 : Fin m → ℝ)
    · rw [indicator_of_mem ((append_mem_Ici y z).mpr ⟨hy, hz⟩), indicator_of_mem hz]
    · rw [indicator_of_notMem (fun h => hz ((append_mem_Ici y z).mp h).2), indicator_of_notMem hz]
  · rw [indicator_of_notMem hy]
    rw [integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)]
    rw [indicator_of_notMem (fun h => hy ((append_mem_Ici y z).mp h).1)]
    rfl

theorem setIntegral_Ici_perm {r : ℕ} (F : (Fin r → ℝ) → ℝ) (π : Equiv.Perm (Fin r)) :
    ∫ u in Ici (0 : Fin r → ℝ), F (fun i => u (π i)) = ∫ u in Ici (0 : Fin r → ℝ), F u := by
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin r => ℝ) π.symm
  set e := MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) π.symm
  have he : ∀ u : Fin r → ℝ, e u = fun i => u (π i) := by
    intro u; funext i
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin r => ℝ) π.symm u (π i)
    simpa using this
  have hmem : ∀ u : Fin r → ℝ, (fun i => u (π i)) ∈ Ici (0 : Fin r → ℝ) ↔ u ∈ Ici 0 := by
    intro u
    simp only [mem_Ici, Pi.le_def, Pi.zero_apply]
    exact ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
  have : (fun u => (Ici (0 : Fin r → ℝ)).indicator (fun u => F (fun i => u (π i))) u) =
      fun u => (Ici (0 : Fin r → ℝ)).indicator F (e u) := by
    funext u
    rw [he]
    by_cases h : u ∈ Ici (0 : Fin r → ℝ)
    · rw [indicator_of_mem h, indicator_of_mem ((hmem u).mpr h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((hmem u).mp h'))]
  rw [this]
  exact hmp.integral_comp' (f := e) _

theorem exists_perm_of_card_eq {n : ℕ} (S T : Finset (Fin n)) (h : S.card = T.card) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, π i ∈ T ↔ i ∈ S := by
  classical
  have e1 : { x // x ∈ S } ≃ { x // x ∈ T } := Fintype.equivOfCardEq (by simp [h])
  have hc : Fintype.card { x // ¬x ∈ S } = Fintype.card { x // ¬x ∈ T } := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]; simp [h]
  have e2 : { x // ¬x ∈ S } ≃ { x // ¬x ∈ T } := Fintype.equivOfCardEq hc
  refine ⟨Equiv.subtypeCongr e1 e2, fun i => ?_⟩
  by_cases hi : i ∈ S
  · have : Equiv.subtypeCongr e1 e2 i = e1 ⟨i, hi⟩ := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl, hi]
    rw [this]; exact ⟨fun _ => hi, fun _ => (e1 ⟨i, hi⟩).2⟩
  · have : Equiv.subtypeCongr e1 e2 i = e2 ⟨i, hi⟩ := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl, hi]
    rw [this]; exact ⟨fun h' => absurd h' (e2 ⟨i, hi⟩).2, fun h' => absurd h' hi⟩

theorem setIntegral_Ici_fin0 (H : (Fin 0 → ℝ) → ℝ) : ∫ x in Ici (0 : Fin 0 → ℝ), H x = H 0 := by
  have : Ici (0 : Fin 0 → ℝ) = univ := eq_univ_of_forall fun x => by intro i; exact Fin.elim0 i
  rw [this, Measure.restrict_univ, MeasureTheory.volume_pi, Measure.pi_of_empty _ 0, integral_dirac]

theorem setIntegral_Ici_fin1 (H : (Fin 1 → ℝ) → ℝ) :
    ∫ x in Ici (0 : Fin 1 → ℝ), H x = ∫ t in Ici (0 : ℝ), H (fun _ => t) := by
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
  have h := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).integral_comp' ((Ici (0 : Fin 1 → ℝ)).indicator H)
  refine h.symm.trans ?_
  congr 1; funext t
  have e : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm t = fun _ => t := rfl
  rw [e]
  by_cases ht : 0 ≤ t
  · rw [indicator_of_mem (show (fun _ => t) ∈ Ici (0 : Fin 1 → ℝ) from fun _ => ht),
      indicator_of_mem (show t ∈ Ici (0:ℝ) from ht)]
  · rw [indicator_of_notMem (show (fun _ => t) ∉ Ici (0 : Fin 1 → ℝ) from fun h => ht (h 0)),
      indicator_of_notMem (show t ∉ Ici (0:ℝ) from ht)]

end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSInt

section Src_Distinct67_WPF_MomDSBlock

open MeasureTheory Set

noncomputable section

namespace Distinct67.WPF.MD

def wS {n : ℕ} (S : Finset (Fin n)) (w : ℕ) (x : Fin n → ℝ) : ℝ :=
  if w = 0 then 1
  else if w = 1 then 1 / 2 - ∑ i ∈ Sᶜ, x i + (∑ i ∈ Sᶜ, x i) ^ 2 / 2 - ∑ i ∈ Sᶜ, x i ^ 2
  else ∑ i ∈ Sᶜ, x i

def Lam {n : ℕ} (F : (Fin n → ℝ) → ℝ) (S : Finset (Fin n)) (w : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∫ x in Ici (0 : Fin n → ℝ), F x * wS S w x * φ (∑ i ∈ S, x i)

def bval : BD → (ℝ → ℝ) → ℝ
  | BD.a α, φ => (α : ℝ) * φ 0
  | BD.r s ρ, φ => (s : ℝ) * ∫ t in Ici 0, pf ρ t * φ t

def BlockOK (L : LD) {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ S : Finset (Fin n), ∀ w, w < 3 → ∀ φ, Adm φ → Lam F S w φ = bval (bdata L S.card w) φ) ∧
    ∀ k w s ρ, bdata L k w = BD.r s ρ → PcsOK ρ

theorem w0_zero : w0 0 = 1 := rfl
theorem w0_one : w0 1 = 1 / 2 := rfl
theorem w0_two : w0 2 = 0 := rfl
theorem wJ_zero : wJ 0 = [1] := rfl
theorem wJ_one : wJ 1 = [1 / 2, -1, -1 / 2] := rfl
theorem wJ_two : wJ 2 = [0, 1] := rfl

theorem w0_cast (w : ℕ) (hw : w < 3) : ((w0 w : ℚ) : ℝ) = if w = 0 then 1 else if w = 1 then 1 / 2 else 0 := by
  interval_cases w <;> simp [w0_zero, w0_one, w0_two]

theorem wS_univ {n : ℕ} (w : ℕ) (hw : w < 3) (x : Fin n → ℝ) : wS Finset.univ w x = ((w0 w : ℚ) : ℝ) := by
  rw [w0_cast w hw]; simp [wS]

theorem intOn_Ici_box {n : ℕ} {G : (Fin n → ℝ) → ℝ} (hG : Measurable G) {C R : ℝ}
    (hb : ∀ x ∈ Ici (0 : Fin n → ℝ), |G x| ≤ C) (hs : ∀ x ∈ Ici (0 : Fin n → ℝ), G x ≠ 0 → ∀ i, x i ≤ R) :
    IntegrableOn G (Ici 0) := by
  have h1 : IntegrableOn ((Ici (0 : Fin n → ℝ)).indicator G) (Ici 0) := by
    refine integrableOn_Ici_of_bdd (C := max C 0) (R := R)
      (hG.indicator measurableSet_Ici).aestronglyMeasurable (fun x _ => ?_) (fun x hx => ?_)
    · by_cases h : x ∈ Ici (0 : Fin n → ℝ)
      · rw [indicator_of_mem h]; exact (hb x h).trans (le_max_left _ _)
      · rw [indicator_of_notMem h]; simp
    · have h : x ∈ Ici (0 : Fin n → ℝ) := by
        by_contra h; exact hx (indicator_of_notMem h _)
      rw [indicator_of_mem h] at hx
      exact fun i => ⟨h i, hs x h hx i⟩
  exact h1.congr_fun (fun x hx => indicator_of_mem hx _) measurableSet_Ici

theorem mem_Ici_iff {n : ℕ} (x : Fin n → ℝ) : x ∈ Ici (0 : Fin n → ℝ) ↔ ∀ i, 0 ≤ x i := by
  simp [mem_Ici, Pi.le_def]

theorem sum_nonneg_of_Ici {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Ici (0 : Fin n → ℝ)) (S : Finset (Fin n)) :
    0 ≤ ∑ i ∈ S, x i := Finset.sum_nonneg fun i _ => (mem_Ici_iff x).mp hx i

theorem wS_measurable {n : ℕ} (S : Finset (Fin n)) (w : ℕ) : Measurable (wS S w) := by
  unfold wS
  split_ifs
  · exact measurable_const
  · fun_prop
  · fun_prop

theorem wS_abs_le {n : ℕ} (S : Finset (Fin n)) (w : ℕ) {x : Fin n → ℝ} (hx : x ∈ Ici (0 : Fin n → ℝ))
    (hs : ∑ i, x i ≤ 1) : |wS S w x| ≤ 4 := by
  have h0 : ∀ i, 0 ≤ x i := (mem_Ici_iff x).mp hx
  have hX0 : 0 ≤ ∑ i ∈ Sᶜ, x i := Finset.sum_nonneg fun i _ => h0 i
  have hX1 : ∑ i ∈ Sᶜ, x i ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => h0 i).trans hs
  have hQ0 : 0 ≤ ∑ i ∈ Sᶜ, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hQ1 : ∑ i ∈ Sᶜ, x i ^ 2 ≤ (∑ i ∈ Sᶜ, x i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun j => x i * x j) (fun j _ => mul_nonneg (h0 i) (h0 j)) hi
  unfold wS
  split_ifs
  · norm_num
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> linarith

theorem blockOK_E : BlockOK LD.E (fun _ : Fin 0 → ℝ => (1 : ℝ)) := by
  refine ⟨fun S w hw φ _ => ?_, fun k w s ρ h => by simp [bdata] at h⟩
  have hS : S = Finset.univ := Subsingleton.elim _ _
  subst hS
  rw [Lam, setIntegral_Ici_fin0, wS_univ w hw]
  simp [bdata, bval]

theorem intOn_pf_cont (ps : List (ℚ × List ℚ)) {h : ℝ → ℝ} (hh : Continuous h) (hps : ∀ x ∈ ps, (x.1 : ℝ) ≤ 1) :
    IntegrableOn (fun t => pf ps t * h t) (Ici 0) := by
  obtain ⟨M, hM⟩ := pf_bdd ps
  obtain ⟨Mh, hMh⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hh.continuousOn
  refine intOn_Ici_of_bdd ((pf_measurable ps).mul hh.measurable) (R := 1) (C := M * Mh) (fun t ht0 ht1 => ?_)
    (fun t ht => ?_)
  · rw [abs_mul]
    have := hMh t ⟨ht0, ht1⟩; rw [Real.norm_eq_abs] at this
    exact mul_le_mul (hM t) this (abs_nonneg _) ((abs_nonneg _).trans (hM t))
  · suffices pf ps t = 0 by rw [this, zero_mul]
    clear hM
    induction ps with
    | nil => rfl
    | cons x ps ih =>
      rw [pf_cons, ih (fun y hy => hps y (List.mem_cons_of_mem _ hy)), pc,
        if_neg (fun h => by linarith [h.2, hps x (List.mem_cons_self ..)]), add_zero]

theorem momJ_eq (ps : List (ℚ × List ℚ)) (hps : PcsOK ps) (hps1 : ∀ x ∈ ps, (x.1 : ℝ) ≤ 1) (q : List ℚ) :
    ((momJ ps q : ℚ) : ℝ) = ∫ t in Ici 0, pf ps t * pe q t := by
  induction ps with
  | nil => simp [momJ]
  | cons x ps ih =>
    have e : momJ (x :: ps) q = pintM (pmul x.2 q) 0 x.1 + momJ ps q := rfl
    have hx := hps x (List.mem_cons_self ..)
    have e2 : (fun t => pf (x :: ps) t * pe q t) = fun t => pc x.1 x.2 t * pe q t + pf ps t * pe q t := by
      funext t; rw [pf_cons]; ring
    rw [e, Rat.cast_add, ih (fun y hy => hps y (List.mem_cons_of_mem _ hy))
      (fun y hy => hps1 y (List.mem_cons_of_mem _ hy)), e2, integral_add, pintM_eq]
    · congr 1
      rw [setIntegral_Ici_eq_interval hx (fun t ht => by
        rw [pc, if_neg (fun h => not_le.mpr ht h.2), zero_mul])]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hx] at ht
      simp only [pc, if_pos (show 0 ≤ t ∧ t ≤ (x.1 : ℝ) from ht), pe_pmul, pow_zero, one_mul]
    · have := intOn_pf_cont [x] (pe_continuous q) (fun y hy => by
        rw [List.mem_singleton] at hy; rw [hy]; exact hps1 x (List.mem_cons_self ..))
      simp only [pf_cons, pf_nil, add_zero] at this; exact this
    · exact intOn_pf_cont ps (pe_continuous q) (fun y hy => hps1 y (List.mem_cons_of_mem _ hy))

theorem wJ_eq (w : ℕ) (hw : w < 3) (t : ℝ) :
    wS (∅ : Finset (Fin 1)) w (fun _ => t) = pe (wJ w) t := by
  interval_cases w <;> simp [wS, wJ_zero, wJ_one, wJ_two, pe_cons] <;> ring

theorem finset_fin1 (S : Finset (Fin 1)) : S = ∅ ∨ S = Finset.univ := by
  rcases Finset.eq_empty_or_nonempty S with h | ⟨i, hi⟩
  · exact Or.inl h
  · right; ext j
    simp only [Finset.mem_univ, iff_true]
    rwa [Subsingleton.elim j i]

theorem blockOK_J (ps : List (ℚ × List ℚ)) (hps : PcsOK ps) (hps1 : ∀ x ∈ ps, (x.1 : ℝ) ≤ 1) (σ : ℝ → ℝ)
    (hσ : ∀ t, 0 < t → σ t = pf ps t) : BlockOK (LD.J ps) (fun x : Fin 1 → ℝ => σ (x 0)) := by
  have hae : ∀ G : ℝ → ℝ, ∫ t in Ici 0, σ t * G t = ∫ t in Ici 0, pf ps t * G t := by
    intro G
    rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [hσ t ht]
  refine ⟨fun S w hw φ hφ => ?_, fun k w s ρ h => ?_⟩
  · rw [Lam, setIntegral_Ici_fin1]
    rcases finset_fin1 S with rfl | rfl
    · simp only [Finset.sum_empty, Finset.card_empty]
      rw [show bdata (LD.J ps) 0 w = BD.a (momJ ps (wJ w)) from rfl, bval,
        momJ_eq ps hps hps1, ← hae, ← integral_mul_const]
      congr 1; funext t; rw [wJ_eq w hw]
    · rw [Finset.card_univ, Fintype.card_fin, show bdata (LD.J ps) 1 w = BD.r (w0 w) ps from rfl, bval, ← hae,
        ← integral_const_mul]
      congr 1; funext t
      rw [wS_univ w hw]
      have : ∑ i ∈ (Finset.univ : Finset (Fin 1)), (fun _ : Fin 1 => t) i = t := by simp
      rw [this]; ring
  · cases k with
    | zero => simp [bdata] at h
    | succ k =>
      simp only [bdata, BD.r.injEq] at h
      rw [← h.2]; exact hps

end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSBlock
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
