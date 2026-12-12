/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part23
section Src_BHB_Arith_LCListAux1
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith
theorem cut_levels_aux {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {T : ℝ} (hT : 1 ≤ T) :
    T ^ θ ≤ c0 θ T ∧ c0 θ T ≤ Real.sqrt T ∧ Real.sqrt T ≤ zcut θ T ∧ zcut θ T ≤ A0 θ T ∧
    c0 θ T * zcut θ T = A0 θ T ∧ c0 θ T * A0 θ T = X0 θ T ∧ X0 θ T ≤ zcut θ T * A0 θ T ∧
    X0 θ T ≤ A0 θ T * Real.sqrt T ∧ T ^ θ * Wsc θ T ^ 2 = X1 θ T ∧ 1 ≤ Wsc θ T ∧ 1 ≤ c0 θ T := by
  have hT0 : 0 < T := by linarith
  have he : eps θ = (1 - 2 * θ) / 40 := rfl
  have hmono : ∀ a b : ℝ, a ≤ b → T ^ a ≤ T ^ b :=
    fun a b h => Real.rpow_le_rpow_of_exponent_le hT h
  have hsqrt : Real.sqrt T = T ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
  unfold c0 zcut A0 X0 Wsc X1
  rw [hsqrt]
  refine ⟨hmono _ _ ?_, hmono _ _ ?_, hmono _ _ ?_, hmono _ _ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he]; linarith
  · rw [he]; linarith
  · rw [he]; linarith
  · rw [he]; linarith
  · rw [← Real.rpow_add hT0]; congr 1; ring
  · rw [← Real.rpow_add hT0]; congr 1; ring
  · rw [← Real.rpow_add hT0]; exact hmono _ _ (by rw [he]; linarith)
  · rw [← Real.rpow_add hT0]; exact hmono _ _ (by rw [he]; linarith)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0]
    congr 1; push_cast; ring
  · exact Real.one_le_rpow hT (by rw [he]; linarith)
  · exact Real.one_le_rpow hT (by rw [he]; linarith)
theorem wp8_c0_pos (θ : ℝ) {T : ℝ} (hT : 0 < T) : 0 < c0 θ T := Real.rpow_pos_of_pos hT _
theorem wp8_A0_pos (θ : ℝ) {T : ℝ} (hT : 0 < T) : 0 < A0 θ T := Real.rpow_pos_of_pos hT _
theorem wp8_zcut_pos (θ : ℝ) {T : ℝ} (hT : 0 < T) : 0 < zcut θ T := Real.rpow_pos_of_pos hT _
theorem wp8_X0_pos (θ : ℝ) {T : ℝ} (hT : 0 < T) : 0 < X0 θ T := Real.rpow_pos_of_pos hT _
theorem wp8_large_T {T : ℝ} (hT : Real.exp 1 ≤ T) : 1 ≤ T ∧ 0 < T ∧ 1 ≤ Real.log T := by
  have h1 : (1 : ℝ) ≤ T := le_trans (Real.one_le_exp zero_le_one) hT
  have h0 : (0 : ℝ) < T := by linarith
  exact ⟨h1, h0, (Real.le_log_iff_exp_le h0).mpr hT⟩
theorem wp8_delta_zero : delta 0 = 0 := by simp [delta]
theorem wp8_convL_zero (l : List (ℕ → ℝ)) : convL l 0 = 0 := by
  cases l with
  | nil => exact wp8_delta_zero
  | cons f l => exact dconv_zero_right _ _
theorem wp8_delta_dconv {a : ℕ → ℝ} (ha : a 0 = 0) : dconv delta a = a := by
  rw [dconv_comm, dconv_delta ha]
theorem wp8_DB_delta (s : ℕ) : DB s 1 delta := by
  intro n
  by_cases h : n = 1
  · subst h
    simp [delta, dtau_one_right]
  · have h1 : delta n = 0 := by simp [delta, h]
    rw [h1, abs_zero]
    have h2 : 0 ≤ 1 + Real.log n := by
      have := Real.log_natCast_nonneg n
      linarith
    exact mul_nonneg (mul_nonneg zero_le_one (pow_nonneg h2 s)) (dtau_nonneg s n)
theorem wp8_SuppLe_delta {X : ℝ} (hX : 1 ≤ X) : SuppLe X delta := by
  intro n hn
  have : n ≠ 1 := by
    rintro rfl
    norm_num at hn
    linarith
  simp [delta, this]
theorem SuppLe.mono_wp8 {X Y : ℝ} {a : ℕ → ℝ} (h : SuppLe X a) (hXY : X ≤ Y) : SuppLe Y a :=
  fun n hn => h n (lt_of_le_of_lt hXY hn)
theorem SuppGt.mono_wp8 {X Y : ℝ} {a : ℕ → ℝ} (h : SuppGt X a) (hXY : Y ≤ X) : SuppGt Y a :=
  fun n hn => h n (le_trans hn hXY)
theorem wp8_dconv_split_left (X : ℝ) (a b : ℕ → ℝ) (m : ℕ) :
    dconv a b m = dconv (cut X a) b m + dconv (cutgt X a) b m := by
  have h := dconv_add_left (cut X a) (cutgt X a) b
  rw [cut_add_cutgt] at h
  exact congrFun h m
theorem wp8_dconv_split_right (X : ℝ) (a b : ℕ → ℝ) (m : ℕ) :
    dconv a b m = dconv a (cut X b) m + dconv a (cutgt X b) m := by
  have h := dconv_add_right a (cut X b) (cutgt X b)
  rw [cut_add_cutgt] at h
  exact congrFun h m
theorem wp8_dconv_right_comm (a b c : ℕ → ℝ) : dconv (dconv a b) c = dconv (dconv a c) b := by
  rw [dconv_assoc, dconv_comm b c, ← dconv_assoc]
theorem IsRough.mono_wp8 {θ T B B' : ℝ} {f : ℕ → ℝ} (h : IsRough θ T B f) (hB : B ≤ B')
    (hB0 : 0 ≤ B) : IsRough θ T B' f :=
  ⟨h.1.mono le_rfl hB hB0, h.2⟩
theorem wp8_one_add_log_nat_nonneg (g : ℕ) : 0 ≤ 1 + Real.log g := by
  have := Real.log_natCast_nonneg g
  linarith
theorem IsSmooth.DB_wp8 {B : ℝ} {f : ℕ → ℝ} (h : IsSmooth B f) : DB 2 B f := by
  obtain ⟨i, g, D, hi, hg, hD, rfl, hB⟩ := h
  have h1 : 1 ≤ dtau 2 D := one_le_dtau (by norm_num) (by omega)
  have h2 : 0 ≤ (1 + Real.log g) ^ 2 := sq_nonneg _
  refine (DB_sml hi hg D).mono le_rfl (le_trans ?_ hB) h2
  exact le_mul_of_one_le_right h2 h1
theorem wp8_atom_DB {θ T B : ℝ} {f : ℕ → ℝ} (h : IsRough θ T B f ∨ IsSmooth B f) : DB 2 B f := by
  rcases h with h | h
  · exact h.1
  · exact h.DB_wp8
theorem LCB.add_wp8 {θ : ℝ} {H : ℝ → ℝ} (hH : Adm H) {T : ℝ} (hT : 0 < T) {g₀ : ℕ} {b b' : ℕ → ℝ}
    {K K' : ℝ} (hb : ∃ (s : ℕ) (B : ℝ), DB s B b) (hb' : ∃ (s : ℕ) (B : ℝ), DB s B b')
    (h : LCB θ H T g₀ b K) (h' : LCB θ H T g₀ b' K') :
    LCB θ H T g₀ (fun m => b m + b' m) (K + K') := by
  have key := LCB.sum (θ := θ) hH hT (g₀ := g₀) (Finset.univ : Finset Bool)
    (fun i => if i then b else b') (fun i => if i then K else K')
    (by intro i _; cases i <;> simpa) (by intro i _; cases i <;> simpa)
  simpa using key
theorem LCB_cross_aux {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H) (s : ℕ) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (BF Bf BR K : ℝ) (F f R : ℕ → ℝ),
      1 ≤ g₀ → 0 ≤ BF → 0 ≤ Bf → 0 ≤ BR → DB s BF F → SuppLe (c0 θ T) F → IsRough θ T Bf f →
      DB s BR R → LCB θ H T g₀ (dconv (cut (c0 θ T) (dconv F f)) R) K →
      LCB θ H T g₀ (dconv (dconv F f) R) (K + C * BF * Bf * BR * Real.log T ^ c) := by
  obtain ⟨C1, T1, c1, hC1, h1⟩ := LCB_typeII hθ hθ' H hH (s + 2)
  obtain ⟨C2, T2, hC2, h2⟩ := LCB_tail hθ hθ' H hH (s + 2 + s)
  refine ⟨C1 + C2, max (max T1 T2) (Real.exp 1), c1, by positivity, ?_⟩
  intro T hT g₀ BF Bf BR K F f R hg₀ hBF hBf hBR hF hFs hf hR hK
  have hT1 : T1 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T2 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  obtain ⟨hTone, hT0, hL⟩ := wp8_large_T (le_trans (le_max_right _ _) hT)
  obtain ⟨-, -, -, -, hl5, hl6, -, -, -, -, -⟩ := cut_levels_aux hθ hθ' hTone
  have hc0 := wp8_c0_pos θ hT0
  have hA0 := wp8_A0_pos θ hT0
  have hz := wp8_zcut_pos θ hT0
  have hX0 := wp8_X0_pos θ hT0
  have hBB : 0 ≤ BF * Bf := mul_nonneg hBF hBf
  have hFf : DB (s + 2) (BF * Bf) (dconv F f) := hF.dconv hf.1 hBF hBf
  have hαDB : DB (s + 2) (BF * Bf) (cutgt (c0 θ T) (dconv F f)) := hFf.cutgt hBB _
  have hαle : SuppLe (A0 θ T) (cutgt (c0 θ T) (dconv F f)) := by
    intro n hn
    have h0 : dconv F f n = 0 := by
      have := SuppLe.dconv hFs hf.2 hc0.le hz.le
      rw [hl5] at this
      exact this n hn
    unfold cutgt
    rw [h0, ite_self]
  have hαgt : SuppGt (c0 θ T) (cutgt (c0 θ T) (dconv F f)) := SuppGt_cutgt _ _
  have hR' : DB (s + 2) BR R := hR.mono (by omega) le_rfl hBR
  have hII := h1 T hT1 g₀ (BF * Bf) BR (cutgt (c0 θ T) (dconv F f)) (cut (A0 θ T) R) hg₀ hBB hBR
    hαDB (hR'.cut hBR _) hαle (SuppLe_cut _ _)
  have htailDB : DB (s + 2 + s) (BF * Bf * BR)
      (dconv (cutgt (c0 θ T) (dconv F f)) (cutgt (A0 θ T) R)) :=
    hαDB.dconv (hR.cutgt hBR _) hBB hBR
  have htailS : SuppGt (X0 θ T / g₀)
      (dconv (cutgt (c0 θ T) (dconv F f)) (cutgt (A0 θ T) R)) := by
    have := SuppGt.dconv hαgt (SuppGt_cutgt (A0 θ T) R) hc0.le hA0.le
    rw [hl6] at this
    exact this.mono_wp8 (div_le_self hX0.le (by exact_mod_cast hg₀))
  have htail := h2 T hT2 g₀ (BF * Bf * BR) _ hg₀ (mul_nonneg hBB hBR) htailDB htailS
  have hdec : dconv (dconv F f) R = fun m => dconv (cut (c0 θ T) (dconv F f)) R m
      + (dconv (cutgt (c0 θ T) (dconv F f)) (cut (A0 θ T) R) m
        + dconv (cutgt (c0 θ T) (dconv F f)) (cutgt (A0 θ T) R) m) := by
    funext m
    rw [wp8_dconv_split_left (c0 θ T) (dconv F f) R m,
      wp8_dconv_split_right (A0 θ T) (cutgt (c0 θ T) (dconv F f)) R m]
  rw [hdec]
  have hsum := LCB.add_wp8 hH hT0
    ⟨_, _, ((hFf.cut hBB (c0 θ T)).dconv hR hBB hBR)⟩
    ⟨_, _, ((hαDB.dconv (hR'.cut hBR (A0 θ T)) hBB hBR).add
      (htailDB.mono (by omega) le_rfl (mul_nonneg hBB hBR)))⟩
    hK (LCB.add_wp8 hH hT0 ⟨_, _, hαDB.dconv (hR'.cut hBR (A0 θ T)) hBB hBR⟩ ⟨_, _, htailDB⟩ hII htail)
  refine hsum.mono ?_ hT0
  have hP : 0 ≤ BF * Bf * BR := mul_nonneg hBB hBR
  have hLc : 1 ≤ Real.log T ^ c1 := one_le_pow₀ hL
  have h3 : C2 * (BF * Bf * BR) / T ≤ C2 * (BF * Bf * BR) * Real.log T ^ c1 :=
    calc C2 * (BF * Bf * BR) / T ≤ C2 * (BF * Bf * BR) :=
          div_le_self (mul_nonneg hC2.le hP) hTone
      _ ≤ C2 * (BF * Bf * BR) * Real.log T ^ c1 :=
          le_mul_of_one_le_right (mul_nonneg hC2.le hP) hLc
  linarith [h3]
theorem isRough_cut_sml_aux (θ T : ℝ) {i g : ℕ} (hi : i ≤ 2) (hg : 1 ≤ g) (D : ℕ) :
    IsRough θ T ((1 + Real.log g) ^ 2) (cut (zcut θ T) (sml i g D)) :=
  ⟨(DB_sml hi hg D).cut (sq_nonneg _) _, SuppLe_cut _ _⟩
theorem wp8_cutgt_cutgt_of_le {X Y : ℝ} (h : X ≤ Y) (a : ℕ → ℝ) (n : ℕ) :
    cutgt Y a n = cutgt Y (cutgt X a) n := by
  unfold cutgt
  by_cases hn : Y < (n : ℝ)
  · rw [if_pos hn, if_pos hn, if_pos (lt_of_le_of_lt h hn)]
  · rw [if_neg hn, if_neg hn]
theorem LCB_smooth_split_aux {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H)
    (s : ℕ) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (BF BR K : ℝ) (F R : ℕ → ℝ) (i g D : ℕ),
      1 ≤ g₀ → 0 ≤ BF → 0 ≤ BR → DB s BF F → SuppLe (c0 θ T) F → DB s BR R → i ≤ 2 → 1 ≤ g →
      1 ≤ D → LCB θ H T g₀ (dconv (dconv F (cut (zcut θ T) (sml i g D))) R) K →
      LCB θ H T g₀ (dconv (dconv F (sml i g D)) R)
        (K + C * BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * BR * Real.log T ^ c) := by
  obtain ⟨C1, T1, hC1, h1⟩ := LCB_typeI hθ hθ' H hH (s + s)
  obtain ⟨C2, T2, c2, hC2, h2⟩ := LCB_typeII hθ hθ' H hH (s + s + 2)
  obtain ⟨C3, T3, hC3, h3⟩ := LCB_tail hθ hθ' H hH (2 + (s + s))
  refine ⟨C1 + C2 + C3, max (max (max T1 T2) T3) (Real.exp 1), c2, by positivity, ?_⟩
  intro T hT g₀ BF BR K F R i g D hg₀ hBF hBR hF hFs hR hi hg hD hK
  have hT1 : T1 ≤ T :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hT
  have hT2 : T2 ≤ T :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hT
  have hT3 : T3 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  obtain ⟨hTone, hT0, hL⟩ := wp8_large_T (le_trans (le_max_right _ _) hT)
  obtain ⟨-, -, -, hl4, -, -, hl7, -, -, -, -⟩ := cut_levels_aux hθ hθ' hTone
  have hA0 := wp8_A0_pos θ hT0
  have hz := wp8_zcut_pos θ hT0
  have hX0 := wp8_X0_pos θ hT0
  have hG : 0 ≤ (1 + Real.log g) ^ 2 := sq_nonneg _
  have hτD : 1 ≤ dtau 2 D := one_le_dtau (by norm_num) (by omega)
  have hBB : 0 ≤ BF * BR := mul_nonneg hBF hBR
  have hf : DB 2 ((1 + Real.log g) ^ 2) (sml i g D) := DB_sml hi hg D
  have hFR : DB (s + s) (BF * BR) (dconv F R) := hF.dconv hR hBF hBR
  have hmidDB : DB 2 ((1 + Real.log g) ^ 2)
      (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))) := (hf.cutgt hG _).cut hG _
  have hmidGt : SuppGt (zcut θ T) (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))) := by
    intro n hn
    unfold cut
    rw [SuppGt_cutgt (zcut θ T) (sml i g D) n hn, ite_self]
  have hI := h1 T hT1 g₀ (BF * BR) (dconv F R) i g D hg₀ hBB hFR hi hg hD
  have hII := h2 T hT2 g₀ ((1 + Real.log g) ^ 2) (BF * BR)
    (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))) (cut (A0 θ T) (dconv F R)) hg₀ hG hBB
    (hmidDB.mono (by omega) le_rfl hG) ((hFR.cut hBB _).mono (by omega) le_rfl hBB)
    (SuppLe_cut _ _) (SuppLe_cut _ _)
  have htailDB : DB (2 + (s + s)) ((1 + Real.log g) ^ 2 * (BF * BR))
      (dconv (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))) (cutgt (A0 θ T) (dconv F R))) :=
    hmidDB.dconv (hFR.cutgt hBB _) hG hBB
  have htailS : SuppGt (X0 θ T / g₀)
      (dconv (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))) (cutgt (A0 θ T) (dconv F R))) := by
    have := SuppGt.dconv hmidGt (SuppGt_cutgt (A0 θ T) (dconv F R)) hz.le hA0.le
    exact this.mono_wp8 (le_trans (div_le_self hX0.le (by exact_mod_cast hg₀)) hl7)
  have htail := h3 T hT3 g₀ _ _ hg₀ (mul_nonneg hG hBB) htailDB htailS
  have hdec : dconv (dconv F (sml i g D)) R = fun m =>
      dconv (dconv F (cut (zcut θ T) (sml i g D))) R m
      + ((dconv (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))) (cut (A0 θ T) (dconv F R)) m
          + dconv (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))) (cutgt (A0 θ T) (dconv F R)) m)
        + dconv (dconv F R) (cutgt (A0 θ T) (sml i g D)) m) := by
    funext m
    rw [wp8_dconv_right_comm F (sml i g D) R, wp8_dconv_split_right (zcut θ T) (dconv F R) (sml i g D) m,
      wp8_dconv_split_right (A0 θ T) (dconv F R) (cutgt (zcut θ T) (sml i g D)) m,
      wp8_dconv_right_comm F (cut (zcut θ T) (sml i g D)) R,
      dconv_comm (dconv F R) (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))),
      wp8_dconv_split_right (A0 θ T) (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))) (dconv F R) m]
    have e : cutgt (A0 θ T) (cutgt (zcut θ T) (sml i g D)) = cutgt (A0 θ T) (sml i g D) := by
      funext n
      exact (wp8_cutgt_cutgt_of_le hl4 _ n).symm
    rw [e]
  rw [hdec]
  have hDBII : DB (2 + (s + s)) ((1 + Real.log g) ^ 2 * (BF * BR))
      (dconv (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))) (cut (A0 θ T) (dconv F R))) :=
    hmidDB.dconv (hFR.cut hBB _) hG hBB
  have hDBI : DB (s + s + 2) (BF * BR * (1 + Real.log g) ^ 2)
      (dconv (dconv F R) (cutgt (A0 θ T) (sml i g D))) :=
    hFR.dconv (hf.cutgt hG _) hBB hG
  have hsum := LCB.add_wp8 hH hT0
    ⟨_, _, (((hF.dconv (hf.cut hG (zcut θ T)) hBF hG).dconv hR (mul_nonneg hBF hG) hBR))⟩
    ⟨_, _, ((hDBII.add htailDB).mono (show 2 + (s + s) ≤ s + s + 2 by omega) le_rfl
        (by positivity)).add hDBI⟩
    hK (LCB.add_wp8 hH hT0 ⟨_, _, hDBII.add htailDB⟩ ⟨_, _, hDBI⟩
      (LCB.add_wp8 hH hT0 ⟨_, _, hDBII⟩ ⟨_, _, htailDB⟩ hII htail) hI)
  refine hsum.mono ?_ hT0
  have hLc : 1 ≤ Real.log T ^ c2 := one_le_pow₀ hL
  have hP : 0 ≤ (1 + Real.log g) ^ 2 * (BF * BR) := mul_nonneg hG hBB
  have hPD : (1 + Real.log g) ^ 2 * (BF * BR) ≤ BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * BR := by
    have : (1 + Real.log g) ^ 2 * (BF * BR) * 1 ≤ (1 + Real.log g) ^ 2 * (BF * BR) * dtau 2 D :=
      mul_le_mul_of_nonneg_left hτD hP
    nlinarith [this]
  have hPD0 : 0 ≤ BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * BR := le_trans hP hPD
  have e1 : C2 * (1 + Real.log g) ^ 2 * (BF * BR) * Real.log T ^ c2
      ≤ C2 * (BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * BR) * Real.log T ^ c2 := by
    have := mul_le_mul_of_nonneg_left hPD hC2.le
    have := mul_le_mul_of_nonneg_right this (le_trans zero_le_one hLc)
    linarith [this]
  have e2 : C3 * ((1 + Real.log g) ^ 2 * (BF * BR)) / T
      ≤ C3 * (BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * BR) * Real.log T ^ c2 :=
    calc C3 * ((1 + Real.log g) ^ 2 * (BF * BR)) / T
        ≤ C3 * ((1 + Real.log g) ^ 2 * (BF * BR)) := div_le_self (mul_nonneg hC3.le hP) hTone
      _ ≤ C3 * (BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * BR) :=
          mul_le_mul_of_nonneg_left hPD hC3.le
      _ ≤ C3 * (BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * BR) * Real.log T ^ c2 :=
          le_mul_of_one_le_right (mul_nonneg hC3.le hPD0) hLc
  have e3 : C1 * (BF * BR) * ((1 + Real.log g) ^ 2 * dtau 2 D)
      ≤ C1 * (BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * BR) * Real.log T ^ c2 := by
    have := le_mul_of_one_le_right (mul_nonneg hC1.le hPD0) hLc
    linarith [this]
  linarith [e1, e2, e3]
theorem LCB_prefix_aux {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H) (N : ℕ) :
    ∀ n ≤ N, ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (BF B : ℝ) (F : ℕ → ℝ)
      (l : List (ℕ → ℝ)), 1 ≤ g₀ → 0 ≤ BF → 1 ≤ B → DB (2 * (N - n)) BF F → SuppLe (c0 θ T) F →
      l.length = n → (∀ f ∈ l, IsRough θ T B f ∨ IsSmooth B f) →
      LCB θ H T g₀ (dconv F (convL l)) (C * BF * B ^ n * Real.log T ^ c) := by
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨C1, T1, c1, hC1, h1⟩ := LCB_typeII hθ hθ' H hH (2 * N)
    refine ⟨C1, max T1 1, c1, hC1, ?_⟩
    intro T hT g₀ BF B F l hg₀ hBF hB hF hFs hl hat
    have hT1 : T1 ≤ T := le_trans (le_max_left _ _) hT
    have hTone : 1 ≤ T := le_trans (le_max_right _ _) hT
    obtain ⟨-, hl2, hl3, hl4, -, -, -, -, -, -, hl11⟩ := cut_levels_aux hθ hθ' hTone
    have hcA : c0 θ T ≤ A0 θ T := le_trans hl2 (le_trans hl3 hl4)
    have hl' : l = [] := List.length_eq_zero_iff.mp hl
    subst hl'
    have key := h1 T hT1 g₀ BF 1 F delta hg₀ hBF zero_le_one (by simpa using hF) (wp8_DB_delta _)
      (hFs.mono_wp8 hcA) (wp8_SuppLe_delta (le_trans hl11 hcA))
    simpa [convL] using key
  | succ n ih =>
    intro hn
    obtain ⟨Cn, Tn, cn, hCn, hn'⟩ := ih (by omega)
    obtain ⟨Cx, Tx, cx, hCx, hx⟩ := LCB_cross_aux hθ hθ' H hH (2 * N)
    obtain ⟨Cs, Ts, cs, hCs, hs⟩ := LCB_smooth_split_aux hθ hθ' H hH (2 * N)
    refine ⟨Cn + Cx + Cs, max (max (max Tn Tx) Ts) (Real.exp 1), max (max cn cx) cs,
      by positivity, ?_⟩
    intro T hT g₀ BF B F l hg₀ hBF hB hF hFs hl hat
    have hTn : Tn ≤ T :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hT
    have hTx : Tx ≤ T :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hT
    have hTs : Ts ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
    obtain ⟨hTone, hT0, hL⟩ := wp8_large_T (le_trans (le_max_right _ _) hT)
    have hB0 : 0 ≤ B := le_trans zero_le_one hB
    obtain ⟨f, l', rfl⟩ : ∃ f l', l = f :: l' := by
      cases l with
      | nil => simp at hl
      | cons f l' => exact ⟨f, l', rfl⟩
    have hl' : l'.length = n := by simpa using hl
    have hat' : ∀ f ∈ l', IsRough θ T B f ∨ IsSmooth B f :=
      fun f hf => hat f (List.mem_cons_of_mem _ hf)
    have hR : DB (2 * N) (B ^ n) (convL l') := by
      have := DB_convL hB l' (fun f hf => wp8_atom_DB (hat' f hf))
      rw [hl'] at this
      exact this.mono (by omega) le_rfl (pow_nonneg hB0 n)
    have hF' : DB (2 * N) BF F := hF.mono (by omega) le_rfl hBF
    have hBn : 0 ≤ B ^ n := pow_nonneg hB0 n
    have hP : 0 ≤ BF * B ^ (n + 1) := mul_nonneg hBF (pow_nonneg hB0 _)
    have hcn : Real.log T ^ cn ≤ Real.log T ^ max (max cn cx) cs :=
      pow_le_pow_right₀ hL (le_trans (le_max_left _ _) (le_max_left _ _))
    have hcx : Real.log T ^ cx ≤ Real.log T ^ max (max cn cx) cs :=
      pow_le_pow_right₀ hL (le_trans (le_max_right _ _) (le_max_left _ _))
    have hcs : Real.log T ^ cs ≤ Real.log T ^ max (max cn cx) cs :=
      pow_le_pow_right₀ hL (le_max_right _ _)
    have rough : ∀ f₀ : ℕ → ℝ, IsRough θ T B f₀ →
        LCB θ H T g₀ (dconv (dconv F f₀) (convL l'))
          ((Cn + Cx) * (BF * B ^ (n + 1)) * Real.log T ^ max (max cn cx) cs) := by
      intro f₀ hf₀
      have hpre : DB (2 * (N - n)) (BF * B) (cut (c0 θ T) (dconv F f₀)) :=
        ((hF.dconv hf₀.1 hBF hB0).cut (mul_nonneg hBF hB0) (c0 θ T)).mono (by omega) le_rfl
          (mul_nonneg hBF hB0)
      have hK := hn' T hTn g₀ (BF * B) B _ l' hg₀ (mul_nonneg hBF hB0) hB hpre (SuppLe_cut _ _)
        hl' hat'
      have key := hx T hTx g₀ BF B (B ^ n) _ F f₀ (convL l') hg₀ hBF hB0 hBn hF' hFs hf₀ hR hK
      refine key.mono ?_ hT0
      have e1 : Cn * (BF * B) * B ^ n * Real.log T ^ cn
          ≤ Cn * (BF * B ^ (n + 1)) * Real.log T ^ max (max cn cx) cs := by
        have : Cn * (BF * B) * B ^ n = Cn * (BF * B ^ (n + 1)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hcn (mul_nonneg hCn.le hP)
      have e2 : Cx * BF * B * B ^ n * Real.log T ^ cx
          ≤ Cx * (BF * B ^ (n + 1)) * Real.log T ^ max (max cn cx) cs := by
        have : Cx * BF * B * B ^ n = Cx * (BF * B ^ (n + 1)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hcx (mul_nonneg hCx.le hP)
      linarith [e1, e2]
    show LCB θ H T g₀ (dconv F (dconv f (convL l'))) _
    rw [← dconv_assoc]
    have hLm : 0 ≤ Real.log T ^ max (max cn cx) cs := pow_nonneg (le_trans zero_le_one hL) _
    rcases hat f List.mem_cons_self with hf | ⟨i, g, D, hi, hg, hD, rfl, hBD⟩
    · refine (rough f hf).mono ?_ hT0
      have : 0 ≤ Cs * (BF * B ^ (n + 1)) * Real.log T ^ max (max cn cx) cs :=
        mul_nonneg (mul_nonneg hCs.le hP) hLm
      linarith [this]
    · have hG0 : 0 ≤ (1 + Real.log g) ^ 2 := sq_nonneg _
      have hτD : 1 ≤ dtau 2 D := one_le_dtau (by norm_num) (by omega)
      have hG : (1 + Real.log g) ^ 2 ≤ B := le_trans (le_mul_of_one_le_right hG0 hτD) hBD
      have hrz : IsRough θ T B (cut (zcut θ T) (sml i g D)) :=
        (isRough_cut_sml_aux θ T hi hg D).mono_wp8 hG hG0
      have key := hs T hTs g₀ BF (B ^ n) _ F (convL l') i g D hg₀ hBF hBn hF' hFs hR hi hg hD
        (rough _ hrz)
      refine key.mono ?_ hT0
      have hGD0 : 0 ≤ (1 + Real.log g) ^ 2 * dtau 2 D := mul_nonneg hG0 (le_trans zero_le_one hτD)
      have e3 : Cs * BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * B ^ n * Real.log T ^ cs
          ≤ Cs * (BF * B ^ (n + 1)) * Real.log T ^ max (max cn cx) cs := by
        have h1 : Cs * BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * B ^ n
            ≤ Cs * (BF * B ^ (n + 1)) := by
          have : Cs * (BF * B ^ (n + 1)) = Cs * BF * B * B ^ n := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBD (mul_nonneg hCs.le hBF)) hBn
        calc Cs * BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * B ^ n * Real.log T ^ cs
            ≤ Cs * (BF * B ^ (n + 1)) * Real.log T ^ cs :=
              mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_trans zero_le_one hL) _)
          _ ≤ Cs * (BF * B ^ (n + 1)) * Real.log T ^ max (max cn cx) cs :=
              mul_le_mul_of_nonneg_left hcs (mul_nonneg hCs.le hP)
      linarith [e3]
theorem LCB_convL_reduced_aux {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H)
    (N : ℕ) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (B : ℝ) (l : List (ℕ → ℝ)), 1 ≤ g₀ →
      1 ≤ B → l.length ≤ N → (∀ f ∈ l, IsRough θ T B f ∨ IsSmooth B f) →
      LCB θ H T g₀ (convL l) (C * B ^ N * Real.log T ^ c) := by
  have h := LCB_prefix_aux hθ hθ' H hH N
  have h' : ∀ n : ℕ, ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ (n ≤ N → ∀ T ≥ T₀, ∀ (g₀ : ℕ) (BF B : ℝ)
      (F : ℕ → ℝ) (l : List (ℕ → ℝ)), 1 ≤ g₀ → 0 ≤ BF → 1 ≤ B → DB (2 * (N - n)) BF F →
      SuppLe (c0 θ T) F → l.length = n → (∀ f ∈ l, IsRough θ T B f ∨ IsSmooth B f) →
      LCB θ H T g₀ (dconv F (convL l)) (C * BF * B ^ n * Real.log T ^ c)) := by
    intro n
    by_cases hn : n ≤ N
    · obtain ⟨C, T₀, c, hC, hh⟩ := h n hn
      exact ⟨C, T₀, c, hC, fun _ => hh⟩
    · exact ⟨1, 0, 0, one_pos, fun hh => absurd hh hn⟩
  choose Cf Tf cf hCf hf using h'
  refine ⟨∑ n ∈ Finset.range (N + 1), Cf n,
    max (∑ n ∈ Finset.range (N + 1), |Tf n|) (Real.exp 1),
    ∑ n ∈ Finset.range (N + 1), cf n, ?_, ?_⟩
  · exact Finset.sum_pos (fun n _ => hCf n) ⟨0, by simp⟩
  intro T hT g₀ B l hg₀ hB hl hat
  obtain ⟨hTone, hT0, hL⟩ := wp8_large_T (le_trans (le_max_right _ _) hT)
  have hmem : l.length ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hTf : Tf l.length ≤ T := by
    refine le_trans (le_trans (le_abs_self _) ?_) (le_trans (le_max_left _ _) hT)
    exact Finset.single_le_sum (f := fun n => |Tf n|) (fun n _ => abs_nonneg _) hmem
  have hCle : Cf l.length ≤ ∑ n ∈ Finset.range (N + 1), Cf n :=
    Finset.single_le_sum (f := Cf) (fun n _ => (hCf n).le) hmem
  have hcle : cf l.length ≤ ∑ n ∈ Finset.range (N + 1), cf n :=
    Finset.single_le_sum (f := cf) (fun n _ => Nat.zero_le _) hmem
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hl11⟩ := cut_levels_aux hθ hθ' hTone
  have key := hf l.length hl T hTf g₀ 1 B delta l hg₀ zero_le_one hB (wp8_DB_delta _)
    (wp8_SuppLe_delta hl11) rfl hat
  rw [wp8_delta_dconv (wp8_convL_zero l)] at key
  refine key.mono ?_ hT0
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one hL
  calc Cf l.length * 1 * B ^ l.length * Real.log T ^ cf l.length
      = Cf l.length * B ^ l.length * Real.log T ^ cf l.length := by ring
    _ ≤ (∑ n ∈ Finset.range (N + 1), Cf n) * B ^ N
          * Real.log T ^ (∑ n ∈ Finset.range (N + 1), cf n) :=
        mul_le_mul (mul_le_mul hCle (pow_le_pow_right₀ hB hl) (pow_nonneg hB0 _)
            (le_trans (hCf _).le hCle))
          (pow_le_pow_right₀ hL hcle) (pow_nonneg hL0 _)
          (mul_nonneg (le_trans (hCf _).le hCle) (pow_nonneg hB0 _))
theorem wp8_P0_sum_le {H : ℝ → ℝ} (hH : Adm H) {T : ℝ} (hT : 0 < T) {r : ℕ} (hr : 1 ≤ r) (Q : ℕ)
    {ι : Type*} (S : Finset ι) (b : ι → ℕ → ℝ) (hb : ∀ i ∈ S, ∃ (s : ℕ) (B : ℝ), DB s B (b i)) :
    P0 H (fun m => ∑ i ∈ S, b i m) r T Q ≤ ∑ i ∈ S, P0 H (b i) r T Q := by
  unfold P0
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q hq => ?_
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hq).1
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ψ _ => ?_) (by positivity)
  have hc : 0 < 2 * π / (q * r * T) := by
    have h1 : (0 : ℝ) < q := by exact_mod_cast hq0
    have h2 : (0 : ℝ) < r := by exact_mod_cast hr
    positivity
  rw [TW0_sum hH S b hb hc ψ]
  exact norm_sum_le _ _
theorem wp8_P0_smul (H : ℝ → ℝ) (b : ℕ → ℝ) (x : ℝ) (r : ℕ) (T : ℝ) (Q : ℕ) :
    P0 H (fun m => x * b m) r T Q = |x| * P0 H b r T Q := by
  unfold P0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [TW0_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [← Finset.mul_sum]
  ring
theorem wp8_wt_nonneg (g r : ℕ) : 0 ≤ wt g r :=
  mul_nonneg (pow_nonneg (dtau_nonneg 2 g) _) (pow_nonneg (dtau_nonneg 2 r) _)
theorem wp8_bound_factor_nonneg (θ : ℝ) {T : ℝ} (hT : 0 < T) (r Q : ℕ) :
    0 ≤ (r : ℝ) * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ)) := by
  have : (0 : ℝ) ≤ (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ) := by positivity
  positivity
theorem LCU.mono_wp8 {θ : ℝ} {H : ℝ → ℝ} {T : ℝ} {a : ℕ → ℝ} {K K' : ℝ} (h : LCU θ H T a K)
    (hK : K ≤ K') (hT : 0 < T) : LCU θ H T a K' := by
  intro g r Q hg hr hQ hgrQ
  refine le_trans (h g r Q hg hr hQ hgrQ) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (wp8_wt_nonneg g r))
    (wp8_bound_factor_nonneg θ hT r Q)
theorem wp8_rd_sum_smul {ι : Type*} (S : Finset ι) (sg : ι → ℝ) (b : ι → ℕ → ℝ) (g r : ℕ) :
    rd (fun m => ∑ k ∈ S, sg k * b k m) g r = fun m => ∑ k ∈ S, sg k * rd (b k) g r m := by
  funext m
  unfold rd
  split_ifs
  · rfl
  · simp
theorem LCU.sum_smul_wp8 {θ : ℝ} {H : ℝ → ℝ} (hH : Adm H) {T : ℝ} (hT : 0 < T) {ι : Type*}
    (S : Finset ι) (sg : ι → ℝ) (b : ι → ℕ → ℝ) (K : ι → ℝ)
    (hb : ∀ k ∈ S, ∃ (s : ℕ) (B : ℝ), 0 ≤ B ∧ DB s B (b k))
    (h : ∀ k ∈ S, LCU θ H T (b k) (K k)) :
    LCU θ H T (fun m => ∑ k ∈ S, sg k * b k m) (∑ k ∈ S, |sg k| * K k) := by
  intro g r Q hg hr hQ hgrQ
  rw [wp8_rd_sum_smul]
  refine le_trans (wp8_P0_sum_le hH hT hr Q S (fun k m => sg k * rd (b k) g r m) ?_) ?_
  · intro k hk
    obtain ⟨s, B, hB, hDB⟩ := hb k hk
    exact ⟨s, _, (hDB.rd hB hg r).smul (sg k)⟩
  · rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [wp8_P0_smul]
    have key := h k hk g r Q hg hr hQ hgrQ
    calc |sg k| * P0 H (rd (b k) g r) r T Q
        ≤ |sg k| * (K k * wt g r * (r * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ)))) :=
          mul_le_mul_of_nonneg_left key (abs_nonneg _)
      _ = |sg k| * K k * wt g r * (r * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ))) := by ring
theorem wp8_dconv_sum_smul_right {ι : Type*} (S : Finset ι) (a : ℕ → ℝ) (sg : ι → ℝ)
    (p : ι → ℕ → ℝ) :
    dconv a (fun n => ∑ k ∈ S, sg k * p k n) = fun n => ∑ k ∈ S, sg k * dconv a (p k) n := by
  rw [dconv_sum_right S a (fun k n => sg k * p k n)]
  funext m
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dconv_smul_right]
theorem wp8_forall₂_mem_right {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hR⟩ := ih b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hR⟩
theorem wp8_one_add_log_pow_le {L : ℝ} (hL : 1 ≤ L) (k : ℕ) : (1 + L) ^ k ≤ 2 ^ k * L ^ k := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith) (by linarith) k
theorem wp8_one_add_log_dvd_le {d g : ℕ} (hd : d ∣ g) (hg : 1 ≤ g) {T : ℝ} (hgT : (g : ℝ) ≤ T) :
    1 + Real.log d ≤ 1 + Real.log T := by
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hg
  have hdg : (d : ℝ) ≤ g := by exact_mod_cast Nat.le_of_dvd hg hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have := Real.log_le_log hd0 (le_trans hdg hgT)
  linarith
theorem wp8_g_le_T {θ : ℝ} (hθ' : θ < 1 / 2) {T : ℝ} (hT : 1 ≤ T) {g r Q : ℕ} (hr : 1 ≤ r)
    (hQ : 1 ≤ Q) (h : ((g * r * Q : ℕ) : ℝ) ≤ T ^ θ) : (g : ℝ) ≤ T := by
  have hnat : g ≤ g * r * Q := by
    simpa using Nat.mul_le_mul (Nat.mul_le_mul (le_refl g) hr) hQ
  have h1 : (g : ℝ) ≤ ((g * r * Q : ℕ) : ℝ) := by exact_mod_cast hnat
  have h2 : T ^ θ ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le hT (by linarith : θ ≤ 1)
    rwa [Real.rpow_one] at this
  linarith
end BHB.Arith
end
end Src_BHB_Arith_LCListAux1
section Src_BHB_Arith_LCListAux2
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith
theorem aux2_sum_flatMap {α β : Type*} (xs : List α) (f : α → List β) (φ : β → ℝ) :
    ((xs.flatMap f).map φ).sum = (xs.map (fun a => ((f a).map φ).sum)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
theorem aux2_length_flatMap_le {α β : Type*} (xs : List α) (f : α → List β) (c : ℝ)
    (h : ∀ a ∈ xs, (((f a).length : ℕ) : ℝ) ≤ c) :
    (((xs.flatMap f).length : ℕ) : ℝ) ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one]
    have e : ((xs.length : ℝ) + 1) * c = xs.length * c + c := by ring
    rw [e]
    linarith
theorem aux2_dconv_list_sum {β : Type*} (a : ℕ → ℝ) (LL : List β) (φ : β → ℕ → ℝ) (m : ℕ) :
    dconv a (fun m => (LL.map (fun L => φ L m)).sum) m
      = (LL.map (fun L => dconv a (φ L) m)).sum := by
  induction LL with
  | nil => simp [dconv]
  | cons L LL ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    exact congrFun (dconv_add_right a (φ L) (fun m => (LL.map (fun L => φ L m)).sum)) m
theorem aux2_rd_convL_list (l : List (ℕ → ℝ)) : ∀ (g r : ℕ), 1 ≤ g →
    ∃ LL : List (List (ℕ → ℝ)), (((LL.length : ℕ) : ℝ) ≤ dtau 2 g ^ l.length) ∧
      (∀ m, rd (convL l) g r m = (LL.map (fun L => convL L m)).sum) ∧
      ∀ L ∈ LL, List.Forall₂
        (fun f f' => ∃ g₁ D : ℕ, g₁ ∣ g ∧ D ∣ r * g ∧ f' = rd f g₁ D) l L := by
  induction l with
  | nil =>
    intro g r hg
    have hrd := rd_delta hg r
    by_cases h1 : g = 1
    · refine ⟨[[]], by simp, fun m => ?_, ?_⟩
      · have := congrFun hrd m
        rw [if_pos h1] at this
        show rd delta g r m = _
        rw [this]
        simp [convL]
      · intro L hL
        rw [List.mem_singleton] at hL
        subst hL
        exact List.Forall₂.nil
    · refine ⟨[], by simp, fun m => ?_, by simp⟩
      have := congrFun hrd m
      rw [if_neg h1] at this
      show rd delta g r m = _
      rw [this]
      simp
  | cons f l ih =>
    intro g r hg
    have hg0 : g ≠ 0 := by omega
    have key : ∀ g₁ : ℕ, ∃ LL : List (List (ℕ → ℝ)), g₁ ∈ g.divisors →
        ((((LL.length : ℕ) : ℝ) ≤ dtau 2 (g / g₁) ^ l.length) ∧
        (∀ m, rd (convL l) (g / g₁) r m = (LL.map (fun L => convL L m)).sum) ∧
        ∀ L ∈ LL, List.Forall₂
          (fun f f' => ∃ g₂ D : ℕ, g₂ ∣ g / g₁ ∧ D ∣ r * (g / g₁) ∧ f' = rd f g₂ D) l L) := by
      intro g₁
      by_cases hg₁ : g₁ ∈ g.divisors
      · have hdvd := (Nat.mem_divisors.mp hg₁).1
        have h1 : 1 ≤ g / g₁ :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.pos_of_dvd_of_pos hdvd (by omega))
        obtain ⟨LL, h⟩ := ih (g / g₁) r h1
        exact ⟨LL, fun _ => h⟩
      · exact ⟨[], fun h => absurd h hg₁⟩
    choose LLf hLLf using key
    refine ⟨g.divisors.toList.flatMap
      (fun g₁ => (LLf g₁).map (fun L => rd f g₁ (r * (g / g₁)) :: L)), ?_, ?_, ?_⟩
    · have h := aux2_length_flatMap_le g.divisors.toList
        (fun g₁ => (LLf g₁).map (fun L => rd f g₁ (r * (g / g₁)) :: L)) (dtau 2 g ^ l.length) ?_
      · rw [Finset.length_toList, ← dtau_two] at h
        rw [List.length_cons, pow_succ']
        exact h
      · intro g₁ hg₁
        rw [Finset.mem_toList] at hg₁
        rw [List.length_map]
        refine le_trans (hLLf g₁ hg₁).1 ?_
        exact pow_le_pow_left₀ (dtau_nonneg _ _)
          (dtau_dvd_le (by norm_num) (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hg₁).1) hg0) _
    · intro m
      rw [aux2_sum_flatMap, Finset.sum_map_toList]
      have h := congrFun (rd_dconv f (convL l) hg r) m
      show rd (dconv f (convL l)) g r m = _
      rw [h]
      refine Finset.sum_congr rfl fun g₁ hg₁ => ?_
      rw [List.map_map]
      have h2 : rd (convL l) (g / g₁) r = fun m => ((LLf g₁).map (fun L => convL L m)).sum :=
        funext (hLLf g₁ hg₁).2.1
      rw [h2]
      exact aux2_dconv_list_sum _ _ convL m
    · intro L hL
      rw [List.mem_flatMap] at hL
      obtain ⟨g₁, hg₁, hL⟩ := hL
      rw [Finset.mem_toList] at hg₁
      rw [List.mem_map] at hL
      obtain ⟨L₀, hL₀, rfl⟩ := hL
      have hdvd := (Nat.mem_divisors.mp hg₁).1
      have hdvd' : g / g₁ ∣ g := Nat.div_dvd_of_dvd hdvd
      refine List.Forall₂.cons ⟨g₁, r * (g / g₁), hdvd, Nat.mul_dvd_mul_left r hdvd', rfl⟩ ?_
      refine List.Forall₂.imp ?_ ((hLLf g₁ hg₁).2.2 L₀ hL₀)
      rintro a b ⟨g₂, D, h1, h2, h3⟩
      exact ⟨g₂, D, h1.trans hdvd', h2.trans (Nat.mul_dvd_mul_left r hdvd'), h3⟩
theorem rd_convL_aux (l : List (ℕ → ℝ)) {g : ℕ} (hg : 1 ≤ g) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (n : ℕ) (L' : Fin n → List (ℕ → ℝ)), (n : ℝ) ≤ dtau 2 g ^ l.length ∧
      rd (convL l) g r = (fun m => ∑ t : Fin n, convL (L' t) m) ∧
      ∀ t, List.Forall₂
        (fun f f' => ∃ g₁ D : ℕ, g₁ ∣ g ∧ D ∣ r * g ∧ f' = rd f g₁ D) l (L' t) := by
  obtain ⟨LL, h1, h2, h3⟩ := aux2_rd_convL_list l g r hg
  refine ⟨LL.length, fun t => LL[t.1], h1, ?_, fun t => h3 _ (List.getElem_mem _)⟩
  funext m
  rw [h2 m]
  exact (Fin.sum_univ_fun_getElem LL (fun L => convL L m)).symm
def aux2_mu (n : ℕ) : ℝ := ((ArithmeticFunction.moebius n : ℤ) : ℝ)
def aux2_ml (a : ℕ → ℝ) (n : ℕ) : ℝ := a n * Real.log n
def aux2_afCut (X : ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨cut X f, by simp [cut]⟩
def aux2_afCutgt (X : ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨cutgt X f, by simp [cutgt]⟩
theorem aux2_coe_afCut (X : ℝ) (f : ArithmeticFunction ℝ) :
    (⇑(aux2_afCut X f) : ℕ → ℝ) = cut X ⇑f := rfl
theorem aux2_coe_afCutgt (X : ℝ) (f : ArithmeticFunction ℝ) :
    (⇑(aux2_afCutgt X f) : ℕ → ℝ) = cutgt X ⇑f := rfl
theorem aux2_coe_mul (f g : ArithmeticFunction ℝ) : (⇑(f * g) : ℕ → ℝ) = dconv ⇑f ⇑g := by
  funext n
  rw [ArithmeticFunction.mul_apply]
  rfl
theorem aux2_afCut_add (X : ℝ) (f : ArithmeticFunction ℝ) :
    aux2_afCut X f + aux2_afCutgt X f = f := by
  ext n
  rw [ArithmeticFunction.add_apply]
  exact congrFun (cut_add_cutgt X ⇑f) n
theorem aux2_coe_vonMangoldt : (⇑ArithmeticFunction.vonMangoldt : ℕ → ℝ) = vm 0 := by
  funext n
  simp [vm]
theorem aux2_coe_zeta :
    (⇑((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) : ℕ → ℝ)
      = lg 0 := by
  funext n
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  unfold lg
  split_ifs <;> simp
theorem aux2_coe_log : (⇑ArithmeticFunction.log : ℕ → ℝ) = lg 1 := by
  funext n
  rw [ArithmeticFunction.log_apply]
  unfold lg
  split_ifs with h
  · simp [h]
  · simp
theorem aux2_coe_moebius :
    (⇑((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) : ℕ → ℝ)
      = aux2_mu := by
  funext n
  rfl
theorem aux2_vaughan_ring {R : Type*} [CommRing R] (Lam Lam1 Lam2 mu mu1 mu2 lg' z : R)
    (h1 : mu * z = 1) (h2 : Lam * z = lg') (h3 : mu1 + mu2 = mu) (h4 : Lam1 + Lam2 = Lam) :
    Lam + mu1 * (Lam1 * z) = Lam1 + mu1 * lg' + mu2 * z * Lam2 := by
  linear_combination (mu1 * z - 1) * h4 - Lam2 * h1 - z * Lam2 * h3 + mu1 * h2
theorem aux2_vaughan0 (X : ℝ) (m : ℕ) :
    vm 0 m = cut X (vm 0) m + dconv (cut X aux2_mu) (lg 1) m
      - dconv (cut X aux2_mu) (dconv (cut X (vm 0)) (lg 0)) m
      + dconv (dconv (cutgt X aux2_mu) (lg 0)) (cutgt X (vm 0)) m := by
  have hid := aux2_vaughan_ring ArithmeticFunction.vonMangoldt
    (aux2_afCut X ArithmeticFunction.vonMangoldt) (aux2_afCutgt X ArithmeticFunction.vonMangoldt)
    ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)
    (aux2_afCut X ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ))
    (aux2_afCutgt X ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ))
    ArithmeticFunction.log
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)
    ArithmeticFunction.coe_moebius_mul_coe_zeta ArithmeticFunction.vonMangoldt_mul_zeta
    (aux2_afCut_add X _) (aux2_afCut_add X _)
  have h := DFunLike.congr_fun hid m
  simp only [ArithmeticFunction.add_apply, aux2_coe_mul, aux2_coe_afCut, aux2_coe_afCutgt,
    aux2_coe_vonMangoldt, aux2_coe_zeta, aux2_coe_log, aux2_coe_moebius] at h
  linarith
theorem aux2_ml_dconv (a b : ℕ → ℝ) (n : ℕ) :
    aux2_ml (dconv a b) n = dconv (aux2_ml a) b n + dconv a (aux2_ml b) n := by
  simp only [aux2_ml, dconv]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hmul, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : (x.1 : ℝ) ≠ 0 := by
    exact_mod_cast left_ne_zero_of_mul (hmul ▸ hn)
  have h2 : (x.2 : ℝ) ≠ 0 := by
    exact_mod_cast right_ne_zero_of_mul (hmul ▸ hn)
  rw [← hmul, Nat.cast_mul, Real.log_mul h1 h2]
  ring
theorem aux2_ml_cut (X : ℝ) (a : ℕ → ℝ) : aux2_ml (cut X a) = cut X (aux2_ml a) := by
  funext n
  simp only [aux2_ml, cut]
  split_ifs
  · rfl
  · rw [zero_mul]
theorem aux2_ml_cutgt (X : ℝ) (a : ℕ → ℝ) : aux2_ml (cutgt X a) = cutgt X (aux2_ml a) := by
  funext n
  simp only [aux2_ml, cutgt]
  split_ifs
  · rfl
  · rw [zero_mul]
theorem aux2_ml_vm0 : aux2_ml (vm 0) = vm 1 := by
  funext n
  simp [aux2_ml, vm]
theorem aux2_ml_lg (i : ℕ) : aux2_ml (lg i) = lg (i + 1) := by
  funext n
  simp only [aux2_ml, lg]
  split_ifs
  · rw [zero_mul]
  · rw [pow_succ]
theorem aux2_vaughan1 (X : ℝ) (m : ℕ) :
    vm 1 m = cut X (vm 1) m + dconv (cut X (aux2_ml aux2_mu)) (lg 1) m
      + dconv (cut X aux2_mu) (lg 2) m
      - dconv (cut X (aux2_ml aux2_mu)) (dconv (cut X (vm 0)) (lg 0)) m
      - dconv (cut X aux2_mu) (dconv (cut X (vm 1)) (lg 0)) m
      - dconv (cut X aux2_mu) (dconv (cut X (vm 0)) (lg 1)) m
      + dconv (aux2_ml (dconv (cutgt X aux2_mu) (lg 0))) (cutgt X (vm 0)) m
      + dconv (dconv (cutgt X aux2_mu) (lg 0)) (cutgt X (vm 1)) m := by
  have key := congrArg (fun x : ℝ => x * Real.log m) (aux2_vaughan0 X m)
  simp only [add_mul, sub_mul] at key
  have t0 : vm 0 m * Real.log m = vm 1 m := by
    have h : aux2_ml (vm 0) m = vm 1 m := by rw [aux2_ml_vm0]
    exact h
  have t1 : cut X (vm 0) m * Real.log m = cut X (vm 1) m := by
    have h : aux2_ml (cut X (vm 0)) m = cut X (vm 1) m := by rw [aux2_ml_cut, aux2_ml_vm0]
    exact h
  have t2 : dconv (cut X aux2_mu) (lg 1) m * Real.log m
      = dconv (cut X (aux2_ml aux2_mu)) (lg 1) m + dconv (cut X aux2_mu) (lg 2) m := by
    have h := aux2_ml_dconv (cut X aux2_mu) (lg 1) m
    rw [aux2_ml_cut, aux2_ml_lg] at h
    exact h
  have t3 : dconv (cut X aux2_mu) (dconv (cut X (vm 0)) (lg 0)) m * Real.log m
      = dconv (cut X (aux2_ml aux2_mu)) (dconv (cut X (vm 0)) (lg 0)) m
        + (dconv (cut X aux2_mu) (dconv (cut X (vm 1)) (lg 0)) m
          + dconv (cut X aux2_mu) (dconv (cut X (vm 0)) (lg 1)) m) := by
    have h := aux2_ml_dconv (cut X aux2_mu) (dconv (cut X (vm 0)) (lg 0)) m
    have h' : aux2_ml (dconv (cut X (vm 0)) (lg 0))
        = fun n => dconv (cut X (vm 1)) (lg 0) n + dconv (cut X (vm 0)) (lg 1) n := by
      funext n
      rw [aux2_ml_dconv, aux2_ml_cut, aux2_ml_vm0, aux2_ml_lg]
    rw [h', dconv_add_right, aux2_ml_cut] at h
    exact h
  have t4 : dconv (dconv (cutgt X aux2_mu) (lg 0)) (cutgt X (vm 0)) m * Real.log m
      = dconv (aux2_ml (dconv (cutgt X aux2_mu) (lg 0))) (cutgt X (vm 0)) m
        + dconv (dconv (cutgt X aux2_mu) (lg 0)) (cutgt X (vm 1)) m := by
    have h := aux2_ml_dconv (dconv (cutgt X aux2_mu) (lg 0)) (cutgt X (vm 0)) m
    rw [aux2_ml_cutgt, aux2_ml_vm0] at h
    exact h
  linarith
theorem aux2_DB_of_le_dtau {a : ℕ → ℝ} (h : ∀ n, |a n| ≤ dtau 2 n) :
    DB 2 1 a ∧ DB 2 1 (aux2_ml a) := by
  have key : ∀ n : ℕ, 0 ≤ Real.log n := fun n => Real.log_natCast_nonneg n
  constructor
  · intro n
    have h1 := h n
    have h2 := dtau_nonneg 2 n
    have h3 : (1 : ℝ) ≤ (1 + Real.log n) ^ 2 := by nlinarith [key n]
    have h4 := mul_le_mul_of_nonneg_right h3 h2
    linarith
  · intro n
    have h1 := h n
    have h2 := dtau_nonneg 2 n
    have h3 : Real.log n ≤ (1 + Real.log n) ^ 2 := by nlinarith [key n]
    have h4 := mul_le_mul_of_nonneg_right h3 h2
    have h5 := mul_le_mul_of_nonneg_right h1 (key n)
    show |a n * Real.log n| ≤ _
    rw [abs_mul, abs_of_nonneg (key n)]
    linarith
theorem aux2_abs_mu_le_one (n : ℕ) : |aux2_mu n| ≤ 1 := by
  unfold aux2_mu
  rw [← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one
theorem aux2_abs_mu_le_dtau (n : ℕ) : |aux2_mu n| ≤ dtau 2 n := by
  by_cases hn : n = 0
  · subst hn
    simp [aux2_mu, dtau_zero_right]
  · exact le_trans (aux2_abs_mu_le_one n) (one_le_dtau (by norm_num) hn)
theorem aux2_abs_dconv_le {a b : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1) (hb : ∀ n, |b n| ≤ 1) (n : ℕ) :
    |dconv a b n| ≤ dtau 2 n := by
  unfold dconv
  calc |∑ d ∈ n.divisorsAntidiagonal, a d.1 * b d.2|
      ≤ ∑ d ∈ n.divisorsAntidiagonal, |a d.1 * b d.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ n.divisorsAntidiagonal, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
        rw [abs_mul]
        exact mul_le_one₀ (ha _) (abs_nonneg _) (hb _)
    _ = dtau 2 n := by
        rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ℝ)), dtau_two]
        simp
theorem aux2_abs_cutgt_le (X : ℝ) {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1) (n : ℕ) :
    |cutgt X a n| ≤ 1 := by
  unfold cutgt
  split_ifs
  · exact ha n
  · simp
theorem aux2_lg_zero_right (i : ℕ) : lg i 0 = 0 := by
  simp [lg]
theorem aux2_abs_lg_zero_le (n : ℕ) : |lg 0 n| ≤ 1 := by
  unfold lg
  split_ifs <;> simp
theorem aux2_SuppGt_ml {X : ℝ} {a : ℕ → ℝ} (h : SuppGt X a) : SuppGt X (aux2_ml a) := by
  intro n hn
  simp [aux2_ml, h n hn]
theorem aux2_convL_one {a : ℕ → ℝ} (ha : a 0 = 0) : convL [a] = a := by
  show dconv a delta = a
  exact dconv_delta ha
theorem aux2_convL_two (a : ℕ → ℝ) {b : ℕ → ℝ} (hb : b 0 = 0) : convL [a, b] = dconv a b := by
  show dconv a (dconv b delta) = _
  rw [dconv_delta hb]
theorem aux2_convL_three (a b : ℕ → ℝ) {c : ℕ → ℝ} (hc : c 0 = 0) :
    convL [a, b, c] = dconv a (dconv b c) := by
  show dconv a (dconv b (dconv c delta)) = _
  rw [dconv_delta hc]
theorem aux2_forall1 {P : (ℕ → ℝ) → Prop} {a : ℕ → ℝ} (ha : P a) : ∀ f ∈ [a], P f := by
  intro f hf
  rw [List.mem_singleton] at hf
  subst hf
  exact ha
theorem aux2_forall2 {P : (ℕ → ℝ) → Prop} {a b : ℕ → ℝ} (ha : P a) (hb : P b) :
    ∀ f ∈ [a, b], P f := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ha
  · exact aux2_forall1 hb f hf
theorem aux2_forall3 {P : (ℕ → ℝ) → Prop} {a b c : ℕ → ℝ} (ha : P a) (hb : P b) (hc : P c) :
    ∀ f ∈ [a, b, c], P f := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ha
  · exact aux2_forall2 hb hc f hf
theorem vaughan_aux {T : ℝ} (hT : 1 ≤ T) {j : ℕ} (hj : j ≤ 1) :
    ∃ (n : ℕ) (p : Fin n → ℕ → ℝ) (sg : Fin n → ℝ), n ≤ 8 ∧ (∀ k, |sg k| ≤ 1) ∧
      vm j = (fun m => ∑ k : Fin n, sg k * p k m) ∧
      ∀ k, (∃ l : List (ℕ → ℝ), l.length ≤ 3 ∧
              (∀ f ∈ l, (DB 2 1 f ∧ SuppLe (Real.sqrt T) f) ∨ ∃ i : ℕ, i ≤ 2 ∧ f = lg i) ∧
              p k = convL l) ∨
           (∃ E M : ℕ → ℝ, DB 2 1 E ∧ DB 2 1 M ∧ SuppGt (Real.sqrt T) E ∧
              SuppGt (Real.sqrt T) M ∧ p k = dconv E M) := by
  generalize Real.sqrt T = X
  have hv0 : DB 2 1 (vm 0) := DB_vm (by norm_num)
  have hv1 : DB 2 1 (vm 1) := DB_vm (by norm_num)
  have hμ := aux2_DB_of_le_dtau aux2_abs_mu_le_dtau
  have hE := aux2_DB_of_le_dtau
    (aux2_abs_dconv_le (aux2_abs_cutgt_le X aux2_abs_mu_le_one) aux2_abs_lg_zero_le)
  have hEs : SuppGt X (dconv (cutgt X aux2_mu) (lg 0)) := suppGt_dconv_left (SuppGt_cutgt X _) _
  have hEs' := aux2_SuppGt_ml hEs
  have aΛ : (DB 2 1 (cut X (vm 0)) ∧ SuppLe X (cut X (vm 0))) ∨
      ∃ i : ℕ, i ≤ 2 ∧ cut X (vm 0) = lg i :=
    Or.inl ⟨hv0.cut zero_le_one X, SuppLe_cut X _⟩
  have aΛ' : (DB 2 1 (cut X (vm 1)) ∧ SuppLe X (cut X (vm 1))) ∨
      ∃ i : ℕ, i ≤ 2 ∧ cut X (vm 1) = lg i :=
    Or.inl ⟨hv1.cut zero_le_one X, SuppLe_cut X _⟩
  have aμ : (DB 2 1 (cut X aux2_mu) ∧ SuppLe X (cut X aux2_mu)) ∨
      ∃ i : ℕ, i ≤ 2 ∧ cut X aux2_mu = lg i :=
    Or.inl ⟨hμ.1.cut zero_le_one X, SuppLe_cut X _⟩
  have aμ' : (DB 2 1 (cut X (aux2_ml aux2_mu)) ∧ SuppLe X (cut X (aux2_ml aux2_mu))) ∨
      ∃ i : ℕ, i ≤ 2 ∧ cut X (aux2_ml aux2_mu) = lg i :=
    Or.inl ⟨hμ.2.cut zero_le_one X, SuppLe_cut X _⟩
  have al : ∀ i : ℕ, i ≤ 2 → ((DB 2 1 (lg i) ∧ SuppLe X (lg i)) ∨
      ∃ i' : ℕ, i' ≤ 2 ∧ lg i = lg i') := fun i hi => Or.inr ⟨i, hi, rfl⟩
  have hM : DB 2 1 (cutgt X (vm 0)) := hv0.cutgt zero_le_one X
  have hM' : DB 2 1 (cutgt X (vm 1)) := hv1.cutgt zero_le_one X
  have z0 : cut X (vm 0) 0 = 0 := (hv0.cut zero_le_one X).zero
  have z1 : cut X (vm 1) 0 = 0 := (hv1.cut zero_le_one X).zero
  interval_cases j
  · refine ⟨4, ![convL [cut X (vm 0)], convL [cut X aux2_mu, lg 1],
        convL [cut X aux2_mu, cut X (vm 0), lg 0],
        dconv (dconv (cutgt X aux2_mu) (lg 0)) (cutgt X (vm 0))],
      ![1, 1, -1, 1], by norm_num, ?_, ?_, ?_⟩
    · intro k
      fin_cases k <;> simp
    · funext m
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [aux2_convL_one z0, aux2_convL_two _ (aux2_lg_zero_right 1),
        aux2_convL_three _ _ (aux2_lg_zero_right 0)]
      linarith [aux2_vaughan0 X m]
    · intro k
      fin_cases k
      · exact Or.inl ⟨_, by simp, aux2_forall1 aΛ, rfl⟩
      · exact Or.inl ⟨_, by simp, aux2_forall2 aμ (al 1 (by norm_num)), rfl⟩
      · exact Or.inl ⟨_, by simp, aux2_forall3 aμ aΛ (al 0 (by norm_num)), rfl⟩
      · exact Or.inr ⟨_, _, hE.1, hM, hEs, SuppGt_cutgt X _, rfl⟩
  · refine ⟨8, ![convL [cut X (vm 1)], convL [cut X (aux2_ml aux2_mu), lg 1],
        convL [cut X aux2_mu, lg 2],
        convL [cut X (aux2_ml aux2_mu), cut X (vm 0), lg 0],
        convL [cut X aux2_mu, cut X (vm 1), lg 0],
        convL [cut X aux2_mu, cut X (vm 0), lg 1],
        dconv (aux2_ml (dconv (cutgt X aux2_mu) (lg 0))) (cutgt X (vm 0)),
        dconv (dconv (cutgt X aux2_mu) (lg 0)) (cutgt X (vm 1))],
      ![1, 1, 1, -1, -1, -1, 1, 1], le_refl _, ?_, ?_, ?_⟩
    · intro k
      fin_cases k <;> simp
    · funext m
      rw [Fin.sum_univ_eight]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [aux2_convL_one z1, aux2_convL_two _ (aux2_lg_zero_right 1),
        aux2_convL_two _ (aux2_lg_zero_right 2), aux2_convL_three _ _ (aux2_lg_zero_right 0),
        aux2_convL_three _ _ (aux2_lg_zero_right 0), aux2_convL_three _ _ (aux2_lg_zero_right 1)]
      linarith [aux2_vaughan1 X m]
    · intro k
      fin_cases k
      · exact Or.inl ⟨_, by simp, aux2_forall1 aΛ', rfl⟩
      · exact Or.inl ⟨_, by simp, aux2_forall2 aμ' (al 1 (by norm_num)), rfl⟩
      · exact Or.inl ⟨_, by simp, aux2_forall2 aμ (al 2 (by norm_num)), rfl⟩
      · exact Or.inl ⟨_, by simp, aux2_forall3 aμ' aΛ (al 0 (by norm_num)), rfl⟩
      · exact Or.inl ⟨_, by simp, aux2_forall3 aμ aΛ' (al 0 (by norm_num)), rfl⟩
      · exact Or.inl ⟨_, by simp, aux2_forall3 aμ aΛ (al 1 (by norm_num)), rfl⟩
      · exact Or.inr ⟨_, _, hE.2, hM, hEs', SuppGt_cutgt X _, rfl⟩
      · exact Or.inr ⟨_, _, hE.1, hM', hEs, SuppGt_cutgt X _, rfl⟩
end BHB.Arith
end
end Src_BHB_Arith_LCListAux2
section Src_BHB_Arith_LCList
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith
theorem cut_levels {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {T : ℝ} (hT : 1 ≤ T) :
    T ^ θ ≤ c0 θ T ∧ c0 θ T ≤ Real.sqrt T ∧ Real.sqrt T ≤ zcut θ T ∧ zcut θ T ≤ A0 θ T ∧
    c0 θ T * zcut θ T = A0 θ T ∧ c0 θ T * A0 θ T = X0 θ T ∧ X0 θ T ≤ zcut θ T * A0 θ T ∧
    X0 θ T ≤ A0 θ T * Real.sqrt T ∧ T ^ θ * Wsc θ T ^ 2 = X1 θ T ∧ 1 ≤ Wsc θ T ∧ 1 ≤ c0 θ T :=
  cut_levels_aux hθ hθ' hT
theorem LCB_convL_reduced {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H)
    (N : ℕ) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (B : ℝ) (l : List (ℕ → ℝ)), 1 ≤ g₀ →
      1 ≤ B → l.length ≤ N → (∀ f ∈ l, IsRough θ T B f ∨ IsSmooth B f) →
      LCB θ H T g₀ (convL l) (C * B ^ N * Real.log T ^ c) :=
  LCB_convL_reduced_aux hθ hθ' H hH N
theorem rd_convL (l : List (ℕ → ℝ)) {g : ℕ} (hg : 1 ≤ g) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (n : ℕ) (L' : Fin n → List (ℕ → ℝ)), (n : ℝ) ≤ dtau 2 g ^ l.length ∧
      rd (convL l) g r = (fun m => ∑ t : Fin n, convL (L' t) m) ∧
      ∀ t, List.Forall₂
        (fun f f' => ∃ g₁ D : ℕ, g₁ ∣ g ∧ D ∣ r * g ∧ f' = rd f g₁ D) l (L' t) :=
  rd_convL_aux l hg hr
theorem LCU_convL {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (B : ℝ) (l : List (ℕ → ℝ)), 1 ≤ B →
      l.length ≤ 6 → (∀ f ∈ l, IsRough θ T B f ∨ ∃ i : ℕ, i ≤ 2 ∧ f = lg i) →
      LCU θ H T (convL l) (C * B ^ 6 * Real.log T ^ c) := by
  obtain ⟨C1, T1, c1, hC1, h1⟩ := LCB_convL_reduced hθ hθ' H hH 6
  refine ⟨C1 * 2 ^ 12, max T1 (Real.exp 1), c1 + 12, by positivity, ?_⟩
  intro T hT B l hB hl hat g r Q hg hr hQ hgrQ
  have hT1 : T1 ≤ T := le_trans (le_max_left _ _) hT
  obtain ⟨hTone, hT0, hL⟩ := wp8_large_T (le_trans (le_max_right _ _) hT)
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one hL
  have hgT : (g : ℝ) ≤ T := wp8_g_le_T hθ' hTone hr hQ hgrQ
  have hτg : 1 ≤ dtau 2 g := one_le_dtau (by norm_num) (by omega)
  have hτr : 1 ≤ dtau 2 r := one_le_dtau (by norm_num) (by omega)
  have hτg0 : 0 ≤ dtau 2 g := dtau_nonneg 2 g
  have hτr0 : 0 ≤ dtau 2 r := dtau_nonneg 2 r
  obtain ⟨n, L', hn, hrd, hfa⟩ := rd_convL l hg hr
  have hW0 : 0 ≤ (1 + Real.log T) ^ 2 * (dtau 2 g * dtau 2 r) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg hτg0 hτr0)
  have hW1 : 1 ≤ (1 + Real.log T) ^ 2 * (dtau 2 g * dtau 2 r) := by
    have h1' : (1 : ℝ) ≤ (1 + Real.log T) ^ 2 := one_le_pow₀ (by linarith)
    have h2' : (1 : ℝ) ≤ dtau 2 g * dtau 2 r := one_le_mul_of_one_le_of_one_le hτg hτr
    exact one_le_mul_of_one_le_of_one_le h1' h2'
  have hB' : 1 ≤ B * ((1 + Real.log T) ^ 2 * (dtau 2 g * dtau 2 r)) :=
    one_le_mul_of_one_le_of_one_le hB hW1
  have hatoms : ∀ t, ∀ f' ∈ L' t,
      IsRough θ T (B * ((1 + Real.log T) ^ 2 * (dtau 2 g * dtau 2 r))) f' ∨
      IsSmooth (B * ((1 + Real.log T) ^ 2 * (dtau 2 g * dtau 2 r))) f' := by
    intro t f' hf'
    obtain ⟨f, hf, g₁, D, hg₁, hD, rfl⟩ := wp8_forall₂_mem_right (hfa t) f' hf'
    have hg₁1 : 1 ≤ g₁ := Nat.pos_of_dvd_of_pos hg₁ hg
    have hD1 : 1 ≤ D := Nat.pos_of_dvd_of_pos hD (Nat.mul_pos hr hg)
    have hlog : (1 + Real.log g₁) ^ 2 ≤ (1 + Real.log T) ^ 2 :=
      pow_le_pow_left₀ (wp8_one_add_log_nat_nonneg g₁) (wp8_one_add_log_dvd_le hg₁ hg hgT) 2
    have hτg₁ : dtau 2 g₁ ≤ dtau 2 g * dtau 2 r :=
      le_trans (dtau_dvd_le (by norm_num) hg₁ (by omega)) (le_mul_of_one_le_right hτg0 hτr)
    have hτD : dtau 2 D ≤ dtau 2 g * dtau 2 r :=
      calc dtau 2 D ≤ dtau 2 (r * g) :=
            dtau_dvd_le (by norm_num) hD (Nat.mul_ne_zero (by omega) (by omega))
        _ ≤ dtau 2 r * dtau 2 g := dtau_mul_le 2 r g
        _ = dtau 2 g * dtau 2 r := mul_comm _ _
    rcases hat f hf with hfr | ⟨i, hi, rfl⟩
    · left
      refine (hfr.rd hB0 hTone hg₁1 D).mono_wp8 ?_ ?_
      · exact mul_le_mul_of_nonneg_left
          (mul_le_mul hlog hτg₁ (dtau_nonneg _ _) (sq_nonneg _)) hB0
      · exact mul_nonneg hB0 (mul_nonneg (sq_nonneg _) (dtau_nonneg _ _))
    · right
      rw [rd_lg hg₁1 i D]
      refine ⟨i, g₁, D, hi, hg₁1, hD1, rfl, ?_⟩
      calc (1 + Real.log g₁) ^ 2 * dtau 2 D
          ≤ (1 + Real.log T) ^ 2 * (dtau 2 g * dtau 2 r) :=
            mul_le_mul hlog hτD (dtau_nonneg _ _) (sq_nonneg _)
        _ ≤ B * ((1 + Real.log T) ^ 2 * (dtau 2 g * dtau 2 r)) := le_mul_of_one_le_left hW0 hB
  have hlen : ∀ t, (L' t).length ≤ 6 := fun t => by
    rw [← (hfa t).length_eq]
    exact hl
  have hsum := LCB.sum hH hT0 (g₀ := g) (θ := θ) Finset.univ (fun t => convL (L' t))
    (fun _ => C1 * (B * ((1 + Real.log T) ^ 2 * (dtau 2 g * dtau 2 r))) ^ 6 * Real.log T ^ c1)
    (fun t _ => ⟨_, _, DB_convL hB' (L' t) (fun f hf => wp8_atom_DB (hatoms t f hf))⟩)
    (fun t _ => h1 T hT1 g _ (L' t) hg hB' (hlen t) (hatoms t))
  rw [hrd]
  refine le_trans (hsum r Q hr hQ hgrQ) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (wp8_bound_factor_nonneg θ hT0 r Q)
  have hn6 : (n : ℝ) ≤ dtau 2 g ^ 6 := le_trans hn (pow_le_pow_right₀ hτg hl)
  have h12 : (1 + Real.log T) ^ 12 ≤ 2 ^ 12 * Real.log T ^ 12 := wp8_one_add_log_pow_le hL 12
  have hg12 : dtau 2 g ^ 12 ≤ dtau 2 g ^ 16 := pow_le_pow_right₀ hτg (by norm_num)
  have hr6 : dtau 2 r ^ 6 ≤ dtau 2 r ^ 8 := pow_le_pow_right₀ hτr (by norm_num)
  have hCB : 0 ≤ C1 * B ^ 6 * Real.log T ^ c1 :=
    mul_nonneg (mul_nonneg hC1.le (pow_nonneg hB0 _)) (pow_nonneg hL0 _)
  calc (n : ℝ) * (C1 * (B * ((1 + Real.log T) ^ 2 * (dtau 2 g * dtau 2 r))) ^ 6
          * Real.log T ^ c1)
      ≤ dtau 2 g ^ 6 * (C1 * (B * ((1 + Real.log T) ^ 2 * (dtau 2 g * dtau 2 r))) ^ 6
          * Real.log T ^ c1) :=
        mul_le_mul_of_nonneg_right hn6
          (mul_nonneg (mul_nonneg hC1.le (pow_nonneg (le_trans zero_le_one hB') _))
            (pow_nonneg hL0 _))
    _ = C1 * B ^ 6 * Real.log T ^ c1 * (1 + Real.log T) ^ 12
          * (dtau 2 g ^ 12 * dtau 2 r ^ 6) := by ring
    _ ≤ C1 * B ^ 6 * Real.log T ^ c1 * (2 ^ 12 * Real.log T ^ 12)
          * (dtau 2 g ^ 16 * dtau 2 r ^ 8) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h12 hCB)
          (mul_le_mul hg12 hr6 (pow_nonneg hτr0 _) (pow_nonneg hτg0 _))
          (mul_nonneg (pow_nonneg hτg0 _) (pow_nonneg hτr0 _))
          (mul_nonneg hCB (by positivity))
    _ = C1 * 2 ^ 12 * B ^ 6 * Real.log T ^ (c1 + 12) * wt g r := by
        unfold wt
        ring
theorem LCU_vaughanII {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (B : ℝ) (X E M : ℕ → ℝ), 1 ≤ B → DB 6 B X →
      DB 2 1 E → DB 2 1 M → SuppGt (Real.sqrt T) E → SuppGt (Real.sqrt T) M →
      LCU θ H T (dconv X (dconv E M)) (C * B * Real.log T ^ c) := by
  obtain ⟨C1, T1, c1, hC1, h1⟩ := LCB_vaughanII hθ hθ' H hH 8
  refine ⟨C1 * 2 ^ 10, max T1 (Real.exp 1), c1 + 10, by positivity, ?_⟩
  intro T hT B X E M hB hX hE hM hEs hMs g r Q hg hr hQ hgrQ
  have hT1 : T1 ≤ T := le_trans (le_max_left _ _) hT
  obtain ⟨hTone, hT0, hL⟩ := wp8_large_T (le_trans (le_max_right _ _) hT)
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one hL
  have hgT : (g : ℝ) ≤ T := wp8_g_le_T hθ' hTone hr hQ hgrQ
  have hτg : 1 ≤ dtau 2 g := one_le_dtau (by norm_num) (by omega)
  have hτr : 1 ≤ dtau 2 r := one_le_dtau (by norm_num) (by omega)
  have hτg0 : 0 ≤ dtau 2 g := dtau_nonneg 2 g
  have hτr0 : 0 ≤ dtau 2 r := dtau_nonneg 2 r
  have h1L : 0 ≤ 1 + Real.log T := by linarith
  have hrw : dconv X (dconv E M) = dconv M (dconv E X) := by
    rw [dconv_comm X (dconv E M), dconv_comm E M, dconv_assoc]
  have hEX : DB 8 (1 * B) (dconv E X) := hE.dconv hX zero_le_one hB0
  have hEXs : SuppGt (Real.sqrt T) (dconv E X) := suppGt_dconv_left hEs X
  have hKM0 : 0 ≤ (1 + Real.log T) ^ 2 * dtau 2 g := mul_nonneg (sq_nonneg _) hτg0
  have hKG0 : 0 ≤ B * ((1 + Real.log T) ^ 8 * dtau 2 g ^ 7) :=
    mul_nonneg hB0 (mul_nonneg (pow_nonneg h1L _) (pow_nonneg hτg0 _))
  have hpieces : ∀ g₁ ∈ g.divisors,
      DB 8 ((1 + Real.log T) ^ 2 * dtau 2 g) (rd M g₁ (r * (g / g₁))) ∧
      DB 8 (B * ((1 + Real.log T) ^ 8 * dtau 2 g ^ 7)) (rd (dconv E X) (g / g₁) r) ∧
      SuppGt (Real.sqrt T / g) (rd M g₁ (r * (g / g₁))) ∧
      SuppGt (Real.sqrt T / g) (rd (dconv E X) (g / g₁) r) := by
    intro g₁ hg₁
    have hd : g₁ ∣ g := Nat.dvd_of_mem_divisors hg₁
    have hg₁1 : 1 ≤ g₁ := Nat.pos_of_dvd_of_pos hd hg
    have hd2 : g / g₁ ∣ g := Nat.div_dvd_of_dvd hd
    have hg₂1 : 1 ≤ g / g₁ := Nat.pos_of_dvd_of_pos hd2 hg
    have hgpos : (0 : ℝ) < g := by exact_mod_cast hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (hM.rd zero_le_one hg₁1 (r * (g / g₁))).mono (by norm_num) ?_ ?_
      · rw [one_mul]
        exact mul_le_mul
          (pow_le_pow_left₀ (wp8_one_add_log_nat_nonneg g₁) (wp8_one_add_log_dvd_le hd hg hgT) 2)
          (dtau_dvd_le (by norm_num) hd (by omega)) (dtau_nonneg _ _) (sq_nonneg _)
      · rw [one_mul]
        exact mul_nonneg (sq_nonneg _) (dtau_nonneg _ _)
    · refine (hEX.rd (by linarith) hg₂1 r).mono le_rfl ?_ ?_
      · rw [one_mul]
        refine mul_le_mul_of_nonneg_left ?_ hB0
        refine mul_le_mul
          (pow_le_pow_left₀ (wp8_one_add_log_nat_nonneg _) (wp8_one_add_log_dvd_le hd2 hg hgT) 8)
          ?_ (dtau_nonneg _ _) (pow_nonneg h1L _)
        exact le_trans (dtau_succ_le_pow 7 (g / g₁))
          (pow_le_pow_left₀ (dtau_nonneg _ _) (dtau_dvd_le (by norm_num) hd2 (by omega)) 7)
      · rw [one_mul]
        exact mul_nonneg hB0
          (mul_nonneg (pow_nonneg (wp8_one_add_log_nat_nonneg _) _) (dtau_nonneg _ _))
    · refine (hMs.rd hg₁1 (r * (g / g₁))).mono_wp8 ?_
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg T) (by exact_mod_cast hg₁1)
        (by exact_mod_cast Nat.le_of_dvd hg hd)
    · refine (hEXs.rd hg₂1 r).mono_wp8 ?_
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg T) (by exact_mod_cast hg₂1)
        (by exact_mod_cast Nat.le_of_dvd hg hd2)
  have hsum := LCB.sum hH hT0 (g₀ := g) (θ := θ) g.divisors
    (fun g₁ => dconv (rd M g₁ (r * (g / g₁))) (rd (dconv E X) (g / g₁) r))
    (fun _ => C1 * ((1 + Real.log T) ^ 2 * dtau 2 g)
      * (B * ((1 + Real.log T) ^ 8 * dtau 2 g ^ 7)) * Real.log T ^ c1)
    (fun g₁ hg₁ => ⟨_, _, (hpieces g₁ hg₁).1.dconv (hpieces g₁ hg₁).2.1 hKM0 hKG0⟩)
    (fun g₁ hg₁ => h1 T hT1 g _ _ _ _ hg hKM0 hKG0 (hpieces g₁ hg₁).1 (hpieces g₁ hg₁).2.1
      (hpieces g₁ hg₁).2.2.1 (hpieces g₁ hg₁).2.2.2)
  rw [hrw, rd_dconv M (dconv E X) hg r]
  refine le_trans (hsum r Q hr hQ hgrQ) ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← dtau_two]
  refine mul_le_mul_of_nonneg_right ?_ (wp8_bound_factor_nonneg θ hT0 r Q)
  have h10 : (1 + Real.log T) ^ 10 ≤ 2 ^ 10 * Real.log T ^ 10 := wp8_one_add_log_pow_le hL 10
  have hg9 : dtau 2 g ^ 9 ≤ dtau 2 g ^ 16 * dtau 2 r ^ 8 :=
    le_trans (pow_le_pow_right₀ hτg (by norm_num))
      (le_mul_of_one_le_right (pow_nonneg hτg0 _) (one_le_pow₀ hτr))
  have hCB : 0 ≤ C1 * B * Real.log T ^ c1 :=
    mul_nonneg (mul_nonneg hC1.le hB0) (pow_nonneg hL0 _)
  calc dtau 2 g * (C1 * ((1 + Real.log T) ^ 2 * dtau 2 g)
          * (B * ((1 + Real.log T) ^ 8 * dtau 2 g ^ 7)) * Real.log T ^ c1)
      = C1 * B * Real.log T ^ c1 * (1 + Real.log T) ^ 10 * dtau 2 g ^ 9 := by ring
    _ ≤ C1 * B * Real.log T ^ c1 * (2 ^ 10 * Real.log T ^ 10)
          * (dtau 2 g ^ 16 * dtau 2 r ^ 8) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h10 hCB) hg9 (pow_nonneg hτg0 _)
          (mul_nonneg hCB (by positivity))
    _ = C1 * 2 ^ 10 * B * Real.log T ^ (c1 + 10) * wt g r := by
        unfold wt
        ring
theorem vaughan {T : ℝ} (hT : 1 ≤ T) {j : ℕ} (hj : j ≤ 1) :
    ∃ (n : ℕ) (p : Fin n → ℕ → ℝ) (sg : Fin n → ℝ), n ≤ 8 ∧ (∀ k, |sg k| ≤ 1) ∧
      vm j = (fun m => ∑ k : Fin n, sg k * p k m) ∧
      ∀ k, (∃ l : List (ℕ → ℝ), l.length ≤ 3 ∧
              (∀ f ∈ l, (DB 2 1 f ∧ SuppLe (Real.sqrt T) f) ∨ ∃ i : ℕ, i ≤ 2 ∧ f = lg i) ∧
              p k = convL l) ∨
           (∃ E M : ℕ → ℝ, DB 2 1 E ∧ DB 2 1 M ∧ SuppGt (Real.sqrt T) E ∧
              SuppGt (Real.sqrt T) M ∧ p k = dconv E M) :=
  vaughan_aux hT hj
theorem LCU_seqA {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (F : ℕ → ℝ) (is : List ℕ) (j : ℕ), DB 1 1 F →
      SuppLe (T ^ θ) F → is.length ≤ 2 → (∀ i ∈ is, i ≤ 2) → j ≤ 1 →
      LCU θ H T (seqA F is j) (C * Real.log T ^ c) := by
  obtain ⟨C1, T1, c1, hC1, h1⟩ := LCU_convL hθ hθ' H hH
  obtain ⟨C2, T2, c2, hC2, h2⟩ := LCU_vaughanII hθ hθ' H hH
  refine ⟨8 * (C1 + C2), max (max T1 T2) (Real.exp 1), max c1 c2, by positivity, ?_⟩
  intro T hT F is j hF hFs his hi hj
  have hT1 : T1 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T2 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  obtain ⟨hTone, hT0, hL⟩ := wp8_large_T (le_trans (le_max_right _ _) hT)
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one hL
  obtain ⟨hl1, hl2, hl3, -, -, -, -, -, -, -, -⟩ := cut_levels hθ hθ' hTone
  obtain ⟨n, p, sg, hn, hsg, hvm, hp⟩ := vaughan hTone hj
  have hc1 : Real.log T ^ c1 ≤ Real.log T ^ max c1 c2 := pow_le_pow_right₀ hL (le_max_left _ _)
  have hc2 : Real.log T ^ c2 ≤ Real.log T ^ max c1 c2 := pow_le_pow_right₀ hL (le_max_right _ _)
  have hLm : 0 ≤ Real.log T ^ max c1 c2 := pow_nonneg hL0 _
  have hSatoms : ∀ f ∈ is.map lg, DB 2 1 f := by
    intro f hf
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hf
    exact DB_lg (hi i hi')
  have hS : DB 4 1 (smoothConv is) := by
    have h := DB_convL (B := 1) le_rfl (is.map lg) hSatoms
    rw [List.length_map, one_pow] at h
    exact h.mono (by omega) le_rfl zero_le_one
  have hFS : DB 6 1 (dconv F (smoothConv is)) :=
    (hF.dconv hS zero_le_one zero_le_one).mono (by norm_num) (by norm_num) (by norm_num)
  have hFrough : IsRough θ T 1 F :=
    ⟨hF.mono (by norm_num) le_rfl zero_le_one, hFs.mono_wp8 (le_trans hl1 (le_trans hl2 hl3))⟩
  have hseq : seqA F is j
      = fun m => ∑ k : Fin n, sg k * dconv (dconv F (smoothConv is)) (p k) m := by
    unfold seqA
    rw [hvm, wp8_dconv_sum_smul_right]
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      (∃ (s : ℕ) (B : ℝ), 0 ≤ B ∧ DB s B (dconv (dconv F (smoothConv is)) (p k))) ∧
      LCU θ H T (dconv (dconv F (smoothConv is)) (p k))
        ((C1 + C2) * Real.log T ^ max c1 c2) := by
    intro k _
    rcases hp k with ⟨l, hl, hat, hpk⟩ | ⟨E, M, hE, hM, hEs, hMs, hpk⟩
    · rw [hpk]
      have hlDB : ∀ f ∈ l, DB 2 1 f := by
        intro f hf
        rcases hat f hf with h | ⟨i, hi', rfl⟩
        · exact h.1
        · exact DB_lg hi'
      refine ⟨⟨_, _, by norm_num, hFS.dconv (DB_convL (B := 1) le_rfl l hlDB) zero_le_one
        (by norm_num)⟩, ?_⟩
      have e : dconv (dconv F (smoothConv is)) (convL l) = convL (F :: (is.map lg ++ l)) := by
        show _ = dconv F (convL (is.map lg ++ l))
        rw [convL_append, dconv_assoc]
        rfl
      rw [e]
      have hlen : (F :: (is.map lg ++ l)).length ≤ 6 := by
        simp only [List.length_cons, List.length_append, List.length_map]
        omega
      have hatoms : ∀ f ∈ F :: (is.map lg ++ l),
          IsRough θ T 1 f ∨ ∃ i : ℕ, i ≤ 2 ∧ f = lg i := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact Or.inl hFrough
        · rcases List.mem_append.mp hf with hf | hf
          · obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hf
            exact Or.inr ⟨i, hi i hi', rfl⟩
          · rcases hat f hf with h | h
            · exact Or.inl ⟨h.1, h.2.mono_wp8 hl3⟩
            · exact Or.inr h
      refine (h1 T hT1 1 _ le_rfl hlen hatoms).mono_wp8 ?_ hT0
      have : C1 * 1 ^ 6 * Real.log T ^ c1 ≤ C1 * Real.log T ^ max c1 c2 := by
        rw [one_pow, mul_one]
        exact mul_le_mul_of_nonneg_left hc1 hC1.le
      have h' : 0 ≤ C2 * Real.log T ^ max c1 c2 := mul_nonneg hC2.le hLm
      linarith [this, h']
    · rw [hpk]
      refine ⟨⟨_, _, by norm_num, hFS.dconv (hE.dconv hM zero_le_one zero_le_one) zero_le_one
        (by norm_num)⟩, ?_⟩
      refine (h2 T hT2 1 _ E M le_rfl hFS hE hM hEs hMs).mono_wp8 ?_ hT0
      have : C2 * 1 * Real.log T ^ c2 ≤ C2 * Real.log T ^ max c1 c2 := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left hc2 hC2.le
      have h' : 0 ≤ C1 * Real.log T ^ max c1 c2 := mul_nonneg hC1.le hLm
      linarith [this, h']
  rw [hseq]
  refine (LCU.sum_smul_wp8 hH hT0 Finset.univ sg
    (fun k => dconv (dconv F (smoothConv is)) (p k))
    (fun _ => (C1 + C2) * Real.log T ^ max c1 c2)
    (fun k hk => (hterm k hk).1) (fun k hk => (hterm k hk).2)).mono_wp8 ?_ hT0
  have hK0 : 0 ≤ (C1 + C2) * Real.log T ^ max c1 c2 := mul_nonneg (by linarith) hLm
  calc ∑ k : Fin n, |sg k| * ((C1 + C2) * Real.log T ^ max c1 c2)
      ≤ ∑ _k : Fin n, (C1 + C2) * Real.log T ^ max c1 c2 :=
        Finset.sum_le_sum fun k _ => mul_le_of_le_one_left hK0 (hsg k)
    _ = (n : ℝ) * ((C1 + C2) * Real.log T ^ max c1 c2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 8 * ((C1 + C2) * Real.log T ^ max c1 c2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hK0
    _ = 8 * (C1 + C2) * Real.log T ^ max c1 c2 := by ring
end BHB.Arith
end
end Src_BHB_Arith_LCList
section Src_BHB_Arith_SmallCondAux1
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith.SC9
theorem sum_vonMangoldt_not_coprime_le {D : ℕ} (hD : 1 ≤ D) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (if Nat.Coprime n D then 0 else Λ n)
      ≤ (Nat.log 2 N : ℝ) * Real.log D := by
  classical
  have hsub : (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n D ∧ Λ n ≠ 0)
      ⊆ (D.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 N)).image
          (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hcop, hΛ⟩ := hn
    have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    rw [Finset.mem_image]
    refine ⟨(p, k), ?_, rfl⟩
    rw [Finset.mem_product, Nat.mem_primeFactors, Finset.mem_Icc]
    have hpD : p ∣ D := by
      by_contra h
      exact hcop (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr h))
    refine ⟨⟨hp, hpD, by omega⟩, hk, ?_⟩
    apply Nat.le_log_of_pow_le (by norm_num)
    exact le_trans (Nat.pow_le_pow_left hp.two_le k) hnN
  have hprod : ∑ p ∈ D.primeFactors, Real.log (p : ℝ) ≤ Real.log D := by
    rw [← Real.log_prod (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity)]
    have hdvd : ∏ p ∈ D.primeFactors, p ∣ D := Nat.prod_primeFactors_dvd D
    have hle : ∏ p ∈ D.primeFactors, p ≤ D := Nat.le_of_dvd (by omega) hdvd
    have hpos : 0 < ∏ p ∈ D.primeFactors, p :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have h1 : ((∏ p ∈ D.primeFactors, p : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hle
    rw [Nat.cast_prod] at h1
    apply Real.log_le_log _ h1
    have : (0 : ℝ) < ((∏ p ∈ D.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast hpos
    rwa [Nat.cast_prod] at this
  calc ∑ n ∈ Finset.Icc 1 N, (if Nat.Coprime n D then 0 else Λ n)
      = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n D ∧ Λ n ≠ 0), Λ n := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        by_cases h : Nat.Coprime n D
        · simp [h]
        · by_cases h' : Λ n = 0
          · simp [h, h']
          · simp [h, h']
    _ ≤ ∑ n ∈ (D.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 N)).image
          (fun pk : ℕ × ℕ => pk.1 ^ pk.2), Λ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ pk ∈ D.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 N), Λ (pk.1 ^ pk.2) :=
        Finset.sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = ∑ p ∈ D.primeFactors, ∑ k ∈ Finset.Icc 1 (Nat.log 2 N), Real.log (p : ℝ) := by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro k hk
        have hk1 := (Finset.mem_Icc.mp hk).1
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primeFactors hp)]
    _ = (Nat.log 2 N : ℝ) * ∑ p ∈ D.primeFactors, Real.log (p : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp
    _ ≤ (Nat.log 2 N : ℝ) * Real.log D := by
        gcongr
theorem natLog_two_floor_le {x : ℝ} (hx : 1 ≤ x) : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ 2 * Real.log x := by
  have hN : ⌊x⌋₊ ≠ 0 := by
    have := Nat.floor_pos.mpr hx
    omega
  have h1 : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 hN
  have h2 : ((2 : ℝ)) ^ Nat.log 2 ⌊x⌋₊ ≤ x := by
    have : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    push_cast at this
    exact le_trans this (Nat.floor_le (by linarith))
  have h3 : Real.log ((2 : ℝ) ^ Nat.log 2 ⌊x⌋₊) ≤ Real.log x :=
    Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have hl2 := Real.log_two_gt_d9
  have hk : (0 : ℝ) ≤ (Nat.log 2 ⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith
theorem siegelWalfisz_coprime_aux (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ D : ℕ, 1 ≤ D →
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if Nat.Coprime n D then (Λ n : ℂ) * χ (n : ZMod q) else 0‖
          ≤ C * x / Real.log x ^ A + 2 * Real.log D * Real.log x := by
  obtain ⟨C, hC, hSW⟩ := BHB.siegelWalfisz A hA
  refine ⟨C, hC, ?_⟩
  intro x hx q hq hqx χ hχ D hD
  have h1 := hSW x hx q hq hqx χ hχ
  have hsplit : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (if Nat.Coprime n D then (Λ n : ℂ) * χ (n : ZMod q) else 0)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)
        - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (if Nat.Coprime n D then 0 else (Λ n : ℂ) * χ (n : ZMod q)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> ring
  have h2 : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (if Nat.Coprime n D then 0 else (Λ n : ℂ) * χ (n : ZMod q))‖
      ≤ 2 * Real.log D * Real.log x := by
    calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (if Nat.Coprime n D then 0 else (Λ n : ℂ) * χ (n : ZMod q))‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ‖(if Nat.Coprime n D then 0 else (Λ n : ℂ) * χ (n : ZMod q))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if Nat.Coprime n D then 0 else Λ n) := by
          apply Finset.sum_le_sum
          intro n _
          split_ifs
          · simp
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
              (DirichletCharacter.norm_le_one χ _)
      _ ≤ (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log D := sum_vonMangoldt_not_coprime_le hD _
      _ ≤ (2 * Real.log x) * Real.log D := by
          apply mul_le_mul_of_nonneg_right (natLog_two_floor_le (by linarith))
          exact Real.log_natCast_nonneg D
      _ = 2 * Real.log D * Real.log x := by ring
  rw [hsplit]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)
        - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (if Nat.Coprime n D then 0 else (Λ n : ℂ) * χ (n : ZMod q))‖
      ≤ ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)‖
        + ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (if Nat.Coprime n D then 0 else (Λ n : ℂ) * χ (n : ZMod q))‖ := norm_sub_le _ _
    _ ≤ C * x / Real.log x ^ A + 2 * Real.log D * Real.log x := add_le_add h1 h2
end BHB.Arith.SC9
end
end Src_BHB_Arith_SmallCondAux1
section Src_BHB_Arith_SmallCondAux2
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith.SC9
theorem abel_improper_bound (c : ℕ → ℂ) (hc : c 0 = 0) {f f' g : ℝ → ℝ}
    (hf : ∀ t, 1 ≤ t → HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Set.Ici 1))
    (hg : IntegrableOn g (Set.Ioi 1))
    (hdom : ∀ t, 1 ≤ t → |f' t| * ‖∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k‖ ≤ g t)
    (hlim : Filter.Tendsto (fun n : ℕ => ((f n : ℝ) : ℂ) * ∑ k ∈ Finset.Icc 0 n, c k)
      Filter.atTop (nhds 0))
    (hsum : Summable (fun n : ℕ => ((f n : ℝ) : ℂ) * c n)) :
    ‖∑' n : ℕ, ((f n : ℝ) : ℂ) * c n‖ ≤ ∫ t in Set.Ioi 1, g t := by
  set F : ℝ → ℂ := fun t => ((f t : ℝ) : ℂ) with hF
  have hFd : ∀ t, 1 ≤ t → HasDerivAt F ((f' t : ℝ) : ℂ) t := fun t ht => (hf t ht).ofReal_comp
  have hderiv : ∀ t, 1 ≤ t → deriv F t = ((f' t : ℝ) : ℂ) := fun t ht => (hFd t ht).deriv
  have hcont : ContinuousOn (deriv F) (Set.Ici 1) :=
    (Complex.continuous_ofReal.comp_continuousOn hf').congr (fun t ht => hderiv t ht)
  have hdomO : (fun t : ℝ => deriv F t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =O[Filter.atTop] g := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    rw [norm_mul, hderiv t ht, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact le_trans (hdom t ht) (le_abs_self _)
  have h1 := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ c hc (f := F)
    (fun t ht => (hFd t ht).differentiableAt) (hcont.locallyIntegrableOn measurableSet_Ici)
    hlim hdomO ⟨Set.Ioi 1, Filter.Ioi_mem_atTop 1, hg⟩
  have h2 : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, F k * c k) Filter.atTop
      (nhds (∑' n : ℕ, F n * c n)) := by
    have h3 := hsum.hasSum.tendsto_sum_nat
    have h4 := (Filter.tendsto_add_atTop_iff_nat 1).mpr h3
    refine h4.congr fun n => ?_
    rw [Nat.range_succ_eq_Icc_zero]
  have h5 := tendsto_nhds_unique h2 h1
  change ‖∑' n : ℕ, F n * c n‖ ≤ _
  rw [h5, zero_sub, norm_neg]
  apply norm_integral_le_of_norm_le hg
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun t ht => ?_
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  rw [norm_mul, hderiv t ht1, Complex.norm_real, Real.norm_eq_abs]
  exact hdom t ht1
theorem integral_decay_sq {X : ℝ} (hX : 0 < X) {K : ℝ} (hK : 0 ≤ K) :
    IntegrableOn (fun t : ℝ => K / (X * (1 + t / X) ^ 2)) (Set.Ioi 1) ∧
      ∫ t in Set.Ioi 1, K / (X * (1 + t / X) ^ 2) ≤ K := by
  have hpos : ∀ t : ℝ, 1 ≤ t → 0 < 1 + t / X := fun t ht => by
    have : 0 < t / X := div_pos (by linarith) hX
    linarith
  have hd : ∀ t ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun t : ℝ => -K / (1 + t / X)) (K / (X * (1 + t / X) ^ 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => 1 + t / X) (1 / X) t := by
      simpa using ((hasDerivAt_id t).div_const X).const_add 1
    have hp := (hpos t ht).ne'
    have h2 : HasDerivAt (fun t : ℝ => -K * (1 + t / X)⁻¹)
        (-K * (-(1 / X) / (1 + t / X) ^ 2)) t := (h1.inv hp).const_mul (-K)
    have h3 : (fun t : ℝ => -K / (1 + t / X)) = fun t => -K * (1 + t / X)⁻¹ := by
      funext s
      rw [div_eq_mul_inv]
    rw [h3]
    refine h2.congr_deriv ?_
    rw [neg_div, mul_neg, neg_mul, neg_neg, div_div, mul_one_div]
  have hlim : Filter.Tendsto (fun t : ℝ => -K / (1 + t / X)) Filter.atTop (nhds 0) := by
    apply Filter.Tendsto.const_div_atTop
    apply Filter.tendsto_atTop_add_const_left
    exact Filter.Tendsto.atTop_div_const hX Filter.tendsto_id
  have hnn : ∀ t ∈ Set.Ioi (1 : ℝ), 0 ≤ K / (X * (1 + t / X) ^ 2) := fun t ht => by
    have := hpos t (le_of_lt ht)
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim]
  have h1 : (0 : ℝ) < 1 + 1 / X := by positivity
  have h2 : (1 : ℝ) ≤ 1 + 1 / X := by
    have : (0 : ℝ) ≤ 1 / X := by positivity
    linarith
  rw [zero_sub, neg_div, neg_neg]
  exact div_le_self hK h2
theorem hasDerivAt_logpow_weight {H H' : ℝ → ℝ} (hH'd : ∀ x, HasDerivAt H (H' x) x) (X : ℝ)
    (j : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun t : ℝ => Real.log t ^ j * H (t / X))
      ((j : ℝ) * Real.log t ^ (j - 1) * t⁻¹ * H (t / X)
        + Real.log t ^ j * (H' (t / X) * (1 / X))) t := by
  have ht0 : t ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => Real.log t ^ j) ((j : ℝ) * Real.log t ^ (j - 1) * t⁻¹) t :=
    (Real.hasDerivAt_log ht0).pow j
  have h2 : HasDerivAt (fun t : ℝ => t / X) (1 / X) t := by
    simpa using (hasDerivAt_id t).div_const X
  have h3 : HasDerivAt (fun t : ℝ => H (t / X)) (H' (t / X) * (1 / X)) t :=
    (hH'd (t / X)).comp t h2
  exact h1.mul h3
theorem abs_deriv_logpow_weight_le {H H' : ℝ → ℝ} {C₁ C₂ C₄ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (_hC₄ : 0 ≤ C₄) (hlin : ∀ x : ℝ, 0 ≤ x → |H x| ≤ C₁ * x)
    (hdec : ∀ x : ℝ, 0 ≤ x → |H x| ≤ C₂ / (1 + x) ^ 3)
    (hH' : ∀ x : ℝ, 0 ≤ x → |H' x| ≤ C₄ / (1 + x) ^ 4) {X : ℝ} (hX : 1 ≤ X) {j : ℕ} (hj : j ≤ 1)
    {t : ℝ} (ht : 1 ≤ t) :
    |(j : ℝ) * Real.log t ^ (j - 1) * t⁻¹ * H (t / X)
        + Real.log t ^ j * (H' (t / X) * (1 / X))|
      ≤ (8 * C₁ + C₂ + C₄) * (1 + Real.log X) / (X * (1 + t / X) ^ 3) := by
  have hX0 : 0 < X := by linarith
  have ht0 : 0 < t := by linarith
  have ht_eq : t = t / X * X := by field_simp
  have hLX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hLt : 0 ≤ Real.log t := Real.log_nonneg ht
  have hlogt : Real.log t = Real.log X + Real.log (t / X) := by
    rw [Real.log_div ht0.ne' hX0.ne']
    ring
  generalize t / X = u at *
  have hu0 : 0 < u := by
    by_contra h
    have : u * X ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hX0.le
    linarith
  have h1u : 0 < 1 + u := by linarith
  have hH1 : |H u| ≤ (8 * C₁ + C₂) * u / (1 + u) ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    rcases le_or_gt u 1 with h | h
    · have h8 : (1 + u) ^ 3 ≤ 8 := by
        have h2 : 1 + u ≤ 2 := by linarith
        calc (1 + u) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ h1u.le h2 3
          _ = 8 := by norm_num
      calc |H u| * (1 + u) ^ 3 ≤ (C₁ * u) * 8 :=
            mul_le_mul (hlin u hu0.le) h8 (by positivity) (by positivity)
        _ ≤ (8 * C₁ + C₂) * u := by nlinarith [mul_nonneg hC₂ hu0.le]
    · have h2 := hdec u hu0.le
      rw [le_div_iff₀ (by positivity)] at h2
      calc |H u| * (1 + u) ^ 3 ≤ C₂ := h2
        _ ≤ C₂ * u := by nlinarith
        _ ≤ (8 * C₁ + C₂) * u := by nlinarith [mul_nonneg hC₁ hu0.le]
  have hterm1 : |(j : ℝ) * Real.log t ^ (j - 1) * t⁻¹ * H u|
      ≤ (8 * C₁ + C₂) / (X * (1 + u) ^ 3) := by
    have hj' : |(j : ℝ) * Real.log t ^ (j - 1)| ≤ 1 := by
      interval_cases j
      · simp
      · simp
    calc |(j : ℝ) * Real.log t ^ (j - 1) * t⁻¹ * H u|
        = |(j : ℝ) * Real.log t ^ (j - 1)| * (t⁻¹ * |H u|) := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ht0)]
          ring
      _ ≤ 1 * (t⁻¹ * ((8 * C₁ + C₂) * u / (1 + u) ^ 3)) := by
          apply mul_le_mul hj' _ (by positivity) zero_le_one
          exact mul_le_mul_of_nonneg_left hH1 (inv_pos.mpr ht0).le
      _ = (8 * C₁ + C₂) / (X * (1 + u) ^ 3) := by
          rw [ht_eq]
          field_simp
  have hlog : 1 + Real.log t ≤ (1 + Real.log X) * (1 + u) := by
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
    nlinarith [mul_nonneg hLX hu0.le]
  have hterm2 : |Real.log t ^ j * (H' u * (1 / X))|
      ≤ C₄ * (1 + Real.log X) / (X * (1 + u) ^ 3) := by
    have hpow : |Real.log t ^ j| ≤ 1 + Real.log t := by
      rw [abs_of_nonneg (pow_nonneg hLt j)]
      interval_cases j
      · simpa using hLt
      · simp
    calc |Real.log t ^ j * (H' u * (1 / X))| = |Real.log t ^ j| * (|H' u| * (1 / X)) := by
          rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hX0)]
      _ ≤ ((1 + Real.log X) * (1 + u)) * (C₄ / (1 + u) ^ 4 * (1 / X)) := by
          apply mul_le_mul (le_trans hpow hlog) _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (hH' u hu0.le) (by positivity)
      _ = C₄ * (1 + Real.log X) / (X * (1 + u) ^ 3) := by
          field_simp
  calc |(j : ℝ) * Real.log t ^ (j - 1) * t⁻¹ * H u + Real.log t ^ j * (H' u * (1 / X))|
      ≤ |(j : ℝ) * Real.log t ^ (j - 1) * t⁻¹ * H u| + |Real.log t ^ j * (H' u * (1 / X))| :=
        abs_add_le _ _
    _ ≤ (8 * C₁ + C₂) / (X * (1 + u) ^ 3) + C₄ * (1 + Real.log X) / (X * (1 + u) ^ 3) :=
        add_le_add hterm1 hterm2
    _ ≤ (8 * C₁ + C₂ + C₄) * (1 + Real.log X) / (X * (1 + u) ^ 3) := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [mul_nonneg (by positivity : 0 ≤ 8 * C₁ + C₂) hLX]
theorem norm_coprime_vonMangoldt_le {q : ℕ} (χ : DirichletCharacter ℂ q) (D n : ℕ) :
    ‖(if Nat.Coprime n D then (Λ n : ℂ) * χ (n : ZMod q) else 0)‖ ≤ Λ n := by
  split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
      (DirichletCharacter.norm_le_one χ _)
  · rw [norm_zero]
    exact ArithmeticFunction.vonMangoldt_nonneg
theorem abs_logpow_weight_nat_le {H : ℝ → ℝ} {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hdec4 : ∀ x : ℝ, 0 ≤ x → |H x| ≤ C₂ / (1 + x) ^ 4) {X : ℝ} (hX0 : 0 < X) {j : ℕ}
    (hj : j ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    |Real.log n ^ j * H ((n : ℝ) / X)| ≤ C₂ * X ^ 4 / (n : ℝ) ^ 3 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogn' : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos hn0
    linarith
  have hpow : |Real.log n ^ j| ≤ n := by
    rw [abs_of_nonneg (pow_nonneg hlogn j)]
    interval_cases j
    · simpa using hn1
    · simpa using hlogn'
  have hH4 : |H (n / X)| ≤ C₂ * X ^ 4 / (n : ℝ) ^ 4 := by
    refine le_trans (hdec4 _ (by positivity)) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (n : ℝ) ^ 4 ≤ X ^ 4 * (1 + n / X) ^ 4 := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ hn0.le
      have h2 : X * (1 + n / X) = X + n := by field_simp
      rw [h2]
      linarith
    calc C₂ * (n : ℝ) ^ 4 ≤ C₂ * (X ^ 4 * (1 + n / X) ^ 4) :=
          mul_le_mul_of_nonneg_left h1 hC₂.le
      _ = C₂ * X ^ 4 * (1 + n / X) ^ 4 := by ring
  rw [abs_mul]
  calc |Real.log n ^ j| * |H (n / X)| ≤ n * (C₂ * X ^ 4 / (n : ℝ) ^ 4) :=
        mul_le_mul hpow hH4 (abs_nonneg _) hn0.le
    _ = C₂ * X ^ 4 / (n : ℝ) ^ 3 := by field_simp
theorem sw_smooth_core {H H' : ℝ → ℝ} (hH'd : ∀ x, HasDerivAt H (H' x) x) (hH'c : Continuous H')
    {C₁ C₂ C₄ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₄ : 0 < C₄)
    (hlin : ∀ x : ℝ, 0 ≤ x → |H x| ≤ C₁ * x)
    (hdec4 : ∀ x : ℝ, 0 ≤ x → |H x| ≤ C₂ / (1 + x) ^ 4)
    (hH'b : ∀ x : ℝ, 0 ≤ x → |H' x| ≤ C₄ / (1 + x) ^ 4)
    {X : ℝ} (hX : 1 ≤ X) {q : ℕ} (χ : DirichletCharacter ℂ q) {D j : ℕ} (hj : j ≤ 1)
    {a₀ a₁ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hS : ∀ t : ℝ, 1 ≤ t → ‖∑ k ∈ Finset.Icc 0 ⌊t⌋₊,
        (if Nat.Coprime k D then (Λ k : ℂ) * χ (k : ZMod q) else 0)‖
          ≤ a₀ + a₁ * t + a₂ * Real.log t) :
    ‖∑' n : ℕ, (rd (vm j) 1 D n : ℂ) * χ (n : ZMod q) * (H ((n : ℝ) / X) : ℂ)‖
      ≤ (a₀ + a₁ * X + a₂ * (1 + Real.log X)) * ((8 * C₁ + C₂ + C₄) * (1 + Real.log X)) := by
  have hX0 : 0 < X := by linarith
  have hL0 : 0 ≤ Real.log X := Real.log_nonneg hX
  have hdec3 : ∀ x : ℝ, 0 ≤ x → |H x| ≤ C₂ / (1 + x) ^ 3 := fun x hx => by
    refine le_trans (hdec4 x hx) ?_
    apply div_le_div_of_nonneg_left hC₂.le (by positivity)
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  set cψ := Real.log 4 + 4 with hcψ
  have hcψ0 : 0 < cψ := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    linarith
  set c : ℕ → ℂ := fun n => if Nat.Coprime n D then (Λ n : ℂ) * χ (n : ZMod q) else 0 with hc
  set f : ℝ → ℝ := fun t => Real.log t ^ j * H (t / X) with hf
  set f' : ℝ → ℝ := fun t => (j : ℝ) * Real.log t ^ (j - 1) * t⁻¹ * H (t / X)
      + Real.log t ^ j * (H' (t / X) * (1 / X)) with hf'
  set Atot := a₀ + a₁ * X + a₂ * (1 + Real.log X) with hAtot
  set M := (8 * C₁ + C₂ + C₄) * (1 + Real.log X) with hM
  set g : ℝ → ℝ := fun t => Atot * M / (X * (1 + t / X) ^ 2) with hg
  have hAtot0 : 0 ≤ Atot := by positivity
  have hM0 : 0 ≤ M := by positivity
  have hc0 : c 0 = 0 := by simp [hc]
  have hterm : ∀ n : ℕ, (rd (vm j) 1 D n : ℂ) * χ (n : ZMod q) * (H ((n : ℝ) / X) : ℂ)
      = ((f n : ℝ) : ℂ) * c n := by
    intro n
    simp only [hf, hc, rd, vm, one_mul]
    split_ifs
    · push_cast
      ring
    · simp
  have hcn : ∀ n : ℕ, ‖c n‖ ≤ Λ n := fun n => norm_coprime_vonMangoldt_le χ D n
  have hdom : ∀ t, 1 ≤ t → |f' t| * ‖∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k‖ ≤ g t := by
    intro t ht
    have hu0 : 0 < t / X := div_pos (by linarith) hX0
    have h1u : 0 < 1 + t / X := by linarith
    have hd : |f' t| ≤ M / (X * (1 + t / X) ^ 3) :=
      abs_deriv_logpow_weight_le hC₁.le hC₂.le hC₄.le hlin hdec3 hH'b hX hj ht
    have hs := hS t ht
    have hs2 : a₀ + a₁ * t + a₂ * Real.log t ≤ Atot * (1 + t / X) := by
      have ht_eq : t = t / X * X := by field_simp
      have hlogt : Real.log t ≤ Real.log X + t / X := by
        have h1 : Real.log t = Real.log X + Real.log (t / X) := by
          rw [Real.log_div (by linarith) hX0.ne']
          ring
        have h2 := Real.log_le_sub_one_of_pos hu0
        linarith
      have e1 : a₀ ≤ a₀ * (1 + t / X) := le_mul_of_one_le_right ha₀ (by linarith)
      have e2 : a₁ * t ≤ a₁ * X * (1 + t / X) := by
        have h1 : a₁ * X * (1 + t / X) = a₁ * X + a₁ * (t / X * X) := by ring
        rw [h1, ← ht_eq]
        have : 0 ≤ a₁ * X := by positivity
        linarith
      have e3 : a₂ * Real.log t ≤ a₂ * (1 + Real.log X) * (1 + t / X) := by
        have h1 : Real.log X + t / X ≤ (1 + Real.log X) * (1 + t / X) := by
          nlinarith [mul_nonneg hL0 hu0.le]
        calc a₂ * Real.log t ≤ a₂ * ((1 + Real.log X) * (1 + t / X)) :=
              mul_le_mul_of_nonneg_left (le_trans hlogt h1) ha₂
          _ = a₂ * (1 + Real.log X) * (1 + t / X) := by ring
      rw [hAtot]
      linarith
    calc |f' t| * ‖∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k‖
        ≤ (M / (X * (1 + t / X) ^ 3)) * (Atot * (1 + t / X)) :=
          mul_le_mul hd (le_trans hs hs2) (norm_nonneg _) (by positivity)
      _ = g t := by
          simp only [hg]
          field_simp
  have hfn : ∀ n : ℕ, 1 ≤ n → |f n| ≤ C₂ * X ^ 4 / (n : ℝ) ^ 3 := fun n hn =>
    abs_logpow_weight_nat_le hC₂ hdec4 hX0 hj hn
  have hsum : Summable (fun n : ℕ => ((f n : ℝ) : ℂ) * c n) := by
    apply Summable.of_norm_bounded (g := fun n : ℕ => C₂ * X ^ 4 * (1 / (n : ℝ) ^ 2))
    · exact (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left _
    · intro n
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        simp [hc0]
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
        have hn0 : (0 : ℝ) < n := by linarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hΛ : Λ n ≤ n := by
          have h1 := Real.log_le_sub_one_of_pos hn0
          have h2 := ArithmeticFunction.vonMangoldt_le_log (n := n)
          linarith
        calc |f n| * ‖c n‖ ≤ (C₂ * X ^ 4 / (n : ℝ) ^ 3) * n :=
              mul_le_mul (hfn n hpos) (le_trans (hcn n) hΛ) (norm_nonneg _) (by positivity)
          _ = C₂ * X ^ 4 * (1 / (n : ℝ) ^ 2) := by field_simp
  have hlim : Filter.Tendsto (fun n : ℕ => ((f n : ℝ) : ℂ) * ∑ k ∈ Finset.Icc 0 n, c k)
      Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ => (C₂ * X ^ 4 * cψ) / (n : ℝ))
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hSn : ‖∑ k ∈ Finset.Icc 0 n, c k‖ ≤ cψ * n := by
        calc ‖∑ k ∈ Finset.Icc 0 n, c k‖ ≤ ∑ k ∈ Finset.Icc 0 n, ‖c k‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.Icc 0 n, Λ k := Finset.sum_le_sum fun k _ => hcn k
          _ = Chebyshev.psi n := by rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
          _ ≤ cψ * n := Chebyshev.psi_le_const_mul_self (by positivity)
      calc |f n| * ‖∑ k ∈ Finset.Icc 0 n, c k‖ ≤ (C₂ * X ^ 4 / (n : ℝ) ^ 3) * (cψ * n) :=
            mul_le_mul (hfn n hn) hSn (norm_nonneg _) (by positivity)
        _ = (C₂ * X ^ 4 * cψ) / (n : ℝ) ^ 2 := by field_simp
        _ ≤ (C₂ * X ^ 4 * cψ) / (n : ℝ) := by
            apply div_le_div_of_nonneg_left (by positivity) hn0
            nlinarith
    · exact tendsto_const_div_atTop_nhds_zero_nat _
  have hf'cont : ContinuousOn f' (Set.Ici 1) := by
    have hlog : ContinuousOn Real.log (Set.Ici (1 : ℝ)) :=
      Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le one_pos ht)
    have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Ici (1 : ℝ)) :=
      continuousOn_inv₀.mono fun t ht => ne_of_gt (lt_of_lt_of_le one_pos ht)
    have hHc : Continuous H := continuous_iff_continuousAt.mpr fun x => (hH'd x).continuousAt
    have hdiv : Continuous (fun t : ℝ => t / X) := continuous_id.div_const X
    exact (((continuousOn_const.mul (hlog.pow _)).mul hinv).mul
      (hHc.comp hdiv).continuousOn).add
      ((hlog.pow j).mul (((hH'c.comp hdiv).continuousOn).mul continuousOn_const))
  have hint := integral_decay_sq hX0 (K := Atot * M) (by positivity)
  have hmain := abel_improper_bound c hc0 (f := f) (f' := f') (g := g)
    (fun t ht => hasDerivAt_logpow_weight hH'd X j ht) hf'cont hint.1 hdom hlim hsum
  rw [tsum_congr hterm]
  exact le_trans hmain hint.2
theorem sw_partial_sum_le {A E Cs : ℝ} (hEA : A + 1 ≤ E) (hCs : 0 < Cs)
    (hSWc : ∀ x : ℝ, 2 ≤ x → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log x ^ E →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ D : ℕ, 1 ≤ D →
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if Nat.Coprime n D then (Λ n : ℂ) * χ (n : ZMod q) else 0‖
          ≤ Cs * x / Real.log x ^ E + 2 * Real.log D * Real.log x)
    {X : ℝ} (hX16 : 16 ≤ X) (hL2A : (2 : ℝ) ^ (A + 1) ≤ Real.log X) (hA : 0 < A)
    {q : ℕ} (hq : 2 ≤ q) (hqX : (q : ℝ) ≤ Real.log X ^ A) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {D : ℕ} (hD : 1 ≤ D) {t : ℝ} (ht : 1 ≤ t) :
    ‖∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if Nat.Coprime k D then (Λ k : ℂ) * χ (k : ZMod q) else 0)‖
      ≤ (Real.log 4 + 4) * Real.sqrt X + Cs * 2 ^ E / Real.log X ^ E * t
        + 2 * Real.log D * Real.log t := by
  have hX0 : 0 < X := by linarith
  have hE0 : 0 < E := by linarith
  set L := Real.log X with hL
  have hL2 : 2 ≤ L := by
    refine le_trans ?_ hL2A
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ (A + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hL0 : 0 < L := by linarith
  have h2E : 0 < (2 : ℝ) ^ E := Real.rpow_pos_of_pos two_pos E
  have hLE' : 0 < L ^ E := Real.rpow_pos_of_pos hL0 E
  have hsqrt4 : 4 ≤ Real.sqrt X := by
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h16]
    exact Real.sqrt_le_sqrt hX16
  have hLD : 0 ≤ Real.log D := Real.log_natCast_nonneg D
  have hcψ0 : 0 < Real.log 4 + 4 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    linarith
  have hLt : 0 ≤ Real.log t := Real.log_nonneg ht
  have ht0 : 0 < t := by linarith
  rcases lt_or_ge t (Real.sqrt X) with h | h
  · have h1 : ‖∑ k ∈ Finset.Icc 0 ⌊t⌋₊,
        (if Nat.Coprime k D then (Λ k : ℂ) * χ (k : ZMod q) else 0)‖ ≤ Chebyshev.psi t := by
      rw [Chebyshev.psi_eq_sum_Icc]
      exact le_trans (norm_sum_le _ _)
        (Finset.sum_le_sum fun k _ => norm_coprime_vonMangoldt_le χ D k)
    have h2 := Chebyshev.psi_le_const_mul_self (x := t) (by linarith)
    have h3 : (Real.log 4 + 4) * t ≤ (Real.log 4 + 4) * Real.sqrt X :=
      mul_le_mul_of_nonneg_left h.le hcψ0.le
    have h4 : 0 ≤ Cs * 2 ^ E / L ^ E * t := by positivity
    have h5 : 0 ≤ 2 * Real.log D * Real.log t := by positivity
    linarith
  · have hIcc : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊,
          (if Nat.Coprime k D then (Λ k : ℂ) * χ (k : ZMod q) else 0)
        = ∑ k ∈ Finset.Icc 1 ⌊t⌋₊,
          (if Nat.Coprime k D then (Λ k : ℂ) * χ (k : ZMod q) else 0) := by
      symm
      apply Finset.sum_subset
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        omega
      · intro k hk hk'
        rw [Finset.mem_Icc] at hk hk'
        have : k = 0 := by omega
        rw [this]
        simp
    rw [hIcc]
    have ht2 : 2 ≤ t := by linarith
    have hlogt : L / 2 ≤ Real.log t := by
      rw [hL, ← Real.log_sqrt hX0.le]
      exact Real.log_le_log (by linarith) h
    have hL21 : 1 ≤ L / 2 := by linarith
    have hqt : (q : ℝ) ≤ Real.log t ^ E := by
      have h2A : 0 < (2 : ℝ) ^ A := Real.rpow_pos_of_pos two_pos A
      have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
      have h2A1 : (2 : ℝ) ^ (A + 1) = 2 ^ A * 2 := by
        rw [Real.rpow_add two_pos, Real.rpow_one]
      calc (q : ℝ) ≤ L ^ A := hqX
        _ ≤ (L / 2) ^ (A + 1) := by
            rw [Real.rpow_add (by linarith), Real.rpow_one, Real.div_rpow hL0.le (by norm_num),
              div_mul_div_comm, le_div_iff₀ (by positivity)]
            have h3 : 2 ^ A * 2 ≤ L := by rw [← h2A1]; exact hL2A
            exact mul_le_mul_of_nonneg_left h3 hLA.le
        _ ≤ (L / 2) ^ E := Real.rpow_le_rpow_of_exponent_le hL21 hEA
        _ ≤ Real.log t ^ E := Real.rpow_le_rpow (by linarith) hlogt hE0.le
    have h1 := hSWc t ht2 q (by omega) hqt χ hχ D hD
    have h2 : Cs * t / Real.log t ^ E ≤ Cs * 2 ^ E / L ^ E * t := by
      have hLE : 0 < (L / 2) ^ E := Real.rpow_pos_of_pos (by linarith) E
      calc Cs * t / Real.log t ^ E ≤ Cs * t / (L / 2) ^ E := by
            apply div_le_div_of_nonneg_left (by positivity) hLE
            exact Real.rpow_le_rpow (by linarith) hlogt hE0.le
        _ = Cs * 2 ^ E / L ^ E * t := by
            rw [Real.div_rpow hL0.le (by norm_num)]
            field_simp
    have h3 : 0 ≤ (Real.log 4 + 4) * Real.sqrt X := by positivity
    linarith
theorem sw_final_arith {cψ C₅ K S X L LB LE lD : ℝ} (hcψ : 0 ≤ cψ) (hC₅ : 0 ≤ C₅) (hK : 0 ≤ K)
    (hS : 0 ≤ S) (hSX : S * S = X) (hL2 : 2 ≤ L) (hLB : 0 < LB) (hLE : 0 < LE)
    (hsqrt : LB * L ≤ S) (hLBE : LB * L ≤ LE) (hlD : 0 ≤ lD) :
    (cψ * S + K / LE * X + 2 * lD * (1 + L)) * (C₅ * (1 + L))
      ≤ C₅ * (2 * cψ + 2 * K + 8) * (X / LB + (1 + lD) * L ^ 3) := by
  have hL0 : 0 < L := by linarith
  have hX0 : 0 ≤ X := by rw [← hSX]; positivity
  have hi : S * (1 + L) ≤ 2 * (X / LB) := by
    have h1 : S * L ≤ X / LB := by
      rw [le_div_iff₀ hLB]
      calc S * L * LB = S * (LB * L) := by ring
        _ ≤ S * S := mul_le_mul_of_nonneg_left hsqrt hS
        _ = X := hSX
    have h2 : S * (1 + L) ≤ S * (2 * L) := mul_le_mul_of_nonneg_left (by linarith) hS
    linarith
  have hii : K / LE * X * (1 + L) ≤ 2 * K * (X / LB) := by
    have e1 : K / LE * X * (1 + L) = K * X * ((1 + L) / LE) := by ring
    have e2 : 2 * K * (X / LB) = K * X * (2 / LB) := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ hLE hLB]
    have h3 : (1 + L) * LB ≤ 2 * (LB * L) := by nlinarith
    linarith
  have hiii : 2 * lD * (1 + L) * (1 + L) ≤ 8 * ((1 + lD) * L ^ 3) := by
    have h1 : (1 + L) * (1 + L) ≤ 4 * L ^ 3 := by nlinarith [mul_pos hL0 hL0]
    have h2 : 0 ≤ L ^ 3 := by positivity
    calc 2 * lD * (1 + L) * (1 + L) = 2 * lD * ((1 + L) * (1 + L)) := by ring
      _ ≤ 2 * lD * (4 * L ^ 3) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 8 * ((1 + lD) * L ^ 3) := by nlinarith
  have hY : 0 ≤ X / LB := by positivity
  have hZ : 0 ≤ (1 + lD) * L ^ 3 := by positivity
  have hcZ : 0 ≤ cψ * ((1 + lD) * L ^ 3) := mul_nonneg hcψ hZ
  have hKZ : 0 ≤ K * ((1 + lD) * L ^ 3) := mul_nonneg hK hZ
  calc (cψ * S + K / LE * X + 2 * lD * (1 + L)) * (C₅ * (1 + L))
      = C₅ * (cψ * (S * (1 + L)) + K / LE * X * (1 + L) + 2 * lD * (1 + L) * (1 + L)) := by ring
    _ ≤ C₅ * (cψ * (2 * (X / LB)) + 2 * K * (X / LB) + 8 * ((1 + lD) * L ^ 3)) := by
        apply mul_le_mul_of_nonneg_left _ hC₅
        have := mul_le_mul_of_nonneg_left hi hcψ
        linarith
    _ ≤ C₅ * ((2 * cψ + 2 * K + 8) * (X / LB + (1 + lD) * L ^ 3)) := by
        apply mul_le_mul_of_nonneg_left _ hC₅
        have e : (2 * cψ + 2 * K + 8) * (X / LB + (1 + lD) * L ^ 3)
            = cψ * (2 * (X / LB)) + 2 * K * (X / LB) + 8 * ((1 + lD) * L ^ 3)
              + (8 * (X / LB) + 2 * (cψ * ((1 + lD) * L ^ 3))
                + 2 * (K * ((1 + lD) * L ^ 3))) := by ring
        rw [e]
        linarith
    _ = C₅ * (2 * cψ + 2 * K + 8) * (X / LB + (1 + lD) * L ^ 3) := by ring
theorem siegelWalfisz_smooth_aux (H : ℝ → ℝ) (hH : Adm H) (A B : ℝ) (hA : 0 < A) (_hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 2 ≤ q → (q : ℝ) ≤ Real.log X ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ D j : ℕ, 1 ≤ D → j ≤ 1 →
        ‖∑' n : ℕ, (rd (vm j) 1 D n : ℂ) * χ (n : ZMod q) * (H ((n : ℝ) / X) : ℂ)‖
          ≤ C * (X / Real.log X ^ B + (1 + Real.log D) * Real.log X ^ 3) := by
  obtain ⟨C₁, hC₁, hlin⟩ := hH.abs_le_mul
  obtain ⟨C₂, hC₂, hdec4⟩ := hH.decay' 4
  obtain ⟨H', hH'd, hH'c, hH'dec⟩ := hH.deriv
  obtain ⟨C₄', hC₄'⟩ := hH'dec 4
  set C₄ := max C₄' 1 with hC₄def
  have hC₄ : 0 < C₄ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hH'b : ∀ x : ℝ, 0 ≤ x → |H' x| ≤ C₄ / (1 + x) ^ 4 := fun x hx =>
    le_trans (hC₄' x hx) (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  set E := max A B + 1 with hE
  have hEA : A + 1 ≤ E := by
    have := le_max_left A B
    linarith
  have hEB : B + 1 ≤ E := by
    have := le_max_right A B
    linarith
  have hE0 : 0 < E := by linarith
  obtain ⟨Cs, hCs, hSWc⟩ := siegelWalfisz_coprime_aux E hE0
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (B + 1) (by norm_num : (0 : ℝ) < 1 / 2)).bound one_pos)
  set cψ := Real.log 4 + 4 with hcψ
  have hcψ0 : 0 < cψ := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    linarith
  set C₅ := 8 * C₁ + C₂ + C₄ with hC₅
  have hC₅0 : 0 < C₅ := by positivity
  have h2E : 0 < (2 : ℝ) ^ E := Real.rpow_pos_of_pos two_pos E
  refine ⟨C₅ * (2 * cψ + 2 * Cs * 2 ^ E + 8), max (max 16 (Real.exp (2 ^ (A + 1)))) x₁,
    by positivity, ?_, ?_⟩
  · exact le_trans (by norm_num) (le_trans (le_max_left (16 : ℝ) _) (le_max_left _ _))
  intro X hX q hq hqX χ hχ D j hD hj
  have hX16 : (16 : ℝ) ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXexp : Real.exp (2 ^ (A + 1)) ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXx₁ : x₁ ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := by linarith
  have hL2A : (2 : ℝ) ^ (A + 1) ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    exact hXexp
  set L := Real.log X with hL
  have hL2 : 2 ≤ L := by
    refine le_trans ?_ hL2A
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ (A + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hL0 : 0 < L := by linarith
  have hLB : 0 < L ^ B := Real.rpow_pos_of_pos hL0 B
  have hLE' : 0 < L ^ E := Real.rpow_pos_of_pos hL0 E
  have hsqrt : L ^ (B + 1) ≤ Real.sqrt X := by
    have h := hx₁ X hXx₁
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL0 _),
      abs_of_pos (Real.rpow_pos_of_pos hX0 _)] at h
    rwa [Real.sqrt_eq_rpow]
  have hLD : 0 ≤ Real.log D := Real.log_natCast_nonneg D
  set a₁ := Cs * 2 ^ E / L ^ E with ha₁
  have ha₁0 : 0 ≤ a₁ := by positivity
  have hcore := sw_smooth_core hH'd hH'c hC₁ hC₂ hC₄ hlin hdec4 hH'b (by linarith : (1 : ℝ) ≤ X)
    χ (D := D) hj (a₀ := cψ * Real.sqrt X) (a₁ := a₁) (a₂ := 2 * Real.log D)
    (by positivity) ha₁0 (by positivity)
    (fun t ht => sw_partial_sum_le hEA hCs hSWc hX16 hL2A hA hq hqX χ hχ hD ht)
  refine le_trans hcore ?_
  have hLB1 : L ^ (B + 1) = L ^ B * L := by rw [Real.rpow_add hL0, Real.rpow_one]
  have hLBE : L ^ B * L ≤ L ^ E := by
    rw [← hLB1]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hEB
  have hfin := sw_final_arith (cψ := cψ) (C₅ := C₅) (K := Cs * 2 ^ E) (S := Real.sqrt X) (X := X)
    (L := L) (LB := L ^ B) (LE := L ^ E) (lD := Real.log D) hcψ0.le hC₅0.le (by positivity)
    (Real.sqrt_nonneg X) (Real.mul_self_sqrt hX0.le) hL2 hLB hLE' (by rw [← hLB1]; exact hsqrt)
    hLBE hLD
  have e : 2 * (Cs * 2 ^ E) = 2 * Cs * 2 ^ E := by ring
  rw [e] at hfin
  exact hfin
end BHB.Arith.SC9
end
end Src_BHB_Arith_SmallCondAux2
section Src_BHB_Arith_SmallCondAux3
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith.SC9
theorem vonMangoldt_mul_le {a : ℕ} (ha : 2 ≤ a) (b : ℕ) : Λ (a * b) ≤ Real.log a := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  split_ifs with h
  · have h1 : (a * b).minFac ≤ a.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le ((Nat.minFac_dvd a).mul_right b)
    have h2 : a.minFac ≤ a := Nat.minFac_le (by omega)
    have h3 : 0 < (a * b).minFac := Nat.minFac_pos _
    exact Real.log_le_log (by exact_mod_cast h3) (by exact_mod_cast le_trans h1 h2)
  · exact Real.log_natCast_nonneg a
theorem eq_pow_of_vonMangoldt_mul_ne_zero {g n : ℕ} (hg : 2 ≤ g) (h : Λ (g * n) ≠ 0) :
    ∃ k : ℕ, g.minFac ^ k = n := by
  have hpp : IsPrimePow (g * n) := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h
  obtain ⟨r, m, hr, hm, hrm⟩ := (isPrimePow_nat_iff _).mp hpp
  have hp : g.minFac.Prime := Nat.minFac_prime (by omega)
  have h1 : g.minFac ∣ r ^ m := by
    rw [hrm]
    exact (Nat.minFac_dvd g).mul_right n
  have h2 : g.minFac = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h1)
  have h3 : n ∣ r ^ m := by
    rw [hrm]
    exact Dvd.intro_left g rfl
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hr).mp h3
  exact ⟨k, by rw [h2, hk]⟩
theorem tsum_dyadic_decay_le {X : ℝ} (hX : 1 ≤ X) :
    Summable (fun k : ℕ => (1 + (k : ℝ)) / (1 + 2 ^ k / X)) ∧
      ∑' k : ℕ, (1 + (k : ℝ)) / (1 + 2 ^ k / X) ≤ 9 * (1 + Real.log X) ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hLX : 0 ≤ Real.log X := Real.log_nonneg hX
  set K₀ := ⌈Real.logb 2 X⌉₊ with hK₀
  have hlogb : 0 ≤ Real.logb 2 X := Real.logb_nonneg (by norm_num) hX
  have hXK : X ≤ 2 ^ K₀ := by
    have h1 : Real.logb 2 X ≤ K₀ := Nat.le_ceil _
    calc X = 2 ^ (Real.logb 2 X) := (Real.rpow_logb two_pos (by norm_num) hX0).symm
      _ ≤ (2 : ℝ) ^ (K₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = 2 ^ K₀ := Real.rpow_natCast 2 K₀
  have hK₀le : (K₀ : ℝ) ≤ 1 + 2 * Real.log X := by
    have h1 : (K₀ : ℝ) < Real.logb 2 X + 1 := Nat.ceil_lt_add_one hlogb
    have h2 : Real.logb 2 X ≤ 2 * Real.log X := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      have := Real.log_two_gt_d9
      nlinarith
    linarith
  set a : ℕ → ℝ := fun k => (1 + (k : ℝ)) / (1 + 2 ^ k / X) with ha
  set b : ℕ → ℝ := fun m => (1 + (K₀ : ℝ)) * (1 / 2) ^ m + (m : ℝ) * (1 / 2) ^ m with hb
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    simp only [ha]
    positivity
  have hb_sum : HasSum b ((1 + (K₀ : ℝ)) * 2 + 2) := by
    have h1 : HasSum (fun m : ℕ => (1 + (K₀ : ℝ)) * (1 / 2 : ℝ) ^ m) ((1 + (K₀ : ℝ)) * 2) :=
      hasSum_geometric_two.mul_left _
    have h2 : HasSum (fun m : ℕ => (m : ℝ) * (1 / 2 : ℝ) ^ m) 2 := by
      have h3 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ))
        (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
      have h4 : (1 / 2 / (1 - 1 / 2) ^ 2 : ℝ) = 2 := by norm_num
      rw [h4] at h3
      exact h3
    exact h1.add h2
  have hab : ∀ m, a (m + K₀) ≤ b m := by
    intro m
    simp only [ha, hb]
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    have h1 : (2 : ℝ) ^ m ≤ 2 ^ (m + K₀) / X := by
      rw [le_div_iff₀ hX0, pow_add]
      exact mul_le_mul_of_nonneg_left hXK h2m.le
    have h2 : (1 + ((m + K₀ : ℕ) : ℝ)) / (1 + 2 ^ (m + K₀) / X)
        ≤ (1 + ((m + K₀ : ℕ) : ℝ)) / 2 ^ m := by
      apply div_le_div_of_nonneg_left (by positivity) h2m
      linarith
    refine le_trans h2 ?_
    rw [one_div, inv_pow]
    push_cast
    apply le_of_eq
    field_simp
    ring
  have hshift : Summable (fun m => a (m + K₀)) :=
    Summable.of_nonneg_of_le (fun m => ha0 _) hab hb_sum.summable
  have hsum : Summable a := (summable_nat_add_iff K₀).mp hshift
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_nat_add K₀]
  have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have h1 : ∑ k ∈ Finset.range K₀, a k ≤ (K₀ : ℝ) * K₀ := by
    calc ∑ k ∈ Finset.range K₀, a k ≤ ∑ k ∈ Finset.range K₀, (K₀ : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' : k < K₀ := Finset.mem_range.mp hk
          simp only [ha]
          have h3 : (1 : ℝ) + k ≤ K₀ := by exact_mod_cast (by omega : 1 + k ≤ K₀)
          refine le_trans (div_le_self (by positivity) ?_) h3
          have : (0 : ℝ) ≤ 2 ^ k / X := by positivity
          linarith
      _ = (K₀ : ℝ) * K₀ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : ∑' m, a (m + K₀) ≤ (1 + (K₀ : ℝ)) * 2 + 2 := by
    rw [← hb_sum.tsum_eq]
    exact hshift.tsum_le_tsum hab hb_sum.summable
  have h3 : (K₀ : ℝ) * K₀ ≤ (1 + 2 * Real.log X) * (1 + 2 * Real.log X) :=
    mul_le_mul hK₀le hK₀le hK0 (by linarith)
  nlinarith
theorem sparse_prime_sum_le_aux (H : ℝ → ℝ) (hH : Adm H) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℝ) (g' j : ℕ), 1 ≤ X → 2 ≤ g' → j ≤ 1 →
      Summable (fun n : ℕ => |vm j (g' * n)| * |H ((n : ℝ) / X)|) ∧
      ∑' n : ℕ, |vm j (g' * n)| * |H ((n : ℝ) / X)|
        ≤ C * (1 + Real.log g') ^ 2 * (1 + Real.log X) ^ 3 := by
  obtain ⟨C₁, hC₁, hdec⟩ := hH.decay' 1
  refine ⟨9 * C₁, by positivity, ?_⟩
  intro X g' j hX hg hj
  have hX0 : 0 < X := by linarith
  set p := g'.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hpg : p ≤ g' := Nat.minFac_le (by omega)
  have hLg : 0 ≤ Real.log g' := Real.log_natCast_nonneg g'
  have hLX : 0 ≤ Real.log X := Real.log_nonneg hX
  set F : ℕ → ℝ := fun n => |vm j (g' * n)| * |H ((n : ℝ) / X)| with hF
  have hsupp : Function.support F ⊆ Set.range (fun k : ℕ => p ^ k) := by
    intro n hn
    rw [Function.mem_support] at hn
    have h1 : Λ (g' * n) ≠ 0 := by
      intro h0
      apply hn
      simp only [hF, vm, h0, zero_mul, abs_zero]
    obtain ⟨k, hk⟩ := eq_pow_of_vonMangoldt_mul_ne_zero hg h1
    exact ⟨k, hk⟩
  have hinj : Function.Injective (fun k : ℕ => p ^ k) := Nat.pow_right_injective hpp.two_le
  have hre : ∑' n : ℕ, F n = ∑' k : ℕ, F (p ^ k) := (hinj.tsum_eq hsupp).symm
  set K₁ := C₁ * (Real.log g' * (1 + Real.log g')) with hK₁
  have hFk : ∀ k : ℕ, F (p ^ k) ≤ K₁ * ((1 + (k : ℝ)) / (1 + 2 ^ k / X)) := by
    intro k
    simp only [hF, vm]
    have hΛ : Λ (g' * p ^ k) ≤ Real.log g' := vonMangoldt_mul_le hg _
    have hΛ0 : 0 ≤ Λ (g' * p ^ k) := ArithmeticFunction.vonMangoldt_nonneg
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hlog : Real.log ((g' * p ^ k : ℕ) : ℝ) ≤ (1 + k) * (1 + Real.log g') := by
      have hg0 : (0 : ℝ) < g' := by exact_mod_cast (by omega : 0 < g')
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      push_cast
      rw [Real.log_mul hg0.ne' (by positivity), Real.log_pow]
      have h1 : Real.log (p : ℝ) ≤ Real.log g' :=
        Real.log_le_log hp0 (by exact_mod_cast hpg)
      have h2 : (k : ℝ) * Real.log p ≤ k * Real.log g' := mul_le_mul_of_nonneg_left h1 hk0
      nlinarith
    have hlog0 : 0 ≤ Real.log ((g' * p ^ k : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have hpow : |Real.log ((g' * p ^ k : ℕ) : ℝ) ^ j| ≤ (1 + k) * (1 + Real.log g') := by
      rw [abs_of_nonneg (pow_nonneg hlog0 j)]
      interval_cases j
      · rw [pow_zero]
        nlinarith
      · rw [pow_one]
        exact hlog
    have hH1 : |H (((p ^ k : ℕ) : ℝ) / X)| ≤ C₁ / (1 + 2 ^ k / X) := by
      have h1 := hdec (((p ^ k : ℕ) : ℝ) / X) (by positivity)
      rw [pow_one] at h1
      refine le_trans h1 ?_
      apply div_le_div_of_nonneg_left hC₁.le (by positivity)
      have h2 : (2 : ℝ) ^ k ≤ ((p ^ k : ℕ) : ℝ) := by
        push_cast
        exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hpp.two_le) k
      have h3 := div_le_div_of_nonneg_right h2 hX0.le
      linarith
    rw [abs_mul, abs_of_nonneg hΛ0]
    calc Λ (g' * p ^ k) * |Real.log ((g' * p ^ k : ℕ) : ℝ) ^ j| * |H (((p ^ k : ℕ) : ℝ) / X)|
        ≤ Real.log g' * ((1 + k) * (1 + Real.log g')) * (C₁ / (1 + 2 ^ k / X)) :=
          mul_le_mul (mul_le_mul hΛ hpow (abs_nonneg _) hLg) hH1 (abs_nonneg _) (by positivity)
      _ = K₁ * ((1 + (k : ℝ)) / (1 + 2 ^ k / X)) := by
          rw [hK₁]
          ring
  obtain ⟨hasum, hale⟩ := tsum_dyadic_decay_le hX
  have hF0 : ∀ n, 0 ≤ F n := fun n => by
    simp only [hF]
    positivity
  have hsumK : Summable (fun k : ℕ => K₁ * ((1 + (k : ℝ)) / (1 + 2 ^ k / X))) :=
    hasum.mul_left K₁
  have hsumF : Summable (fun k : ℕ => F (p ^ k)) :=
    Summable.of_nonneg_of_le (fun k => hF0 _) hFk hsumK
  have hsummF : Summable F := by
    refine (hinj.summable_iff fun n hn => ?_).mp hsumF
    by_contra h0
    exact hn (hsupp (Function.mem_support.mpr h0))
  refine ⟨hsummF, ?_⟩
  rw [hre]
  calc ∑' k : ℕ, F (p ^ k) ≤ ∑' k : ℕ, K₁ * ((1 + (k : ℝ)) / (1 + 2 ^ k / X)) :=
        hsumF.tsum_le_tsum hFk hsumK
    _ = K₁ * ∑' k : ℕ, (1 + (k : ℝ)) / (1 + 2 ^ k / X) := tsum_mul_left
    _ ≤ K₁ * (9 * (1 + Real.log X) ^ 2) := mul_le_mul_of_nonneg_left hale (by positivity)
    _ ≤ 9 * C₁ * (1 + Real.log g') ^ 2 * (1 + Real.log X) ^ 3 := by
        rw [hK₁]
        have h1 : Real.log g' * (1 + Real.log g') ≤ (1 + Real.log g') ^ 2 := by nlinarith
        have h2 : (1 + Real.log X) ^ 2 ≤ (1 + Real.log X) ^ 3 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        calc C₁ * (Real.log g' * (1 + Real.log g')) * (9 * (1 + Real.log X) ^ 2)
            ≤ C₁ * ((1 + Real.log g') ^ 2) * (9 * (1 + Real.log X) ^ 3) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 hC₁.le) (by linarith) (by positivity)
                (by positivity)
          _ = 9 * C₁ * (1 + Real.log g') ^ 2 * (1 + Real.log X) ^ 3 := by ring
end BHB.Arith.SC9
end
end Src_BHB_Arith_SmallCondAux3
section Src_BHB_Arith_SmallCondAux4
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith.SC9
theorem primitive_ne_one {q : ℕ} (hq : 2 ≤ q) {ψ : DirichletCharacter ℂ q} (hψ : ψ.IsPrimitive) :
    ψ ≠ 1 := by
  intro h
  have : NeZero q := ⟨by omega⟩
  have h1 : ψ.conductor = q := hψ
  rw [h, DirichletCharacter.conductor_one] at h1
  omega
theorem norm_TW0_dconv_le {H : ℝ → ℝ} (hH : Adm H) {s t : ℕ} {B B' : ℝ} {F P : ℕ → ℝ}
    (hF : DB s B F) (hP : DB t B' P) {c : ℝ} (hc : 0 < c) {q : ℕ} (ψ : DirichletCharacter ℂ q)
    {N : ℕ} (hN : ∀ v : ℕ, N < v → F v = 0) :
    ‖TW0 H (dconv F P) c ψ‖ ≤ ∑ v ∈ Finset.Icc 1 N, |F v| * ‖TW0 H P (c * v) ψ‖ := by
  obtain ⟨hsumm, hTW⟩ := TW0_dconv hH hF hP hc ψ
  rw [hTW]
  set f : ℕ × ℕ → ℂ := fun p => (F p.1 : ℂ) * (P p.2 : ℂ) * ψ (p.1 : ZMod q) * ψ (p.2 : ZMod q)
    * (H (c * p.1 * p.2) : ℂ) with hf
  have hfs : Summable f := by
    apply Summable.of_norm_bounded hsumm
    intro p
    simp only [hf]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := DirichletCharacter.norm_le_one ψ (p.1 : ZMod q)
    have h2 := DirichletCharacter.norm_le_one ψ (p.2 : ZMod q)
    calc |F p.1| * |P p.2| * ‖ψ (p.1 : ZMod q)‖ * ‖ψ (p.2 : ZMod q)‖ * |H (c * p.1 * p.2)|
        ≤ |F p.1| * |P p.2| * 1 * 1 * |H (c * p.1 * p.2)| := by gcongr
      _ = |F p.1| * |P p.2| * |H (c * p.1 * p.2)| := by ring
  rw [hfs.tsum_prod]
  have hinner : ∀ v : ℕ, ∑' n : ℕ, f (v, n)
      = ((F v : ℂ) * ψ (v : ZMod q)) * TW0 H P (c * v) ψ := by
    intro v
    unfold TW0
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [hf]
    ring
  have hzero : ∀ v ∉ Finset.Icc 1 N, ∑' n : ℕ, f (v, n) = 0 := by
    intro v hv
    rw [hinner v]
    have h0 : F v = 0 := by
      rw [Finset.mem_Icc] at hv
      rcases Nat.eq_zero_or_pos v with h0 | hpos
      · rw [h0]
        exact hF.zero
      · exact hN v (by omega)
    rw [h0]
    simp
  rw [tsum_eq_sum hzero]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun v _ => ?_)
  rw [hinner v, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := DirichletCharacter.norm_le_one ψ (v : ZMod q)
  calc |F v| * ‖ψ (v : ZMod q)‖ * ‖TW0 H P (c * v) ψ‖
      ≤ |F v| * 1 * ‖TW0 H P (c * v) ψ‖ := by gcongr
    _ = |F v| * ‖TW0 H P (c * v) ψ‖ := by ring
theorem prime_length {ε T X₀ : ℝ} (hε : 0 < ε) (hT : 1 ≤ T) (hX₀ : 3 ≤ X₀)
    (hTε : π * X₀ ≤ T ^ ε) {q r v : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (hv : 1 ≤ v)
    (hvX : (v : ℝ) ≤ T ^ (1 - 2 * ε)) (hqr : (q : ℝ) * r ≤ T) :
    X₀ ≤ q * r * T / (2 * π * v) ∧ 1 ≤ q * r * T / (2 * π * v) ∧
    q * r * T / (2 * π * v) ≤ q * r * T / v ∧
    ε * Real.log T ≤ Real.log (q * r * T / (2 * π * v)) ∧
    Real.log (q * r * T / (2 * π * v)) ≤ 2 * Real.log T := by
  have hT0 : 0 < T := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hv0 : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hπ3 : (3 : ℝ) < π := Real.pi_gt_three
  have hqrT : 0 < (q : ℝ) * r * T := by positivity
  have hX_le : (q : ℝ) * r * T / (2 * π * v) ≤ q * r * T / v := by
    apply div_le_div_of_nonneg_left hqrT.le hv0
    nlinarith
  have hTε1 : 1 ≤ T ^ ε := Real.one_le_rpow hT hε.le
  have hX_ge : T ^ ε * X₀ ≤ q * r * T / (2 * π * v) := by
    rw [le_div_iff₀ (by positivity)]
    have h2 : T ^ ε * T ^ ε * T ^ (1 - 2 * ε) = T := by
      rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
      have : ε + ε + (1 - 2 * ε) = 1 := by ring
      rw [this, Real.rpow_one]
    have hTε0 : 0 < T ^ ε := by positivity
    have h3 : T ^ ε * (π * X₀) * v ≤ T ^ ε * T ^ ε * T ^ (1 - 2 * ε) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hTε hTε0.le) hvX hv0.le (by positivity)
    have hqr2 : (2 : ℝ) ≤ (q : ℝ) * r := by nlinarith
    have h4 : 2 * T ≤ q * r * T := mul_le_mul_of_nonneg_right hqr2 hT0.le
    calc T ^ ε * X₀ * (2 * π * v) = 2 * (T ^ ε * (π * X₀) * v) := by ring
      _ ≤ 2 * T := by linarith
      _ ≤ q * r * T := h4
  have hX₀' : X₀ ≤ q * r * T / (2 * π * v) :=
    le_trans (le_mul_of_one_le_left (by linarith) hTε1) hX_ge
  have hXTε : T ^ ε ≤ q * r * T / (2 * π * v) :=
    le_trans (le_mul_of_one_le_right (by positivity) (by linarith)) hX_ge
  have hX1 : 1 ≤ (q : ℝ) * r * T / (2 * π * v) := by linarith
  have hX0 : 0 < (q : ℝ) * r * T / (2 * π * v) := by linarith
  have hX_T2 : (q : ℝ) * r * T / (2 * π * v) ≤ T ^ 2 := by
    calc (q : ℝ) * r * T / (2 * π * v) ≤ q * r * T / v := hX_le
      _ ≤ q * r * T := div_le_self hqrT.le hv1
      _ ≤ T * T := mul_le_mul_of_nonneg_right hqr hT0.le
      _ = T ^ 2 := by ring
  refine ⟨hX₀', hX1, hX_le, ?_, ?_⟩
  · calc ε * Real.log T = Real.log (T ^ ε) := by rw [Real.log_rpow hT0]
      _ ≤ Real.log (q * r * T / (2 * π * v)) := Real.log_le_log (by positivity) hXTε
  · calc Real.log (q * r * T / (2 * π * v)) ≤ Real.log (T ^ 2) := Real.log_le_log hX0 hX_T2
      _ = 2 * Real.log T := by
          rw [Real.log_pow]
          push_cast
          ring
theorem inner_prime_le {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H)
    (A B'' : ℝ) (hA : 0 < A) (hB'' : 0 < B'') :
    ∃ C T₀ : ℝ, 0 < C ∧ 3 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ (j g' D r q v : ℕ) (ψ : DirichletCharacter ℂ q),
      j ≤ 1 → 1 ≤ g' → (g' : ℝ) ≤ T → 1 ≤ D → (D : ℝ) ≤ T ^ 2 → 1 ≤ r → 2 ≤ q →
      (q : ℝ) ≤ Real.log T ^ A → (q : ℝ) * r ≤ T → ψ.IsPrimitive → 1 ≤ v → (v : ℝ) ≤ X1 θ T →
      ‖TW0 H (rd (vm j) g' D) (2 * π / (q * r * T) * v) ψ‖
        ≤ C * ((q * r * T / v) / Real.log T ^ B'' + Real.log T ^ 5) := by
  have hε : 0 < eps θ := by
    unfold eps
    linarith
  obtain ⟨Csw, X₀, hCsw, hX₀, hsw⟩ :=
    siegelWalfisz_smooth_aux H hH (A + 1) B'' (by linarith) hB''
  obtain ⟨Csp, hCsp, hsp⟩ := sparse_prime_sum_le_aux H hH
  have hεB : 0 < eps θ ^ B'' := Real.rpow_pos_of_pos hε _
  have hεA : 0 < eps θ ^ (A + 1) := Real.rpow_pos_of_pos hε _
  refine ⟨Csw * (1 / eps θ ^ B'' + 24) + 108 * Csp,
    max (max 3 ((π * X₀) ^ (1 / eps θ))) (Real.exp (1 / eps θ ^ (A + 1))), by positivity,
    le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro T hT j g' D r q v ψ hj hg' hg'T hD hDT hr hq hqA hqrT hψ hv hvX
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : (π * X₀) ^ (1 / eps θ) ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT4 : Real.exp (1 / eps θ ^ (A + 1)) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    have := Real.exp_one_lt_d9
    linarith
  have hLε : 1 / eps θ ^ (A + 1) ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hT4
  have hTε : π * X₀ ≤ T ^ eps θ := by
    have hπX : 0 < π * X₀ := by positivity
    calc π * X₀ = ((π * X₀) ^ (1 / eps θ)) ^ eps θ := by
          rw [← Real.rpow_mul hπX.le, one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one]
      _ ≤ T ^ eps θ := Real.rpow_le_rpow (by positivity) hT2 hε.le
  obtain ⟨hX₀', hX1, hX_le, hlogX_ge, hlogX_le⟩ :=
    prime_length hε (by linarith : (1 : ℝ) ≤ T) hX₀ hTε hq hr hv hvX hqrT
  set L := Real.log T with hL
  set X := (q : ℝ) * r * T / (2 * π * v) with hXdef
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < L := by linarith
  have hεL : 0 < eps θ * L := by positivity
  have hv0 : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hLB : 0 < L ^ B'' := Real.rpow_pos_of_pos hL0 _
  have hY0 : 0 ≤ (q : ℝ) * r * T / v / L ^ B'' := by positivity
  have hZ0 : 0 ≤ L ^ 5 := by positivity
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hTW : TW0 H (rd (vm j) g' D) (2 * π / (q * r * T) * v) ψ
      = ∑' n : ℕ, (rd (vm j) g' D n : ℂ) * ψ (n : ZMod q) * (H ((n : ℝ) / X) : ℂ) := by
    unfold TW0
    refine tsum_congr fun n => ?_
    congr 3
    rw [hXdef]
    field_simp
  rw [hTW]
  have ha0 : 0 ≤ 1 / eps θ ^ B'' := by positivity
  rcases Nat.eq_or_lt_of_le hg' with hg1 | hg2
  ·
    subst hg1
    have hqX : (q : ℝ) ≤ Real.log X ^ (A + 1) := by
      have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
      have h1 : 1 ≤ eps θ ^ (A + 1) * L := by
        have h2 := (div_le_iff₀ hεA).mp hLε
        linarith
      calc (q : ℝ) ≤ L ^ A := hqA
        _ ≤ (eps θ * L) ^ (A + 1) := by
            rw [Real.mul_rpow hε.le hL0.le, Real.rpow_add hL0, Real.rpow_one]
            calc L ^ A = 1 * L ^ A := (one_mul _).symm
              _ ≤ (eps θ ^ (A + 1) * L) * L ^ A := mul_le_mul_of_nonneg_right h1 hLA.le
              _ = eps θ ^ (A + 1) * (L ^ A * L) := by ring
        _ ≤ Real.log X ^ (A + 1) := Real.rpow_le_rpow hεL.le hlogX_ge (by linarith)
    have h1 := hsw X hX₀' q hq hqX ψ (primitive_ne_one hq hψ) D j hD hj
    refine le_trans h1 ?_
    have hlogD : Real.log D ≤ 2 * L := by
      calc Real.log D ≤ Real.log (T ^ 2) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < D)) hDT
        _ = 2 * L := by
            rw [Real.log_pow]
            push_cast
            ring
    have e1 : X / Real.log X ^ B'' ≤ (1 / eps θ ^ B'') * ((q * r * T / v) / L ^ B'') := by
      calc X / Real.log X ^ B'' ≤ X / (eps θ * L) ^ B'' := by
            apply div_le_div_of_nonneg_left hX0.le (Real.rpow_pos_of_pos hεL _)
            exact Real.rpow_le_rpow hεL.le hlogX_ge hB''.le
        _ ≤ (q * r * T / v) / (eps θ * L) ^ B'' :=
            div_le_div_of_nonneg_right hX_le (Real.rpow_pos_of_pos hεL _).le
        _ = (1 / eps θ ^ B'') * ((q * r * T / v) / L ^ B'') := by
            rw [Real.mul_rpow hε.le hL0.le]
            field_simp
    have e2 : (1 + Real.log D) * Real.log X ^ 3 ≤ 24 * L ^ 5 := by
      have h3 : Real.log X ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlogX0 hlogX_le 3
      have h4 : 1 + Real.log D ≤ 3 * L := by linarith
      have h5 : L ^ 4 ≤ L ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
      calc (1 + Real.log D) * Real.log X ^ 3 ≤ (3 * L) * (2 * L) ^ 3 :=
            mul_le_mul h4 h3 (by positivity) (by positivity)
        _ = 24 * L ^ 4 := by ring
        _ ≤ 24 * L ^ 5 := by linarith
    have e3 : (1 / eps θ ^ B'') * ((q * r * T / v) / L ^ B'') + 24 * L ^ 5
        ≤ (1 / eps θ ^ B'' + 24) * ((q * r * T / v) / L ^ B'' + L ^ 5) := by
      have h6 := mul_nonneg ha0 hZ0
      nlinarith
    calc Csw * (X / Real.log X ^ B'' + (1 + Real.log D) * Real.log X ^ 3)
        ≤ Csw * ((1 / eps θ ^ B'' + 24) * ((q * r * T / v) / L ^ B'' + L ^ 5)) :=
          mul_le_mul_of_nonneg_left (by linarith) hCsw.le
      _ ≤ (Csw * (1 / eps θ ^ B'' + 24) + 108 * Csp) * ((q * r * T / v) / L ^ B'' + L ^ 5) := by
          have h7 : 0 ≤ 108 * Csp * ((q * r * T / v) / L ^ B'' + L ^ 5) := by positivity
          linarith
  ·
    obtain ⟨hsumm, hle⟩ := hsp X g' j hX1 hg2 hj
    have hbound : ∀ n : ℕ, ‖(rd (vm j) g' D n : ℂ) * ψ (n : ZMod q) * (H ((n : ℝ) / X) : ℂ)‖
        ≤ |vm j (g' * n)| * |H ((n : ℝ) / X)| := by
      intro n
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have h1 := DirichletCharacter.norm_le_one ψ (n : ZMod q)
      have h2 : |rd (vm j) g' D n| ≤ |vm j (g' * n)| := by
        unfold rd
        split_ifs
        · exact le_rfl
        · rw [abs_zero]
          exact abs_nonneg _
      calc |rd (vm j) g' D n| * ‖ψ (n : ZMod q)‖ * |H (n / X)|
          ≤ |vm j (g' * n)| * 1 * |H (n / X)| := by gcongr
        _ = |vm j (g' * n)| * |H (n / X)| := by ring
    have h1 := tsum_of_norm_bounded hsumm.hasSum hbound
    refine le_trans h1 (le_trans hle ?_)
    have hlogg : Real.log g' ≤ L :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < g')) hg'T
    have hlogg0 : 0 ≤ Real.log g' := Real.log_natCast_nonneg g'
    have h3 : (1 + Real.log g') ^ 2 ≤ (2 * L) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 : (1 + Real.log X) ^ 3 ≤ (3 * L) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    calc Csp * (1 + Real.log g') ^ 2 * (1 + Real.log X) ^ 3
        ≤ Csp * (2 * L) ^ 2 * (3 * L) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hCsp.le) h4 (by positivity) (by positivity)
      _ = 108 * Csp * L ^ 5 := by ring
      _ ≤ (Csw * (1 / eps θ ^ B'' + 24) + 108 * Csp) * ((q * r * T / v) / L ^ B'' + L ^ 5) := by
          have h7 : 0 ≤ Csw * (1 / eps θ ^ B'' + 24) * ((q * r * T / v) / L ^ B'' + L ^ 5) := by
            positivity
          have h8 : 0 ≤ 108 * Csp * ((q * r * T / v) / L ^ B'') := by positivity
          linarith
theorem scb_prime_arith {Ci B Y L LB LBs T X₁ S₁ S₂ Nr : ℝ} {s : ℕ} (hCi : 0 ≤ Ci) (hB : 0 ≤ B)
    (hL1 : 1 ≤ L) (hLB : 0 < LB) (hLBs : LBs = LB * L ^ (2 * s)) (hT : 0 < T) (hTY : T ≤ Y)
    (_hNr : 0 ≤ Nr) (hNX : Nr ≤ X₁) (hpow : L ^ (2 * s + 5) * LB * X₁ ≤ T)
    (hS₁ : S₁ ≤ B * (4 ^ s * L ^ (2 * s))) (hS₂ : S₂ ≤ B * Nr * (4 ^ s * L ^ (2 * s))) :
    Ci * (Y / LBs) * S₁ + Ci * L ^ 5 * S₂ ≤ 2 * 4 ^ s * Ci * B / LB * Y := by
  have hL0 : 0 < L := by linarith
  have hL2s : 0 < L ^ (2 * s) := by positivity
  have hY0 : 0 < Y := by linarith
  have h1 : Ci * (Y / LBs) * S₁ ≤ 4 ^ s * Ci * B / LB * Y := by
    calc Ci * (Y / LBs) * S₁ ≤ Ci * (Y / LBs) * (B * (4 ^ s * L ^ (2 * s))) := by
          apply mul_le_mul_of_nonneg_left hS₁
          rw [hLBs]
          positivity
      _ = 4 ^ s * Ci * B / LB * Y := by
          rw [hLBs]
          field_simp
  have h2 : Ci * L ^ 5 * S₂ ≤ 4 ^ s * Ci * B / LB * Y := by
    have h3 : L ^ 5 * (Nr * L ^ (2 * s)) ≤ Y / LB := by
      rw [le_div_iff₀ hLB]
      calc L ^ 5 * (Nr * L ^ (2 * s)) * LB = L ^ (2 * s + 5) * LB * Nr := by ring
        _ ≤ L ^ (2 * s + 5) * LB * X₁ := mul_le_mul_of_nonneg_left hNX (by positivity)
        _ ≤ T := hpow
        _ ≤ Y := hTY
    calc Ci * L ^ 5 * S₂ ≤ Ci * L ^ 5 * (B * Nr * (4 ^ s * L ^ (2 * s))) :=
          mul_le_mul_of_nonneg_left hS₂ (by positivity)
      _ = 4 ^ s * Ci * B * (L ^ 5 * (Nr * L ^ (2 * s))) := by ring
      _ ≤ 4 ^ s * Ci * B * (Y / LB) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 4 ^ s * Ci * B / LB * Y := by ring
  calc Ci * (Y / LBs) * S₁ + Ci * L ^ 5 * S₂
      ≤ 4 ^ s * Ci * B / LB * Y + 4 ^ s * Ci * B / LB * Y := add_le_add h1 h2
    _ = 2 * 4 ^ s * Ci * B / LB * Y := by ring
theorem SCB_prime_aux {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H) (s : ℕ)
    (A B' : ℝ) (hA : 0 < A) (hB' : 0 < B') :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (B : ℝ) (F : ℕ → ℝ) (j g' D : ℕ), 1 ≤ g₀ → 0 ≤ B →
      DB s B F → SuppLe (X1 θ T) F → j ≤ 1 → 1 ≤ g' → (g' : ℝ) ≤ T → 1 ≤ D → (D : ℝ) ≤ T ^ 2 →
      SCB θ H T A g₀ (dconv F (rd (vm j) g' D)) (C * B / Real.log T ^ B') := by
  have hε : 0 < eps θ := by
    unfold eps
    linarith
  obtain ⟨Ci, T₁, hCi, hT₁, hinner⟩ :=
    inner_prime_le hθ hθ' H hH A (B' + 2 * s) hA (by positivity)
  obtain ⟨t₂, ht₂⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (2 * s + 5 + B') (by positivity : (0 : ℝ) < 2 * eps θ)).bound
      one_pos)
  refine ⟨2 * 4 ^ s * Ci, max T₁ t₂, by positivity, ?_⟩
  intro T hT g₀ B F j g' D hg₀ hB hF hsupp hj hg' hg'T hD hDT r q ψ hr hq hqA hgrq hψ
  have hTT₁ : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT3 : 3 ≤ T := le_trans hT₁ hTT₁
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    have := Real.exp_one_lt_d9
    linarith
  set L := Real.log T with hL
  have hL0 : 0 < L := by linarith
  have hpow : L ^ (2 * (s : ℝ) + 5 + B') ≤ T ^ (2 * eps θ) := by
    have h := ht₂ T (le_trans (le_max_right _ _) hT)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL0 _),
      abs_of_pos (Real.rpow_pos_of_pos hT0 _)] at h
    exact h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hqr : (q : ℝ) * r ≤ T := by
    have h2 : T ^ θ ≤ T := by
      calc T ^ θ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = T := Real.rpow_one T
    have h3 : r * q ≤ g₀ * r * q := by
      calc r * q = 1 * (r * q) := (one_mul _).symm
        _ ≤ g₀ * (r * q) := Nat.mul_le_mul_right _ hg₀
        _ = g₀ * r * q := (mul_assoc _ _ _).symm
    have h4 : ((r * q : ℕ) : ℝ) ≤ ((g₀ * r * q : ℕ) : ℝ) := by exact_mod_cast h3
    have h5 : ((r * q : ℕ) : ℝ) = (q : ℝ) * r := by
      push_cast
      ring
    linarith
  have hc0 : 0 < 2 * π / (q * r * T) := by positivity
  have hX1pos : 0 < X1 θ T := Real.rpow_pos_of_pos hT0 _
  set N := ⌊X1 θ T⌋₊ with hN
  have hFN : ∀ v : ℕ, N < v → F v = 0 := fun v hv => hsupp v (Nat.lt_of_floor_lt hv)
  have hP : DB 2 (1 * ((1 + Real.log g') ^ 2 * dtau 2 g')) (rd (vm j) g' D) :=
    (DB_vm hj).rd zero_le_one hg' D
  refine le_trans (norm_TW0_dconv_le hH hF hP hc0 ψ hFN) ?_
  have h2 : ∑ v ∈ Finset.Icc 1 N, |F v| * ‖TW0 H (rd (vm j) g' D) (2 * π / (q * r * T) * v) ψ‖
      ≤ ∑ v ∈ Finset.Icc 1 N, (Ci * ((q * r * T) / L ^ (B' + 2 * s)) * (|F v| / v)
          + Ci * L ^ 5 * |F v|) := by
    apply Finset.sum_le_sum
    intro v hv
    rw [Finset.mem_Icc] at hv
    have hvX : (v : ℝ) ≤ X1 θ T := le_trans (by exact_mod_cast hv.2) (Nat.floor_le hX1pos.le)
    have h3 := hinner T hTT₁ j g' D r q v ψ hj hg' hg'T hD hDT hr hq hqA hqr hψ hv.1 hvX
    have hv0 : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
    calc |F v| * ‖TW0 H (rd (vm j) g' D) (2 * π / (q * r * T) * v) ψ‖
        ≤ |F v| * (Ci * ((q * r * T / v) / L ^ (B' + 2 * s) + L ^ 5)) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = Ci * ((q * r * T) / L ^ (B' + 2 * s)) * (|F v| / v) + Ci * L ^ 5 * |F v| := by ring
  refine le_trans h2 ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h4 := hF.sum_abs_div_le hB N
  have h5 := hF.sum_abs_le hB N
  have hNle : (N : ℝ) ≤ X1 θ T := Nat.floor_le hX1pos.le
  have hX1T : X1 θ T ≤ T := by
    unfold X1
    calc T ^ (1 - 2 * eps θ) ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = T := Real.rpow_one T
  have hlogN0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hlogN : 1 + Real.log N ≤ 2 * L := by
    have h6 : Real.log N ≤ L := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · rw [h0]
        simp
        exact hL0.le
      · exact Real.log_le_log (by exact_mod_cast hpos) (le_trans hNle hX1T)
    linarith
  have hpowN : (1 + Real.log N) ^ (2 * s) ≤ 4 ^ s * L ^ (2 * s) := by
    calc (1 + Real.log N) ^ (2 * s) ≤ (2 * L) ^ (2 * s) :=
          pow_le_pow_left₀ (by linarith) hlogN _
      _ = 4 ^ s * L ^ (2 * s) := by
          rw [mul_pow, pow_mul]
          norm_num
  have hLB : 0 < L ^ B' := Real.rpow_pos_of_pos hL0 _
  have hLBs : L ^ (B' + 2 * (s : ℝ)) = L ^ B' * L ^ (2 * s) := by
    rw [Real.rpow_add hL0, ← Real.rpow_natCast L (2 * s)]
    push_cast
    rfl
  have hpow' : L ^ (2 * s + 5) * L ^ B' * X1 θ T ≤ T := by
    have h7 : L ^ (2 * (s : ℝ) + 5 + B') = L ^ (2 * s + 5) * L ^ B' := by
      rw [Real.rpow_add hL0, ← Real.rpow_natCast L (2 * s + 5)]
      push_cast
      rfl
    have h8 : T ^ (2 * eps θ) * X1 θ T = T := by
      unfold X1
      rw [← Real.rpow_add hT0]
      have : 2 * eps θ + (1 - 2 * eps θ) = 1 := by ring
      rw [this, Real.rpow_one]
    calc L ^ (2 * s + 5) * L ^ B' * X1 θ T ≤ T ^ (2 * eps θ) * X1 θ T := by
          rw [← h7]
          exact mul_le_mul_of_nonneg_right hpow hX1pos.le
      _ = T := h8
  have hTY : T ≤ q * r * T := by
    have : (1 : ℝ) ≤ (q : ℝ) * r := by nlinarith
    calc T = 1 * T := (one_mul T).symm
      _ ≤ q * r * T := mul_le_mul_of_nonneg_right this hT0.le
  have hS₁ : ∑ v ∈ Finset.Icc 1 N, |F v| / v ≤ B * (4 ^ s * L ^ (2 * s)) :=
    le_trans h4 (mul_le_mul_of_nonneg_left hpowN hB)
  have hS₂ : ∑ v ∈ Finset.Icc 1 N, |F v| ≤ B * N * (4 ^ s * L ^ (2 * s)) :=
    le_trans h5 (mul_le_mul_of_nonneg_left hpowN (by positivity))
  exact scb_prime_arith hCi.le hB hL1 hLB hLBs hT0 hTY (Nat.cast_nonneg N) hNle hpow' hS₁ hS₂
end BHB.Arith.SC9
end
end Src_BHB_Arith_SmallCondAux4
section Src_BHB_Arith_SmallCondAux5
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith.SC9
theorem _root_.BHB.Arith.SuppLe.mono_wp9 {X Y : ℝ} {a : ℕ → ℝ} (h : SuppLe X a) (hXY : X ≤ Y) : SuppLe Y a :=
  fun n hn => h n (lt_of_le_of_lt hXY hn)
theorem SCB_add {θ : ℝ} {H : ℝ → ℝ} (hH : Adm H) {T A : ℝ} (hT : 0 < T) {g₀ : ℕ}
    {b₁ b₂ : ℕ → ℝ} {K₁ K₂ : ℝ} {s₁ s₂ : ℕ} {B₁ B₂ : ℝ} (hb₁ : DB s₁ B₁ b₁) (hb₂ : DB s₂ B₂ b₂)
    (h₁ : SCB θ H T A g₀ b₁ K₁) (h₂ : SCB θ H T A g₀ b₂ K₂) :
    SCB θ H T A g₀ (fun m => b₁ m + b₂ m) (K₁ + K₂) := by
  have h := SCB.sum (θ := θ) hH (A := A) hT (g₀ := g₀) (Finset.univ : Finset (Fin 2))
    ![b₁, b₂] ![K₁, K₂]
    (by
      intro i _
      fin_cases i
      · exact ⟨s₁, B₁, hb₁⟩
      · exact ⟨s₂, B₂, hb₂⟩)
    (by
      intro i _
      fin_cases i
      · exact h₁
      · exact h₂)
  simpa [Fin.sum_univ_two] using h
theorem dconv_right_comm (X t P : ℕ → ℝ) : dconv (dconv X t) P = dconv (dconv X P) t := by
  rw [dconv_assoc, dconv_comm t P, ← dconv_assoc]
theorem wsc_facts {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {T : ℝ} (hT : 1 ≤ T) :
    1 ≤ Wsc θ T ∧ T ^ θ * (Wsc θ T * Wsc θ T) = X1 θ T ∧ 0 ≤ T ^ θ ∧ T ^ θ ≤ X1 θ T ∧
      T ^ θ * Wsc θ T ≤ X1 θ T := by
  have hT0 : 0 < T := by linarith
  have hW : 1 ≤ Wsc θ T := by
    unfold Wsc eps
    apply Real.one_le_rpow hT
    linarith
  have hTθ : 0 < T ^ θ := Real.rpow_pos_of_pos hT0 θ
  have hX : T ^ θ * (Wsc θ T * Wsc θ T) = X1 θ T := by
    unfold Wsc X1
    rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
    congr 1
    ring
  refine ⟨hW, hX, hTθ.le, ?_, ?_⟩
  · rw [← hX]
    have : 1 ≤ Wsc θ T * Wsc θ T := by nlinarith
    exact le_mul_of_one_le_right hTθ.le this
  · rw [← hX]
    apply mul_le_mul_of_nonneg_left _ hTθ.le
    nlinarith
theorem prime_atom_const_le {T B' : ℝ} (hT : 3 ≤ T)
    (hpow : Real.log T ^ (B' + 2) ≤ 1 / 4 * T ^ (1 / 8 : ℝ)) {g' : ℕ} (hg' : 1 ≤ g')
    (hg'T : (g' : ℝ) ≤ T) :
    (1 + Real.log g') ^ 2 * dtau 2 g' * T ^ (-(1 / 8 : ℝ)) ≤ dtau 2 g' / Real.log T ^ B' := by
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    have := Real.exp_one_lt_d9
    linarith
  set L := Real.log T with hL
  have hL0 : 0 < L := by linarith
  have hLB : 0 < L ^ B' := Real.rpow_pos_of_pos hL0 _
  have hT8 : 0 < T ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hT0 _
  have hτ : 0 ≤ dtau 2 g' := dtau_nonneg 2 g'
  have hlogg : Real.log g' ≤ L :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < g')) hg'T
  have hlogg0 : 0 ≤ Real.log g' := Real.log_natCast_nonneg g'
  have h1 : (1 + Real.log g') ^ 2 ≤ 4 * L ^ 2 := by nlinarith
  have h2 : L ^ (B' + 2) = L ^ B' * L ^ 2 := by
    rw [Real.rpow_add hL0, ← Real.rpow_natCast L 2]
    norm_num
  have h3 : 4 * L ^ 2 * L ^ B' ≤ T ^ (1 / 8 : ℝ) := by
    rw [h2] at hpow
    linarith
  rw [Real.rpow_neg hT0.le]
  have h4 : (1 + Real.log g') ^ 2 * (T ^ (1 / 8 : ℝ))⁻¹ ≤ 1 / L ^ B' := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hT8 hLB]
    calc (1 + Real.log g') ^ 2 * L ^ B' ≤ 4 * L ^ 2 * L ^ B' :=
          mul_le_mul_of_nonneg_right h1 hLB.le
      _ ≤ T ^ (1 / 8 : ℝ) := h3
      _ = 1 * T ^ (1 / 8 : ℝ) := (one_mul _).symm
  calc (1 + Real.log g') ^ 2 * dtau 2 g' * (T ^ (1 / 8 : ℝ))⁻¹
      = dtau 2 g' * ((1 + Real.log g') ^ 2 * (T ^ (1 / 8 : ℝ))⁻¹) := by ring
    _ ≤ dtau 2 g' * (1 / L ^ B') := mul_le_mul_of_nonneg_left h4 hτ
    _ = dtau 2 g' / L ^ B' := by ring
theorem SCB_typeI_term {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H)
    (A B' : ℝ) (hA : 0 < A) :
    ∃ C T₀ : ℝ, 0 < C ∧ 3 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (B BX : ℝ) (X f : ℕ → ℝ) (j g' D : ℕ),
      1 ≤ g₀ → 1 ≤ B → 0 ≤ BX → DB 4 BX X → IsSmooth B f → j ≤ 1 → 1 ≤ g' → (g' : ℝ) ≤ T →
      SCB θ H T A g₀ (dconv (dconv X (cutgt (Wsc θ T) f)) (rd (vm j) g' D))
        (C * BX * B * dtau 2 g' / Real.log T ^ B') := by
  obtain ⟨Ct, Tt, hCt, htI⟩ := SCB_typeI hθ hθ' H hH 6 A hA
  obtain ⟨t₃, ht₃⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (B' + 2) (by norm_num : (0 : ℝ) < 1 / 8)).bound
      (by norm_num : (0 : ℝ) < 1 / 4))
  refine ⟨Ct, max (max Tt t₃) 3, hCt, le_max_right _ _, ?_⟩
  intro T hT g₀ B BX X f j g' D hg₀ hB hBX hX hf hj hg' hg'T
  have hTt : Tt ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTt₃ : t₃ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 < Real.log T := by linarith
  have hpow : Real.log T ^ (B' + 2) ≤ 1 / 4 * T ^ (1 / 8 : ℝ) := by
    have h := ht₃ T hTt₃
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL0 _),
      abs_of_pos (Real.rpow_pos_of_pos hT0 _)] at h
    exact h
  obtain ⟨i, g, D₁, hi, hg, hD₁, rfl, hBf⟩ := hf
  have hτ : 0 ≤ dtau 2 g' := dtau_nonneg 2 g'
  have hBP0 : 0 ≤ (1 + Real.log g') ^ 2 * dtau 2 g' := by positivity
  have hBf0 : 0 ≤ (1 + Real.log g) ^ 2 * dtau 2 D₁ :=
    mul_nonneg (by positivity) (dtau_nonneg 2 D₁)
  have hP : DB 2 (1 * ((1 + Real.log g') ^ 2 * dtau 2 g')) (rd (vm j) g' D) :=
    (DB_vm hj).rd zero_le_one hg' D
  have hα : DB (4 + 2) (BX * (1 * ((1 + Real.log g') ^ 2 * dtau 2 g')))
      (dconv X (rd (vm j) g' D)) := hX.dconv hP hBX (by positivity)
  have h := htI T hTt g₀ _ _ i g D₁ hg₀ (by positivity) hα hi hg hD₁
  rw [dconv_right_comm]
  refine h.mono ?_ hT0
  have hLB : 0 < Real.log T ^ B' := Real.rpow_pos_of_pos hL0 _
  have h5 := prime_atom_const_le hT3 hpow hg' hg'T
  calc Ct * (BX * (1 * ((1 + Real.log g') ^ 2 * dtau 2 g')))
        * ((1 + Real.log g) ^ 2 * dtau 2 D₁) * T ^ (-(1 / 8 : ℝ))
      = Ct * BX * ((1 + Real.log g) ^ 2 * dtau 2 D₁)
        * ((1 + Real.log g') ^ 2 * dtau 2 g' * T ^ (-(1 / 8 : ℝ))) := by ring
    _ ≤ Ct * BX * B * (dtau 2 g' / Real.log T ^ B') :=
        mul_le_mul (mul_le_mul_of_nonneg_left hBf (by positivity)) h5
          (by positivity) (by positivity)
    _ = Ct * BX * B * dtau 2 g' / Real.log T ^ B' := by ring
end BHB.Arith.SC9
end
end Src_BHB_Arith_SmallCondAux5
section Src_BHB_Arith_SmallCondAux6
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith.SC9
theorem _root_.BHB.Arith.IsSmooth.DB_wp9 {B : ℝ} {f : ℕ → ℝ} (hf : IsSmooth B f) : DB 2 B f := by
  obtain ⟨i, g, D, hi, hg, hD, rfl, hB⟩ := hf
  have h1 : 1 ≤ dtau 2 D := one_le_dtau (by norm_num) (by omega)
  have h2 : (0 : ℝ) ≤ (1 + Real.log g) ^ 2 := by positivity
  exact (DB_sml hi hg D).mono le_rfl (le_trans (le_mul_of_one_le_right h2 h1) hB) h2
theorem dconv_split_left (W : ℝ) (f g : ℕ → ℝ) :
    dconv f g = fun m => dconv (cut W f) g m + dconv (cutgt W f) g m := by
  conv_lhs => rw [← cut_add_cutgt W f]
  rw [dconv_add_left]
theorem dconv_split_right (W : ℝ) (f g : ℕ → ℝ) :
    dconv f g = fun m => dconv f (cut W g) m + dconv f (cutgt W g) m := by
  conv_lhs => rw [← cut_add_cutgt W g]
  rw [dconv_add_right]
theorem SCB_reduced_core {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {H : ℝ → ℝ} (hH : Adm H)
    {A B' T Cp Ct : ℝ} (hT : 3 ≤ T) (hCp : 0 < Cp) (hCt : 0 < Ct)
    (hprime : ∀ (g₀ : ℕ) (B : ℝ) (F : ℕ → ℝ) (j g' D : ℕ), 1 ≤ g₀ → 0 ≤ B → DB 6 B F →
      SuppLe (X1 θ T) F → j ≤ 1 → 1 ≤ g' → (g' : ℝ) ≤ T → 1 ≤ D → (D : ℝ) ≤ T ^ 2 →
      SCB θ H T A g₀ (dconv F (rd (vm j) g' D)) (Cp * B / Real.log T ^ B'))
    (htype : ∀ (g₀ : ℕ) (B BX : ℝ) (X f : ℕ → ℝ) (j g' D : ℕ), 1 ≤ g₀ → 1 ≤ B → 0 ≤ BX →
      DB 4 BX X → IsSmooth B f → j ≤ 1 → 1 ≤ g' → (g' : ℝ) ≤ T →
      SCB θ H T A g₀ (dconv (dconv X (cutgt (Wsc θ T) f)) (rd (vm j) g' D))
        (Ct * BX * B * dtau 2 g' / Real.log T ^ B'))
    (g₀ : ℕ) (B : ℝ) (F : ℕ → ℝ) (l : List (ℕ → ℝ)) (j g' D : ℕ) (hg₀ : 1 ≤ g₀) (hB : 1 ≤ B)
    (hF : DB 2 B F) (hsupp : SuppLe (T ^ θ) F) (hlen : l.length ≤ 2)
    (hl : ∀ f ∈ l, IsSmooth B f) (hj : j ≤ 1) (hg' : 1 ≤ g') (hg'T : (g' : ℝ) ≤ T)
    (hD : 1 ≤ D) (hDT : (D : ℝ) ≤ T ^ 2) :
    SCB θ H T A g₀ (dconv (dconv F (convL l)) (rd (vm j) g' D))
      ((Cp + 2 * Ct) * B ^ 3 * dtau 2 g' / Real.log T ^ B') := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 < Real.log T := by linarith
  have hLB : 0 < Real.log T ^ B' := Real.rpow_pos_of_pos hL0 _
  obtain ⟨hW1, hWX, hTθ0, hTθX, hTθWX⟩ := wsc_facts hθ hθ' hT1
  have hW0 : 0 ≤ Wsc θ T := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hτ1 : 1 ≤ dtau 2 g' := one_le_dtau (by norm_num) (by omega)
  have hτ0 : 0 ≤ dtau 2 g' := by linarith
  have hBP0 : 0 ≤ 1 * ((1 + Real.log g') ^ 2 * dtau 2 g') := by positivity
  have hP : DB 2 (1 * ((1 + Real.log g') ^ 2 * dtau 2 g')) (rd (vm j) g' D) :=
    (DB_vm hj).rd zero_le_one hg' D
  have hBB : B * B ≤ B ^ 3 := by nlinarith [mul_nonneg hB0 hB0]
  have hB1 : B ≤ B ^ 3 := by nlinarith [mul_nonneg hB0 hB0]
  have hB3τ : B ^ 3 ≤ B ^ 3 * dtau 2 g' := le_mul_of_one_le_right (by positivity) hτ1
  have hCtB : 0 ≤ Ct * (B ^ 3 * dtau 2 g') := by positivity
  have hCpB : 0 ≤ Cp * (B ^ 3 * dtau 2 g') := by positivity
  have hfin : (Cp + 2 * Ct) * B ^ 3 * dtau 2 g'
      = Cp * (B ^ 3 * dtau 2 g') + 2 * (Ct * (B ^ 3 * dtau 2 g')) := by ring
  match l, hlen, hl with
  | [], _, _ =>
    have e : dconv F (convL []) = F := dconv_delta hF.zero
    rw [e]
    have h := hprime g₀ B F j g' D hg₀ hB0 (hF.mono (by norm_num) le_rfl hB0)
      (hsupp.mono_wp9 hTθX) hj hg' hg'T hD hDT
    refine h.mono ?_ hT0
    apply div_le_div_of_nonneg_right _ hLB.le
    have e1 : Cp * B ≤ Cp * (B ^ 3 * dtau 2 g') :=
      mul_le_mul_of_nonneg_left (by linarith) hCp.le
    rw [hfin]
    linarith
  | [f₁], _, hl =>
    have hf₁ : IsSmooth B f₁ := hl f₁ (by simp)
    have hd₁ : DB 2 B f₁ := hf₁.DB_wp9
    have e : convL [f₁] = f₁ := dconv_delta hd₁.zero
    rw [e]
    have esplit : dconv (dconv F f₁) (rd (vm j) g' D)
        = fun m => dconv (dconv F (cut (Wsc θ T) f₁)) (rd (vm j) g' D) m
          + dconv (dconv F (cutgt (Wsc θ T) f₁)) (rd (vm j) g' D) m := by
      rw [dconv_split_right (Wsc θ T) F f₁, dconv_add_left]
    rw [esplit]
    have hA1 : DB (2 + 2) (B * B) (dconv F (cut (Wsc θ T) f₁)) :=
      hF.dconv (hd₁.cut hB0 _) hB0 hB0
    have hA1s : SuppLe (X1 θ T) (dconv F (cut (Wsc θ T) f₁)) :=
      (hsupp.dconv (SuppLe_cut _ f₁) hTθ0 hW0).mono_wp9 hTθWX
    have hA := hprime g₀ (B * B) _ j g' D hg₀ (by positivity)
      (hA1.mono (by norm_num) le_rfl (by positivity)) hA1s hj hg' hg'T hD hDT
    have hB1' := htype g₀ B B F f₁ j g' D hg₀ hB hB0 (hF.mono (by norm_num) le_rfl hB0) hf₁ hj
      hg' hg'T
    have hdA := hA1.dconv hP (by positivity) hBP0
    have hdB := (hF.dconv (hd₁.cutgt hB0 (Wsc θ T)) hB0 hB0).dconv hP (by positivity) hBP0
    refine (SCB_add hH hT0 hdA hdB hA hB1').mono ?_ hT0
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hLB.le
    have e1 : Cp * (B * B) ≤ Cp * (B ^ 3 * dtau 2 g') :=
      mul_le_mul_of_nonneg_left (by linarith) hCp.le
    have e2 : Ct * B * B * dtau 2 g' ≤ Ct * (B ^ 3 * dtau 2 g') := by
      calc Ct * B * B * dtau 2 g' = Ct * ((B * B) * dtau 2 g') := by ring
        _ ≤ Ct * (B ^ 3 * dtau 2 g') :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBB hτ0) hCt.le
    rw [hfin]
    linarith
  | [f₁, f₂], _, hl =>
    have hf₁ : IsSmooth B f₁ := hl f₁ (by simp)
    have hf₂ : IsSmooth B f₂ := hl f₂ (by simp)
    have hd₁ : DB 2 B f₁ := hf₁.DB_wp9
    have hd₂ : DB 2 B f₂ := hf₂.DB_wp9
    have e : convL [f₁, f₂] = dconv f₁ f₂ := by
      show dconv f₁ (dconv f₂ delta) = dconv f₁ f₂
      rw [dconv_delta hd₂.zero]
    rw [e]
    have hc₁ : DB 2 B (cut (Wsc θ T) f₁) := hd₁.cut hB0 _
    have hc₂ : DB 2 B (cut (Wsc θ T) f₂) := hd₂.cut hB0 _
    have ht₁ : DB 2 B (cutgt (Wsc θ T) f₁) := hd₁.cutgt hB0 _
    have ht₂ : DB 2 B (cutgt (Wsc θ T) f₂) := hd₂.cutgt hB0 _
    have h3 : dconv F (dconv f₁ f₂)
        = fun m => dconv F (dconv (cut (Wsc θ T) f₁) f₂) m
          + dconv F (dconv (cutgt (Wsc θ T) f₁) f₂) m := by
      rw [dconv_split_left (Wsc θ T) f₁ f₂, dconv_add_right]
    have h4 : dconv F (dconv (cut (Wsc θ T) f₁) f₂)
        = fun m => dconv F (dconv (cut (Wsc θ T) f₁) (cut (Wsc θ T) f₂)) m
          + dconv F (dconv (cut (Wsc θ T) f₁) (cutgt (Wsc θ T) f₂)) m := by
      rw [dconv_split_right (Wsc θ T) (cut (Wsc θ T) f₁) f₂, dconv_add_right]
    have h5 : dconv (dconv F (dconv f₁ f₂)) (rd (vm j) g' D)
        = fun m => dconv (dconv F (dconv (cut (Wsc θ T) f₁) f₂)) (rd (vm j) g' D) m
          + dconv (dconv F (dconv (cutgt (Wsc θ T) f₁) f₂)) (rd (vm j) g' D) m := by
      rw [h3, dconv_add_left]
    have h6 : dconv (dconv F (dconv (cut (Wsc θ T) f₁) f₂)) (rd (vm j) g' D)
        = fun m => dconv (dconv F (dconv (cut (Wsc θ T) f₁) (cut (Wsc θ T) f₂)))
            (rd (vm j) g' D) m
          + dconv (dconv F (dconv (cut (Wsc θ T) f₁) (cutgt (Wsc θ T) f₂))) (rd (vm j) g' D) m := by
      rw [h4, dconv_add_left]
    have hA1 : DB (2 + (2 + 2)) (B * (B * B))
        (dconv F (dconv (cut (Wsc θ T) f₁) (cut (Wsc θ T) f₂))) :=
      hF.dconv (hc₁.dconv hc₂ hB0 hB0) hB0 (by positivity)
    have hA1s : SuppLe (X1 θ T) (dconv F (dconv (cut (Wsc θ T) f₁) (cut (Wsc θ T) f₂))) :=
      (hsupp.dconv ((SuppLe_cut _ f₁).dconv (SuppLe_cut _ f₂) hW0 hW0) hTθ0
        (by positivity)).mono_wp9 (le_of_eq hWX)
    have hA := hprime g₀ (B * (B * B)) _ j g' D hg₀ (by positivity)
      (hA1.mono (by norm_num) le_rfl (by positivity)) hA1s hj hg' hg'T hD hDT
    have hX₁ : DB (2 + 2) (B * B) (dconv F (cut (Wsc θ T) f₁)) := hF.dconv hc₁ hB0 hB0
    have hBt := htype g₀ B (B * B) (dconv F (cut (Wsc θ T) f₁)) f₂ j g' D hg₀ hB (by positivity)
      hX₁ hf₂ hj hg' hg'T
    rw [dconv_assoc F (cut (Wsc θ T) f₁) (cutgt (Wsc θ T) f₂)] at hBt
    have hX₂ : DB (2 + 2) (B * B) (dconv F f₂) := hF.dconv hd₂ hB0 hB0
    have hCt' := htype g₀ B (B * B) (dconv F f₂) f₁ j g' D hg₀ hB (by positivity) hX₂ hf₁ hj
      hg' hg'T
    rw [dconv_assoc F f₂ (cutgt (Wsc θ T) f₁), dconv_comm f₂ (cutgt (Wsc θ T) f₁)] at hCt'
    have hdA := hA1.dconv hP (by positivity) hBP0
    have hdB := (hF.dconv (hc₁.dconv ht₂ hB0 hB0) hB0 (by positivity)).dconv hP
      (by positivity) hBP0
    have hdAB := (hF.dconv (hc₁.dconv hd₂ hB0 hB0) hB0 (by positivity)).dconv hP
      (by positivity) hBP0
    have hdC := (hF.dconv (ht₁.dconv hd₂ hB0 hB0) hB0 (by positivity)).dconv hP
      (by positivity) hBP0
    have hAB : SCB θ H T A g₀
        (dconv (dconv F (dconv (cut (Wsc θ T) f₁) f₂)) (rd (vm j) g' D))
        (Cp * (B * (B * B)) / Real.log T ^ B'
          + Ct * (B * B) * B * dtau 2 g' / Real.log T ^ B') := by
      rw [h6]
      exact SCB_add hH hT0 hdA hdB hA hBt
    rw [h5]
    refine (SCB_add hH hT0 hdAB hdC hAB hCt').mono ?_ hT0
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hLB.le
    have e1 : Cp * (B * (B * B)) ≤ Cp * (B ^ 3 * dtau 2 g') := by
      have : B * (B * B) = B ^ 3 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hB3τ hCp.le
    have e2 : Ct * (B * B) * B * dtau 2 g' = Ct * (B ^ 3 * dtau 2 g') := by ring
    rw [hfin, e2]
    linarith
  | _ :: _ :: _ :: _, hlen, _ =>
    exfalso
    simp only [List.length_cons] at hlen
    omega
end BHB.Arith.SC9
end
end Src_BHB_Arith_SmallCondAux6
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
