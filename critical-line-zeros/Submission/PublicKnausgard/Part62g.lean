/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part62f
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomDSLettersJ
open MeasureTheory Set
noncomputable section
namespace Distinct67.WPF.MD
open Raw B16
theorem letterOK_Jgen (σ : ℝ → ℝ) (h : ℝ) (hreg : (Letter.J σ h).Regular) (ps : List (ℚ × List ℚ))
    (hps : PcsOK ps) (hps1 : ∀ x ∈ ps, (x.1 : ℝ) ≤ 1) (hσ : ∀ t, 0 < t → σ t = pf ps t) :
    LetterOK (LD.J ps) (fun u : Fin 1 → ℝ => σ (u 0)) := by
  obtain ⟨_, hh1, hfr, hsupp⟩ := hreg
  refine ⟨rfl, blockOK_J ps hps hps1 σ hσ, hfr.meas, hfr.bdd, fun u hu => ?_⟩
  obtain ⟨h0, h1⟩ := hsupp (u 0) hu
  refine ⟨fun i => by rw [Subsingleton.elim i 0]; exact h0, ?_⟩
  simp only [Fin.sum_univ_one]; linarith
theorem pf3 (a b c : ℚ) (p q r : List ℚ) (t : ℝ) :
    pf [(a, p), (b, q), (c, r)] t = pc a p t + pc b q t + pc c r t := by
  simp only [pf_cons, pf_nil]; ring
theorem hat_pf (m : ℕ) {t : ℝ} (ht : 0 < t) : hat 20 m t = pf (hatPcs m) t := by
  match m with
  | 0 =>
    have e : hatPcs 0 = [(1 / 20, [1, -20])] := rfl
    rw [e]
    simp only [hat, if_pos rfl, pf_cons, pf_nil, add_zero, pc, pe_cons, pe_nil]
    push_cast
    by_cases h : t ≤ 1 / 20
    · rw [if_pos ⟨ht, by norm_num; linarith⟩, if_pos ⟨ht.le, h⟩]; ring
    · rw [if_neg (fun h' => h (by norm_num at h'; linarith [h'.2])), if_neg (fun h' => h h'.2)]
  | 1 =>
    have e : hatPcs 1 = [(1 / 20, [-2, 40]), (2 / 20, [2, -20])] := rfl
    rw [e]
    simp only [hat, one_ne_zero, if_false, pf_cons, pf_nil, add_zero, pc, pe_cons, pe_nil]
    push_cast
    rcases le_or_gt t (1 / 20) with h1 | h1
    · rw [if_pos ⟨ht.le, h1⟩, if_pos ⟨ht.le, by linarith⟩, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    · rcases le_or_gt t (2 / 20) with h2 | h2
      · rw [if_neg (fun h' => by linarith [h'.2]), if_pos ⟨ht.le, h2⟩, abs_of_pos (by linarith),
          max_eq_right (by linarith)]
        ring
      · rw [if_neg (fun h' => by linarith [h'.2]), if_neg (fun h' => by linarith [h'.2]), abs_of_pos (by linarith),
          max_eq_left (by linarith)]
        ring
  | m' + 2 =>
    have e : hatPcs (m' + 2) = [((((m' + 2 : ℕ) : ℚ) - 1) / 20, [((m' + 2 : ℕ) : ℚ) - 1, -20]),
        (((m' + 2 : ℕ) : ℚ) / 20, [-2 * ((m' + 2 : ℕ) : ℚ), 40]),
        ((((m' + 2 : ℕ) : ℚ) + 1) / 20, [((m' + 2 : ℕ) : ℚ) + 1, -20])] := rfl
    rw [e, pf3]
    simp only [hat, show m' + 2 ≠ 0 by omega, if_false, pc, pe_cons, pe_nil]
    push_cast
    set M : ℝ := (m' : ℝ) + 2 with hM
    have hM2 : 2 ≤ M := by rw [hM]; linarith [(Nat.cast_nonneg m' : (0:ℝ) ≤ m')]
    rcases le_or_gt t ((M - 1) / 20) with h1 | h1
    · rw [if_pos ⟨ht.le, h1⟩, if_pos ⟨ht.le, by linarith⟩, if_pos ⟨ht.le, by linarith⟩,
        abs_of_nonpos (by linarith), max_eq_left (by linarith)]
      ring
    · rcases le_or_gt t (M / 20) with h2 | h2
      · rw [if_neg (fun h' => by linarith [h'.2]), if_pos ⟨ht.le, h2⟩, if_pos ⟨ht.le, by linarith⟩,
          abs_of_nonpos (by linarith), max_eq_right (by linarith)]
        ring
      · rcases le_or_gt t ((M + 1) / 20) with h3 | h3
        · rw [if_neg (fun h' => by linarith [h'.2]), if_neg (fun h' => by linarith [h'.2]),
            if_pos ⟨ht.le, h3⟩, abs_of_pos (by linarith), max_eq_right (by linarith)]
          ring
        · rw [if_neg (fun h' => by linarith [h'.2]), if_neg (fun h' => by linarith [h'.2]),
            if_neg (fun h' => by linarith [h'.2]), abs_of_pos (by linarith), max_eq_left (by linarith)]
          ring
theorem hatPcs_ok (m : ℕ) (hm : m ≤ 19) : PcsOK (hatPcs m) ∧ ∀ x ∈ hatPcs m, (x.1 : ℝ) ≤ 1 := by
  match m with
  | 0 => refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> simp [hatPcs] at hx <;> rw [hx] <;> norm_num
  | 1 =>
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> simp [hatPcs] at hx <;> rcases hx with hx | hx <;> rw [hx] <;>
      norm_num
  | m' + 2 =>
    have hm' : (m' : ℝ) ≤ 17 := by exact_mod_cast (show m' ≤ 17 by omega)
    have h0 : (0 : ℝ) ≤ m' := Nat.cast_nonneg m'
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> simp only [hatPcs, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hx <;> rcases hx with hx | hx | hx <;> rw [hx] <;> push_cast <;> linarith
theorem letterOf_hat {i : ℕ} (h1 : 8 ≤ i) (h2 : i < 27) : letterOf i = hatLetter 20 (hm (i - 8)) := by
  unfold letterOf L16
  simp only [Nat.mod_eq_of_lt (show i < 28 by omega)]
  rw [if_neg (by omega), if_pos h2]
theorem ldOf_hat {i : ℕ} (h1 : 8 ≤ i) (h2 : i < 27) : ldOf kq i = LD.J (hatPcs (hm (i - 8))) := by
  unfold ldOf
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]
  rfl
theorem pe_kq (t : ℝ) : pe kq t = ∑ n ∈ Finset.range 26, MJ.kcoef n * t ^ n := by
  simp only [kq, pe_cons, pe_nil, Finset.sum_range_succ, Finset.sum_range_zero, MJ.kcoef]
  push_cast
  ring
theorem q_pf {t : ℝ} (ht : 0 < t) :
    (fun u => if 0 < u then (phiW W16 1 0 0 u).re else 0) t = pf [(1, kq)] t := by
  simp only [if_pos ht, pf_cons, pf_nil, add_zero, pc]
  by_cases h1 : t ≤ 1
  · rw [MJ.phi00_eq ht.le h1, if_pos ⟨ht.le, by exact_mod_cast h1⟩, pe_kq]
  · rw [phiW_eq_zero W16 one_pos 0 0 (by rw [abs_of_pos ht]; exact not_le.mp h1),
      if_neg (fun h => h1 (by exact_mod_cast h.2))]
    simp
theorem letter_okJ (i : ℕ) (hi : i < 28) (hJ : i < 4 ∨ 8 ≤ i) :
    ∃ n, ∃ F : (Fin n → ℝ) → ℝ, (letterOf i).kern = Kern.single n F ∧ LetterOK (ldOf kq i) F := by
  rcases hJ with h | h
  · exact letter_ok i (by omega)
  · by_cases h27 : i < 27
    · have hm19 : hm (i - 8) ≤ 19 := by unfold hm; split_ifs <;> omega
      obtain ⟨hp1, hp2⟩ := hatPcs_ok _ hm19
      have hreg : (hatLetter 20 (hm (i - 8))).Regular := by rw [← letterOf_hat h h27]; exact letterOf_regular i
      refine ⟨1, fun u => hat 20 (hm (i - 8)) (u 0), by rw [letterOf_hat h h27]; rfl, ?_⟩
      rw [ldOf_hat h h27]
      exact letterOK_Jgen _ _ hreg _ hp1 hp2 fun t ht => hat_pf _ ht
    · have hi27 : i = 27 := by omega
      subst hi27
      refine ⟨1, fun u => (fun u => if 0 < u then (phiW W16 1 0 0 u).re else 0) (u 0), rfl, ?_⟩
      exact letterOK_Jgen _ _ (letterOf_regular 27) [(1, kq)]
        (fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; norm_num)
        (fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; norm_num) fun t ht => q_pf ht
theorem ldOf_noJ2 (i : ℕ) : (ldOf kq i).noJ2 := by
  unfold ldOf; split_ifs <;> trivial
theorem single1_mul_single1 (σ1 σ2 : ℝ → ℝ) :
    Kern.single 1 (fun u : Fin 1 → ℝ => σ1 (u 0)) * Kern.single 1 (fun u : Fin 1 → ℝ => σ2 (u 0)) =
      Kern.single 2 (fun u : Fin 2 → ℝ => σ1 (u 0) * σ2 (u 1) + σ1 (u 1) * σ2 (u 0)) := by
  ext r u
  by_cases hr : r = 2
  · subst hr
    rw [single_mul_f]
    simp only [Kern.single, ↓reduceDIte]
    have hU : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by decide
    have h01 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    have h10 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    rw [hU, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have he0 : ∀ (n : ℕ) (h : ({0} : Finset (Fin 2)).card = n) (i : Fin n),
        ({0} : Finset (Fin 2)).orderEmbOfFin h i = 0 := fun _ h i =>
      Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({0} : Finset (Fin 2)) h i)
    have he1 : ∀ (n : ℕ) (h : ({1} : Finset (Fin 2)).card = n) (i : Fin n),
        ({1} : Finset (Fin 2)).orderEmbOfFin h i = 1 := fun _ h i =>
      Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({1} : Finset (Fin 2)) h i)
    simp only [Finset.card_empty, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
      Nat.zero_ne_one, Nat.reduceEqDiff, ↓reduceDIte, zero_mul, zero_add, add_zero, h01, h10,
      he0, he1, Fin.cast_refl, id_eq]
  · rw [conc_single_mul 1 1 _ _ r hr u]
    simp [Kern.single, hr]
theorem letter_okJ2 (a b : ℕ) (ha1 : 8 ≤ a) (ha2 : a < 27) (hb1 : 8 ≤ b) (hb2 : b < 27)
    (hlen : hm (a - 8) + 1 + (hm (b - 8) + 1) ≤ 20) :
    ∃ F : (Fin 2 → ℝ) → ℝ, (letterOf a).kern * (letterOf b).kern = Kern.single 2 F ∧
      LetterOK (ldPair kq a b) F := by
  have hma : hm (a - 8) ≤ 19 := by unfold hm; split_ifs <;> omega
  have hmb : hm (b - 8) ≤ 19 := by unfold hm; split_ifs <;> omega
  obtain ⟨hp1a, hp2a⟩ := hatPcs_ok _ hma
  obtain ⟨hp1b, hp2b⟩ := hatPcs_ok _ hmb
  have hrega : (hatLetter 20 (hm (a - 8))).Regular := by rw [← letterOf_hat ha1 ha2]; exact letterOf_regular a
  have hregb : (hatLetter 20 (hm (b - 8))).Regular := by rw [← letterOf_hat hb1 hb2]; exact letterOf_regular b
  obtain ⟨_, _, hfra, hsuppa⟩ := hrega
  obtain ⟨_, _, hfrb, hsuppb⟩ := hregb
  set σa := hat 20 (hm (a - 8))
  set σb := hat 20 (hm (b - 8))
  have hmσa : Measurable σa := by
    have e : σa = (fun u : Fin 1 → ℝ => σa (u 0)) ∘ (fun (t : ℝ) (_ : Fin 1) => t) := rfl
    rw [e]; exact hfra.meas.comp (measurable_pi_iff.mpr fun _ => measurable_id)
  have hmσb : Measurable σb := by
    have e : σb = (fun u : Fin 1 → ℝ => σb (u 0)) ∘ (fun (t : ℝ) (_ : Fin 1) => t) := rfl
    rw [e]; exact hfrb.meas.comp (measurable_pi_iff.mpr fun _ => measurable_id)
  obtain ⟨Ca, hCa⟩ := hfra.bdd
  obtain ⟨Cb, hCb⟩ := hfrb.bdd
  refine ⟨fun u => σa (u 0) * σb (u 1) + σa (u 1) * σb (u 0), ?_, ?_⟩
  · rw [letterOf_hat ha1 ha2, letterOf_hat hb1 hb2]; exact single1_mul_single1 σa σb
  · have hld : ldPair kq a b = LD.J2 (hatPcs (hm (a - 8))) (hatPcs (hm (b - 8))) := by
      unfold ldPair; rw [ldOf_hat ha1 ha2, ldOf_hat hb1 hb2]
    rw [hld]
    refine ⟨rfl, blockOK_J2 _ _ hp1a hp1b hp2a hp2b σa σb (fun t ht => hat_pf _ ht) (fun t ht => hat_pf _ ht),
      ?_, ?_, ?_⟩
    · exact ((hmσa.comp (measurable_pi_apply 0)).mul (hmσb.comp (measurable_pi_apply 1))).add
        ((hmσa.comp (measurable_pi_apply 1)).mul (hmσb.comp (measurable_pi_apply 0)))
    · refine ⟨2 * (max Ca 0 * max Cb 0), fun u => ?_⟩
      have ha0 := (hCa (fun _ => u 0)).trans (le_max_left Ca 0)
      have ha1' := (hCa (fun _ => u 1)).trans (le_max_left Ca 0)
      have hb0 := (hCb (fun _ => u 0)).trans (le_max_left Cb 0)
      have hb1' := (hCb (fun _ => u 1)).trans (le_max_left Cb 0)
      calc |σa (u 0) * σb (u 1) + σa (u 1) * σb (u 0)|
          ≤ |σa (u 0) * σb (u 1)| + |σa (u 1) * σb (u 0)| := abs_add_le _ _
        _ ≤ max Ca 0 * max Cb 0 + max Ca 0 * max Cb 0 := add_le_add
            (by rw [abs_mul]; exact mul_le_mul ha0 hb1' (abs_nonneg _) (le_max_right Ca 0))
            (by rw [abs_mul]; exact mul_le_mul ha1' hb0 (abs_nonneg _) (le_max_right Ca 0))
        _ = 2 * (max Ca 0 * max Cb 0) := by ring
    · intro u hu
      have hlenR : ((hm (a - 8) : ℝ) + 1) / 20 + ((hm (b - 8) : ℝ) + 1) / 20 ≤ 1 := by
        have h' : ((hm (a - 8) + 1 + (hm (b - 8) + 1) : ℕ) : ℝ) ≤ (20 : ℕ) := by exact_mod_cast hlen
        push_cast at h'; linarith
      have hcase : (σa (u 0) ≠ 0 ∧ σb (u 1) ≠ 0) ∨ (σa (u 1) ≠ 0 ∧ σb (u 0) ≠ 0) := by
        by_contra h
        push_neg at h
        apply hu
        have h1 : σa (u 0) * σb (u 1) = 0 := by
          by_cases ha : σa (u 0) = 0
          · rw [ha, zero_mul]
          · rw [h.1 ha, mul_zero]
        have h2 : σa (u 1) * σb (u 0) = 0 := by
          by_cases ha : σa (u 1) = 0
          · rw [ha, zero_mul]
          · rw [h.2 ha, mul_zero]
        rw [h1, h2, add_zero]
      rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · obtain ⟨ha0, hal⟩ := hsuppa (u 0) h0
        obtain ⟨hb0, hbl⟩ := hsuppb (u 1) h1
        refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
        rw [Fin.sum_univ_two]; linarith
      · obtain ⟨ha0, hal⟩ := hsuppa (u 1) h0
        obtain ⟨hb0, hbl⟩ := hsuppb (u 0) h1
        refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
        rw [Fin.sum_univ_two]; linarith
end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSLettersJ
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
