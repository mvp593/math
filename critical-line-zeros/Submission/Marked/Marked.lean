/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.MarkedSound
attribute [-instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 4000000
section Src_Distinct67_MarkedPF_MomDetSound
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.MarkedPF.Raw
theorem wordsA : ∀ i < 191, isJ (word i) = false →
    i < 45 ∧ ((word i).length = 1 ∨ (word i).length = 2) ∧ ∀ l ∈ word i, l < 8 := by
  decide +kernel
theorem lVal_eq (t i : ℕ) : lVal t i = ((MD.lQ t i : ℚ) : ℝ) := by
  unfold lVal ev MD.lQ
  push_cast
  ring
theorem detA_slice : DetSliceStd fun a => isJ a = false := by
  intro t ht i hi hA
  obtain ⟨hi45, hlen, hlt⟩ := wordsA i hi hA
  rw [lVal_eq, ← MD.detA_check ht hi45]
  show _ = Delta (tap t) (1 / 2) 1 (wkern (rawW.getD i []))
  have hlt' : ∀ l ∈ rawW.getD i [], l < 8 := hlt
  have hlen' : (rawW.getD i []).length = 1 ∨ (rawW.getD i []).length = 2 := hlen
  generalize rawW.getD i [] = w at hlt' hlen' ⊢
  match w, hlen', hlt' with
  | [a], _, hl =>
    obtain ⟨n, F, hk, hok⟩ := MD.letter_ok a (hl a (List.mem_singleton_self a))
    rw [wkern_cons, wkern_nil, hk, MD.one_eq_single, MD.delta_eq_detQ hok MD.letterOK_E trivial]
    rfl
  | [a, b], _, hl =>
    obtain ⟨n1, F1, hk1, hok1⟩ := MD.letter_ok a (hl a (by simp))
    obtain ⟨n2, F2, hk2, hok2⟩ := MD.letter_ok b (hl b (by simp))
    rw [wkern_cons, wkern_cons, wkern_nil, Kern.mul_one', hk1, hk2, MD.delta_eq_detQ hok1 hok2 (MD.ldOf_noJ2 b)]
    rfl
def isJ3ok (w : List ℕ) : Bool :=
  match w with
  | [a, b, _] => decide (8 ≤ a ∧ a < 27 ∧ 8 ≤ b ∧ b < 27 ∧ B16.hm (a - 8) + 1 + (B16.hm (b - 8) + 1) ≤ 20)
  | _ => decide (w.length ≤ 2)
theorem wordsJ : ∀ i < 191, isJ (word i) = true →
    isJ3ok (word i) = true ∧ ∀ l ∈ word i, l < 28 ∧ (l < 4 ∨ 8 ≤ l) := by
  decide +kernel
theorem detJ_slice : DetSliceStd fun a => isJ a = true := by
  intro t ht i hi hJ
  obtain ⟨h3, hlt⟩ := wordsJ i hi hJ
  rw [lVal_eq, ← MD.det_check ht hi]
  show _ = Delta (tap t) (1 / 2) 1 (wkern (rawW.getD i []))
  have hlt' : ∀ l ∈ rawW.getD i [], l < 28 ∧ (l < 4 ∨ 8 ≤ l) := hlt
  have h3' : isJ3ok (rawW.getD i []) = true := h3
  generalize rawW.getD i [] = w at hlt' h3' ⊢
  match w, h3', hlt' with
  | [], _, _ =>
    rw [wkern_nil, ← Kern.mul_one' 1, MD.one_eq_single, MD.delta_eq_detQ MD.letterOK_E MD.letterOK_E trivial]
    rfl
  | [a], _, hl =>
    obtain ⟨ha1, ha2⟩ := hl a (List.mem_singleton_self a)
    obtain ⟨n, F, hk, hok⟩ := MD.letter_okJ a ha1 ha2
    rw [wkern_cons, wkern_nil, hk, MD.one_eq_single, MD.delta_eq_detQ hok MD.letterOK_E trivial]
    rfl
  | [a, b], _, hl =>
    obtain ⟨ha1, ha2⟩ := hl a (by simp)
    obtain ⟨hb1, hb2⟩ := hl b (by simp)
    obtain ⟨n1, F1, hk1, hok1⟩ := MD.letter_okJ a ha1 ha2
    obtain ⟨n2, F2, hk2, hok2⟩ := MD.letter_okJ b hb1 hb2
    rw [wkern_cons, wkern_cons, wkern_nil, Kern.mul_one', hk1, hk2, MD.delta_eq_detQ hok1 hok2 (MD.ldOf_noJ2 b)]
    rfl
  | [a, b, c], hok3, hl =>
    simp only [isJ3ok, decide_eq_true_eq] at hok3
    obtain ⟨ha1, ha2, hb1, hb2, hlen⟩ := hok3
    obtain ⟨hc1, hc2⟩ := hl c (by simp)
    obtain ⟨F12, hk12, hok12⟩ := MD.letter_okJ2 a b ha1 ha2 hb1 hb2 hlen
    obtain ⟨n3, F3, hk3, hok3'⟩ := MD.letter_okJ c hc1 hc2
    rw [wkern_cons, wkern_cons, wkern_cons, wkern_nil, Kern.mul_one', ← mul_assoc, hk12, hk3,
      MD.delta_eq_detQ hok12 hok3' (MD.ldOf_noJ2 c)]
    rfl
  | _ :: _ :: _ :: _ :: _, h, _ => simp [isJ3ok] at h
private def mkSpec (k : ℕ) : ℕ × ℕ :=
  MarkedGram.markedSpecs9.getD k (0, 0)
private def isPureJFast (w : List ℕ) : Bool :=
  w.all fun x => (Distinct67.MarkedPF.MarkedMixed.jFastOf x).isSome
private noncomputable def chkMkEntry (k j c i : ℕ) : Bool :=
  let w := rawW.getD i []
  let q := Distinct67.MarkedPF.MarkedMixed.detGWFast MD.kq w j c
  let e := (lTab.getD (6 + k) []).getD i (0, 0)
  decide (q.num * (lDen : ℤ) = e.1 * ((2 ^ e.2 : ℕ) : ℤ) * (q.den : ℤ))
private noncomputable def chkMkSlice (onlyJ : Bool) (k j c : ℕ) : Bool :=
  (List.range 191).all fun i =>
    if isPureJFast (rawW.getD i []) == onlyJ then chkMkEntry k j c i else true
private theorem rawW_mk_meta :
    (∀ i < 191, (rawW.getD i []).length ≤ 2 ∧ ∀ l ∈ rawW.getD i [], l < 28) ∧ 0 < lDen := by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem chkMk_0J : chkMkSlice true 0 1 2 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem chkMk_0O : chkMkSlice false 0 1 2 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem chkMk_1J : chkMkSlice true 1 1 3 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem chkMk_1O : chkMkSlice false 1 1 3 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem chkMk_2J : chkMkSlice true 2 1 4 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem chkMk_2O : chkMkSlice false 2 1 4 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem chkMk_3J : chkMkSlice true 3 2 2 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem chkMk_3O : chkMkSlice false 3 2 2 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem chkMk_4J : chkMkSlice true 4 2 3 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem chkMk_4O : chkMkSlice false 4 2 3 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem chkMk_5J : chkMkSlice true 5 2 4 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem chkMk_5O : chkMkSlice false 5 2 4 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem chkMk_6J : chkMkSlice true 6 3 2 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem chkMk_6O : chkMkSlice false 6 3 2 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem chkMk_7J : chkMkSlice true 7 3 3 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem chkMk_7O : chkMkSlice false 7 3 3 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem chkMk_8J : chkMkSlice true 8 3 4 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem chkMk_8O : chkMkSlice false 8 3 4 = true := by decide +kernel
private theorem chkMkEntry_of_slices {k j c i : ℕ} (hi : i < 191)
    (hJ : chkMkSlice true k j c = true) (hO : chkMkSlice false k j c = true) :
    chkMkEntry k j c i = true := by
  have h1 := List.all_eq_true.mp hJ i (List.mem_range.mpr hi)
  have h2 := List.all_eq_true.mp hO i (List.mem_range.mpr hi)
  cases hb : isPureJFast (rawW.getD i [])
  · rw [hb] at h2; simpa using h2
  · rw [hb] at h1; simpa using h1
private theorem chkMkEntry_all (k : ℕ) (hk : k < 9) (i : ℕ) (hi : i < 191) :
    chkMkEntry k (mkSpec k).1 (mkSpec k).2 i = true ∧ 1 ≤ (mkSpec k).1 := by
  interval_cases k
  · exact ⟨chkMkEntry_of_slices hi chkMk_0J chkMk_0O, by decide⟩
  · exact ⟨chkMkEntry_of_slices hi chkMk_1J chkMk_1O, by decide⟩
  · exact ⟨chkMkEntry_of_slices hi chkMk_2J chkMk_2O, by decide⟩
  · exact ⟨chkMkEntry_of_slices hi chkMk_3J chkMk_3O, by decide⟩
  · exact ⟨chkMkEntry_of_slices hi chkMk_4J chkMk_4O, by decide⟩
  · exact ⟨chkMkEntry_of_slices hi chkMk_5J chkMk_5O, by decide⟩
  · exact ⟨chkMkEntry_of_slices hi chkMk_6J chkMk_6O, by decide⟩
  · exact ⟨chkMkEntry_of_slices hi chkMk_7J chkMk_7O, by decide⟩
  · exact ⟨chkMkEntry_of_slices hi chkMk_8J chkMk_8O, by decide⟩
private theorem basis15Spec_mk_eq (k : ℕ) (hk : k < 9) :
    MarkedGram.basis15Spec ⟨6 + k, by omega⟩ = .mk1 (mkSpec k).1 (mkSpec k).2 := by
  interval_cases k <;> rfl
theorem detMarked_slice : DetSliceMk := by
  intro k hk i hi
  obtain ⟨hchk, hjpos⟩ := chkMkEntry_all k hk i hi
  obtain ⟨hwlen, hwlt⟩ := rawW_mk_meta.1 i hi
  have hlDen : (0 : ℝ) < lDen := by exact_mod_cast rawW_mk_meta.2
  rw [basis15Spec_mk_eq k hk]
  change lVal (6 + k) i = MarkedMixed.DeltaG (MarkedMixed.monoTapPoly (mkSpec k).1 (1 / 2))
    (Polynomial.X ^ (mkSpec k).2) (1 / 2) 1 (wkern (rawW.getD i []))
  rw [MarkedMixed.deltaG_mono_eq_detGWFast (rawW.getD i []) hwlen hwlt (mkSpec k).1 (mkSpec k).2 hjpos]
  unfold chkMkEntry at hchk
  have hEqZ : (Distinct67.MarkedPF.MarkedMixed.detGWFast MD.kq (rawW.getD i []) (mkSpec k).1 (mkSpec k).2).num * (lDen : ℤ) =
      ((lTab.getD (6 + k) []).getD i (0, 0)).1 * ((2 ^ ((lTab.getD (6 + k) []).getD i (0, 0)).2 : ℕ) : ℤ) *
        ((Distinct67.MarkedPF.MarkedMixed.detGWFast MD.kq (rawW.getD i []) (mkSpec k).1 (mkSpec k).2).den : ℤ) :=
    of_decide_eq_true hchk
  set q : ℚ := Distinct67.MarkedPF.MarkedMixed.detGWFast MD.kq (rawW.getD i []) (mkSpec k).1 (mkSpec k).2
  have hqden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hEqR : (q.num : ℝ) * (lDen : ℝ) =
      (((lTab.getD (6 + k) []).getD i (0, 0)).1 : ℝ) * (2 : ℝ) ^ ((lTab.getD (6 + k) []).getD i (0, 0)).2 * (q.den : ℝ) := by
    exact_mod_cast hEqZ
  unfold lVal ev
  rw [Rat.cast_def, div_eq_div_iff hlDen.ne' hqden.ne']
  linarith
end Distinct67.MarkedPF.Raw
end Src_Distinct67_MarkedPF_MomDetSound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
