/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part63c
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomDetSound
namespace Distinct67.WPF.Raw
theorem wordsA : ∀ i < 259, isJ (word i) = false →
    i < 45 ∧ ((word i).length = 1 ∨ (word i).length = 2) ∧ ∀ l ∈ word i, l < 8 := by
  decide +kernel
theorem lVal_eq (t i : ℕ) : lVal t i = ((MD.lQ t i : ℚ) : ℝ) := by
  unfold lVal ev MD.lQ
  push_cast
  ring
theorem detA_slice : DetSlice fun a => isJ a = false := by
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
theorem wordsJ : ∀ i < 259, isJ (word i) = true →
    isJ3ok (word i) = true ∧ ∀ l ∈ word i, l < 28 ∧ (l < 4 ∨ 8 ≤ l) := by
  decide +kernel
theorem detJ_slice : DetSlice fun a => isJ a = true := by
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
end Distinct67.WPF.Raw
end Src_Distinct67_WPF_MomDetSound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
