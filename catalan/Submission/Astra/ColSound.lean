/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColField

set_option autoImplicit false
set_option Elab.async false
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 CapFields CapSourceData ColCert.Moved
open RowCertMoved (movSeq)
open OAI.InternalCatalan

noncomputable def term0 (s : ℝ) := 2 * barrierTrialT (movSeq move0.ws move0.D) s
noncomputable def term1 (s : ℝ) := 2 * barrierTrialT (movSeq move1.ws move1.D) s +
  1/25 * Real.log (1 + 3/4*s)
noncomputable def term2 (s : ℝ) := 2 * barrierTrialT (movSeq move1.ws move1.D) s +
  51/500 * Real.log (1 + 3/4*s)

def Caps (u : UnitD) := MvCapU term0 ((cut0:ℝ)/10^9) u ∧
  MvCapU term1 ((cut1:ℝ)/10^9) u ∧ MvCapU term2 ((cut2:ℝ)/10^9) u

theorem score_real {p : List ℤ} {e L i c : ℤ} {z : ℝ} (hz : |z| ≤ 1) (hl : Box L i z)
    (h : score p e L i * 1000000000 ≤ c * P2 64) :
    (evalZ p z + e) / 2 ^ 64 ≤ (c:ℝ)/10^9 :=
  to_cap_real _ _ _ (score_bound hl hz p e) h

theorem caps_basic {u : UnitD} (hu : UnitV' u) (hb0 : move0.b = bPoly move0.ws)
    (hb1 : move1.b = bPoly move1.ws)
    (h : finMv u move0 move1 cut0 cut1 cut2 = true) : Caps u :=
  ⟨cap0_of_fin u hu _ _ hb0 h, cap1_of_fin u hu _ _ hb1 h, cap2_of_fin u hu _ _ hb1 h⟩

set_option maxHeartbeats 900000 in
theorem caps_pass {u : UnitD} (hu : UnitV' u) (hb0 : move0.b = bPoly move0.ws)
    (hb1 : move1.b = bPoly move1.ws) {L : ℕ} (h : pass u L = true) : Caps u := by
  simp only [pass, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm0,hm1⟩,hg1⟩,hg2⟩,hL⟩,hall⟩ := h
  have aux (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
      (h1 : ((u.M - u.δ : ℤ) : ℝ) / 10 ^ 12 ≤ s) (h2 : s ≤ ((u.M + u.δ : ℤ) : ℝ) / 10 ^ 12) :
      capSource.colField 0 s + term0 s ≤ (cut0:ℝ)/10^9 ∧
      capSource.colField 0 s + term1 s ≤ (cut1:ℝ)/10^9 ∧
      capSource.colField 0 s + term2 s ≤ (cut2:ℝ)/10^9 := by
    obtain ⟨z, hz, h0, h1', rfl⟩ := unit_z (unit_delta_pos hu) hs0 hs1 h1 h2
    obtain ⟨k,hk,hl⟩ := box_cover hL hz
    have hc := hall k hk
    simp only [slice, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hc0,hc1⟩,hc2⟩ := hc
    refine ⟨?_,?_,?_⟩
    · have key := base_sliced u hu move0 hb0 hm0 hz hl h0 h1'
      have fin := score_real hz hl hc0
      unfold term0; unfold newE at key
      push_cast at fin key
      linarith only [key,fin]
    · have key := log_sliced u hu move1 hb1 hm1 hg1 hz hl h0 h1'
      have fin := score_real hz hl hc1
      unfold term1; unfold newE at key
      push_cast at fin key
      linarith only [key,fin]
    · have key := log_sliced u hu move1 hb1 hm1 hg2 hz hl h0 h1'
      have fin := score_real hz hl hc2
      unfold term2; unfold newE at key
      push_cast at fin key
      linarith only [key,fin]
  exact ⟨fun s a b c d => (aux s a b c d).1, fun s a b c d => (aux s a b c d).2.1,
    fun s a b c d => (aux s a b c d).2.2⟩

#print axioms caps_pass
end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
