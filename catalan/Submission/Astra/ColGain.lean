/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColGrid
import Submission.Astra.ColBox

set_option autoImplicit false
set_option Elab.async false
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0

theorem endY_bound (n T : ℤ) (δ : ℕ) {L i : ℤ} (hl : -L ≤ i) (hu : i ≤ L) :
    |endY n T δ L i| ≤ 256 * (L * innB T δ) := by
  have hL : 0 ≤ L := by omega
  have hi : |i| ≤ L := abs_le.mpr ⟨hl,hu⟩
  have hs : |side n| = 1 := by unfold side; split_ifs <;> norm_num
  unfold endY innB
  rw [abs_mul, abs_mul, hs, one_mul,abs_of_pos (by norm_num : (0:ℤ) < 256)]
  have ht := abs_sub (T * L) (i*(δ:ℤ))
  rw [abs_mul, abs_mul,abs_of_nonneg hL,Nat.abs_cast] at ht
  linarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℤ) δ)]

set_option maxHeartbeats 500000 in
theorem gain_up (n T : ℤ) (δ : ℕ) {L i : ℤ} {z : ℝ} (h : Box L i z) (hp : 0 < innB T δ) :
    let y : ℝ := side n * (((T:ℝ)-δ*z) / innB T δ)
    y * Real.log y ≤ gain n T δ L i / (1000000:ℝ) := by
  intro y
  let x := endY n T δ L i
  let w := endY n T δ L (i+2)
  let D := L * innB T δ
  have hd : 0 < D := mul_pos h.pos hp
  have hdr : (0:ℝ) < D := by exact_mod_cast hd
  have hb : (0:ℝ) < innB T δ := by exact_mod_cast hp
  have hx : |x| ≤ 256 * D := endY_bound n T δ h.left (by linarith [h.right])
  have hw : |w| ≤ 256 * D := endY_bound n T δ (by linarith [h.left]) h.right
  have ha : -256 ≤ min x w / D := by
    rw [Int.le_ediv_iff_mul_le hd]; apply le_min <;> linarith [(abs_le.mp hx).1,(abs_le.mp hw).1]
  have hb' : -(-max x w / D) ≤ 256 := by
    rw [neg_le, Int.le_ediv_iff_mul_le hd,le_neg]; apply max_le <;> linarith [(abs_le.mp hx).2,(abs_le.mp hw).2]
  have hy : ((min x w:ℤ):ℝ) ≤ 256*y*D ∧ 256*y*D ≤ ((max x w:ℤ):ℝ) := by
    have he : 256*y*D = (side n:ℝ)*((T:ℝ)*L-((L:ℝ)*z)*δ)*256 := by
      unfold y D; push_cast; field_simp
    rw [he]; unfold x w endY; push_cast
    have h1 := mul_le_mul_of_nonneg_right h.lo (Nat.cast_nonneg (α := ℝ) δ)
    have h2 := mul_le_mul_of_nonneg_right h.hi (Nat.cast_nonneg (α := ℝ) δ)
    unfold side; split_ifs <;> push_cast
    · exact ⟨(min_le_right _ _).trans (by linarith), le_max_of_le_left (by linarith)⟩
    · exact ⟨(min_le_left _ _).trans (by linarith), le_max_of_le_right (by linarith)⟩
  refine peak_up ha hb' ?_ ?_
  · apply le_of_mul_le_mul_right _ hdr
    linarith only [(int_lower _ hd).trans hy.1]
  · apply le_of_mul_le_mul_right _ hdr
    linarith only [hy.2.trans (int_upper _ hd)]

#print axioms gain_up
end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
