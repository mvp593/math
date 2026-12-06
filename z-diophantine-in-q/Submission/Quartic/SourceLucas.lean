/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Tactic

namespace Quartic

/-- The smaller-root step of v21's integral Lucas descent. This works in the
quadratic order implicit in the equation, even when its trace `A` is odd. -/
theorem sourceLucas_smaller_root {A t w : ℤ} (hwt : w ≤ t) (hw : 0 < w)
    (h : t ^ 2 - A * t * w + w ^ 2 = 1) :
    let z := A * w - t
    0 ≤ z ∧ z < w ∧ w ^ 2 - A * w * z + z ^ 2 = 1 := by
  dsimp only
  have ht : 0 < t := hw.trans_le hwt
  have hz : t * (A * w - t) = w ^ 2 - 1 := by linear_combination -h
  have hwSq : 1 ≤ w ^ 2 := by
    have hprod := mul_nonneg (show 0 ≤ w - 1 by omega) (show 0 ≤ w + 1 by omega)
    nlinarith only [hprod]
  have hn : 0 ≤ A * w - t :=
    nonneg_of_mul_nonneg_right (hz.symm ▸ sub_nonneg.mpr hwSq) ht
  refine ⟨hn, ?_, ?_⟩
  · by_contra! hg
    have ht1 := mul_le_mul_of_nonneg_left hg ht.le
    have ht2 := mul_le_mul_of_nonneg_right hwt hw.le
    nlinarith only [hz, ht1, ht2]
  · linear_combination h

/-- The integral recurrence attached to `X² - A X + 1`. -/
def sourceLucas (A : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => A * sourceLucas A (n + 1) - sourceLucas A n

/-- A sorted nonnegative solution has consecutive Lucas coordinates. This
substitutes a decreasing integer measure for quadratic-order unit theory. -/
theorem sourceLucas_of_ordered_solution {A t w : ℤ} (hwt : w ≤ t) (hw : 0 ≤ w)
    (h : t ^ 2 - A * t * w + w ^ 2 = 1) :
    ∃ j : ℕ, w = sourceLucas A j ∧ t = sourceLucas A (j + 1) := by
  generalize hk : w.toNat = k
  induction k using Nat.strong_induction_on generalizing t w with
  | ind k ih =>
    by_cases h0 : w = 0
    · have ht : t ^ 2 = 1 := by simpa [h0] using h
      have hfact : (t - 1) * (t + 1) = 0 := by linear_combination ht
      have ht1 : t = 1 := by
        rcases mul_eq_zero.mp hfact with hi | hi <;> omega
      exact ⟨0, h0, ht1⟩
    · let z := A * w - t
      obtain ⟨hz, hzw, hrel⟩ := sourceLucas_smaller_root hwt (lt_of_le_of_ne hw (Ne.symm h0)) h
      have hm : z.toNat < k := by omega
      obtain ⟨j, hj, hj'⟩ := ih z.toNat hm (t := w) (w := z) hzw.le hz hrel rfl
      refine ⟨j + 1, hj', ?_⟩
      change t = A * sourceLucas A (j + 1) - sourceLucas A j
      rw [← hj, ← hj']
      dsimp [z]
      ring

/-- The recurrence commutes with reduction of its trace parameter. -/
theorem sourceLucas_modEq {A B m : ℤ} (h : A ≡ B [ZMOD m]) (j : ℕ) :
    sourceLucas A j ≡ sourceLucas B j [ZMOD m] := by
  induction j using Nat.twoStepInduction with
  | zero => exact Int.ModEq.refl _
  | one => exact Int.ModEq.refl _
  | more n h₀ h₁ => exact (h.mul h₁).sub h₀

theorem sourceLucas_two (j : ℕ) : sourceLucas 2 j = (j : ℤ) := by
  induction j using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ => rw [sourceLucas, h₀, h₁]; push_cast; ring

theorem sourceLucas_neg_two (j : ℕ) :
    sourceLucas (-2) j = -((-1 : ℤ)^j * (j : ℤ)) := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [sourceLucas]
  | one => norm_num [sourceLucas]
  | more n h₀ h₁ => rw [sourceLucas, h₀, h₁]; push_cast; simp only [pow_succ]; ring

theorem sourceLucas_index_dvd_sub_two (A : ℤ) (j : ℕ)
    (h : A-2 ∣ sourceLucas A j) : A-2 ∣ (j : ℤ) := by
  have hA : A ≡ 2 [ZMOD A-2] := Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  have hh := sourceLucas_modEq hA j
  rw [sourceLucas_two] at hh
  exact Int.modEq_zero_iff_dvd.mp (hh.symm.trans (Int.modEq_zero_iff_dvd.mpr h))

theorem sourceLucas_index_dvd_add_two (A : ℤ) (j : ℕ)
    (h : A+2 ∣ sourceLucas A j) : A+2 ∣ (j : ℤ) := by
  have hA : A ≡ -2 [ZMOD A+2] := Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  have hh := sourceLucas_modEq hA j
  rw [sourceLucas_neg_two] at hh
  have hd := Int.modEq_zero_iff_dvd.mp (hh.symm.trans (Int.modEq_zero_iff_dvd.mpr h))
  have he := dvd_mul_of_dvd_right (Int.dvd_neg.mp hd) ((-1 : ℤ)^j)
  rwa [← mul_assoc, ← mul_pow, show (-1 : ℤ) * (-1) = 1 by norm_num, one_pow, one_mul] at he

private theorem sourceLucas_monotone_step {A : ℤ} (hA : 2 ≤ A) (j : ℕ) :
    0 ≤ sourceLucas A j ∧ (A-1) * sourceLucas A j ≤ sourceLucas A (j+1) := by
  induction j with
  | zero => simp [sourceLucas]
  | succ j ih =>
    have hle : sourceLucas A j ≤ sourceLucas A (j+1) :=
      (le_mul_of_one_le_left ih.1 (by omega : 1 ≤ A-1)).trans ih.2
    refine ⟨ih.1.trans hle, ?_⟩
    rw [show j.succ + 1 = j + 2 by omega, sourceLucas]
    linarith only [hle]

theorem sourceLucas_pow_le {A : ℤ} (hA : 2 ≤ A) (k : ℕ) :
    (A-1)^k ≤ sourceLucas A (k+1) := by
  induction k with
  | zero => simp [sourceLucas]
  | succ k ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (by omega)).trans (sourceLucas_monotone_step hA (k+1)).2

/-- A signed Lucas solution with nonzero `b` forces a large second gap.
The descent works for both signs of the trace (and thus both moduli). -/
theorem sourceLucas_signed_growth {a t b : ℤ} (ha : 5 ≤ |a|) (hb : b ≠ 0)
    (he : t^2 - a*(a-2)*t*b + (a-2)^2*b^2 = 1) :
    (|a|-1)^((|a|-4).toNat) ≤ |t| := by
  let A := |a|
  let w := (a-2)*b
  have hA : 5 ≤ A := ha
  have ha2 : a-2 ≠ 0 := by
    intro hh
    have haa : a = 2 := by omega
    norm_num [haa] at ha
  have hw : w ≠ 0 := mul_ne_zero ha2 hb
  have hw' : 0 < |w| := abs_pos.mpr hw
  have hw1 : 1 ≤ |w| := by omega
  have hw2 : 1 ≤ w^2 := by
    rw [← sq_abs]
    nlinarith only [hw1, mul_nonneg (show 0 ≤ |w|-1 by omega) (show 0 ≤ |w|+1 by omega)]
  have h : t^2 - a*t*w + w^2 = 1 := by dsimp only [w]; linear_combination he
  have hmul : 0 ≤ a*t*w := by nlinarith only [h, hw2, sq_nonneg t]
  have habs : A * |t| * |w| = a*t*w := by
    rw [show A * |t| * |w| = |a*t*w| by simp [A, abs_mul], abs_of_nonneg hmul]
  have hpos : |t| ^ 2 - A * |t| * |w| + |w| ^ 2 = 1 := by rw [habs, sq_abs, sq_abs]; exact h
  have hjbound (j : ℕ) (hj : |w| = sourceLucas A j) : A-2 ≤ (j : ℤ) := by
    have hj0 : (j : ℤ) ≠ 0 := by
      intro hz
      have hz' : j = 0 := by exact_mod_cast hz
      simp [hz', sourceLucas, abs_ne_zero.mpr hw] at hj
    have hdvd : a-2 ∣ sourceLucas A j := hj ▸ (dvd_abs _ _).mpr (dvd_mul_right (a-2) b)
    by_cases hp : 0 ≤ a
    · have heq : A = a := abs_of_nonneg hp
      have hd := sourceLucas_index_dvd_sub_two A j (by simpa only [heq] using hdvd)
      have hh := Int.natAbs_le_of_dvd_ne_zero hd hj0
      omega
    · have heq : A = -a := abs_of_neg (lt_of_not_ge hp)
      have hen : A+2 = -(a-2) := by rw [heq]; ring
      have hd := sourceLucas_index_dvd_add_two A j (hen ▸ Int.neg_dvd.mpr hdvd)
      have hh := Int.natAbs_le_of_dvd_ne_zero hd hj0
      omega
  have htbound (k : ℕ) (hk : |t| = sourceLucas A (k+1)) (hAk : (A-4).toNat ≤ k) :
      (A-1)^((A-4).toNat) ≤ |t| := by
    rw [hk]
    exact (pow_le_pow_right₀ (show 1 ≤ A-1 by omega) hAk).trans (sourceLucas_pow_le (by omega) k)
  rcases le_total |w| |t| with hwt | htw
  · obtain ⟨j, hj, ht⟩ := sourceLucas_of_ordered_solution hwt (abs_nonneg _) hpos
    exact htbound j ht (by have := hjbound j hj; omega)
  · obtain ⟨j, ht, hj⟩ := sourceLucas_of_ordered_solution htw (abs_nonneg _)
      (show |w| ^ 2 - A * |w| * |t| + |t| ^ 2 = 1 by linear_combination hpos)
    have hlen := hjbound (j+1) hj
    have hj₀ : 0 < j := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
    exact htbound k ht (by omega)

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
