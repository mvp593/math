/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankPower

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
noncomputable section
set_option maxHeartbeats 320000

/-- A bound relative to one input scale, counting spatial and batch factors separately. -/
structure Major (k : ℕ) (R z x : ℝ) (r l : ℕ) : Prop where
  spatial : 1 ≤ R
  base : 0 ≤ z
  nn : 0 ≤ x
  le : x ≤ R^r * reserve k ^ l * z

namespace Major
variable {k r l s m : ℕ} {R z x y c : ℝ}

theorem start (k : ℕ) (hr : 1 ≤ R) (hx : 0 ≤ x) (h : x ≤ z) : Major k R z x 0 0 :=
  ⟨hr,hx.trans h,hx,by simpa using h⟩

theorem grow (a : Major k R z x r l) (hr : r ≤ s) (hl : l ≤ m) : Major k R z x s m := by
  have h := a.spatial
  have b := two_reserve k
  refine ⟨h,a.base,a.nn,a.le.trans (mul_le_mul_of_nonneg_right ?_ a.base)⟩
  exact mul_le_mul (pow_le_pow_right₀ h hr) (pow_le_pow_right₀ (by linarith) hl)
    (by positivity) (by positivity)

theorem smaller (a : Major k R z x r l) (hy : 0 ≤ y) (h : y ≤ x) : Major k R z y r l :=
  ⟨a.spatial,a.base,hy,h.trans a.le⟩

theorem batch (a : Major k R z x r l) (hc : 0 ≤ c) (h : c ≤ reserve k) :
    Major k R z (c*x) r (l+1) := by
  have b := two_reserve k
  refine ⟨a.spatial,a.base,mul_nonneg hc a.nn,(mul_le_mul h a.le a.nn (by positivity)).trans ?_⟩
  rw [pow_succ]; exact (by ac_rfl : reserve k * (R^r * reserve k^l * z) = _).le

theorem twice (a : Major k R z x r l) : Major k R z (2*x) r (l+1) :=
  a.batch (by norm_num) (two_reserve k)

theorem space (a : Major k R z x r l) : Major k R z (R*x) (r+1) l := by
  have h := a.spatial
  refine ⟨h,a.base,mul_nonneg (by positivity) a.nn,(mul_le_mul_of_nonneg_left a.le (by positivity)).trans ?_⟩
  simp only [pow_succ',mul_assoc,le_refl]

theorem plus (a : Major k R z x r l) (b : Major k R z y s m) :
    Major k R z (x+y) (max r s) (max l m + 1) := by
  have u := a.grow (le_max_left r s) (le_max_left l m)
  have v := b.grow (le_max_right r s) (le_max_right l m)
  exact (Major.twice (x := R^(max r s) * reserve k^(max l m) * z)
    (r := max r s) (l := max l m) (k := k) (z := z) (R := R)
    ⟨a.spatial,a.base,u.nn.trans u.le,le_rfl⟩).smaller (add_nonneg a.nn b.nn)
      (by rw [two_mul]; exact add_le_add u.le v.le)

#print axioms plus
#print axioms space
#print axioms batch
end Major
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
