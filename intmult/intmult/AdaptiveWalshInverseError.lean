/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshLiveSpectralRepair

namespace AdaptiveTape
open OAI.Computability.NearSquareRoot.KernelPass

private theorem pairEntry_abs_le_one (x y : Fin 2 → ZMod 2) : |pairEntry x y| ≤ 1 := by
  unfold pairEntry
  split <;> norm_num

/-- No inverse Walsh coefficient has magnitude above one. -/
theorem walshInverseEntry_abs_le_one {A h : ℕ} (u v : Addr A h) :
    |Plan.walshMatrix A h u v| ≤ 1 := by
  rw [walshMatrix_eq_prod, Finset.abs_prod]
  apply Finset.prod_le_one₀
  · intro t _
    exact abs_nonneg _
  · intro t _
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun c _ => abs_nonneg _) (fun c _ => pairEntry_abs_le_one _ _)

/-- Exact inverse conversion loses at most the address cardinality in the
pointwise error budget. The comparison is with the original spatial bank. -/
theorem walshInverseSample_error {A h n : ℕ} (Y X : Bank A h n)
    (j : Fin n) (u : Addr A h) {ε : ℚ}
    (herr : ∀ v, |Y j v - walshCheckSample X j v| ≤ ε) :
    |walshCheckSample Y j u - X j u| ≤ (Fintype.card (Addr A h) : ℚ) * ε := by
  have he : walshCheckSample (walshCheckSample X) j u = X j u := by
    rw [walshCheckSample_involutive]
  rw [← he, walshCheckSample_eq_sum, walshCheckSample_eq_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v, |Plan.walshMatrix A h u v * Y j v -
      Plan.walshMatrix A h u v * walshCheckSample X j v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Addr A h, ε := by
      apply Finset.sum_le_sum
      intro v _
      rw [← mul_sub, abs_mul]
      exact (mul_le_mul (walshInverseEntry_abs_le_one u v) (herr v)
        (abs_nonneg _) (by norm_num : (0:ℚ) ≤ 1)).trans_eq (one_mul _)
    _ = _ := by simp [nsmul_eq_mul]

/-- Spatial error after the exact inverse at a bank of the permitted volume. -/
theorem walshInverseSample_dyadic {A h n : ℕ} (k : ℕ) (Y X : Bank A h n)
    (hvol : Fintype.card (Addr A h) ≤ 2^(2*k)) (j : Fin n) (u : Addr A h)
    (herr : ∀ v, |Y j v - walshCheckSample X j v| ≤ 1 / (2:ℚ)^(55*k)) :
    |walshCheckSample Y j u - X j u| ≤ 1 / (2:ℚ)^(53*k) := by
  have hc : (Fintype.card (Addr A h) : ℚ) ≤ (2:ℚ)^(2*k) := by exact_mod_cast hvol
  calc
    _ ≤ (Fintype.card (Addr A h) : ℚ) * (1 / (2:ℚ)^(55*k)) := walshInverseSample_error Y X j u herr
    _ ≤ (2:ℚ)^(2*k) * (1 / (2:ℚ)^(55*k)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [show 55*k = 2*k + 53*k by omega, pow_add]; field_simp

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open private querySign from AdaptiveWalshHermite

/-- The active frequency address count is covered by the existing node
volume hypothesis, without any additional bound on the bank. -/
theorem walshInverseAddress_le_count (a : ℕ) (s : Shape) (hl : 0 < s.level) :
    Fintype.card (NodeAddress a s) ≤ count (a+1) s := by
  have hc : Fintype.card (NodeAddress a s) ≤ axisSize a s := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      (KernelScaleLayout.rank (a := a) (h := (a+1)^(s.level-1)))
      (fun x y h => by rw [← KernelScaleLayout.address_rank x, ← KernelScaleLayout.address_rank y, h])
  rw [count, inner_eq a s hl]
  exact hc.trans ((Nat.le_mul_of_pos_right _ s.suff_pos).trans
    (Nat.le_mul_of_pos_left _ s.pref_pos))

/-- Exact inverse of a repaired spectrum is close to the signed original
stored component at every address in the production node. -/
theorem walshLiveInverse_error {a k : ℕ} {s : Shape} (part : Bool)
    (hl : 0 < s.level) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (g : ℕ) (t : Fin s.suff)
    (Y : Bank (a+1) ((a+1)^(s.level-1)) (walshShiftCount k))
    (j : Fin (walshShiftCount k)) (u : NodeAddress a s)
    (herr : ∀ v, |Y j v - (querySign sign : ℚ) * walshLiveSpectrum part width x g t v j| ≤
      1 / (2:ℚ)^(55*k)) :
    |walshCheckSample Y j u - (querySign sign : ℚ) *
      (if part then walshOrdinalBankRe width x g t j u else walshOrdinalBankIm width x g t j u)| ≤
      1 / (2:ℚ)^(53*k) := by
  let X₀ := if part then walshOrdinalBankRe (a := a) width x g t else walshOrdinalBankIm (a := a) width x g t
  let q : ℚ := querySign sign
  let X : Bank (a+1) ((a+1)^(s.level-1)) (walshShiftCount k) := fun b v => q * X₀ b v
  have hlin (v : NodeAddress a s) : walshCheckSample X j v = q * walshLiveSpectrum part width x g t v j := by
    have hs : walshLiveSpectrum part width x g t v j = walshCheckSample X₀ j v := by
      cases part <;> rfl
    rw [hs, walshCheckSample_eq_sum, walshCheckSample_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    change _ * (q * X₀ j b) = q * (_ * X₀ j b)
    ring
  have h := walshInverseSample_dyadic k Y X ((walshInverseAddress_le_count a s hl).trans hvol) j u
    (fun v => by rw [hlin]; exact herr v)
  cases part <;> exact h

#print axioms walshLiveInverse_error
#print axioms walshInverseSample_dyadic
#print axioms walshInverseEntry_abs_le_one
#print axioms walshInverseSample_error
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
