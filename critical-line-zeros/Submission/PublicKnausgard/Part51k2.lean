/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51k1
section Src_Distinct67_WPD_LongDev_SmallCond
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith
namespace LongDev
set_option maxHeartbeats 800000 in
theorem scu_hF_aux {θ' θ₁ h c : ℝ} {R' R : ℕ} {H : ℝ → ℝ} {M : ℝ} {a : ℝ → ℕ → ℝ}
    {T L S : ℝ} {N Z : ℕ} {vv : ℕ → ℝ} {Wt : ℕ → ℝ → ℝ} {g r q : ℕ} {ψ : DirichletCharacter ℂ q}
    (hT0 : 0 < T) (hT1 : 1 < T) (hL0 : 0 < L) (hS : 0 < S) (hS₂ : S ≤ T ^ 2)
    (hNdef : N = ⌊T⌋₊) (hNT : (N : ℝ) ≤ T) (hThT : T ^ h ≤ T) (hgT : (g:ℝ) ≤ T)
    (hcT : CondN h R M T (a T)) (hvdef : vv = fun n : ℕ => if T ^ θ₁ < (n : ℝ) then a T n else 0) (d Dm : ℕ) (hd1 : 1 ≤ d) :
    ∀ m ∉ Finset.Icc 1 N, rd vv d Dm m = 0 := by
  subst hvdef
  subst hNdef
  intro m hm
  unfold rd
  split_ifs with hcop
  · simp only []
    split_ifs with hlow
    · by_contra hne
      obtain ⟨hn1, hnT, -⟩ := hcT.supp _ hne
      apply hm
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, mul_zero] at hn1; omega
        · exact h0
      · have : ((m:ℕ):ℝ) ≤ ((d*m:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left m hd1
        exact Nat.le_floor (this.trans (hnT.trans hThT))
    · rfl
  · rfl
end LongDev
end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SmallCond
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
