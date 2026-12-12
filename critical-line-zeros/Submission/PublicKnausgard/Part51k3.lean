/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51k2
section Src_Distinct67_WPD_LongDev_SmallCond
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith
namespace LongDev
set_option maxHeartbeats 800000 in
theorem scu_hsplit_aux {θ' θ₁ h c : ℝ} {R' R : ℕ} {H : ℝ → ℝ} (hH : Adm H) {M : ℝ} {a : ℝ → ℕ → ℝ}
    {T L S : ℝ} {N Z : ℕ} {vv : ℕ → ℝ} {Wt : ℕ → ℝ → ℝ} {g r q : ℕ} {ψ : DirichletCharacter ℂ q}
    (hLdef : L = Real.log T) (hT1 : 1 < T) (hS : 0 < S) (hL0 : 0 < L) (hN : T ^ h ≤ (N : ℝ)) (hcT : CondN h R M T (a T)) (hvdef : vv = fun n : ℕ => if T ^ θ₁ < (n : ℝ) then a T n else 0)
    (hWt : ∀ m, 1 ≤ m → (∀ t, 0 ≤ t → |Wt m t| ≤ M) ∧
      eVariationOn (Wt m) (Set.Ici 0) ≤ ENNReal.ofReal M ∧
      ∀ p, p.Prime → ¬ p ∣ m → a T (p * m) = un T p * Wt m (un T p))
    (d Dm : ℕ) (hd1 : 1 ≤ d) :
    ∀ j : ℕ, (rd BHB.MT.kap2 (g / d) r j : ℂ) * ψ (j : ZMod q) *
        ∑ m ∈ Finset.Icc 1 N, (rd (fun n : ℕ => if T ^ θ₁ < (n : ℝ) then a T n else 0) d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
        ∑ m₀ ∈ Finset.Icc 1 N, ((if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) * (1 / L : ℂ)) *
          SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
            (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j +
        (rd BHB.MT.kap2 (g / d) r j : ℂ) * ψ (j : ZMod q) *
          ∑ m ∈ (Finset.Icc 1 N).filter (fun m => SCU.Qset d Z m = ∅), (rd (fun n : ℕ => if T ^ θ₁ < (n : ℝ) then a T n else 0) d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) := by
  classical
  subst hvdef
  subst hLdef
  have hψmul : ∀ x y : ℕ, ψ ((x * y : ℕ) : ZMod q) = ψ (x : ZMod q) * ψ (y : ZMod q) := by
    intro x y; rw [Nat.cast_mul, map_mul]
  intro j
  have hs := SCU.split_sum (θ₁ := θ₁) hcT hT1 d Dm Z N hd1 hN Wt (fun m hm => (hWt m hm).2.2)
      (fun m => ψ (m : ZMod q)) hψmul (fun m => (H (1 / S * j * m) : ℂ))
  beta_reduce at hs
  have hs' : ∑ m ∈ Finset.Icc 1 N, (rd (fun n : ℕ => if T ^ θ₁ < (n : ℝ) then a T n else 0) d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
        ∑ m₀ ∈ Finset.Icc 1 N, (if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) *
          ∑ p ∈ SCU.prange T θ₁ h d Dm Z m₀, ((un T p * Wt (d * m₀) (un T p) : ℝ) : ℂ) *
            ψ (p : ZMod q) * (H (1 / S * j * ((m₀ * p : ℕ) : ℝ)) : ℂ) +
        ∑ m ∈ (Finset.Icc 1 N).filter (fun m => SCU.Qset d Z m = ∅), (rd (fun n : ℕ => if T ^ θ₁ < (n : ℝ) then a T n else 0) d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) := hs
  rw [hs', mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m₀ hm₀ => ?_
  rw [SCU.prange_sum_eq hT1 hS ψ H (Wt (d * m₀)) d Dm Z m₀ j (Finset.mem_Icc.mp hm₀).1]
  unfold SCU.blk
  ring
end LongDev
end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SmallCond
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
