/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshInverseSolvedLift

namespace AdaptiveTape
open OAI.Computability.NearSquareRoot.KernelPass

/-- Applying the inverse to a spectral repair combines the original spatial
row with the two inverses at degree width. -/
theorem walshSpatialRepair_eq {A h R s : ℕ} (ρ : Fin R → ℚ)
    (p c : Fin R → ℚ) (X : Bank A h R) (U V : Bank A h s)
    (j : Fin R) (u : Addr A h) :
    walshCheckSample (fun b z => c b * walshCheckSample X b z +
      (-p b) * walshMomentLift ρ U b z + walshMomentLift ρ V b z) j u =
      c j * X j u + (-p j) * walshMomentLift ρ ((walshConversionPlan A s).applyAt h U) j u +
        walshMomentLift ρ ((walshConversionPlan A s).applyAt h V) j u := by
  let C : Bank A h R := fun b z => c b * walshCheckSample X b z
  let P : Bank A h R := fun b z => (-p b) * walshMomentLift ρ U b z
  change walshCheckSample (fun b z => (C b z + P b z) + walshMomentLift ρ V b z) j u = _
  rw [walshCheckSample_add (fun b z => C b z + P b z) (walshMomentLift ρ V),
    walshCheckSample_add C P, walshMomentLift_commute_inverse, walshMomentLift_commute_inverse]
  have pull (f : Fin R → ℚ) (Y : Bank A h R) :
      (∑ z, Plan.walshMatrix A h u z * (f j * Y j z)) = f j * walshCheckSample Y j u := by
    rw [walshCheckSample_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hc : walshCheckSample C j u = c j * X j u := by
    rw [walshCheckSample_eq_sum]
    change (∑ z, Plan.walshMatrix A h u z * (c j * walshCheckSample X j z)) = _
    rw [pull c (walshCheckSample X), walshCheckSample_involutive]
  have hp : walshCheckSample P j u = (-p j) * walshCheckSample (walshMomentLift ρ U) j u := by
    rw [walshCheckSample_eq_sum]
    exact pull (fun b => -p b) (walshMomentLift ρ U)
  rw [hc, hp]

/-- Spatial reconstruction using two approximate short inverses retains the
spectral repair accuracy, with both inverse errors charged independently. -/
theorem walshSpatialRepair_error {A h k : ℕ}
    (hk : 1 ≤ k) (hvol : Fintype.card (Addr A h) ≤ 2^(2*k))
    (p c : Fin (walshShiftCount k) → ℚ) (q : ℚ)
    (X : Bank A h (walshShiftCount k)) (U V : Bank A h (walshRepairChecks k))
    (j : Fin (walshShiftCount k)) (u : Addr A h)
    (hp : |p j| ≤ (2:ℚ)^k)
    (hspec : ∀ z, |c j * walshCheckSample X j z +
      (-p j) * walshMomentLift (fun b => (b.val : ℚ)) U j z +
      walshMomentLift (fun b => (b.val : ℚ)) V j z - q * walshCheckSample X j z| ≤
      1 / (2:ℚ)^(55*k))
    (α β : ℂ)
    (hα : ‖α - (walshMomentLift (fun b => (b.val : ℚ))
      ((walshConversionPlan A (walshRepairChecks k)).applyAt h U) j u : ℚ)‖ ≤ 1 / (2:ℝ)^(57*k))
    (hβ : ‖β - (walshMomentLift (fun b => (b.val : ℚ))
      ((walshConversionPlan A (walshRepairChecks k)).applyAt h V) j u : ℚ)‖ ≤ 1 / (2:ℝ)^(57*k)) :
    ‖(c j : ℂ) * (X j u : ℂ) + (-(p j : ℂ)) * α + β - (q * X j u : ℚ)‖ ≤
      1 / (2:ℝ)^(52*k) := by
  let ρ := fun b : Fin (walshShiftCount k) => (b.val : ℚ)
  let Y : Bank A h (walshShiftCount k) := fun b z => c b * walshCheckSample X b z +
    (-p b) * walshMomentLift ρ U b z + walshMomentLift ρ V b z
  let Z : Bank A h (walshShiftCount k) := fun b z => q * X b z
  have hs := walshInverseSample_dyadic k Y Z hvol j u (fun z => by
    rw [walshCheckSample_smul]; exact hspec z)
  rw [show walshCheckSample Y j u = _ from walshSpatialRepair_eq ρ p c X U V j u] at hs
  let a₀ : ℚ := walshMomentLift ρ ((walshConversionPlan A (walshRepairChecks k)).applyAt h U) j u
  let b₀ : ℚ := walshMomentLift ρ ((walshConversionPlan A (walshRepairChecks k)).applyAt h V) j u
  have hs' : ‖(c j : ℂ) * (X j u : ℂ) + (-(p j : ℂ)) * (a₀ : ℂ) + (b₀ : ℂ) - (q * X j u : ℚ)‖ ≤
      1 / (2:ℝ)^(53*k) := by
    have hh : |c j * X j u + (-p j) * a₀ + b₀ - q * X j u| ≤ 1 / (2:ℚ)^(53*k) := hs
    have hc : ((c j * X j u + (-p j) * a₀ + b₀ - q * X j u : ℚ) : ℂ) =
        (c j : ℂ) * (X j u : ℂ) + (-(p j : ℂ)) * (a₀ : ℂ) + (b₀ : ℂ) - (q * X j u : ℚ) := by push_cast; rfl
    rw [← hc, Complex.norm_ratCast]
    have hh' : ((|c j * X j u + (-p j) * a₀ + b₀ - q * X j u| : ℚ) : ℝ) ≤
        ((1 / (2:ℚ)^(53*k) : ℚ) : ℝ) := Rat.cast_le.mpr hh
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_abs] using hh'
  have hp' : ‖(-(p j : ℂ))‖ ≤ (2:ℝ)^k := by
    rw [norm_neg, Complex.norm_ratCast]
    exact_mod_cast hp
  rw [show (c j : ℂ) * (X j u : ℂ) + (-(p j : ℂ)) * α + β - (q * X j u : ℚ) =
    ((c j : ℂ) * (X j u : ℂ) + (-(p j : ℂ)) * (a₀ : ℂ) + (b₀ : ℂ) - (q * X j u : ℚ)) +
       ((-(p j : ℂ)) * (α - (a₀ : ℂ)) + (β - (b₀ : ℂ))) by ring]
  have hcorr : ‖(-(p j : ℂ)) * (α - (a₀ : ℂ)) + (β - (b₀ : ℂ))‖ ≤
      (2:ℝ)^k * (1 / (2:ℝ)^(57*k)) + 1 / (2:ℝ)^(57*k) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add (mul_le_mul hp' hα (norm_nonneg _) (by positivity)) hβ
  refine (norm_add_le _ _).trans ((add_le_add hs' hcorr).trans ?_)
  have hprod : (2:ℝ)^k * (1 / (2:ℝ)^(57*k)) = 1 / (2:ℝ)^(56*k) := by
      rw [show 57*k = k+56*k by omega, pow_add]; field_simp
  rw [hprod]
  have h1 : 1 / (2:ℝ)^(56*k) + 1 / (2:ℝ)^(57*k) ≤ 1 / (2:ℝ)^(53*k) := by
      have hh : ∀ n : ℕ, 53*k+1 ≤ n → 1 / (2:ℝ)^n ≤ 1 / (2:ℝ)^(53*k+1) := fun n hn =>
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
      calc
        _ ≤ 1 / (2:ℝ)^(53*k+1) + 1 / (2:ℝ)^(53*k+1) := add_le_add (hh _ (by omega)) (hh _ (by omega))
        _ = _ := by rw [pow_succ]; ring
  calc
    _ ≤ 1 / (2:ℝ)^(53*k) + 1 / (2:ℝ)^(53*k) := add_le_add_right h1 _
    _ = 2 / (2:ℝ)^(53*k) := by ring
    _ ≤ (2:ℝ)^k / (2:ℝ)^(53*k) := div_le_div_of_nonneg_right
      (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) (by positivity)
    _ = _ := by rw [show 53*k = k + 52*k by omega, pow_add]; field_simp

#print axioms walshSpatialRepair_error
#print axioms walshSpatialRepair_eq
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
