/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSpatialLive

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private querySign from AdaptiveWalshHermite
open private asRecord from AdaptiveWalshMomentPacket

/-- Rejoin the two separately solved components. Each inverse is permitted
complex rounding error, so the combination retains the full complex norm. -/
noncomputable def walshSpatialComponent {a W k : ℕ} {s : Shape} (part : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) (j : Fin (walshShiftCount k)) : ℂ :=
  let p := generatedWalshRepairPredictorValue k sign j
  let X := if part then walshOrdinalBankRe width x g t j z else walshOrdinalBankIm width x g t j z
  let lift (second : Bool) := ∑ i : Fin (walshRepairChecks k), (j.val : ℂ)^i.val *
    ((2:ℂ)^(9*k) * meaningRow (fractionBits k)
      (walshInverseSolvedDegree part second hw parent width x sign i) (rowPos a s g z t))
  ((p - (2:ℚ)⁻¹ * (p^3-p) : ℚ) : ℂ) * (X : ℂ) + (-(p : ℂ)) * lift false + lift true

/-- The assembled complex spatial reconstruction retains `2^(-51k)` error
relative to the signed original stored record. -/
theorem walshComplexSpatial_accuracy {a W k : ℕ}
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ)^(16*k))
    (g : ℕ) (hg : g < groups W s) (t : Fin s.suff) (z : NodeAddress a s)
    (j : Fin (walshShiftCount k)) :
    ‖walshSpatialComponent true hw parent width x sign g t z j +
      Complex.I * walshSpatialComponent false hw parent width x sign g t z j -
      (querySign sign : ℂ) * value k (asRecord width (x j (rowPos a s g z t)))‖ ≤ 1 / (2:ℝ)^(51*k) := by
  let re := walshSpatialComponent true hw parent width x sign g t z j
  let im := walshSpatialComponent false hw parent width x sign g t z j
  let R := walshOrdinalBankRe width x g t j z
  let I := walshOrdinalBankIm width x g t j z
  let q : ℚ := querySign sign
  have hr : ‖re - (q * R : ℚ)‖ ≤ 1 / (2:ℝ)^(52*k) :=
    walshLiveSpatial_accuracy true hw parent hacc hpos hd hdepth hvol width x sign hx hsrc g hg t z j
  have hi : ‖im - (q * I : ℚ)‖ ≤ 1 / (2:ℝ)^(52*k) :=
    walshLiveSpatial_accuracy false hw parent hacc hpos hd hdepth hvol width x sign hx hsrc g hg t z j
  have he : value k (asRecord width (x j (rowPos a s g z t))) = (R : ℂ) + Complex.I * (I : ℂ) :=
    walshOrdinalValue_eq width x g t j z
  rw [he]
  change ‖re + Complex.I * im - (q : ℂ) * ((R : ℂ) + Complex.I * (I : ℂ))‖ ≤ _
  rw [show re + Complex.I * im - (q : ℂ) * ((R : ℂ) + Complex.I * (I : ℂ)) =
    (re - (q * R : ℚ)) + Complex.I * (im - (q * I : ℚ)) by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  have hk : 1 ≤ k := by have := criterion_of_log_two k hx; omega
  calc
    _ ≤ 1 / (2:ℝ)^(52*k) + 1 / (2:ℝ)^(52*k) := add_le_add hr hi
    _ = 2 / (2:ℝ)^(52*k) := by ring
    _ ≤ (2:ℝ)^k / (2:ℝ)^(52*k) := div_le_div_of_nonneg_right
      (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) (by positivity)
    _ = _ := by rw [show 52*k = k + 51*k by omega, pow_add]; field_simp

#print axioms walshComplexSpatial_accuracy
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
