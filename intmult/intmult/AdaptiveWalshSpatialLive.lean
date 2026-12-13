/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSpatialRepair

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private querySign from AdaptiveWalshHermite

/-- The decoded degree bank is precisely the degree selection from the actual
packet output at each frequency. -/
noncomputable def walshLiveSolvedBank {a W k : ℕ} {s : Shape} (part second : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (g : ℕ) (t : Fin s.suff) : Bank (a+1) ((a+1)^(s.level-1)) (walshRepairChecks k) :=
  fun i z => hermiteFractionValue (walshInverseSolverPick second i
    (walshInverseSolverOutput part hw parent width x sign (rowPos a s g z t)))

/-- The compensated inverse lift is compared with the exact short inverse of
that same decoded degree bank. -/
theorem walshLiveSolvedLift_bank {a W k : ℕ} (part second : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ)^(16*k))
    (g : ℕ) (hg : g < groups W s) (t : Fin s.suff) (z : NodeAddress a s)
    (j : Fin (walshShiftCount k)) :
    let U := walshLiveSolvedBank part second hw parent width x sign g t
    let actual := fun i => (2:ℂ)^(9*k) * meaningRow (fractionBits k)
      (walshInverseSolvedDegree part second hw parent width x sign i) (rowPos a s g z t)
    ‖(∑ i : Fin (walshRepairChecks k), (j.val : ℂ)^i.val * actual i) -
      (walshMomentLift (fun b => (b.val : ℚ)) ((walshConversionPlan (a+1) (walshRepairChecks k)).applyAt
        ((a+1)^(s.level-1)) U) j z : ℚ)‖ ≤ 1 / (2:ℝ)^(57*k) := by
  intro U actual
  have h := walshInverseSolvedLift_accuracy part second hw parent hacc hpos hd hdepth hvol
    width x sign hx hsrc g hg t z j
  rw [walshConversionPlan_applyAt]
  have he : ((walshMomentLift (fun b => (b.val : ℚ)) (walshCheckSample U) j z : ℚ) : ℂ) =
      ∑ i : Fin (walshRepairChecks k), (j.val : ℂ)^i.val *
        ∑ u : NodeAddress a s, ((Plan.walshMatrix (a+1) ((a+1)^(s.level-1)) z u : ℚ) : ℂ) *
          (U i u : ℂ) := by
    change ((∑ i : Fin (walshRepairChecks k), (j.val : ℚ)^i.val * walshCheckSample U i z : ℚ) : ℂ) = _
    simp only [walshCheckSample_eq_sum, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
  rw [he]
  exact h

set_option maxHeartbeats 1200000 in
/-- The two decoded degree banks satisfy the spectral repair bound at every
frequency, using the same actual output pair at that frequency. -/
theorem walshLiveSolvedBank_spectral {a W k : ℕ} (part : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ)^(16*k))
    (g : ℕ) (hg : g < groups W s) (t : Fin s.suff) (z : NodeAddress a s)
    (j : Fin (walshShiftCount k)) :
    let U := walshLiveSolvedBank part false hw parent width x sign g t
    let V := walshLiveSolvedBank part true hw parent width x sign g t
    let p := generatedWalshRepairPredictorValue k sign j
    let S := walshLiveSpectrum part width x g t z j
    |(p - (2:ℚ)⁻¹ * (p^3-p)) * S + (-p) * walshMomentLift (fun b => (b.val : ℚ)) U j z +
      walshMomentLift (fun b => (b.val : ℚ)) V j z - (querySign sign : ℚ) * S| ≤ 1 / (2:ℚ)^(55*k) := by
  intro U V p S
  obtain ⟨f,r,he,hr⟩ := walshLivePacketSpectralRepair part hw parent hacc hpos hd hdepth hvol
    width x sign hx hsrc g hg t z
  let out := walshInverseSolverOutput part hw parent width x sign (rowPos a s g z t)
  have hdecode : (out.1.map hermiteFractionValue, out.2.map hermiteFractionValue) = (List.ofFn f,List.ofFn r) := he
  have hU : (fun i => U i z) = f := by
    funext i
    exact walshInverseSolverPick_value false i out f r hdecode
  have hV : (fun i => V i z) = r := by
    funext i
    exact walshInverseSolverPick_value true i out f r hdecode
  unfold walshMomentLift
  rw [hU, hV, neg_mul, ← sub_eq_add_neg]
  -- Match the signed combination in the spectral certificate.
  exact hr j

set_option maxHeartbeats 1200000 in
/-- Spatial reconstruction of either stored component from the actual short
inverse rows, including compensation, is within `2^(-52k)` of the signed
original component. -/
theorem walshLiveSpatial_accuracy {a W k : ℕ} (part : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ)^(16*k))
    (g : ℕ) (hg : g < groups W s) (t : Fin s.suff) (z : NodeAddress a s)
    (j : Fin (walshShiftCount k)) :
    let p := generatedWalshRepairPredictorValue k sign j
    let X := if part then walshOrdinalBankRe width x g t j z else walshOrdinalBankIm width x g t j z
    let lift (second : Bool) := ∑ i : Fin (walshRepairChecks k), (j.val : ℂ)^i.val *
      ((2:ℂ)^(9*k) * meaningRow (fractionBits k)
        (walshInverseSolvedDegree part second hw parent width x sign i) (rowPos a s g z t))
    ‖((p - (2:ℚ)⁻¹ * (p^3-p) : ℚ) : ℂ) * (X : ℂ) + (-(p : ℂ)) * lift false + lift true -
      ((querySign sign : ℚ) * X : ℚ)‖ ≤ 1 / (2:ℝ)^(52*k) := by
  intro p X lift
  let B := if part then walshOrdinalBankRe (a := a) width x g t else walshOrdinalBankIm (a := a) width x g t
  let P := generatedWalshRepairPredictorValue k sign
  let C := fun j => P j - (2:ℚ)⁻¹ * (P j ^ 3 - P j)
  let U := walshLiveSolvedBank part false hw parent width x sign g t
  let V := walshLiveSolvedBank part true hw parent width x sign g t
  have hl : 0 < s.level := by omega
  have hk : 1 ≤ k := by have := criterion_of_log_two k hx; omega
  have hap := walshLiveSolvedLift_bank part false hw parent hacc hpos hd hdepth hvol width x sign hx hsrc g hg t z j
  have hbp := walshLiveSolvedLift_bank part true hw parent hacc hpos hd hdepth hvol width x sign hx hsrc g hg t z j
  have hspec (v : NodeAddress a s) : walshCheckSample B j v = walshLiveSpectrum part width x g t v j := by
    cases part <;> rfl
  have h := walshSpatialRepair_error hk ((walshInverseAddress_le_count a s hl).trans hvol)
    P C (querySign sign : ℚ) B U V j z
    (generatedPredictor_abs_le_pow_k sign (walshPredictorBits_le_of_clog k (by omega)) j)
    (fun v => by
      rw [hspec]
      exact walshLiveSolvedBank_spectral part hw parent hacc hpos hd hdepth hvol
        width x sign hx hsrc g hg t v j)
    (lift false) (lift true) hap hbp
  cases part <;> exact h

#print axioms walshLiveSpatial_accuracy
#print axioms walshLiveSolvedBank_spectral
#print axioms walshLiveSolvedLift_bank
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
