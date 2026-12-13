/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFitWeightedEnvelope
import AdaptiveWalshFitGuard

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private asRecord from AdaptiveWalshMomentPacket

/-- The actual generated paired check bank reaches its recursive conversion
without any separate caller-supplied row-fit or readiness certificate. -/
theorem walshPairedWeightedBank_ready {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k)) (hk : 1 ≤ k)
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 ≤ k)
    (hlog : 256 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (16*k)) :
    Ready (walshMomentNodeOps hw parent) (walshMomentNodeGuards hw parent)
      (walshConversionPlan (a+1) (walshRepairChecks k)) s
      (fun l => walshPairedRowField a W s width x sign (walshScaledScale k l.val) l.val) := by
  let rows (l : Fin (walshRepairChecks k)) : Data s :=
    walshPairedRowField a W s width x sign (walshScaledScale k l.val) l.val
  have hl : 0 < s.level := by omega
  have hsrc' (j) : ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17*k) :=
    (hsrc j).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have guards := walshPairCheckGuards_of_reachedNorm (a := a) hw hl hd width x sign hlog hsrc'
  have henv (l : Fin (walshRepairChecks k)) :
      Reached.childValues (a := a) (W := W) (fractionBits k) s (rows l) +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k) := by
    have hmul := Nat.mul_le_mul_left (6 * walshShiftDegree k ^ 2)
      (show l.val + 1 ≤ walshRepairChecks k from l.isLt)
    exact walshPairedWeightedLane_childEnvelope width x sign l
      (fun c => (guards l c).1) (fun c => (guards l c).2.1)
      (fun c => (guards l c).2.2.1) (fun c => (guards l c).2.2.2)
      hw hl hd hvol hk (by omega) hlog hsrc
  refine (Reached.ready_walshConversionPlan (coords a W) Shape.w (Header.wire (a+1)) (xor a)
    (fun axis v => run hw parent (descend (a+1) W axis v))
    (fun _ _ _ => True) (fun axis v => Good hw parent (descend (a+1) W axis v)) s rows).mpr fun l => ?_
  have hR : (0:ℝ) < (2:ℝ)^(17*k)+1 := by positivity
  have hδ : (0:ℝ) ≤ 1/(2:ℝ)^(68*k) := by positivity
  have htrans := Reached.chain_transfer_pos (k := k) hw parent hpos
    (List.finRange (a+1)) (rows l)
    (R := (2:ℝ)^(17*k)+1) (T := ((2:ℝ)^(17*k)+1)*((2:ℝ)^(17*k)+1))
    (δ := 1/(2:ℝ)^(68*k))
    (M := Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
      (rows l))
    hR hδ
    (fun α => nodeAccurate_of_runAccurateAt hw parent hacc hpos width hd hdepth hvol α)
    le_rfl (by
      intro t ht
      rw [List.length_finRange] at ht
      have ht' : (t : ℝ) ≤ ((a+1 : ℕ) : ℝ) := by exact_mod_cast ht
      have hscaled : (t : ℝ) * (1/(2:ℝ)^(68*k)) ≤ ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) :=
        mul_le_mul_of_nonneg_right ht' hδ
      have h1 : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
            (rows l) +
          (t : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k) := by
        have := henv l
        linarith
      have h2 : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
            (rows l) +
          (t : ℝ) * (1/(2:ℝ)^(68*k)) + 1 ≤ (2:ℝ)^(17*k)+1 := by linarith
      exact mul_le_mul_of_nonneg_left h2 (le_of_lt hR))
  exact htrans.2

#print axioms walshPairedWeightedBank_ready
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
