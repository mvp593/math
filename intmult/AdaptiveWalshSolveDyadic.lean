/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSolveMargin

namespace AdaptiveTape
open private querySign from AdaptiveWalshHermite

/-- The generated solver retains a `2^(-58k)` margin in both outputs when
both input check vectors meet the pinned `2^(-67k)` error budget. -/
theorem generatedWalshCorrection_dyadic (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hwidth : walshPredictorBits k ≤ k)
    (hlog : 4076863488 ≤ Nat.clog 2 (2+k))
    (px x px₀ x₀ : Fin (walshRepairChecks k) → ℚ)
    (hp : ∀ t, |px t - px₀ t| ≤ 1 / (2:ℚ)^(67*k))
    (hx : ∀ t, |x t - x₀ t| ≤ 1 / (2:ℚ)^(67*k))
    (i : Fin (walshRepairChecks k)) :
    let solve := binaryHermiteCorrection (fun b => (b.val : ℚ))
      (generatedWalshRepairPredictorValue k sign) (querySign sign : ℚ)
      (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign)
    |(solve (px,x)).1 i - (solve (px₀,x₀)).1 i| ≤ 1 / (2:ℚ)^(58*k) ∧
      |(solve (px,x)).2 i - (solve (px₀,x₀)).2 i| ≤ 1 / (2:ℚ)^(58*k) := by
  let j := (walshTapeRepairPositions k sign).length
  let C : ℚ := (1 + walshShiftCount k)^j
  let A := (walshRepairChecks k : ℚ) * (j * (C * ((2:ℚ)^k + 1) * C))
  let δ : ℚ := 1 / (2:ℚ)^(67*k)
  have hA : A ≤ (2:ℚ)^(8*k) := walshSolveAmplification_le k hlog j
    (walshTapeRepairPositions_fit k sign)
  have hk : 1 ≤ k := by have := criterion_of_log_two k hlog; omega
  have hsmall : A * (δ + δ) ≤ 1 / (2:ℚ)^(58*k) := by
    calc
      _ ≤ (2:ℚ)^(8*k) * (δ + δ) := mul_le_mul_of_nonneg_right hA (by dsimp [δ]; positivity)
      _ = (2:ℚ)^(8*k+1) / (2:ℚ)^(67*k) := by dsimp [δ]; rw [pow_succ]; ring
      _ ≤ (2:ℚ)^(9*k) / (2:ℚ)^(67*k) := by
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ = _ := by
        rw [show 67*k = 9*k + 58*k by omega, pow_add]
        field_simp
  have h := generatedWalshCorrection_error k sign hwidth px x px₀ x₀ δ δ hp hx i
  exact ⟨h.1.trans hsmall, h.2.trans hsmall⟩

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

set_option maxHeartbeats 1200000 in
/-- The actual packet solver's decoded outputs retain the dyadic margin.
The two approximation premises refer to the distinct packet entries. -/
theorem walshPacketSolve_dyadic {a W k : ℕ} (part : Bool)
    (sign : Fin (walshQueryCount k) → ZMod 2) (s : Shape) (pos : 0 < s.level)
    (width : s.w = componentBits k) (yPx yX : Fin (walshRepairChecks k) → Data s)
    (m : Fin (laneCount a W s)) (hwidth : walshPredictorBits k ≤ k)
    (hlog : 4076863488 ≤ Nat.clog 2 (2+k)) (px₀ x₀ : Fin (walshRepairChecks k) → ℚ)
    (hp : ∀ t, |hermiteFractionValue (walshPacketCheckEntry part s width yPx t m) - px₀ t| ≤
      1 / (2:ℚ)^(67*k))
    (hx : ∀ t, |hermiteFractionValue (walshPacketCheckEntry part s width yX t m) - x₀ t| ≤
      1 / (2:ℚ)^(67*k)) :
    let p := ((tally k, List.ofFn (fun i => sign i == 1)), (tally m.val,
      (packet (WalshMomentPacket a W) s yPx, packet (WalshMomentPacket a W) s yX)))
    let out := walshCheckSolveOfPackets part p
    let expected := binaryHermiteCorrection (fun b => (b.val : ℚ))
      (generatedWalshRepairPredictorValue k sign) (querySign sign : ℚ)
      (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign) (px₀,x₀)
    ∃ f g : Fin (walshRepairChecks k) → ℚ,
      (out.1.map hermiteFractionValue, out.2.map hermiteFractionValue) = (List.ofFn f,List.ofFn g) ∧
      ∀ i, |f i - expected.1 i| ≤ 1 / (2:ℚ)^(58*k) ∧ |g i - expected.2 i| ≤ 1 / (2:ℚ)^(58*k) := by
  intro p out expected
  let px t := hermiteFractionValue (walshPacketCheckEntry part s width yPx t m)
  let x t := hermiteFractionValue (walshPacketCheckEntry part s width yX t m)
  let actual := binaryHermiteCorrection (fun b => (b.val : ℚ))
    (generatedWalshRepairPredictorValue k sign) (querySign sign : ℚ)
    (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign) (px,x)
  refine ⟨actual.1, actual.2, ?_, ?_⟩
  · exact (walshCheckSolveOfPackets_correct (a := a) (W := W) (k := k) part sign s pos width yPx yX m).2.2
  · exact generatedWalshCorrection_dyadic k sign hwidth hlog px x px₀ x₀ hp hx

#print axioms generatedWalshCorrection_dyadic
#print axioms walshPacketSolve_dyadic
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
