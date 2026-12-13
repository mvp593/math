/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshReconstructionError
import AdaptiveWalshPredictorMomentSplit

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.LinearAlgebra.FiniteFourier Matrix
open private querySign from AdaptiveWalshHermite

/-- One spectral sample of the original stored source bank. -/
noncomputable def walshLiveSpectrum {a k : ℕ} {s : Shape} (part : Bool)
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) (j : Fin (walshShiftCount k)) : ℚ :=
  if part then walshCheckSample (walshOrdinalBankRe width x g t) j z
  else walshCheckSample (walshOrdinalBankIm width x g t) j z

/-- Both reference check vectors are the restricted-check matrix applied to
one and the same spectrum, with the predictor applied only on the first side. -/
theorem walshLiveReferenceChecks_eq {a k : ℕ} {s : Shape} (part : Bool)
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    let H := repairCheck (fun j : Fin (walshShiftCount k) => (j.val : ℚ)) (walshRepairChecks k)
    let S := walshLiveSpectrum part width x g t z
    ((fun i => walshRationalWeightedCheck part width x sign i g t z),
      (fun i => if part then walshLiveCheckRe width x i g t z else walshLiveCheckIm width x i g t z)) =
      (H *ᵥ (generatedWalshRepairPredictorValue k sign * S), H *ᵥ S) := by
  intro H S
  congr 1 <;> funext i
  · change _ = ∑ j, (j.val : ℚ)^i.val * (generatedWalshRepairPredictorValue k sign j * S j)
    unfold walshRationalWeightedCheck
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc]
    congr 1
    cases part <;> simp [S, walshLiveSpectrum, walshCheckSample_eq_sum]
  · change _ = ∑ j, (j.val : ℚ)^i.val * S j
    cases part <;> simp [S, walshLiveSpectrum, walshLiveCheckRe_eq_samples, walshLiveCheckIm_eq_samples]

set_option maxHeartbeats 1200000 in
/-- The exact repair at a live ordinal restores the query-sign spectrum of
 the original sampled records. The reference vectors are not abstract inputs. -/
theorem walshLiveReferenceRepair_eq {a k : ℕ} {s : Shape} (part : Bool)
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s)
    (j : Fin (walshShiftCount k)) :
    let ρ := fun b : Fin (walshShiftCount k) => (b.val : ℚ)
    let p := generatedWalshRepairPredictorValue k sign
    let q : ℚ := querySign sign
    let S := walshLiveSpectrum part width x g t z
    let H := repairCheck ρ (walshRepairChecks k)
    let R := binaryHermiteCorrection ρ p q (walshTapeRepairEmbedding k sign)
      (walshTapeRepairPositions_fit k sign)
      ((fun i => walshRationalWeightedCheck part width x sign i g t z),
        (fun i => if part then walshLiveCheckRe width x i g t z else walshLiveCheckIm width x i g t z))
    (p j - (2 : ℚ)⁻¹ * (p j ^ 3 - p j)) * S j - p j * (Hᵀ *ᵥ R.1) j +
      (Hᵀ *ᵥ R.2) j = q * S j := by
  intro ρ p q S H R
  dsimp only [R]
  rw [walshLiveReferenceChecks_eq]
  have hρ : Function.Injective ρ := by
    intro b c h
    apply Fin.ext
    change (b.val : ℚ) = (c.val : ℚ) at h
    exact_mod_cast h
  have hq : q ^ 2 = 1 := by
    have ha : |q| = 1 := by simp [q, querySign, abs_pow]
    rw [← sq_abs, ha, one_pow]
  exact binaryHermiteCorrection_correct ρ p hρ q hq (by norm_num)
    (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign)
    (walshPredictorSupport k sign) S j

set_option maxHeartbeats 1200000 in
/-- The two approximate correction vectors reconstruct the signed live
spectrum to within `2^(-55k)` before inverse-axis execution and rounding. -/
theorem walshLiveSpectralRepair_error {a k : ℕ} {s : Shape} (part : Bool)
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s)
    (hx : 4076863488 ≤ Nat.clog 2 (2+k)) (j : Fin (walshShiftCount k))
    (u₁ u₂ : Fin (walshRepairChecks k) → ℚ) :
    let ρ := fun b : Fin (walshShiftCount k) => (b.val : ℚ)
    let p := generatedWalshRepairPredictorValue k sign
    let q : ℚ := querySign sign
    let S := walshLiveSpectrum part width x g t z
    let H := repairCheck ρ (walshRepairChecks k)
    let R := binaryHermiteCorrection ρ p q (walshTapeRepairEmbedding k sign)
      (walshTapeRepairPositions_fit k sign)
      ((fun i => walshRationalWeightedCheck part width x sign i g t z),
        (fun i => if part then walshLiveCheckRe width x i g t z else walshLiveCheckIm width x i g t z))
    (∀ i, |u₁ i - R.1 i| ≤ 1 / (2:ℚ)^(58*k)) →
    (∀ i, |u₂ i - R.2 i| ≤ 1 / (2:ℚ)^(58*k)) →
    |(p j - (2 : ℚ)⁻¹ * (p j ^ 3 - p j)) * S j - p j * (Hᵀ *ᵥ u₁) j +
      (Hᵀ *ᵥ u₂) j - q * S j| ≤ 1 / (2:ℚ)^(55*k) := by
  intro ρ p q S H R hu₁ hu₂
  let F := (p j - (2 : ℚ)⁻¹ * (p j ^ 3 - p j)) * S j
  have he : F - p j * (Hᵀ *ᵥ R.1) j + (Hᵀ *ᵥ R.2) j = q * S j :=
    walshLiveReferenceRepair_eq part width x sign g t z j
  have h := walshRepairSpectral_error k hx sign j u₁ u₂ R.1 R.2 hu₁ hu₂
  change |F - p j * (Hᵀ *ᵥ u₁) j + (Hᵀ *ᵥ u₂) j - q * S j| ≤ _
  rw [← he]
  convert h using 1
  change |F - p j * (Hᵀ *ᵥ u₁) j + (Hᵀ *ᵥ u₂) j -
    (F - p j * (Hᵀ *ᵥ R.1) j + (Hᵀ *ᵥ R.2) j)| =
    |(-p j * (Hᵀ *ᵥ u₁) j + (Hᵀ *ᵥ u₂) j) - (-p j * (Hᵀ *ᵥ R.1) j + (Hᵀ *ᵥ R.2) j)|
  congr 1
  ring

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalsh

set_option maxHeartbeats 1500000 in
/-- One execution result at the production ordinal supplies the two decoded
vectors used by *all* shift reconstructions at that frequency. -/
theorem walshLivePacketSpectralRepair {a W k : ℕ} (part : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (16*k))
    (g : ℕ) (hg : g < groups W s) (t : Fin s.suff) (z : NodeAddress a s) :
    let yPx := fun l : Fin (walshRepairChecks k) =>
      Reached.applyAxes hw parent s (List.finRange (a+1))
        (walshPairedRowField a W s width x sign (walshScaledScale k l.val) l.val)
    let yX := perDegreeConvertedRow hw (parent := parent) width x
    let m := laneOrdinal (a := a) (W := W) s (by omega) g hg z t
    let input := ((tally k, List.ofFn (fun i => sign i == 1)), (tally m.val,
      (packet (WalshMomentPacket a W) s yPx, packet (WalshMomentPacket a W) s yX)))
    let out := walshCheckSolveOfPackets part input
    let p := generatedWalshRepairPredictorValue k sign
    let S := walshLiveSpectrum part width x g t z
    let H := repairCheck (fun j : Fin (walshShiftCount k) => (j.val : ℚ)) (walshRepairChecks k)
    ∃ f r : Fin (walshRepairChecks k) → ℚ,
      (out.1.map hermiteFractionValue, out.2.map hermiteFractionValue) = (List.ofFn f,List.ofFn r) ∧
      ∀ j, |(p j - (2 : ℚ)⁻¹ * (p j ^ 3 - p j)) * S j - p j * (Hᵀ *ᵥ f) j +
        (Hᵀ *ᵥ r) j - (querySign sign : ℚ) * S j| ≤ 1 / (2:ℚ)^(55*k) := by
  intro yPx yX m input out p S H
  obtain ⟨f, r, hdecode, herr⟩ := walshLivePacketSolve_accuracy_rational part hw parent hacc
    hpos hd hdepth hvol width x sign hx hsrc g hg t z
  exact ⟨f, r, hdecode, fun j => walshLiveSpectralRepair_error part width x sign g t z hx j f r
    (fun i => (herr i).1) (fun i => (herr i).2)⟩

#print axioms walshLivePacketSpectralRepair
#print axioms walshLiveSpectralRepair_error
#print axioms walshLiveReferenceChecks_eq
#print axioms walshLiveReferenceRepair_eq
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
