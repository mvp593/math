/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeRepairSolve

/-! Correctness of the encoded Walsh correction on both spectral check vectors. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open private hermiteDiagonal hermiteDiagonal_spec hermiteSyndrome hermiteSyndrome_spec
  walshRepairPassData hermiteAlignedPairs_ofFn walshRepairCorrectionVectors
  hermiteScaledCorrection_spec from AdaptiveWalshTapeRepairSolve

set_option maxHeartbeats 400000 in
theorem generatedWalshRepairCorrection_correct (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) (z : HermiteFraction)
    (predictor : Fin (walshShiftCount k) → ℚ)
    (p : Fin (walshTapeRepairPositions k sign).length → HermiteFraction)
    (c₁ c₂ : Fin (walshRepairChecks k) → HermiteFraction)
    (hz : hermiteFractionValid z) (hp : ∀ t, hermiteFractionValid (p t))
    (h₁ : ∀ t, hermiteFractionValid (c₁ t)) (h₂ : ∀ t, hermiteFractionValid (c₂ t))
    (predictorValues : ∀ t, hermiteFractionValue (p t) = predictor (walshTapeRepairEmbedding k sign t)) :
    let out := generatedWalshRepairCorrection ((k,List.ofFn (fun q => sign q == 1)),
      ((tally (walshRepairChecks k),z),(List.ofFn p,List.ofFn c₁,List.ofFn c₂)))
    let expected := binaryHermiteCorrection (fun i => (i.val : ℚ)) predictor (hermiteFractionValue z)
      (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign)
      (hermiteFractionValue ∘ c₁, hermiteFractionValue ∘ c₂)
    (∀ q ∈ out.1, hermiteFractionValid q) ∧ (∀ q ∈ out.2, hermiteFractionValid q) ∧
      (out.1.map hermiteFractionValue,out.2.map hermiteFractionValue) =
        (List.ofFn expected.1,List.ofFn expected.2) := by
  intro out expected
  let header := (k,List.ofFn (fun q => sign q == 1))
  let d i := hermiteDiagonal (z,p i)
  let x i := hermiteSyndrome (z,c₁ i,c₂ i)
  let a := generatedWalshRepairPasses (header,(tally (walshRepairChecks k),List.ofFn d,List.ofFn x))
  have diag (i : Fin (walshTapeRepairPositions k sign).length) :
      hermiteFractionValue (d i) =
        -(predictor (walshTapeRepairEmbedding k sign i) + 2 * hermiteFractionValue z) / 2 := by
    rw [← predictorValues i]
    exact (hermiteDiagonal_spec z (p i) hz (hp i)).2
  have syd (i : Fin (walshRepairChecks k)) :
      hermiteFractionValue (x i) = ((hermiteFractionValue ∘ c₁) -
        hermiteFractionValue z • (hermiteFractionValue ∘ c₂)) i := by
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] using
      (hermiteSyndrome_spec z (c₁ i) (c₂ i) hz (h₁ i) (h₂ i)).2
  have hpass : walshRepairPassData
      ((tally (walshRepairChecks k),z),(List.ofFn p,List.ofFn c₁,List.ofFn c₂)) =
      (tally (walshRepairChecks k),List.ofFn d,List.ofFn x) := by
    dsimp only [walshRepairPassData]
    rw [hermiteAlignedPairs_ofFn]
    simp only [polyPush, List.map_ofFn, Function.comp_def, d, x]
  have hout : out = (a, polyPush hermiteFractionMul (z,a)) := by
    unfold out generatedWalshRepairCorrection walshRepairCorrectionVectors
    rw [hpass]
    rfl
  obtain ⟨ha,hval⟩ := generatedWalshRepairPasses_correction k sign (hermiteFractionValue z)
    predictor (hermiteFractionValue ∘ c₁,hermiteFractionValue ∘ c₂) d x
    (fun t => (hermiteDiagonal_spec z (p t) hz (hp t)).1)
    (fun t => (hermiteSyndrome_spec z (c₁ t) (c₂ t) hz (h₁ t) (h₂ t)).1) diag syd
  change (∀ q ∈ a, hermiteFractionValid q) at ha
  change a.map hermiteFractionValue = List.ofFn expected.1 at hval
  obtain ⟨valid₁,valid₂,decoded⟩ := hermiteScaledCorrection_spec z a expected.1 hz ha hval
  have expectedSnd : (fun i => hermiteFractionValue z * expected.1 i) = expected.2 := rfl
  have listSnd := congrArg (List.ofFn (n := walshRepairChecks k)) expectedSnd
  have pairEq := congrArg (Prod.mk (List.ofFn expected.1)) listSnd
  have bothDecoded := decoded.trans pairEq
  rw [hout]
  refine And.intro ?_ (And.intro ?_ ?_)
  · simpa only using valid₁
  · simpa only using valid₂
  · simpa only using bothDecoded

#print axioms generatedWalshRepairCorrection_correct

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
