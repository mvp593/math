/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentConversion
import AdaptiveWalshTapeRepairPredictors
import OAI.Computability.NearSquareRoot.KernelBinaryQueryRational

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot KernelPass
open OAI.LinearAlgebra.FiniteFourier Matrix
open private querySign querySign_eq_prod from AdaptiveWalshHermite
open scoped BigOperators

abbrev WalshGeneratedAxes (k : ℕ) := BinaryQuery.Arity (walshQueryCount k)
  (2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k)

abbrev WalshGeneratedBank (k h : ℕ) := Bank (WalshGeneratedAxes k) h (walshShiftCount k)

def walshGeneratedNodeSign {k h : ℕ} (a : Addr (WalshGeneratedAxes k) h) :
    Fin (walshQueryCount k) → ZMod 2 :=
  fun j => ∑ c, BinaryQuery.test _ _ (a c) j

private def exactFraction (x : ℚ) : HermiteFraction :=
  ((decide (x.num < 0), Bits.phrase (x.num.natAbs + 1) x.num.natAbs),
    Bits.phrase (x.den + 1) x.den)

private theorem exactFraction_spec (x : ℚ) :
    hermiteFractionValue (exactFraction x) = x ∧ hermiteFractionValid (exactFraction x) := by
  have bound (n : ℕ) : n < 2 ^ (n + 1) := by
    have := Nat.lt_two_pow_self (n := n + 1)
    omega
  have whole : Grid.whole (exactFraction x).1 = x.num := by
    change Grid.tag (decide (x.num < 0)) * (Bits.value (Bits.phrase _ _) : ℤ) = _
    rw [Bits.value_phrase (bound _), Int.natCast_natAbs]
    by_cases h : x.num < 0
    · simp [Grid.tag, h, abs_of_neg h]
    · simp [Grid.tag, h, abs_of_nonneg (le_of_not_gt h)]
  unfold hermiteFractionValue hermiteFractionValid
  rw [whole]
  change (x.num : ℚ) / (Bits.value (Bits.phrase _ _) : ℚ) = x ∧ 0 < Bits.value (Bits.phrase _ _)
  rw [Bits.value_phrase (bound _)]
  exact ⟨Rat.num_div_den x, x.den_pos⟩

private abbrev shifts (k : ℕ) := Fin (walshShiftCount k)
private abbrev checks (k : ℕ) := Fin (walshRepairChecks k)
private def rho (k : ℕ) (b : shifts k) : ℚ := b.val
private noncomputable def predictor {k h : ℕ} (a : Addr (WalshGeneratedAxes k) h) :=
  generatedWalshRepairPredictorValue k (walshGeneratedNodeSign a)

/-- The diagonal meaning of the predictor; this is not an ordinary-space
implementation of the generated query polynomial. -/
noncomputable def walshGeneratedPredictor {k h : ℕ} (x : WalshGeneratedBank k h) :
    WalshGeneratedBank k h :=
  walshCheckSample (fun b a => predictor a b * walshCheckSample x b a)

theorem walshGeneratedPredictor_frequency {k h : ℕ} (x : WalshGeneratedBank k h)
    (b : shifts k) (a : Addr (WalshGeneratedAxes k) h) :
    walshCheckSample (walshGeneratedPredictor x) b a = predictor a b * walshCheckSample x b a := by
  rw [walshGeneratedPredictor, walshCheckSample_involutive]

/-- Both degree banks are formed on the same saved source (the first on its
predictor image) and converted before calling the generated solver. -/
noncomputable def walshGeneratedNodeSolveWithImage {k h : ℕ} (x px : WalshGeneratedBank k h)
    (a : Addr (WalshGeneratedAxes k) h) :=
  let C := (walshConversionPlan (WalshGeneratedAxes k) (walshRepairChecks k)).applyAt h
  let weighted := C (walshMomentBank (walshRepairChecks k) (rho k) px)
  let plain := C (walshMomentBank (walshRepairChecks k) (rho k) x)
  generatedWalshCorrectionFromChecks ((k, List.ofFn (fun j => walshGeneratedNodeSign a j == 1)),
    (tally (walshRepairChecks k), (List.ofFn (fun i => exactFraction (weighted i a)),
      List.ofFn (fun i => exactFraction (plain i a)))))

noncomputable def walshGeneratedNodeSolve {k h : ℕ} (x : WalshGeneratedBank k h)
    (a : Addr (WalshGeneratedAxes k) h) :=
  walshGeneratedNodeSolveWithImage x (walshGeneratedPredictor x) a

private noncomputable def solveLegWithImage {k h : ℕ} (second : Bool)
    (x px : WalshGeneratedBank k h) : Bank (WalshGeneratedAxes k) h (walshRepairChecks k) :=
  fun i a => (List.map hermiteFractionValue
    (if second then (walshGeneratedNodeSolveWithImage x px a).2
    else (walshGeneratedNodeSolveWithImage x px a).1)).getD i.val 0

private noncomputable def solveLeg {k h : ℕ} (second : Bool) (x : WalshGeneratedBank k h) :=
  solveLegWithImage second x (walshGeneratedPredictor x)

set_option maxHeartbeats 1500000 in
private theorem solveLeg_eq {k h : ℕ} (x : WalshGeneratedBank k h)
    (a : Addr (WalshGeneratedAxes k) h) :
    let sign := walshGeneratedNodeSign a
    let H := repairCheck (rho k) (walshRepairChecks k)
    let S := fun b => walshCheckSample x b a
    let R := binaryHermiteCorrection (rho k) (predictor a) (querySign sign : ℚ)
      (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign) (H *ᵥ (predictor a * S), H *ᵥ S)
    ((fun i => solveLeg false x i a), (fun i => solveLeg true x i a)) = R := by
  intro sign H S R
  let C := (walshConversionPlan (WalshGeneratedAxes k) (walshRepairChecks k)).applyAt h
  let c₁ := fun i => exactFraction (C (walshMomentBank (walshRepairChecks k) (rho k) (walshGeneratedPredictor x)) i a)
  let c₂ := fun i => exactFraction (C (walshMomentBank (walshRepairChecks k) (rho k) x) i a)
  have decoded := (generatedWalshCorrectionFromChecks_correct k sign c₁ c₂
    (fun _ => (exactFraction_spec _).2) (fun _ => (exactFraction_spec _).2)).2.2
  change ((walshGeneratedNodeSolve x a).1.map hermiteFractionValue,
    (walshGeneratedNodeSolve x a).2.map hermiteFractionValue) = _ at decoded
  have cvals : (hermiteFractionValue ∘ c₁, hermiteFractionValue ∘ c₂) =
      (H *ᵥ (predictor a * S), H *ᵥ S) := by
    convert walshMomentBanks_hermite (walshRepairChecks k) (rho k) x (walshGeneratedPredictor x)
      predictor (fun a b => walshGeneratedPredictor_frequency x b a) a using 1
    exact Prod.ext (funext fun _ => (exactFraction_spec _).1) (funext fun _ => (exactFraction_spec _).1)
  rw [cvals] at decoded
  have outEq : ((walshGeneratedNodeSolve x a).1.map hermiteFractionValue,
      (walshGeneratedNodeSolve x a).2.map hermiteFractionValue) =
        (List.ofFn R.1, List.ofFn R.2) := decoded
  change ((fun i => solveLegWithImage false x (walshGeneratedPredictor x) i a),
    (fun i => solveLegWithImage true x (walshGeneratedPredictor x) i a)) = R
  apply Prod.ext
  · funext i
    have hi := congrArg (fun z : List ℚ × List ℚ => z.1.getD i.val 0) outEq
    simpa only [solveLegWithImage, walshGeneratedNodeSolve, Bool.false_eq_true, ite_false, ite_true, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_true,
      Option.getD_some] using hi
  · funext i
    have hi := congrArg (fun z : List ℚ × List ℚ => z.2.getD i.val 0) outEq
    simpa only [solveLegWithImage, walshGeneratedNodeSolve, Bool.false_eq_true, ite_false, ite_true, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_true,
      Option.getD_some] using hi

/-- Form one inverse-moment leg from the saved source and its saved predictor image. -/
noncomputable def walshGeneratedInverseLegWithImage {k h : ℕ} (second : Bool)
    (x px : WalshGeneratedBank k h) :=
  walshMomentLift (rho k) ((walshConversionPlan (WalshGeneratedAxes k) (walshRepairChecks k)).applyAt h
    (solveLegWithImage second x px))

private noncomputable def inverseLeg {k h : ℕ} (second : Bool) (x : WalshGeneratedBank k h) :=
  walshGeneratedInverseLegWithImage second x (walshGeneratedPredictor x)

/-- Ordinary-space composition: cubic Horner filter of the saved source,
minus the predictor on the first inverse leg, plus the second inverse leg. -/
noncomputable def walshGeneratedRepairedCore {k h : ℕ} (x : WalshGeneratedBank k h) :
    WalshGeneratedBank k h :=
  let P := walshGeneratedPredictor (k := k) (h := h)
  let px := P x
  let p3x := P (P px)
  fun b a => px b a + (-(2 : ℚ)⁻¹ * (p3x b a + (-1 : ℚ) * px b a) +
    ((-1 : ℚ) * P (inverseLeg false x) b a + inverseLeg true x b a))

attribute [local irreducible] solveLegWithImage walshGeneratedNodeSolve predictor

set_option maxHeartbeats 1500000 in
/-- First composed identity, on independent shift rows at the generated
binary-query axes. This includes both legs of the actual generated solve. -/
theorem walshGeneratedRepairedCore_frequency {k h : ℕ} (x : WalshGeneratedBank k h)
    (b : shifts k) (a : Addr (WalshGeneratedAxes k) h) :
    walshCheckSample (walshGeneratedRepairedCore x) b a =
      (∏ j : Fin (walshQueryCount k), (-1 : ℚ) ^ (walshGeneratedNodeSign a j).val) *
        walshCheckSample x b a := by
  classical
  let sign := walshGeneratedNodeSign a
  let p := predictor a
  let S := fun b => walshCheckSample x b a
  let z : ℚ := querySign sign
  let H := repairCheck (rho k) (walshRepairChecks k)
  let R := binaryHermiteCorrection (rho k) p z (walshTapeRepairEmbedding k sign)
    (walshTapeRepairPositions_fit k sign) (H *ᵥ (p * S), H *ᵥ S)
  have hr : ((fun i => solveLeg false x i a), (fun i => solveLeg true x i a)) = R := solveLeg_eq x a
  have leg₁ : walshCheckSample (inverseLeg false x) b a = (Hᵀ *ᵥ R.1) b := by
    rw [inverseLeg, walshGeneratedInverseLegWithImage, walshMomentLift_inverse]
    change (Hᵀ *ᵥ (fun i => solveLeg false x i a)) b = _
    have eq := congrArg (fun q : (checks k → ℚ) × (checks k → ℚ) => (Hᵀ *ᵥ q.1) b) hr
    dsimp only at eq
    exact eq
  have leg₂ : walshCheckSample (inverseLeg true x) b a = (Hᵀ *ᵥ R.2) b := by
    rw [inverseLeg, walshGeneratedInverseLegWithImage, walshMomentLift_inverse]
    change (Hᵀ *ᵥ (fun i => solveLeg true x i a)) b = _
    have eq := congrArg (fun q : (checks k → ℚ) × (checks k → ℚ) => (Hᵀ *ᵥ q.2) b) hr
    dsimp only at eq
    exact eq
  have hinj : Function.Injective (rho k) := by
    intro j i eq
    apply Fin.ext
    change (j.val : ℚ) = (i.val : ℚ) at eq
    exact_mod_cast eq
  have hz : z ^ 2 = 1 := by
    have ha : |z| = 1 := by simp [z, querySign, abs_pow]
    rw [← sq_abs, ha, one_pow]
  have hzprod : z = ∏ j : Fin (walshQueryCount k), (-1 : ℚ) ^ (sign j).val := by
    simp [z, querySign, Finset.prod_pow_eq_pow_sum]
  have main := binaryHermiteCorrection_correct (rho k) p hinj z hz (by norm_num)
    (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign)
    (by simpa only [p, predictor, sign, z] using walshPredictorSupport k sign) S b
  change (p b - (2 : ℚ)⁻¹ * (p b ^ 3 - p b)) * S b - p b * (Hᵀ *ᵥ R.1) b +
    (Hᵀ *ᵥ R.2) b = z * S b at main
  rw [← hzprod, ← main]
  simp only [walshGeneratedRepairedCore, walshCheckSample_add, walshCheckSample_smul,
    walshGeneratedPredictor_frequency, leg₁, leg₂]
  change p b * S b + (-(2 : ℚ)⁻¹ * (p b * (p b * (p b * S b)) + (-1 : ℚ) * (p b * S b)) +
      ((-1 : ℚ) * (p b * (Hᵀ *ᵥ R.1) b) + (Hᵀ *ᵥ R.2) b)) = _
  ring

#print axioms walshGeneratedRepairedCore_frequency
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
