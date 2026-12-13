/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeRepairPredictors
import AdaptiveWalshSolveError
import Mathlib.Data.List.GetD

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open OAI.Computability.IntegerMultiplication Code Bits Matrix
open private querySign from AdaptiveWalshHermite
noncomputable section
set_option maxHeartbeats 720000
variable {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)

abbrev Index (k : ℕ) := Fin (walshRepairChecks k)

def impulse {s : ℕ} (j i : Fin s) : HermiteFraction :=
  if i = j then ((false,[true]),[true]) else hermiteFractionZero

theorem impulse_ok {s : ℕ} (j i : Fin s) : hermiteFractionValid (impulse j i) := by
  unfold impulse; split <;> change 0 < 1 <;> decide

theorem impulse_val {s : ℕ} (j : Fin s) : hermiteFractionValue ∘ impulse j = Pi.single j (1 : ℚ) := by
  funext i
  by_cases h : i = j
  · subst i; rw [Pi.single_eq_same,Function.comp_apply,impulse,if_pos rfl]
    norm_num [hermiteFractionValue,Grid.whole,Grid.tag,Bits.value]
  · rw [Pi.single_eq_of_ne h,Function.comp_apply,impulse,if_neg h]
    norm_num [hermiteFractionZero,hermiteFractionValue,Grid.whole,Grid.tag,Bits.value]

def response (j : Index k) := generatedWalshCorrectionFromChecks
  ((k,List.ofFn (fun i => sign i == 1)),tally (walshRepairChecks k),List.ofFn (impulse j),
    List.ofFn (fun _ : Index k => hermiteFractionZero))

def weight (right : Bool) (i j : Index k) :=
  (if right then (response sign j).2 else (response sign j).1).getD i.val hermiteFractionZero

def read (right : Bool) (i : Index k) (u v : Index k → ℚ) :=
  let r := binaryHermiteCorrection (fun b => (b.val : ℚ)) (generatedWalshRepairPredictorValue k sign)
    (querySign sign : ℚ) (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign) (u,v)
  if right then r.2 i else r.1 i

private theorem get {s : ℕ} (i : Fin s) (l : List HermiteFraction) (f : Fin s → ℚ)
    (hl : ∀ q ∈ l, hermiteFractionValid q) (h : l.map hermiteFractionValue = List.ofFn f) :
    hermiteFractionValid (l.getD i.val hermiteFractionZero) ∧
      hermiteFractionValue (l.getD i.val hermiteFractionZero) = f i := by
  have hn : l.length = s := by simpa using congrArg List.length h
  have hi : i.val < l.length := by rw [hn]; exact i.isLt
  constructor
  · rw [show l.getD i.val hermiteFractionZero = l[i.val] by simp [hi]]
    exact hl _ (List.getElem_mem hi)
  · rw [← List.getD_map l hermiteFractionZero hermiteFractionValue,h]; simp [i.isLt]

theorem weight_spec (right : Bool) (i j : Index k) :
    hermiteFractionValid (weight sign right i j) ∧
    hermiteFractionValue (weight sign right i j) = read sign right i (Pi.single j 1) 0 := by
  have h := generatedWalshCorrectionFromChecks_correct k sign (impulse j) (fun _ => hermiteFractionZero)
    (impulse_ok j) (by intro; change 0 < 1; decide)
  have hz : hermiteFractionValue ∘ (fun _ : Index k => hermiteFractionZero) = 0 := by
    funext; simp [hermiteFractionZero,hermiteFractionValue,Grid.whole,Grid.tag,Bits.value]
  dsimp only at h
  rw [impulse_val,hz] at h
  cases right
  · exact get i _ _ h.1 (Prod.mk.inj h.2.2).1
  · exact get i _ _ h.2.1 (Prod.mk.inj h.2.2).2

theorem weight_val (right : Bool) (i j : Index k) :
    hermiteFractionValue (weight sign right i j) = read sign right i (Pi.single j 1) 0 :=
  (weight_spec sign right i j).2

theorem row (right : Bool) (i : Index k) (u v : Index k → ℚ) :
    read sign right i u v = ∑ j, hermiteFractionValue (weight sign right i j) *
      (u j - (querySign sign : ℚ) * v j) := by
  simp only [weight_val,read,binaryHermiteCorrection_matrix,smul_zero,sub_zero,mulVec_single_one]
  cases right <;> simp only [Bool.false_eq_true,ite_false,ite_true,Pi.smul_apply,smul_eq_mul,
    mulVec,dotProduct,Pi.sub_apply,Finset.mul_sum,mul_assoc]
  all_goals rfl

#print axioms row
#print axioms weight_spec
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
