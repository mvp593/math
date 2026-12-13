/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeGain

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass SynchronizedPadding
open OAI.LinearAlgebra.FiniteFourier Matrix
open private single_conversion stage pairM oneRow_identity from OAI.Computability.NearSquareRoot.KernelPassAxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 1024
variable {a h : ℕ}

def axisQ (i : Fin a) (x : Addr a h → ℚ) := oneRow (Plan.eval h (.child i)) *ᵥ x

theorem axis_unitary (i : Fin a) :
    (complexPlan h (.child i))ᴴ * complexPlan h (.child i) = 1 := by
  let M := oneRow (Plan.eval h (.child i))
  have symm (x y : Addr a h) : M x y = M y x := by
    unfold M; rw [single_conversion]
    change (∏ t, ∏ j, stage i j (x t j) (y t j)) = ∏ t, ∏ j, stage i j (y t j) (x t j)
    apply Finset.prod_congr rfl
    intro t _
    apply Finset.prod_congr rfl
    intro j _
    by_cases e : j = i
    · rw [stage,ite_eq_left e]; exact pairEntry_comm _ _
    · simp [stage,e,Matrix.one_apply,eq_comm]
  have sq : M * M = 1 := by
    have hs (j : Fin a) : stage i j * stage i j = 1 := by
      by_cases e : j = i
      · simp only [stage,ite_eq_left e]; exact Plan.pairEntry_mul_self
      · simp [stage,e]
    unfold M; rw [single_conversion,← tensorMatrix_mul]
    simp only [← tensorMatrix_mul,hs,tensorMatrix_one]
  have adj : (complexPlan h (.child i))ᴴ = complexPlan h (.child i) := by
    ext x y
    change star ((M y x : ℚ) : ℂ) = ((M x y : ℚ) : ℂ)
    rw [symm]; simp
  rw [adj]
  change M.map (Rat.castHom ℂ) * M.map (Rat.castHom ℂ) = _
  rw [← Matrix.map_mul,sq,Matrix.map_one _ (map_zero _) (map_one _)]

def lineVec (x : Addr a h → ℚ) : EuclideanSpace ℂ (Addr a h) := WithLp.toLp 2 (up x)

theorem axis_vec (i : Fin a) (x : Addr a h → ℚ) : lineVec (axisQ i x) =
    Matrix.toEuclideanLin (𝕜 := ℂ) (complexPlan h (.child i)) (lineVec x) := by
  ext1 j
  change ((axisQ i x j : ℚ) : ℂ) = (complexPlan h (.child i) *ᵥ up x) j
  simp only [axisQ,complexPlan,mulVec,dotProduct,up,Matrix.map_apply,Rat.coe_castHom,Rat.cast_sum,Rat.cast_mul]

theorem axis_gap (i : Fin a) (x y : Addr a h → ℚ) :
    ‖lineVec (axisQ i x) - lineVec (axisQ i y)‖ = ‖lineVec x - lineVec y‖ := by
  rw [axis_vec,axis_vec,← map_sub]
  exact norm_matrix_unitary _ (axis_unitary i) _

theorem spine_empty (x : Addr a h → ℚ) : spineQ [] x = x := by
  change oneRow (Plan.eval h KernelPass.identity) *ᵥ x = x
  rw [oneRow_identity,one_mulVec]

theorem spine_push (l : List (Fin a)) (i : Fin a) (x : Addr a h → ℚ) :
    spineQ (l ++ [i]) x = axisQ i (spineQ l x) := by
  rw [spineQ,List.reverse_append]
  change oneRow (Plan.eval h (.child i) * (fullConversion l.reverse).eval h) *ᵥ x = _
  rw [oneRow_mul,← mulVec_mulVec]; rfl

#print axioms axis_gap
#print axioms spine_push
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
