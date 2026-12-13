/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeBalanced

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
open Lift
noncomputable section
set_option maxHeartbeats 620000
variable {k b : ℕ} {ι : Type}

def cost (k b n : ℕ) (d : ℝ) := ((b:ℝ)+1)^n * (d + 2 * spike (61*k))

theorem grow_cost (k b n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    2 * spike (61*k) + (b * cost k b n d + d) ≤ cost k b (n+1) d := by
  have e := grow b n (d + 2 * spike (61*k)) (by unfold spike; positivity)
  unfold cost; linarith only [e]

theorem norm_affine (b : ℕ) (x y : ℂ) {U V : ℝ} (hx : ‖x‖ ≤ U) (hy : ‖y‖ ≤ V) :
    ‖(b:ℂ) * x + y‖ ≤ b*U+V := by
  refine (norm_add_le _ _).trans (add_le_add ?_ hy)
  rw [norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)

variable (x : ι → Record k) (y : ι → ℂ) {U ε : ℝ}

theorem balanced_fold (hu : 0 ≤ U) (he : 0 ≤ ε) (hx : ∀ i, ‖value k (x i)‖ ≤ U)
    (err : ∀ i, ‖value k (x i) - y i‖ ≤ ε) (l : List ι) (fit : cost k b l.length U ≤ (2:ℝ)^(24*k)) :
    let a := go (exactFraction (b:ℚ)) (trim ∘ x) l
    ‖full a‖ ≤ cost k b l.length U ∧ ‖full a - exactGo b y l‖ ≤ cost k b l.length ε := by
  induction l with
  | nil =>
    simp only [go,exactGo,List.reverse_nil,List.foldl_nil,List.foldr_nil,full,value_zero,mul_zero,
      sub_zero,norm_zero,List.length_nil,cost,pow_zero,one_mul]
    unfold spike; constructor <;> positivity
  | cons i l ih =>
    rw [List.length_cons] at fit
    have small : cost k b l.length U ≤ cost k b (l.length+1) U := by
      unfold cost
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) (Nat.le_succ _))
        (by unfold spike; positivity)
    obtain ⟨mag,e⟩ := ih (small.trans fit)
    let a := go (exactFraction (b:ℚ)) (trim ∘ x) l
    have bound := norm_affine b (full a) (value k (x i)) mag (hx i)
    have room : ‖(b:ℂ) * full a + value k (x i)‖ + spike (61*k) ≤ (2:ℝ)^(24*k) := by
      refine le_trans ?_ ((grow_cost k b l.length U hu).trans fit)
      have hp : 0 ≤ spike (61*k) := by unfold spike; positivity
      linarith only [bound,hp]
    have localErr := balanced_step b a (x i) room
    have cons : go (exactFraction (b:ℚ)) (trim ∘ x) (i :: l) =
        walshGrainMulAdd (exactFraction (b:ℚ)) a (trim (x i)) := by
      simp only [a,go,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,Function.comp_apply]
    dsimp only
    rw [cons,List.length_cons]
    constructor
    · exact (norm_le_norm_sub_add _ _).trans ((add_le_add localErr bound).trans (grow_cost k b l.length U hu))
    · refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add localErr ?_).trans
        (grow_cost k b l.length ε he))
      change ‖(b:ℂ)*full a + value k (x i) - ((b:ℂ)*exactGo b y l + y i)‖ ≤ _
      rw [add_sub_add_comm,← mul_sub]
      exact norm_affine b _ _ e (err i)

/-- The error on an inverse child is multiplied only by the true polynomial
lift gain. All 9k compensation has cancelled before that error enters. -/
theorem balanced_leg {n : ℕ} (f : Fin n → Record k) (z : Fin n → ℂ)
    (hu : 0 ≤ U) (he : 0 ≤ ε) (hx : ∀ i, ‖value k (f i)‖ ≤ U)
    (err : ∀ i, ‖value k (f i) - z i‖ ≤ ε) (fit : cost k b n U ≤ (2:ℝ)^(24*k)) :
    ‖value k (realLeg b (trim ∘ f)) - (∑ i, (b:ℂ)^i.val * z i)‖ ≤
      spike (70*k) + cost k b n ε := by
  have h := balanced_fold f z hu he hx err (List.finRange n) (b := b) (by simpa using fit)
  rw [List.length_finRange,exactGo_finite] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (boost_error _ (h.1.trans fit)) h.2)

#print axioms balanced_leg
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
