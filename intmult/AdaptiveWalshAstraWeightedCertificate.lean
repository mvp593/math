/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedPrecision

/-! The segment certificate shared by the agenda and recursive visit proofs. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Filter
noncomputable section
set_option maxHeartbeats 1000000

/-- The ideal operator of the same segment as the rounded records. -/
def op {n : ℕ} (s : WalshTrajectorySegment n) :=
  exactInterval (fun t => walshArrayOperator (s.2 t)) 0 s.1

structure Certified {n : ℕ} (s : WalshTrajectorySegment n) (w B d : ℕ) : Prop where
  valid : ∀ t < s.1, ∀ i, (s.2 t i).Valid
  schedule : WalshArraySchedule s.2 ((2:ℝ)^w) B d 0 s.1
  contract : ‖op s‖ ≤ 1

variable {n w B d k : ℕ}

/-- Numeric premises for `absolute_precision` at the rank of a single
concatenated conversion (one higher than the child rank). -/
structure Budget (k w B d : ℕ) : Prop where
  positive : 1 ≤ k
  branch : 1 ≤ B
  joint : ((B ^ (d+1) : ℕ) : ℝ) * ((((2:ℝ)^w)^B)^(d+1))^2 ≤ 2^k

def eps (k : ℕ) : ℝ := 1 / (2:ℝ)^(68*k)

/-- Complete segments cost at most one absolute error unit in norm, even
when individual primitive instructions amplify the current bank. -/
theorem certified_output {s : WalshTrajectorySegment n} (hc : Certified s w B d)
    (hb : Budget k w B d) (vol : n ≤ 2^(2*k)) (x : Fin n → Record k)
    (hx : ‖recordArray x‖ ≤ (2:ℝ)^(17*k)) :
    let y := recordArray (walshArrayRecords s.2 x s.1)
    ‖y‖ ≤ (2:ℝ)^(19*k) ∧ ‖y - op s (recordArray x)‖ ≤ eps k ∧
      ‖y‖ ≤ ‖recordArray x‖ + eps k := by
  intro y
  have hv : (Fintype.card (Fin n) : ℝ) ≤ 2^(2*k) := by rw [Fintype.card_fin]; exact_mod_cast vol
  obtain ⟨hn,he⟩ := absolute_precision s.2 x hb.positive (one_le_pow₀ (by norm_num)) hb.branch
    hc.schedule hb.joint hv hx hc.valid s.1 le_rfl
  refine ⟨hn,he,?_⟩
  have hh : ‖op s (recordArray x)‖ ≤ ‖recordArray x‖ :=
    ((op s).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hc.contract)
  calc
    _ = ‖op s (recordArray x) + (y - op s (recordArray x))‖ := by rw [add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hh he

#print axioms certified_output
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
