/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedLayout
import AdaptiveWalshPacketNorm

/-! Every MAC of the generated scaled row uses the true `70k+1` grid. The
full physical bank (including padding) is controlled before conversion. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode
open WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 900000

variable {k n : ℕ} {p : Parent}

def foldCharge (k : ℕ) := (walshShiftCount k : ℝ) * (1 / (2:ℝ)^(70*k))

theorem scale_cap (hlog : 4076863488 ≤ Nat.clog 2 (2+k)) (l : Check k) :
    walshScaledScale k l.val + 6 * walshShiftDegree k ^ 2 ≤ k ∧
    walshScaledScale k l.val + 2 ≤ k ∧ walshScaledScale k l.val ≤ fractionBits k := by
  have hcrit := criterion_of_log_two k hlog
  have hd : 2^2 ≤ walshShiftDegree k ^ 2 := Nat.pow_le_pow_left (two_le_shiftDegree k) _
  have hc := walshScaledScale_le_criterion (k := k) (by omega) l.isLt
  unfold fractionBits; omega

theorem foldCharge_le_one (hlog : 4076863488 ≤ Nat.clog 2 (2+k)) : foldCharge k ≤ 1 := by
  have h := criterion_of_log_two k hlog
  unfold foldCharge
  rw [shiftCount_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, mul_one]
  exact (div_le_one (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (by omega))

theorem norm_le_sqrt (x : EuclideanSpace ℂ (Fin n)) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i, ‖x i‖ ≤ r) : ‖x‖ ≤ Real.sqrt n * r := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  simpa only [Fintype.card_fin] using sum_norm_sq_le_of_bound x r hr h

theorem sqrt_le (v : n ≤ 2^(2*k)) : Real.sqrt n ≤ (2:ℝ)^k := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [← pow_mul,Nat.mul_comm k 2]; exact_mod_cast v

def exactRow (x : p.Bank) (l : Check p.k) (j : Fin (sites p)) : ℂ :=
  (((2:ℝ)^walshScaledScale p.k l.val)⁻¹ : ℝ) *
    ∑ b : Shift p.k, (b.val:ℂ)^l.val * value p.k (gather p x b j)

def idealFormed (x : p.Bank) : EuclideanSpace ℂ (Fin (extent p)) :=
  WithLp.toLp 2 (store p (exactRow x))

/-- The moment column bound pays all intermediate MACs of this row, not
just the last exact sum. -/
theorem row_budget (hlog : 4076863488 ≤ Nat.clog 2 (2+p.k)) (x : p.Bank)
    (hx : ∀ i, ‖value p.k (x i)‖ ≤ (2:ℝ)^(16*p.k)) (l : Check p.k) (j : Fin (sites p)) :
    let r := ∑ b : Shift p.k, ‖(b.val:ℂ)^l.val * value p.k (gather p x b j)‖
    r + foldCharge p.k ≤ (2:ℝ)^(24*p.k) ∧
      ‖exactRow x l j‖ + foldCharge p.k ≤ (2:ℝ)^(16*p.k) := by
  intro r
  have hc := criterion_of_log_two _ hlog
  have hk : 1 ≤ p.k := by omega
  have h := (scale_cap hlog l).1
  have hcol := two_mul_momentLaneColumn_le_two_pow (k := p.k) (l := l.val)
    (d := walshScaledScale p.k l.val) le_rfl
  let S := (2:ℝ)^(16*p.k)
  let D := (2:ℝ)^walshScaledScale p.k l.val
  have ds : 0 < D := by unfold D; positivity
  have ss : 2 ≤ S := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ 16*p.k by omega)
  have hr : r ≤ D/2*S := by
    calc
      _ ≤ ∑ b : Shift p.k, (b.val:ℝ)^l.val*S := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hx _) (by positivity)
      _ = momentLaneColumn p.k l.val * S := by rw [← Finset.sum_mul]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold D; linarith only [hcol]) (by linarith)
  have hf := foldCharge_le_one hlog
  constructor
  · have hm : D/2 ≤ (2:ℝ)^p.k := (half_le_self ds.le).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have h₁ := hr.trans (mul_le_mul_of_nonneg_right hm (show 0 ≤ S by linarith))
    have h₂ : (2:ℝ)^p.k * S = 2^(17*p.k) := by
      unfold S; rw [← pow_add,show p.k+16*p.k=17*p.k by omega]
    rw [h₂] at h₁
    calc
      _ ≤ (2:ℝ)^(17*p.k) + 2^(17*p.k) := add_le_add h₁ (hf.trans (one_le_pow₀ (by norm_num)))
      _ = (2:ℝ)^(17*p.k+1) := by rw [pow_succ]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  · have ht : ‖exactRow x l j‖ ≤ S/2 := by
      unfold exactRow
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ds)]
      apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hr) (inv_pos.mpr ds).le).trans
      field_simp
      exact le_rfl
    change _ ≤ S
    linarith only [ht,ss,hf]

theorem formedRow_point (hlog : 4076863488 ≤ Nat.clog 2 (2+p.k)) (x : p.Bank)
    (hx : ∀ i, ‖value p.k (x i)‖ ≤ (2:ℝ)^(16*p.k)) (l : Check p.k) (j : Fin (sites p)) :
    ‖value p.k (formedRow x l j)‖ ≤ (2:ℝ)^(16*p.k) ∧
      ‖value p.k (formedRow x l j) - exactRow x l j‖ ≤ foldCharge p.k := by
  have he : ‖value p.k (formedRow x l j) - exactRow x l j‖ ≤ foldCharge p.k :=
    walshScaledRow_accuracy _ (gather p x) l (fun u => (row_budget hlog x hx l u).1) j
  refine ⟨?_,he⟩
  apply (norm_le_norm_sub_add _ (exactRow x l j)).trans
  rw [add_comm]
  exact (add_le_add le_rfl he).trans (row_budget hlog x hx l j).2

/-- Errors in distinct degree rows are not added pointwise: each physical
slot contains exactly one generated moment or is zero. -/
theorem formed_point (hlog : 4076863488 ≤ Nat.clog 2 (2+p.k)) (x : p.Bank)
    (hx : ∀ i, ‖value p.k (x i)‖ ≤ (2:ℝ)^(16*p.k)) (i : Fin (extent p)) :
    ‖recordArray (formed x) i‖ ≤ (2:ℝ)^(16*p.k) ∧
      ‖(recordArray (formed x) - idealFormed x) i‖ ≤ foldCharge p.k := by
  obtain ⟨⟨b,j⟩,rfl⟩ := (physical p).surjective i
  change ‖value p.k (store p (formedRow x) _)‖ ≤ _ ∧
      ‖value p.k (store p (formedRow x) _) - store p (exactRow x) _‖ ≤ _
  rw [store_physical,store_physical]
  split
  · exact formedRow_point hlog x hx _ j
  · rw [value_zero,sub_self,norm_zero]
    unfold foldCharge; constructor <;> positivity

theorem formed_norm_error (hlog : 4076863488 ≤ Nat.clog 2 (2+p.k))
    (vol : extent p ≤ 2^(2*p.k)) (x : p.Bank)
    (hx : ∀ i, ‖value p.k (x i)‖ ≤ (2:ℝ)^(16*p.k)) :
    ‖recordArray (formed x)‖ ≤ (2:ℝ)^(17*p.k) ∧
      ‖recordArray (formed x) - idealFormed x‖ ≤ Real.sqrt (extent p) * foldCharge p.k := by
  refine ⟨?_,norm_le_sqrt _ (by unfold foldCharge; positivity) (fun i => (formed_point hlog x hx i).2)⟩
  apply (norm_le_sqrt _ (by positivity) (fun i => (formed_point hlog x hx i).1)).trans
  apply (mul_le_mul_of_nonneg_right (sqrt_le vol) (by positivity)).trans
  rw [← pow_add,show p.k+16*p.k=17*p.k by omega]

#print axioms row_budget
#print axioms formedRow_point
#print axioms formed_norm_error
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
