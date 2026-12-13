/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshEmittedPrecision
import AdaptiveWalshLiveSampleBank

/-! Absolute grid faults on the executed rational array, including first-overflow
control. In contrast to a relative-error envelope, this permits compensated
readout. The *product* of the number of faults and the interval gain is budgeted. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot FixedPoint Filter
noncomputable section
set_option maxHeartbeats 1000000

/-- An exponent for any fixed power of the width suffices, including for the
bit lengths of the exact coefficients. The rank may include extra levels
per recursive call; it need not equal the rank of the physical shape. -/
theorem joint_budget (p m e : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ w B d : ℕ,
      w ≤ walshBatchWidth k ^ p → B ≤ walshBatchWidth k ^ m →
      d + 1 ≤ (Nat.log 2 k + 1) * walshBatchWidth k ^ e →
      ((B ^ (d+1) : ℕ) : ℝ) * ((((2:ℝ)^w)^B)^(d+1))^2 ≤ 2^k := by
  filter_upwards [walshBatchWidth_pow_fits (e + (m + (p + 1)))] with k hk w B d hw hB hd
  let W := walshBatchWidth k
  have hW : 3 ≤ W := by
    have h := walshRectangleWordWidth_succ_le_batch k
    unfold walshRectangleWordWidth at h
    unfold W; omega
  have hw' : 1 + 2*w ≤ W^(p+1) := by
    rw [pow_succ]
    have h := Nat.mul_le_mul_left (W^p) hW
    have hw₁ : 1 ≤ W^p := Nat.pow_pos (by omega)
    change w ≤ W^p at hw
    omega
  have hnat : B*(d+1) + w*B*(d+1)*2 ≤ k := by
    calc
      _ = (d+1) * (B * (1+2*w)) := by ring
      _ ≤ ((Nat.log 2 k + 1) * W ^ e) * (W ^ m * W ^ (p+1)) :=
        Nat.mul_le_mul hd (Nat.mul_le_mul hB hw')
      _ = _ := by
        show _ = (Nat.log 2 k + 1) * W ^ (e + (m + (p + 1)))
        rw [pow_add W e, pow_add W m, Nat.mul_assoc]
      _ ≤ k := hk.trans (Nat.div_le_self _ _)
  have hcount : ((B ^ (d+1) : ℕ) : ℝ) ≤ (2:ℝ)^(B*(d+1)) := by
    rw [pow_mul]
    exact_mod_cast Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := B)).le (d+1)
  apply (mul_le_mul_of_nonneg_right hcount (by positivity : (0:ℝ) ≤ ((((2:ℝ)^w)^B)^(d+1))^2)).trans
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by simpa only [Nat.mul_assoc] using hnat)

/-- Bound the two *integer* components, not merely their interpreted rationals. -/
theorem grain_bound {k : ℕ} (hk : 1 ≤ k) (x : Record k)
    (hx : ‖value k x‖ ≤ (2:ℝ)^(19*k)) :
    |(Grid.aspect x).re| ≤ ((2 ^ (96*k-5) : ℕ) : ℤ) ∧
    |(Grid.aspect x).im| ≤ ((2 ^ (96*k-5) : ℕ) : ℤ) := by
  have comp (a : ℤ) (ha : |(a:ℝ) / 2^fractionBits k| ≤ (2:ℝ)^(19*k)) :
      |a| ≤ ((2 ^ (96*k-5) : ℕ) : ℤ) := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ fractionBits k)] at ha
    have h := (div_le_iff₀ (by positivity : (0:ℝ) < 2 ^ fractionBits k)).mp ha
    rw [← pow_add] at h
    have h' : |(a:ℝ)| ≤ (2:ℝ)^(96*k-5) :=
      h.trans (pow_le_pow_right₀ (by norm_num) (by unfold fractionBits; omega))
    exact_mod_cast h'
  constructor
  · apply comp; rw [← walshLiveSampleRecord_meaning k x]
    exact (Complex.abs_re_le_norm _).trans hx
  · apply comp; rw [← walshLiveSampleRecord_meaning_im k x]
    exact (Complex.abs_im_le_norm _).trans hx

variable {ι : Type*} [Fintype ι]

/-- Per-stage absolute L² defect at a guarded input. `hop` bounds the exact
operator at that stage; no bound on the rounded output is hypothesized. -/
theorem stage_fault {k : ℕ} (row : ι → WalshArrayEntry ι) (x : ι → Record k)
    (volume : (Fintype.card ι : ℝ) ≤ 2^(2*k)) (hv : ∀ a, (row a).Valid)
    (hop : ‖walshArrayOperator row‖ ≤ (2:ℝ)^k)
    (hx : ‖recordArray x‖ ≤ (2:ℝ)^(19*k)) :
    ‖recordArray (fun r => (row r).rounded x) - walshArrayOperator row (recordArray x)‖ ≤
      (2:ℝ)^k * (1 / (2:ℝ)^(70*k)) := by
  let z := recordArray (fun r => (row r).rounded x) - walshArrayOperator row (recordArray x)
  let u := 1 / (2:ℝ)^(70*k)
  have hu : 0 ≤ u := by unfold u; positivity
  have coord (r : ι) : ‖z r‖ ≤ u := by
    have fits : ‖(walshArrayOperator row (recordArray x)) r‖ ≤ (2:ℝ)^(24*k) := calc
      _ ≤ ‖walshArrayOperator row (recordArray x)‖ := PiLp.norm_apply_le _ _
      _ ≤ _ := (walshArrayOperator row).le_opNorm _
      _ ≤ (2:ℝ)^k * 2^(19*k) := mul_le_mul hop hx (norm_nonneg _) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    change ‖value k ((row r).rounded x) - (walshArrayOperator row (recordArray x)) r‖ ≤ _
    rw [walshArrayOperator_apply] at fits ⊢
    have hq := hv r
    generalize row r = a at fits hq ⊢
    cases a with
    | copy i =>
      change ‖value k (x i) - value k (x i)‖ ≤ u
      rwa [sub_self, norm_zero]
    | mulAdd q i j =>
      exact walshFixedPointMulAdd_accuracy q (x i) (x j) hq (walshFixedPoint_headroom _ fits)
  change ‖z‖ ≤ (2:ℝ)^k * u
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, ← pow_mul, Nat.mul_comm k 2]
  calc
    _ ≤ ∑ _i : ι, u^2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (coord i) _
    _ = (Fintype.card ι : ℝ) * u^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right volume (sq_nonneg _)

/-- Absolute error and headroom simultaneously for *all* reached prefixes. -/
theorem absolute_precision (plan : ℕ → ι → WalshArrayEntry ι) {N k : ℕ} {A : ℝ} {B d : ℕ}
    (x : ι → Record k) (hk : 1 ≤ k) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h : WalshArraySchedule plan A B d 0 N)
    (joint : ((B ^ (d+1) : ℕ) : ℝ) * ((A^B)^(d+1))^2 ≤ 2^k)
    (volume : (Fintype.card ι : ℝ) ≤ 2^(2*k))
    (hx : ‖recordArray x‖ ≤ (2 : ℝ)^(17*k))
    (valid : ∀ i < N, ∀ r, (plan i r).Valid) :
    let op i := walshArrayOperator (plan i)
    let traj j := recordArray (walshArrayRecords plan x j)
    ∀ j ≤ N, ‖traj j‖ ≤ (2 : ℝ)^(19*k) ∧
      ‖traj j - exactInterval op 0 j (recordArray x)‖ ≤ 1 / (2 : ℝ)^(68*k) := by
  intro op traj
  let G := ((A^B)^(d+1))^2
  let δ := (2:ℝ)^k * (1 / (2:ℝ)^(70*k))
  have hG : 0 ≤ G := sq_nonneg _
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hd := nestedInterval_bounds op hA hB h.nestedInterval
  have gain (j : ℕ) (hj : j ≤ N) (i : ℕ) (hi : i ≤ j) :
      ‖exactInterval op i (j-i)‖ ≤ G := by simpa only [Nat.zero_add] using hd.2.2.2 i j hi hj
  have small : G ≤ (2:ℝ)^k := by
    have hp : (1:ℝ) ≤ ((B ^ (d+1) : ℕ) : ℝ) := by exact_mod_cast (Nat.pow_pos hB : 1 ≤ B^(d+1))
    exact (le_mul_of_one_le_left hG hp).trans joint
  have total : (N:ℝ)*(G*δ) ≤ 1 / (2:ℝ)^(68*k) := by
    have hN : (N:ℝ)*G ≤ 2^k :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd.1) hG).trans joint
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right hN hδ).trans
    unfold δ
    rw [← mul_assoc, ← pow_add, ← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [← pow_add, one_mul, show k+k+68*k=70*k by omega]
  have margin : (2:ℝ)^(18*k) + (N:ℝ)*(G*δ) ≤ 2^(19*k) := by
    have hunit : 1 / (2:ℝ)^(68*k) ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
    calc
      _ ≤ (2:ℝ)^(18*k) + 2^(18*k) :=
        add_le_add le_rfl (total.trans (hunit.trans (one_le_pow₀ (by norm_num))))
      _ = (2:ℝ)^(18*k+1) := by rw [pow_succ]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have exactBound (j : ℕ) (hj : j ≤ N) : ‖exactInterval op 0 j (traj 0)‖ ≤ (2:ℝ)^(18*k) := by
    have hp : ‖exactInterval op 0 j‖ ≤ (2:ℝ)^k := by simpa using (gain j hj 0 (Nat.zero_le _)).trans small
    apply ((exactInterval op 0 j).le_opNorm _).trans
    apply (mul_le_mul hp hx (norm_nonneg _) (by positivity)).trans
    rw [← pow_add, show k+17*k=18*k by omega]
  have fault (i : ℕ) (hi : i < N) (hg : ‖traj i‖ ≤ (2:ℝ)^(19*k)) :
      ‖traj (i+1) - op i (traj i)‖ ≤ δ := by
    have hop : ‖op i‖ ≤ (2:ℝ)^k := by
      simpa [exactInterval, show i+1-i=1 by omega] using (gain (i+1) hi i (Nat.le_succ _)).trans small
    exact stage_fault (plan i) (walshArrayRecords plan x i) volume (valid i hi) hop hg
  intro j hj
  obtain ⟨norm,err⟩ := guardedInterval_fault_bound op traj N hG hδ margin exactBound
    (fun t ht i hi => gain t ht (i+1) hi) fault j hj
  exact ⟨norm,err.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj)
    (mul_nonneg hG hδ)).trans total)⟩

#print axioms joint_budget
#print axioms grain_bound
#print axioms stage_fault
#print axioms absolute_precision
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
