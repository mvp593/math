/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFixedPointPrecision
import AdaptiveWalshPackedRational
import OAI.Computability.NearSquareRoot.PrecisionRecordArithmetic

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot

/-- A coordinate of one array instruction. Copies include the exact
layout permutations and unchanged registers. -/
inductive WalshArrayEntry (ι : Type*) where
  | copy (source : ι)
  | mulAdd (coefficient : HermiteFraction) (source accumulator : ι)

noncomputable def WalshArrayEntry.eval {ι : Type*} (entry : WalshArrayEntry ι)
    (v : ι → ℂ) : ℂ :=
  match entry with
  | .copy source => v source
  | .mulAdd q source accumulator => ((hermiteFractionValue q : ℝ) : ℂ) * v source + v accumulator

def WalshArrayEntry.rounded {ι : Type*} {k : ℕ} (entry : WalshArrayEntry ι)
    (v : ι → FixedPoint.Record k) : FixedPoint.Record k :=
  match entry with
  | .copy source => v source
  | .mulAdd q source accumulator => walshGrainMulAdd q (v source) (v accumulator)

def WalshArrayEntry.Valid {ι : Type*} (entry : WalshArrayEntry ι) : Prop :=
  match entry with
  | .copy _ => True
  | .mulAdd q _ _ => hermiteFractionValid q

private noncomputable def WalshArrayEntry.linear {ι : Type*} [Fintype ι] (entry : WalshArrayEntry ι) :
    EuclideanSpace ℂ ι →L[ℂ] ℂ :=
  let coord (r : ι) : EuclideanSpace ℂ ι →L[ℂ] ℂ := PiLp.proj 2 (fun _ : ι => ℂ) r
  match entry with
  | .copy source => coord source
  | .mulAdd q source accumulator => ((hermiteFractionValue q : ℝ) : ℂ) • coord source + coord accumulator

/-- The exact linear instruction described by the same coordinate entries
as the wrapped array update. -/
noncomputable def walshArrayOperator {ι : Type*} [Fintype ι] (entries : ι → WalshArrayEntry ι) :
    EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι :=
  let product := ContinuousLinearMap.pi (fun r => (entries r).linear)
  let toEuclidean := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => ℂ)).symm.toContinuousLinearMap
  (toEuclidean.comp product).restrictScalars ℝ

theorem walshArrayOperator_apply {ι : Type*} [Fintype ι] (entries : ι → WalshArrayEntry ι)
    (v : EuclideanSpace ℂ ι) (r : ι) : (walshArrayOperator entries v) r = (entries r).eval v := by
  change (entries r).linear v = (entries r).eval v
  cases entries r <;> rfl

/-- Add one scaled source role to a destination role at each address. The
source and destination may be the same role. -/
def walshRoleMultiplyAdd {Role Addr : Type*} [DecidableEq Role]
    (q : Addr → HermiteFraction) (source dest : Role) (r : Role × Addr) :
    WalshArrayEntry (Role × Addr) :=
  if r.1 = dest then .mulAdd (q r.2) (source, r.2) r else .copy r

/-- A role multiply-add amplifies the Euclidean norm by at most one plus
the largest coefficient magnitude, independently of the address count. -/
theorem walshRoleMultiplyAdd_opNorm {Role Addr : Type*}
    [Fintype Role] [Fintype Addr] [DecidableEq Role]
    (q : Addr → HermiteFraction) (source dest : Role) {B : ℝ} (hB : 0 ≤ B)
    (coefficient : ∀ j, |(hermiteFractionValue (q j) : ℝ)| ≤ B) :
    ‖walshArrayOperator (walshRoleMultiplyAdd q source dest)‖ ≤ 1 + B := by
  let op := walshArrayOperator (walshRoleMultiplyAdd q source dest)
  apply ContinuousLinearMap.opNorm_le_bound op (by positivity)
  intro v
  let c (j : Addr) : ℂ := ((hermiteFractionValue (q j) : ℝ) : ℂ)
  let delta := op v - v
  have added (r : Role) (j : Addr) : delta (r,j) = if r = dest then c j * v (source,j) else 0 := by
    change (op v) (r,j) - v (r,j) = _
    rw [show (op v) (r,j) = (walshRoleMultiplyAdd q source dest (r,j)).eval v from
      walshArrayOperator_apply _ _ _]
    by_cases test : r = dest <;> simp [walshRoleMultiplyAdd, WalshArrayEntry.eval, test, c]
  have support : ∑ r : Role × Addr, ‖delta r‖^2 = ∑ j : Addr, ‖c j * v (source,j)‖^2 := by
    rw [Fintype.sum_prod_type]
    have role (r : Role) : (∑ j : Addr, ‖delta (r,j)‖^2) =
        if r = dest then ∑ j : Addr, ‖c j * v (source,j)‖^2 else 0 := by
      by_cases test : r = dest <;> simp [added, test]
    simp_rw [role]
    simp
  have sourceVolume : ∑ j : Addr, ‖v (source,j)‖^2 ≤ ∑ r : Role × Addr, ‖v r‖^2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun r : Role => ∑ j : Addr, ‖v (r,j)‖^2)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ source)
  have update : ‖delta‖ ≤ B * ‖v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, support]
    calc
      _ ≤ ∑ j : Addr, B^2 * ‖v (source,j)‖^2 := by
        apply Finset.sum_le_sum
        intro j _
        have hj : ‖c j‖ ≤ B := by
          simpa only [c, Complex.norm_real, Real.norm_eq_abs] using coefficient j
        rw [norm_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hj (norm_nonneg _)) 2
      _ = B^2 * ∑ j : Addr, ‖v (source,j)‖^2 := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left sourceVolume (sq_nonneg _)
  calc
    ‖op v‖ = ‖v + delta‖ := congrArg norm (by dsimp [delta]; abel)
    _ ≤ ‖v‖ + ‖delta‖ := norm_add_le _ _
    _ ≤ ‖v‖ + B * ‖v‖ := add_le_add_right update _
    _ = _ := by ring

/-- Use the same numerator width charged by the packed scan to bound the
corresponding ordinary instruction in the precision certificate. -/
theorem walshRoleMultiplyAdd_opNorm_of_width {Role Addr : Type*}
    [Fintype Role] [Fintype Addr] [DecidableEq Role]
    (q : Addr → HermiteFraction) (source dest : Role) (b : ℕ)
    (valid : ∀ j, hermiteFractionValid (q j)) (width : ∀ j, (q j).1.2.length ≤ b) :
    ‖walshArrayOperator (walshRoleMultiplyAdd q source dest)‖ ≤ (2 : ℝ)^(b+1) := by
  have magnitude (j : Addr) : |(hermiteFractionValue (q j) : ℝ)| ≤ (2 : ℝ)^b := by
    have den : (1 : ℝ) ≤ (Bits.value (q j).2 : ℝ) := by
      exact_mod_cast (show 1 ≤ Bits.value (q j).2 from valid j)
    have absNum : |(Grid.whole (q j).1 : ℝ)| < (2 : ℝ)^(q j).1.2.length := by
      exact_mod_cast Grid.zone (q j).1
    calc
      _ = |(Grid.whole (q j).1 : ℝ)| / (Bits.value (q j).2 : ℝ) := by
        unfold hermiteFractionValue
        push_cast
        rw [abs_div, abs_of_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans den)]
      _ ≤ |(Grid.whole (q j).1 : ℝ)| := div_le_self (abs_nonneg _) den
      _ ≤ (2 : ℝ)^(q j).1.2.length := absNum.le
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (width j)
  refine (walshRoleMultiplyAdd_opNorm q source dest (by positivity) magnitude).trans ?_
  rw [pow_succ]
  linarith only [show (1 : ℝ) ≤ 2^b from one_le_pow₀ (by norm_num)]

/-- Between instructions the numerical state consists of represented
records. A multiply-add uses the same wrapped result as the tape scan. -/
def walshArrayRecords {ι : Type*} {k : ℕ} (plan : ℕ → ι → WalshArrayEntry ι)
    (initial : ι → FixedPoint.Record k) : ℕ → ι → FixedPoint.Record k
  | 0 => initial
  | i + 1 => fun r => (plan i r).rounded (walshArrayRecords plan initial i)

/-- Obtain local no-wrap and rounding estimates for the same record
trajectory that the tape operations emit. The nested certificate supplies
the one-instruction bound as well as the amplification of partial spans. -/
theorem nestedWalshArray_accuracy {ι : Type*} [Fintype ι]
    (plan : ℕ → ι → WalshArrayEntry ι) (N k : ℕ) {A : ℝ} {B d : ℕ}
    (initial : ι → FixedPoint.Record k)
    (hk : 1 ≤ k) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h : NestedInterval (fun i => walshArrayOperator (plan i)) A B d 0 N)
    (countBound : ((B^(d+1) : ℕ) : ℝ) ≤ 2^k)
    (gainBound : ((A^B)^(d+1))^2 ≤ 2^k)
    (volume : (Fintype.card ι : ℝ) ≤ 2^(2*k))
    (input : ‖FixedPoint.recordArray initial‖ ≤ (2 : ℝ)^(13*k))
    (valid : ∀ i < N, ∀ r, (plan i r).Valid) :
    let op i := walshArrayOperator (plan i)
    let traj j := FixedPoint.recordArray (walshArrayRecords plan initial j)
    ∀ j ≤ N, ‖traj j‖ ≤ (2 : ℝ)^(16*k) ∧
      ‖traj j - exactInterval op 0 j (traj 0)‖ < 1 / (2 : ℝ)^(50*k) := by
  intro op traj
  refine nestedWalsh_fixedPoint_precision op traj N k hk hA hB h countBound gainBound volume input ?_
  intro i hi hg r
  have bounds := nestedInterval_bounds op hA hB h
  have oneOp : ‖op i‖ ≤ (2 : ℝ)^k := by
    have b := (bounds.2.2.2 i (i+1) (Nat.le_succ i) hi).trans gainBound
    simpa [exactInterval, show i+1-i = 1 by omega] using b
  have fits : ‖(op i (traj i)) r‖ ≤ (2 : ℝ)^(24*k) := calc
    _ ≤ ‖op i (traj i)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖op i‖ * ‖traj i‖ := (op i).le_opNorm _
    _ ≤ (2 : ℝ)^k * (2 : ℝ)^(16*k) := mul_le_mul oneOp hg (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  have fault : ‖(traj (i+1) - op i (traj i)) r‖ ≤ 1 / (2 : ℝ)^(70*k) := by
    let before := walshArrayRecords plan initial i
    change ‖FixedPoint.value k ((plan i r).rounded before) - (op i (traj i)) r‖ ≤ _
    have row : (op i (traj i)) r = (plan i r).eval (traj i) := walshArrayOperator_apply _ _ _
    have hq := valid i hi r
    generalize plan i r = entry at row hq ⊢
    cases entry with
    | copy source =>
      rw [row]
      change ‖FixedPoint.value k (before source) - FixedPoint.value k (before source)‖ ≤ _
      rw [sub_self, norm_zero]
      positivity
    | mulAdd q source accumulator =>
      rw [row] at fits ⊢
      change ‖((hermiteFractionValue q : ℝ) : ℂ) * FixedPoint.value k (before source) +
        FixedPoint.value k (before accumulator)‖ ≤ _ at fits
      exact walshFixedPointMulAdd_accuracy q (before source) (before accumulator) hq
        (walshFixedPoint_headroom _ fits)
  exact fault.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (by positivity))

#print axioms walshArrayOperator_apply
#print axioms walshRoleMultiplyAdd_opNorm
#print axioms walshRoleMultiplyAdd_opNorm_of_width
#print axioms nestedWalshArray_accuracy

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
