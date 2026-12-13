/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePairWidths
import AdaptiveNativePairExact

namespace AdaptiveTape.NativePairStage
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
open NativeFieldCommon NativeFieldRowRate NativeFieldScan NativeLiveFieldStep
noncomputable section
namespace Job
variable (j : Job)

def common : CommonFieldInput j.k j.w :=
  ⟨(j.field,j.n),rfl,j.hd.symm,j.aligned_len.symm,
    fun r h => (j.hdst r h).1,fun r h => (j.data.2.1 r h).1,
    fun r h => (j.hdst r h).2,fun r h => (j.data.2.1 r h).2,j.hp,j.ha⟩

theorem budget (C e : ℕ) :
    size j.field + scanTimeCommon C e j.field ≤ (200+2*(C*25^e))*j.meter (2*e+2) := by
  let M := j.base^(2*e+2)
  have hpos : 1 ≤ j.base := by unfold base; omega
  have hs : j.base^2 ≤ M := Nat.pow_le_pow_right hpos (by omega)
  have hn : j.base ≤ j.base^2 := by simpa using Nat.pow_le_pow_right hpos (show 1 ≤ 2 by decide)
  have hkw : j.k*j.w ≤ j.base^2 := by
    rw [sq]; exact Nat.mul_le_mul (by unfold base; omega) (by unfold base; omega)
  have hk : j.k ≤ j.base := by unfold base; omega
  have hw : j.w ≤ j.base := by unfold base; omega
  have htpl : size (j.p,j.a) ≤ 7*j.base^2 := by
    simp only [size_prod,wordSize_eq]; have := j.hp; have := j.ha; omega
  have hpad : paddedWidth j.k j.w ≤ 17*j.base^2 := by
    unfold paddedWidth; rw [Nat.mul_assoc]; omega
  have hpow : commonBudget C e (j.p,j.a) (shortK j.field) (shortW j.field) ≤ C*25^e*M := by
    refine (commonBudget_mono (shortK_le j.common) (shortW_le j.common)).trans ?_
    unfold commonBudget
    have h := Nat.pow_le_pow_left (show size (j.p,j.a) + paddedWidth j.k j.w + 1 ≤
      25*j.base^2 by omega) e
    rw [mul_pow,← pow_mul] at h
    rw [Nat.mul_assoc C]
    exact Nat.mul_le_mul_left C (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by omega))))
  have hm : 1 ≤ M := by omega
  have H : j.n+1 ≤ j.meter (2*e+2) := Nat.le_mul_of_pos_right _ hm
  have hl : j.meter 2 ≤ j.meter (2*e+2) := Nat.mul_le_mul_left _ hs
  have hsize : size j.field ≤ 40*j.meter (2*e+2) := by
    have h : size j.field = size j.side + size j.aligned + 3 := by
      simp only [field,side,size_prod,size_nil]; omega
    have := j.side_size; have := j.aligned_size; omega
  have hA : size (alignedRecords j.field) ≤ 19*j.meter (2*e+2) := by
    have h : size (alignedRecords j.field) ≤ j.n*(paddedWidth j.k j.w+1)+1 := alignedSize_le j.common
    have h' := Nat.mul_le_mul (Nat.le_succ j.n) (show paddedWidth j.k j.w+1 ≤ 18*M by omega)
    rw [Nat.mul_left_comm (j.n+1) 18] at h'
    change _ ≤ 18*j.meter (2*e+2) at h'
    omega
  have hB : (j.n+1)*size (j.p,j.a) ≤ 7*j.meter (2*e+2) := by
    rw [meter,Nat.mul_left_comm 7]; exact Nat.mul_le_mul_left _ (by omega)
  have hD := Nat.mul_le_mul (Nat.le_succ j.n) hpow
  rw [Nat.mul_left_comm (j.n+1) (C*25^e)] at hD
  change j.n*_ ≤ C*25^e*j.meter (2*e+2) at hD
  rw [scanTimeCommon_accounted]
  change size j.field + (size j.field + 2*(size (alignedRecords j.field) +
    (j.dst.length+1)*size (j.p,j.a) + j.dst.length*commonBudget C e (j.p,j.a)
    (shortK j.field) (shortW j.field)) + j.dst.length) ≤ _
  rw [show j.dst.length = j.n from j.hd,Nat.add_mul 200,Nat.mul_assoc 2 (C*25^e)]
  omega
end Job

theorem run : ∃ d : ℕ, 2 ≤ d ∧ BoundedTask (fun j : Job => j.meter d) (fun j => j.meter d)
    (fun j => send (j.side,j.args)) (fun j => send j.result) := by
  obtain ⟨_,C,e,_,_,_,task,_⟩ := liveFieldStream_scan_bounded
  let K := 200+2*(C*25^e)
  refine ⟨2*e+2,by omega,(prepare.compose (task.on Job.field)).bound (K+1) (K+1) ?_ ?_⟩ <;>
    intro j <;> have h : size j.field + scanTimeCommon C e j.field ≤ K*j.meter (2*e+2) := j.budget C e <;>
    have h' : j.meter 2 ≤ j.meter (2*e+2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold Job.base; omega) (by omega))
  · change j.meter 2 + scanTimeCommon C e j.field + 1 ≤ (K+1)*(j.meter (2*e+2)+1)
    rw [Nat.succ_mul K,Nat.mul_succ K]; omega
  · change max (j.meter 2) (size j.field+scanTimeCommon C e j.field)+1 ≤ (K+1)*(j.meter (2*e+2)+1)
    rw [Nat.succ_mul K,Nat.mul_succ K]; omega

#print axioms run
end
end AdaptiveTape.NativePairStage
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
