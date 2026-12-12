/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Weighted.BankEnumeration
import Submission.Weighted.NearBankEnumeration
import Submission.ThreeSum.TernaryEuler

/-! Integral caller schedule. The cache score is distinct from ordinary degree.
These statements certify the actual natural cutoffs, including crossing slack.
-/
namespace ThreeSum.WeightedSchedule
open TernaryJointType WeightedBankEnumeration

def fixedLength (m : ℕ) : ℕ := 600000000000000000000*m
def fixedPi (m : ℕ) : DigitType :=
  ![487233544661782305594*m,95190656671361034048*m,17575798666856660358*m]
def fixedAlpha (m : ℕ) : DigitType :=
  ![540687472553081709404*m,53453927891299403810*m,5858599555618886786*m]
def sourceRank (m : ℕ) : ℕ := 65171127002537177382*m
def bankCut (m : ℕ) : ℕ := 208583773991487092477036400000000000000000000*m
def dropBudget (m : ℕ) : ℕ := 13761895979881286928588753757614465937841904*m
def treeBudget (m : ℕ) : ℕ := dropBudget m+3413539902549447179746663

theorem fixedPi_total (m : ℕ) : ∑ d : Fin 3, fixedPi m d = fixedLength m := by
  simp [Fin.sum_univ_three,fixedPi,fixedLength]; omega

theorem fixedAlpha_total (m : ℕ) : ∑ d : Fin 3, fixedAlpha m d = fixedLength m := by
  simp [Fin.sum_univ_three,fixedAlpha,fixedLength]; omega

theorem thirds (m : ℕ) : fixedPi m 2=3*fixedAlpha m 2 := by
  simp [fixedPi,fixedAlpha]; omega

theorem marginal_schedule (m : ℕ) :
    fixedAlpha m 0=fixedPi m 0+fixedPi m 1/2+fixedPi m 2/3 ∧
    fixedAlpha m 1=fixedPi m 1/2+fixedPi m 2/3 := by
  simp [fixedPi,fixedAlpha]; omega

theorem cacheCost_counts {N : ℕ} (Q : TritWord N) :
    cacheCost Q=1705524319087108937388754*digitCount Q 1+3413539902549447179746664*digitCount Q 2 := by
  unfold cacheCost WeightedCache.cost digitCount
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  generalize Q i=d
  fin_cases d <;> norm_num <;> decide

theorem rank_counts {N : ℕ} (Q : TritWord N) :
    TernaryBank.rank Q=digitCount Q 1+2*digitCount Q 2 := by
  unfold TernaryBank.rank digitCount
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  generalize Q i=d
  fin_cases d <;> norm_num <;> decide

theorem same_type_cost {N : ℕ} {Q R : TritWord N} {π : DigitType}
    (hQ : HasType Q π) (hR : HasType R π) : cacheCost Q=cacheCost R := by
  rw [cacheCost_counts,cacheCost_counts,hQ 1,hQ 2,hR 1,hR 2]

theorem source_rank {m : ℕ} {A : TritWord (fixedLength m)}
    (hA : HasType A (fixedAlpha m)) : TernaryBank.rank A=sourceRank m := by
  rw [rank_counts,hA 1,hA 2]
  simp [fixedAlpha,sourceRank]; omega

theorem output_rank {m : ℕ} {Q : TritWord (fixedLength m)}
    (hQ : HasType Q (fixedPi m)) : TernaryBank.rank Q=2*sourceRank m := by
  rw [rank_counts,hQ 1,hQ 2]
  simp [fixedPi,sourceRank]; omega

theorem output_cost {m : ℕ} {Q : TritWord (fixedLength m)}
    (hQ : HasType Q (fixedPi m)) : cacheCost Q=bankCut m+dropBudget m := by
  rw [cacheCost_counts,hQ 1,hQ 2]
  simp [fixedPi,bankCut,dropBudget]; omega

theorem query_outside {m : ℕ} {Q : TritWord (fixedLength m)}
    (hm : 0<m) (hQ : HasType Q (fixedPi m)) : bankCut m<cacheCost Q := by
  rw [output_cost hQ]; unfold dropBudget; omega

theorem query_boundary {m : ℕ} {Q : TritWord (fixedLength m)}
    (hQ : HasType Q (fixedPi m)) : cacheCost Q+3413539902549447179746663-bankCut m=treeBudget m := by
  rw [output_cost hQ]; unfold treeBudget; omega

theorem base_layer_covered (m : ℕ) : 3413539902549447179746664*sourceRank m≤2*bankCut m := by
  unfold sourceRank bankCut; omega

theorem source_rank_bounded (m : ℕ) : sourceRank m≤2*fixedLength m := by
  unfold sourceRank fixedLength; omega

end ThreeSum.WeightedSchedule
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
