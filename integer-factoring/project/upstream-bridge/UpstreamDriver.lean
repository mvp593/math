/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import UpstreamCoverage
import IntegerFactoring.FactoringDriver
import Cogentic.MissRank

namespace IntegerFactoring

open Cogentic

/-- The analytic results supply constants for the executable cofactor
routine, including its fallback below the common threshold. -/
theorem scheduledFactoringDivisor_of_critical_line (line : DirichletLZerosOnLine) :
    ∃ threshold k : Nat, ∀ n : Nat, 2 ≤ n →
      (scheduledFactoringDivisor threshold k recoverFactoringOrder n).elim n.Prime
        (fun d => 2 ≤ d ∧ d < n ∧ d ∣ n) := by
  obtain ⟨k, hk⟩ := polynomial_generators_from_critical_line line
  obtain ⟨bRank, rank⟩ := Construction.eventual_box_has_rank line
  obtain ⟨bCount, count⟩ := dyadic_count_from_critical_line line
  obtain ⟨bDegree, degree⟩ := factoringDegree_grows (max bCount 10004)
  let cutoff := max bRank bDegree
  let threshold := 2 ^ cutoff
  refine ⟨threshold, k, fun _ hn => scheduledFactoringDivisor_spec threshold k recoverFactoringOrder ?_ ?_ hn⟩
  · intro n _ hn
    letI : NeZero n := ⟨by omega⟩
    have hfit : n < 2 ^ factoringLog n := Nat.lt_log2_self
    exact hk n (factoringLog n) hfit
  · intro n hthreshold hn hnprime hsieve
    let bits := factoringLog n
    have hcut : cutoff ≤ n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).mpr hthreshold
    have hbits : cutoff ≤ bits := hcut.trans (Nat.le_succ _)
    have hd := degree bits ((Nat.le_max_right bRank bDegree).trans hbits)
    have hlarge : 10004 ≤ factoringDegree bits := (Nat.le_max_right bCount 10004).trans hd
    have hbCount : bCount ≤ factoringTargetBits bits := calc
      _ ≤ factoringDegree bits := (Nat.le_max_left bCount 10004).trans hd
      _ ≤ factoringHeight bits := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      _ ≤ factoringTargetBits bits := by unfold factoringTargetBits; omega
    apply denseFactoringHits_of_upstreamBoxRank (by omega) hlarge
      (count (factoringTargetBits bits) hbCount)
    intro a ha
    exact rank ((Nat.le_max_left bRank bDegree).trans hbits) hn hnprime ha (upstreamPresieve_eq_none hsieve)

theorem scheduledFactoringMinimum_of_critical_line (line : DirichletLZerosOnLine) :
    ∃ threshold k : Nat, ∀ n : Nat, scheduledFactoringMinimum threshold k n = n.minFac := by
  obtain ⟨threshold, k, hdivisor⟩ := scheduledFactoringDivisor_of_critical_line line
  exact ⟨threshold, k, minimumFromDivisor_correct _ hdivisor⟩

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
