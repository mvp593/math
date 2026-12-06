/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateSplit
import IntegerFactoring.CandidateOrderSchedule
import IntegerFactoring.DivisorAdapter
import IntegerFactoring.FactoringScheduleMachine
import IntegerFactoring.PresieveMachine

namespace IntegerFactoring

open Groundwork

def generatorCutoff (k bits : Nat) : Nat := (1000 * (k + bits + 1)) ^ 6

def factoringBases (k n : Nat) : List Nat := List.range' 1 (generatorCutoff k (factoringLog n))

theorem factoringBases_length (k n : Nat) :
    (factoringBases k n).length = generatorCutoff k (factoringLog n) := by
  simp [factoringBases]

theorem factoringBases_polyT (k : Nat) : PolyT (factoringBases k) := by
  have hbase : Unary (fun n => 1000 * (k + factoringLog n + 1)) :=
    (Unary.const 1000).mul (((Unary.const k).add factoringLog_unary).add (Unary.const 1))
  have hpow (e : Nat) : Unary (fun n => (1000 * (k + factoringLog n + 1)) ^ e) := by
    induction e with
    | zero => exact Unary.const 1
    | succ e ih =>
      exact (ih.mul hbase).congr (fun n => by simp only [Nat.pow_succ])
  exact (PolyT.comp rangeOne_polyT (hpow 6)).congr (fun n => by simp [factoringBases, generatorCutoff])

/-- On cofactors below a fixed threshold, a bounded trial scan gives the answer. -/
def withTrialFallback (threshold : Nat) (run : Nat → Option Nat) (n : Nat) : Option Nat :=
  if n < threshold then boundedPresieve n 0 threshold 0 else run n

theorem withTrialFallback_spec (threshold : Nat) (run : Nat → Option Nat)
    (hlarge : ∀ n, threshold ≤ n → 2 ≤ n →
      (run n).elim n.Prime (fun d => 2 ≤ d ∧ d < n ∧ d ∣ n)) {n : Nat} (hn : 2 ≤ n) :
    (withTrialFallback threshold run n).elim n.Prime (fun d => 2 ≤ d ∧ d < n ∧ d ∣ n) := by
  by_cases hs : n < threshold
  · unfold withTrialFallback
    rw [if_pos hs]
    cases he : boundedPresieve n 0 threshold 0 with
    | some d => exact boundedPresieve_sound he
    | none =>
      change n.Prime
      by_contra hc
      have hlt := (Nat.not_prime_iff_minFac_lt hn).mp hc
      have hprime := Nat.minFac_prime (by omega : n ≠ 1)
      have hgt := boundedPresieve_forces_large he hprime.two_le hlt (Nat.minFac_dvd n)
      omega
  · simpa [withTrialFallback, hs] using hlarge n (by omega) hn

theorem withTrialFallback_polyT {α : Type} [Enc α] (threshold : Nat)
    (run : α → Nat → Option Nat) (hr : PolyT (fun p : α × Nat => run p.1 p.2)) :
    PolyT (fun p : α × Nat => withTrialFallback threshold (run p.1) p.2) := by
  have htrial : PolyT (fun p : α × Nat => boundedPresieve p.2 0 threshold 0) := by
    have h : PolyT (fun p : α × Nat => boundedPresieve p.2 0 (List.replicate threshold ()).length 0) :=
      PolyT.comp boundedPresieve_polyT (PolyT.prodMk (PolyT.snd PolyT.id')
        (PolyT.const (0, List.replicate threshold (), ([] : List Unit))))
    exact h.congr (fun _ => by simp)
  unfold withTrialFallback
  exact PolyT.ite' (by fun_prop) htrial hr

def scheduledFactoringDivisor (threshold k : Nat)
    (recover : Nat → Nat → (List Int × List Int) → Option CandidateAnswer) : Nat → Option Nat :=
  withTrialFallback threshold (fun n => tryFactoringDivisor n (recover n) (factoringBases k n))

theorem scheduledFactoringDivisor_spec (threshold k : Nat)
    (recover : Nat → Nat → (List Int × List Int) → Option CandidateAnswer)
    (hgen : ∀ n, threshold ≤ n → 2 ≤ n → Subgroup.closure (listedUnits n (factoringBases k n)) = ⊤)
    (hcover : ∀ n, threshold ≤ n → 2 ≤ n → ¬ n.Prime → factoringPresieve n = none →
      DenseFactoringHits n (recover n)) {n : Nat} (hn : 2 ≤ n) :
    (scheduledFactoringDivisor threshold k recover n).elim n.Prime (fun d => 2 ≤ d ∧ d < n ∧ d ∣ n) := by
  apply withTrialFallback_spec threshold _ ?_ hn
  intro m hlarge hm
  exact tryFactoringDivisor_spec (fun hc => tryFactoringDivisor_of_dense_coverage hm hc
    (hgen m hlarge hm) (hcover m hlarge hm hc))

theorem minimumFromScheduledDivisor_correct (threshold k : Nat)
    (recover : Nat → Nat → (List Int × List Int) → Option CandidateAnswer)
    (hgen : ∀ n, threshold ≤ n → 2 ≤ n → Subgroup.closure (listedUnits n (factoringBases k n)) = ⊤)
    (hcover : ∀ n, threshold ≤ n → 2 ≤ n → ¬ n.Prime → factoringPresieve n = none →
      DenseFactoringHits n (recover n)) (n : Nat) :
    minimumFromDivisor (scheduledFactoringDivisor threshold k recover) n = n.minFac :=
  minimumFromDivisor_correct _ (fun _ hm => scheduledFactoringDivisor_spec threshold k recover hgen hcover hm) n

def scheduledFactoringMinimum (threshold k : Nat) : Nat → Nat :=
  minimumFromDivisor (scheduledFactoringDivisor threshold k recoverFactoringOrder)

/-- The concrete candidate and driver return the smallest factor once the
generation and density theorems hold above the small-input threshold. -/
theorem scheduledFactoringMinimum_correct (threshold k : Nat)
    (hgen : ∀ n, threshold ≤ n → 2 ≤ n → Subgroup.closure (listedUnits n (factoringBases k n)) = ⊤)
    (hcover : ∀ n, threshold ≤ n → 2 ≤ n → ¬ n.Prime → factoringPresieve n = none →
      DenseFactoringHits n (recoverFactoringOrder n)) (n : Nat) :
    scheduledFactoringMinimum threshold k n = n.minFac :=
  minimumFromScheduledDivisor_correct threshold k recoverFactoringOrder hgen hcover n

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
