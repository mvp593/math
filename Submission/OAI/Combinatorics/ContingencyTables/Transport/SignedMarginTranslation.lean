-- Repacked for the Big O Speedrun verifier (Submission layout, issue #321); see README.md.
import Submission.OAI.Combinatorics.ContingencyTables.Sampling.SmallEntries
import Submission.ContingencyTablesStatement

namespace OAI

/-! # The literal reference-row/reference-column completion translation -/

namespace ContingencyTables.CompletionTranslation

open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]









omit [Fintype I] in
lemma star_abs_le (R : Option I → ℤ) (P : Option J → ℤ) (M : ℤ)
    (hM : 0 ≤ M) (hR : ∀ i,|R i| ≤ M) (hP : ∀ j,|P j| ≤ M)
    (i : Option I) (j : Option J) :
    |star R P i j| ≤ M*((Fintype.card J:ℤ)+1) := by
  have hsum : |∑ j : J,P (some j)| ≤ (Fintype.card J:ℤ)*M := by
    calc
      _ ≤ ∑ j : J,|P (some j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : J,M := Finset.sum_le_sum (fun j _ => hP (some j))
      _ = _ := by simp
  have hsingle : M ≤ M*((Fintype.card J:ℤ)+1) := by
    nlinarith [mul_nonneg hM (Int.natCast_nonneg (Fintype.card J))]
  cases i with
  | some i =>
    cases j with
    | some j => simpa only [star,abs_zero] using (mul_nonneg hM (by positivity : 0 ≤ (Fintype.card J:ℤ)+1))
    | none => exact (hR (some i)).trans hsingle
  | none =>
    cases j with
    | some j => exact (hP (some j)).trans hsingle
    | none =>
      calc
        _ ≤ |R none|+|∑ j : J,P (some j)| := abs_sub _ _
        _ ≤ M+(Fintype.card J:ℤ)*M := add_le_add (hR none) hsum
        _ = _ := by ring

end ContingencyTables.CompletionTranslation

end OAI
