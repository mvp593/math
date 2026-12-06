/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import FiniteMatrixBridge
import MarkingConstructionBridge
import IntegerFactoring.CandidateTargetMarking
import IntegerFactoring.ObservationMinor
import Cogentic.PeeledCandidate

namespace IntegerFactoring

open Cogentic
open scoped Matrix

/-- The upstream positive core supplies the executable finite family and
the exact observation span in the local retained mark order. -/
theorem candidateFiniteSpan_of_upstreamCore {n target : Nat} {p : Perturbation}
    {fields : List Int × List Int} {rel : Marking.Relations}
    (hn : 0 < n) (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hout : factoringCandidateFieldsOrDivisor n target p = some (.inr fields)) :
    let P := Construction.construct n target p.1.1 p.1.2 p.2.1 p.2.2
    let s := TryPair.fixedInput n target P
    ∀ x : Bool → Fin s.degree → ℝ,
      Marking.stageOne s = some rel → PositiveMarkCore s rel x →
      ∃ marks rows family,
        candidateMarkedRows n target fields = some (marks, rows) ∧
        candidateFiniteFamily n target fields = some (marks, family) ∧
        marks.map Prod.fst = rel.marks.map Int.ofNat ∧
        ∃ hw : marks.length = rel.marks.length,
          let M := bracketMarkMatrix s rel x
          Submodule.span ℝ {y : Fin (2 * s.degree - 2) → ℝ |
            ∃ z : List Int, z.length = marks.length ∧ satisfiesEquations rows z 0 ∧
              y = fun i => realObservationDot z (List.ofFn (fun k : Fin marks.length => M i (Fin.cast hw k)))} = ⊤ := by
  intro P s x hstage hcore
  obtain ⟨marks, rows, hm⟩ := candidateMarkedRows_exists_of_fields hn hlarge htarget hout
  have hpair : fields = (s.first, s.second) :=
    factoringCandidateFields_eq_upstream hn hlarge htarget hout
  have hlocal := hm
  rw [hpair] at hlocal
  have hmarkShape := (candidateMarkedRows_data hlocal).1
  have hposition : marks.map Prod.fst = rel.marks.map Int.ofNat := by
    rw [hmarkShape, ← hpair]
    exact upstreamCandidatePositions_eq hn hlarge htarget hout hstage
  have hw : marks.length = rel.marks.length := by
    simpa only [List.length_map] using congrArg List.length hposition
  have hbase (q : Nat) : q ∈ s.base ↔
      q ∈ candidateFactorBase n (candidateSieveModulus n (s.first, s.second)) :=
    upstreamFactorBase_mem_iff n target p q
  obtain ⟨_, _, ht, hr, _⟩ := Marking.rows_and_guards hstage
  obtain ⟨⟨t, ht'⟩, hspan⟩ := hcore.descent
  obtain ⟨family, hf⟩ := upstreamFiniteWitness_to_local hlocal ht.symm hr hposition hw hbase t ht'
  have hf' := hf
  rw [← hpair] at hf'
  exact ⟨marks, rows, family, hm, hf', hposition, hw,
    upstreamObservationSpan_to_local hlocal ht.symm hr hposition hw hbase _ hspan⟩

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
