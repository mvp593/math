/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Probability.MatroidProphet.Pivots.Greedy
import OAI.Probability.MatroidProphet.CandidateFilter
import OAI.Probability.MatroidProphet.Pivots.Completeness
import Mathlib.Data.Finset.Sort

/-!
A reusable interface for the old-prefix spanning premise of pivot completeness.  It isolates
coverage of the ground set by a finite prefix from the pivot arguments themselves.
-/

namespace TightCorner

/-- Convert the exact integer-weighted role-count certificate used by the record argument into
its rational resource-slack form. Keeping this arithmetic bridge explicit makes the remaining
policy obligation purely combinatorial. -/
theorem weighted_role_card_bound_to_slack {ι : Type*} (R G₁ G₂ G₃ G₄ Z : Finset ι)
    (h : (103 : ℝ) * (G₁.card : ℝ) + (105 : ℝ) * (G₂.card : ℝ) +
      (105 : ℝ) * (G₃.card : ℝ) + (105 : ℝ) * (G₄.card : ℝ) +
      (113 : ℝ) * (Z.card : ℝ) ≤ (8 : ℝ) * (R.card : ℝ)) :
    0 ≤ (R.card : ℝ) - (103 / 8 : ℝ) * (G₁.card : ℝ) -
      (105 / 8 : ℝ) * (G₂.card : ℝ) - (105 / 8 : ℝ) * (G₃.card : ℝ) -
      (105 / 8 : ℝ) * (G₄.card : ℝ) - (113 / 8 : ℝ) * (Z.card : ℝ) := by
  nlinarith

open OAI.MatroidProphet.Pivots

/-- A prefix that lists every ground-set element spans the matroid. -/
theorem oldPrefix_spans_ground_of_cover
    {α : Type*} [Fintype α] (M : Matroid α) (b : ℕ → α) (r : ℕ)
    (hground : ∀ k < r, b k ∈ M.E)
    (hcover : ∀ e, e ∈ M.E → ∃ k < r, b k = e) :
    M.closure (oldPrefix b r) = M.E := by
  apply Set.Subset.antisymm
  · exact M.closure_subset_ground (oldPrefix b r)
  · intro e he
    obtain ⟨k, hk, rfl⟩ := hcover e he
    exact M.subset_closure (oldPrefix b r)
      (by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := hx
        exact hground j hj)
      ⟨k, hk, rfl⟩

/-- Under a full ground-set convention, prefix coverage suffices to span the entire universe. -/
theorem oldPrefix_spans_univ_of_cover
    {α : Type*} [Fintype α] (M : Matroid α) (hE : M.E = Set.univ)
    (b : ℕ → α) (r : ℕ)
    (hcover : ∀ e, ∃ k < r, b k = e) :
    M.closure (oldPrefix b r) = Set.univ := by
  rw [← hE]
  exact oldPrefix_spans_ground_of_cover M b r
    (by intro k hk; simp [hE])
    (fun e _ => hcover e)

/-- Every label in the baseline policy's candidate set is a nonloop, the nonloop premise
needed by `Pivots.recordsPivots_exists`. -/
theorem candidateSet_not_loop {n : ℕ} (M : Matroid (Fin n))
    (d : OAI.MatroidProphet.MainMasks n)
    (a : Fin n → Option ℤ) (e : Fin n)
    (he : e ∈ OAI.MatroidProphet.MainAlgorithm.candidateSet M d a) :
    e ∉ M.closure ∅ := by
  unfold OAI.MatroidProphet.MainAlgorithm.candidateSet at he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact OAI.MatroidProphet.MainAlgorithm.candidate_not_mem_closure_empty M d a e (a e) he

/-- A finite list of candidate labels supplies the ground-membership and nonloop hypotheses
required by pivot completeness. -/
theorem candidateSet_test_ground_nonloop {n m : ℕ} (M : Matroid (Fin n))
    (hE : M.E = Set.univ) (d : OAI.MatroidProphet.MainMasks n)
    (a : Fin n → Option ℤ) (test : Fin m → Fin n)
    (htest : ∀ j, test j ∈ OAI.MatroidProphet.MainAlgorithm.candidateSet M d a) :
    ∀ j, test j ∈ M.E ∧ test j ∉ M.closure ∅ := by
  intro j
  refine ⟨?_, candidateSet_not_loop M d a (test j) (htest j)⟩
  simp [hE]

/-- Candidate test labels admit a marked-pivot pattern when the old labels enumerate the
entire ground set. This packages the upstream pivot-completeness theorem with the candidate
nonloop fact proved above. -/
theorem candidate_tests_marked_pivot_pattern
    {n q m : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) (hn : 0 < n)
    (d : OAI.MatroidProphet.MainMasks n) (seen : Fin n → Option ℤ)
    (a : Fin q → Fin n) (test : Fin m → Fin n)
    (oldMark : Fin n → Bool) (movableMark : Fin q → Bool)
    (time : OAI.MatroidProphet.Pivots.Occurrence n q → ℕ)
    (horder : OAI.MatroidProphet.Pivots.OldOrdered time)
    (htime : Function.Injective time)
    (htest : ∀ j, test j ∈ OAI.MatroidProphet.MainAlgorithm.candidateSet M d seen)
    (ha : ∀ j, a j ∈ M.E) :
    ∃ t, t ∈ OAI.MatroidProphet.Pivots.markedPivotPatterns M
      (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) a test oldMark ∧
      OAI.MatroidProphet.Pivots.RecordsPivots M
        (OAI.MatroidProphet.Pivots.occurrenceLabel (r := n)
          (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) a)
        test time oldMark movableMark t := by
  classical
  have hspan : M.closure (oldPrefix (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) n) = M.E := by
    rw [oldPrefix_spans_univ_of_cover M hE (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) n
      (by
        intro e
        refine ⟨e.val, e.isLt, ?_⟩
        apply Fin.ext
        simp [Nat.mod_eq_of_lt e.isLt]), hE]
  have htest' : ∀ j, test j ∈ M.E ∧ test j ∉ M.closure ∅ :=
    candidateSet_test_ground_nonloop M hE d seen test htest
  have hground : ∀ o : OAI.MatroidProphet.Pivots.Occurrence n q,
      OAI.MatroidProphet.Pivots.occurrenceLabel
        (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) a o ∈ M.E := by
    intro o
    cases o with
    | inl i => simp [OAI.MatroidProphet.Pivots.occurrenceLabel, hE]
    | inr j => exact ha j
  exact OAI.MatroidProphet.Pivots.recorded_pattern_exists_of_old_spanning M
    (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) a test oldMark hspan htest' time horder htime
    movableMark

/-- Every finite candidate set can be enumerated by a `Fin` index, with every test
label still certified as a member of the set. -/
theorem candidateSet_fin_enumeration {n : ℕ} (M : Matroid (Fin n))
    (d : OAI.MatroidProphet.MainMasks n) (seen : Fin n → Option ℤ) :
    ∃ test : Fin (OAI.MatroidProphet.MainAlgorithm.candidateSet M d seen).card → Fin n,
      ∀ j, test j ∈ OAI.MatroidProphet.MainAlgorithm.candidateSet M d seen := by
  classical
  let S := OAI.MatroidProphet.MainAlgorithm.candidateSet M d seen
  refine ⟨fun j => (S.orderIsoOfFin rfl j).val, ?_⟩
  intro j
  exact (S.orderIsoOfFin rfl j).property

/-- If a candidate set is nonempty, its enumeration can be repeated to any larger test
cardinality while preserving membership. This supports paired streams with a common affine test
index when their candidate counts differ. -/
theorem candidateSet_fin_enumeration_pad {n k : ℕ} (M : Matroid (Fin n))
    (d : OAI.MatroidProphet.MainMasks n) (seen : Fin n → Option ℤ)
    (hk : 0 < (OAI.MatroidProphet.MainAlgorithm.candidateSet M d seen).card) :
    ∃ test : Fin k → Fin n,
      ∀ j, test j ∈ OAI.MatroidProphet.MainAlgorithm.candidateSet M d seen := by
  classical
  let S := OAI.MatroidProphet.MainAlgorithm.candidateSet M d seen
  obtain ⟨base, hbase⟩ := candidateSet_fin_enumeration M d seen
  refine ⟨fun j => base ⟨j.val % S.card, Nat.mod_lt _ hk⟩, ?_⟩
  intro j
  exact hbase ⟨j.val % S.card, Nat.mod_lt _ hk⟩

/-- The baseline candidate set itself supplies a finite test family, so pivot completeness
can be invoked without separately choosing a test enumeration. -/
theorem candidateSet_marked_pivot_pattern
    {n q : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) (hn : 0 < n)
    (d : OAI.MatroidProphet.MainMasks n) (seen : Fin n → Option ℤ)
    (a : Fin q → Fin n) (oldMark : Fin n → Bool) (movableMark : Fin q → Bool)
    (time : OAI.MatroidProphet.Pivots.Occurrence n q → ℕ)
    (horder : OAI.MatroidProphet.Pivots.OldOrdered time)
    (htime : Function.Injective time) (ha : ∀ j, a j ∈ M.E) :
    ∃ m, ∃ test : Fin m → Fin n, ∃ t : Finset (Fin m),
      (∀ j, test j ∈ OAI.MatroidProphet.MainAlgorithm.candidateSet M d seen) ∧
      t ∈ OAI.MatroidProphet.Pivots.markedPivotPatterns M
        (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) a test oldMark ∧
      OAI.MatroidProphet.Pivots.RecordsPivots M
        (OAI.MatroidProphet.Pivots.occurrenceLabel (r := n)
          (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) a)
        test time oldMark movableMark t := by
  obtain ⟨test, htest⟩ := candidateSet_fin_enumeration M d seen
  obtain ⟨t, ht, hp⟩ := candidate_tests_marked_pivot_pattern M hE hn d seen a test
    oldMark movableMark time horder htime htest ha
  exact ⟨_, test, t, htest, ht, hp⟩

/-- Apply candidate-to-pivot existence independently in two streams. This packages the pair of
streamwise residual patterns that the paired-affine estimate later intersects. -/
theorem paired_candidate_tests_marked_pivot_patterns
    {n q m : ℕ} (M : Fin 2 → Matroid (Fin n)) (hE : ∀ s, (M s).E = Set.univ)
    (hn : 0 < n) (d : Fin 2 → OAI.MatroidProphet.MainMasks n)
    (seen : Fin 2 → Fin n → Option ℤ) (a : Fin 2 → Fin q → Fin n)
    (test : Fin 2 → Fin m → Fin n) (oldMark : Fin 2 → Fin n → Bool)
    (movableMark : Fin 2 → Fin q → Bool)
    (time : Fin 2 → OAI.MatroidProphet.Pivots.Occurrence n q → ℕ)
    (horder : ∀ s, OAI.MatroidProphet.Pivots.OldOrdered (time s))
    (htime : ∀ s, Function.Injective (time s))
    (ha : ∀ s j, a s j ∈ (M s).E)
    (htest : ∀ s j,
      test s j ∈ OAI.MatroidProphet.MainAlgorithm.candidateSet (M s) (d s) (seen s)) :
    ∃ t : Fin 2 → Finset (Fin m), ∀ s,
      t s ∈ OAI.MatroidProphet.Pivots.markedPivotPatterns (M s)
        (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) (a s) (test s) (oldMark s) ∧
      OAI.MatroidProphet.Pivots.RecordsPivots (M s)
        (OAI.MatroidProphet.Pivots.occurrenceLabel (r := n)
          (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) (a s))
        (test s) (time s) (oldMark s) (movableMark s) (t s) := by
  classical
  have hx (s : Fin 2) : ∃ t : Finset (Fin m),
      t ∈ OAI.MatroidProphet.Pivots.markedPivotPatterns (M s)
        (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) (a s) (test s) (oldMark s) ∧
      OAI.MatroidProphet.Pivots.RecordsPivots (M s)
        (OAI.MatroidProphet.Pivots.occurrenceLabel (r := n)
          (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) (a s))
        (test s) (time s) (oldMark s) (movableMark s) t := by
    exact candidate_tests_marked_pivot_pattern (M s) (hE s) hn (d s) (seen s)
      (a s) (test s) (oldMark s) (movableMark s) (time s) (horder s) (htime s)
      (fun j => htest s j) (fun j => ha s j)
  choose t ht using hx
  exact ⟨t, ht⟩

/-- Two streams may have candidate sets of different cardinalities. This packages the
candidate-set enumeration and pivot witnesses without imposing an artificial shared test index. -/
theorem paired_candidateSet_marked_pivot_patterns
    {n q : ℕ} (M : Fin 2 → Matroid (Fin n)) (hE : ∀ s, (M s).E = Set.univ)
    (hn : 0 < n) (d : Fin 2 → OAI.MatroidProphet.MainMasks n)
    (seen : Fin 2 → Fin n → Option ℤ) (a : Fin 2 → Fin q → Fin n)
    (oldMark : Fin 2 → Fin n → Bool) (movableMark : Fin 2 → Fin q → Bool)
    (time : Fin 2 → OAI.MatroidProphet.Pivots.Occurrence n q → ℕ)
    (horder : ∀ s, OAI.MatroidProphet.Pivots.OldOrdered (time s))
    (htime : ∀ s, Function.Injective (time s))
    (ha : ∀ s j, a s j ∈ (M s).E) :
    ∃ m : Fin 2 → ℕ, ∃ test : ∀ s, Fin (m s) → Fin n,
      ∃ t : ∀ s, Finset (Fin (m s)), ∀ s j,
        test s j ∈ OAI.MatroidProphet.MainAlgorithm.candidateSet (M s) (d s) (seen s) ∧
        t s ∈ OAI.MatroidProphet.Pivots.markedPivotPatterns (M s)
          (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) (a s) (test s) (oldMark s) ∧
        OAI.MatroidProphet.Pivots.RecordsPivots (M s)
          (OAI.MatroidProphet.Pivots.occurrenceLabel (r := n)
            (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) (a s))
          (test s) (time s) (oldMark s) (movableMark s) (t s) := by
  classical
  have hx (s : Fin 2) : ∃ m, ∃ test : Fin m → Fin n, ∃ t : Finset (Fin m),
      (∀ j, test j ∈ OAI.MatroidProphet.MainAlgorithm.candidateSet (M s) (d s) (seen s)) ∧
      t ∈ OAI.MatroidProphet.Pivots.markedPivotPatterns (M s)
        (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) (a s) test (oldMark s) ∧
      OAI.MatroidProphet.Pivots.RecordsPivots (M s)
        (OAI.MatroidProphet.Pivots.occurrenceLabel (r := n)
          (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) (a s))
        test (time s) (oldMark s) (movableMark s) t := by
    exact candidateSet_marked_pivot_pattern (M s) (hE s) hn (d s) (seen s)
      (a s) (oldMark s) (movableMark s) (time s) (horder s) (htime s)
      (fun j => ha s j)
  choose m test t hmem hpattern hpivot using hx
  exact ⟨m, test, t, fun s j => ⟨hmem s j, hpattern s, hpivot s⟩⟩

/-- If both policy candidate sets are nonempty, repeat their enumerations to a common test
cardinality. This removes the artificial difference in test-index types between the two streams,
so the paired pivot-affine theorem can use one shared test index. -/
theorem paired_candidateSet_common_tests_marked_pivot_patterns
    {n q : ℕ} (M : Fin 2 → Matroid (Fin n)) (hE : ∀ s, (M s).E = Set.univ)
    (hn : 0 < n) (d : Fin 2 → OAI.MatroidProphet.MainMasks n)
    (seen : Fin 2 → Fin n → Option ℤ) (a : Fin 2 → Fin q → Fin n)
    (oldMark : Fin 2 → Fin n → Bool) (movableMark : Fin 2 → Fin q → Bool)
    (time : Fin 2 → OAI.MatroidProphet.Pivots.Occurrence n q → ℕ)
    (horder : ∀ s, OAI.MatroidProphet.Pivots.OldOrdered (time s))
    (htime : ∀ s, Function.Injective (time s))
    (ha : ∀ s j, a s j ∈ (M s).E)
    (hcandidate : ∀ s, 0 <
      (OAI.MatroidProphet.MainAlgorithm.candidateSet (M s) (d s) (seen s)).card) :
    ∃ m : ℕ, ∃ test : Fin 2 → Fin m → Fin n,
      ∃ t : Fin 2 → Finset (Fin m), ∀ s j,
        test s j ∈ OAI.MatroidProphet.MainAlgorithm.candidateSet (M s) (d s) (seen s) ∧
        t s ∈ OAI.MatroidProphet.Pivots.markedPivotPatterns (M s)
          (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) (a s) (test s) (oldMark s) ∧
        OAI.MatroidProphet.Pivots.RecordsPivots (M s)
          (OAI.MatroidProphet.Pivots.occurrenceLabel (r := n)
            (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) (a s))
          (test s) (time s) (oldMark s) (movableMark s) (t s) := by
  classical
  let k := max
    (OAI.MatroidProphet.MainAlgorithm.candidateSet (M 0) (d 0) (seen 0)).card
    (OAI.MatroidProphet.MainAlgorithm.candidateSet (M 1) (d 1) (seen 1)).card
  have hpadded : ∀ s : Fin 2, ∃ test : Fin k → Fin n, ∀ j,
      test j ∈ OAI.MatroidProphet.MainAlgorithm.candidateSet (M s) (d s) (seen s) := by
    intro s
    exact candidateSet_fin_enumeration_pad (M s) (d s) (seen s) (hcandidate s)
  choose test htest using hpadded
  obtain ⟨t, ht⟩ := paired_candidate_tests_marked_pivot_patterns M hE hn d seen a
    test oldMark movableMark time horder htime ha htest
  refine ⟨k, test, t, ?_⟩
  intro s j
  exact ⟨htest s j, (ht s).1, (ht s).2⟩

/-- The cyclic enumeration of `Fin n` covers the ground set in its first `n` positions,
so that prefix can be used as the old spanning sequence. -/
theorem fin_cyclic_old_prefix_spans_univ {n : ℕ} (M : Matroid (Fin n))
    (hE : M.E = Set.univ) (hn : 0 < n) :
    M.closure (oldPrefix (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) n) = Set.univ := by
  apply oldPrefix_spans_univ_of_cover M hE (fun k => ⟨k % n, Nat.mod_lt _ hn⟩) n
  intro e
  refine ⟨e.val, e.isLt, ?_⟩
  apply Fin.ext
  simp [Nat.mod_eq_of_lt e.isLt]

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
