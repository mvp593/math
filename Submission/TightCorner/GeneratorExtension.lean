/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.OAI.Probability.MatroidProphet.Density.Basic
import Submission.OAI.Probability.MatroidProphet.RankAccounting

/-!
Independent finite generators over a pre-existing matroid base. This packages the basis-extension
fact used to choose canonical generator batches for a prefix-spanning set.
-/

namespace TightCorner

open Set OAI.MatroidProphet

/-- If `R` is already independent, extend it inside `R ∪ D` to an independent generator set
`R ∪ K` spanning the same flat, with the new generators taken from `D \ R`. -/
theorem exists_independent_extension_generators
    {α : Type*} [Fintype α] (M : Matroid α) (R D : Set α)
    (hR : M.Indep R) (hD : D ⊆ M.E) :
    ∃ K : Set α, K ⊆ D \ R ∧ M.Indep (R ∪ K) ∧
      M.closure (R ∪ K) = M.closure (R ∪ D) ∧
      K.ncard + natRank M R = natRank M (R ∪ D) := by
  classical
  obtain ⟨I, hI, hIR⟩ := M.exists_isBasis_union_inter_isBasis
    (X := D) (Y := R) hD hR.subset_ground
  have hIR_eq : I ∩ R = R :=
    hIR.eq_of_subset_indep hR inter_subset_right rfl.subset
  have hRI : R ⊆ I := by
    intro x hx
    have hx' : x ∈ I ∩ R := by rw [hIR_eq]; exact hx
    exact hx'.1
  let K : Set α := I \ R
  have hIeq : I = R ∪ K := by
    ext x
    simp only [K, mem_union, mem_sdiff]
    constructor
    · intro hx
      by_cases hxR : x ∈ R
      · exact Or.inl hxR
      · exact Or.inr ⟨hx, hxR⟩
    · rintro (hxR | ⟨hxI, _⟩)
      · exact hRI hxR
      · exact hxI
  have hKD : K ⊆ D \ R := by
    intro x hx
    have hxI : x ∈ I := hx.1
    have hxnotR : x ∉ R := hx.2
    have hxUnion := hI.subset hxI
    exact ⟨hxUnion.resolve_right hxnotR, hxnotR⟩
  have hIndependent : M.Indep (R ∪ K) := by
    simpa [hIeq] using hI.indep
  have hSpan : M.closure (R ∪ K) = M.closure (R ∪ D) := by
    rw [← hIeq]
    calc
      M.closure I = M.closure (D ∪ R) := hI.closure_eq_closure
      _ = M.closure (R ∪ D) := by rw [union_comm]
  have hRankBasis : natRank M (R ∪ D) = I.ncard := by
    rw [union_comm]
    exact natRank_eq_ncard_of_basis M hI
  have hRankR : natRank M R = R.ncard :=
    natRank_eq_ncard_of_basis M hR.isBasis_self
  have hRankI : natRank M (R ∪ D) = R.ncard + K.ncard := by
    rw [hIeq, Set.ncard_union_eq disjoint_sdiff_right] at hRankBasis
    omega
  refine ⟨K, hKD, hIndependent, hSpan, ?_⟩
  omega

/-- Choose an independent generator set over a basis of an arbitrary control set. The new
labels lie outside the control closure; this is the rank-witness form suited to greedy retention. -/
theorem exists_independent_closure_witness
    {α : Type*} [Fintype α] (M : Matroid α) (hE : M.E = Set.univ)
    (A S : Set α) :
    ∃ R K : Set α, M.IsBasis R A ∧ K ⊆ S \ M.closure A ∧
      M.Indep (R ∪ K) ∧ M.closure (R ∪ K) = M.closure (A ∪ S) ∧
      K.ncard = conditionalRank M S A := by
  classical
  obtain ⟨R, hR⟩ := M.exists_isBasis A
  obtain ⟨K, hK, hRK, hclosure, hcard⟩ :=
    exists_independent_extension_generators M R S hR.indep (by
      intro x hx
      simpa [hE])
  have hRclosure : M.closure R = M.closure A := hR.closure_eq_closure
  have hKoutside : K ⊆ S \ M.closure A := by
    intro x hx
    refine ⟨(hK hx).1, ?_⟩
    intro hxA
    have hxR : x ∈ M.closure R := by simpa [hRclosure] using hxA
    have hxmem : x ∈ R ∪ K := Or.inr hx
    have hnot := hRK.notMem_closure_sdiff_of_mem (e := x) hxmem
    have hsub : R ⊆ (R ∪ K) \ {x} := by
      intro y hy
      refine ⟨Or.inl hy, ?_⟩
      rintro rfl
      exact (hK hx).2 hy
    exact hnot (M.closure_mono hsub hxR)
  refine ⟨R, K, hR, hKoutside, hRK, ?_, ?_⟩
  · rw [hclosure, ← M.closure_union_closure_left_eq R S, hRclosure,
      M.closure_union_closure_left_eq]
  · have hcond : conditionalRank M S A = conditionalRank M S R := by
      rw [← conditionalRank_closure M S A, ← hRclosure, conditionalRank_closure]
    have hcard' : K.ncard = conditionalRank M S R := by
      dsimp [conditionalRank]
      rw [union_comm R S] at hcard
      omega
    rw [hcond]
    exact hcard'

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
