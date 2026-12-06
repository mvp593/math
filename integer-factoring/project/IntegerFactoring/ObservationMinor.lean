/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateAffineWitness
import IntegerFactoring.CandidateMinorSearch
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Choose

namespace IntegerFactoring

open scoped BigOperators Matrix

noncomputable def exactCandidateMinorMatrix (family : AffineRelationFamily) (indices : List Nat)
    {dimension : Nat} (observations : Fin dimension → List ℝ) :
    Matrix (Fin dimension) (Fin dimension) ℝ :=
  fun i j => realObservationDot (family.2.2[indices[j.val]?.getD 0]?.getD []) (observations i)

/-- A spanning family supplies a nonsingular minor among the increasing
index lists actually enumerated by the candidate search. -/
theorem logarithmicMinorSelections_has_nonsingular {dimension free : Nat}
    (column : Nat → Fin dimension → ℝ)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin free => column i.val) = ⊤) :
    ∃ indices ∈ logarithmicMinorSelections dimension free,
      ∃ hlen : indices.length = dimension,
        (show Matrix (Fin dimension) (Fin dimension) ℝ from
          fun i j => column indices[Fin.cast hlen.symm j] i).det ≠ 0 := by
  classical
  let v (i : Fin free) := column i.val
  have hle : ⊤ ≤ Submodule.span ℝ (Set.range v) := le_of_eq hspan.symm
  let U : Set (Fin dimension → ℝ) := (linearIndepOn_empty ℝ id).extend (Set.empty_subset (Set.range v))
  let b : Module.Basis U ℝ (Fin dimension → ℝ) := Module.Basis.ofSpan hle
  have hb (i : U) : b i ∈ Set.range v :=
    (Module.Basis.ofSpan_subset hle) (Set.mem_range_self i)
  choose pick hpick using hb
  have hinj : Function.Injective pick := by
    intro i j hij
    apply b.injective
    exact (hpick i).symm.trans ((congrArg v hij).trans (hpick j))
  letI : Fintype U := Fintype.ofInjective pick hinj
  let indices := (List.range free).filter (fun j => decide (∃ i : U, (pick i).val = j))
  have hix (i : U) : (pick i).val ∈ indices :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (pick i).isLt, decide_eq_true ⟨i, rfl⟩⟩
  have hex (j : Fin indices.length) : ∃ i : U, (pick i).val = indices[j] :=
    of_decide_eq_true (List.mem_filter.mp (List.getElem_mem j.isLt)).2
  choose source hsource using hex
  have hnd : indices.Nodup := List.nodup_range.filter _
  have hsi : Function.Injective source := by
    intro i j hij
    exact hnd.get_inj_iff.mp ((hsource i).symm.trans
      ((congrArg (fun k => (pick k).val) hij).trans (hsource j)))
  have hss : Function.Surjective source := by
    intro i
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem (hix i)
    refine ⟨⟨j, hj⟩, hinj (Fin.ext ?_)⟩
    exact (hsource ⟨j, hj⟩).trans he
  have hlen : indices.length = dimension := by
    calc
      _ = Fintype.card (Fin indices.length) := (Fintype.card_fin _).symm
      _ = Fintype.card U := Fintype.card_congr (Equiv.ofBijective source ⟨hsi, hss⟩)
      _ = Module.finrank ℝ (Fin dimension → ℝ) := (Module.finrank_eq_card_basis b).symm
      _ = _ := Module.finrank_fin_fun ℝ
  refine ⟨indices, List.mem_sublistsLen.mpr ⟨List.filter_sublist, hlen⟩, hlen, ?_⟩
  let sel (j : Fin dimension) := source (Fin.cast hlen.symm j)
  have hcol (j : Fin dimension) : column indices[Fin.cast hlen.symm j] = b (sel j) := by
    rw [← hsource (Fin.cast hlen.symm j)]
    exact hpick (sel j)
  have hi : LinearIndependent ℝ (fun j : Fin dimension => column indices[Fin.cast hlen.symm j]) := by
    simp only [hcol]
    exact b.linearIndependent.comp sel
      (fun _ _ h => Fin.ext (congrArg (fun j : Fin indices.length => j.val) (hsi h)))
  intro hz
  obtain ⟨z, hnz, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  apply hnz
  apply funext
  apply Fintype.linearIndependent_iff.mp hi z
  funext i
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Pi.zero_apply, mul_comm] using
    congrFun hzero i

/-- Full rank on the finite kernel gives an exact minor of the columns
observed by the candidate solver. -/
theorem affineObservation_has_searched_minor {dimension width : Nat} {rows : List RelationEquation}
    {family : AffineRelationFamily} (h : buildAffineRelationFamily width rows = some family)
    (observations : Fin dimension → List ℝ)
    (hspan : Submodule.span ℝ {x | ∃ z : List Int, z.length = width ∧ satisfiesEquations rows z 0 ∧
      x = fun i => realObservationDot z (observations i)} = ⊤) :
    ∃ indices ∈ logarithmicMinorSelections dimension family.2.2.length,
      ∃ hlen : indices.length = dimension,
        (show Matrix (Fin dimension) (Fin dimension) ℝ from fun i j =>
          realObservationDot (family.2.2[indices[Fin.cast hlen.symm j]]?.getD [])
            (observations i)).det ≠ 0 := by
  let column (j : Nat) (i : Fin dimension) :=
    realObservationDot (family.2.2[j]?.getD []) (observations i)
  apply logarithmicMinorSelections_has_nonsingular column
  have he : (fun j : Fin family.2.2.length => column j.val) =
      (fun j : Fin family.2.2.length => fun i => realObservationDot family.2.2[j] (observations i)) := by
    funext j i
    simp only [column, List.getElem?_eq_getElem j.isLt, Option.getD_some]
    rfl
  rw [he, affineDirectionObservations_span h observations]
  exact hspan

/-- Express the exact rank minor with the same optional indexing used by
the executable square system. The selected indices are in bounds. -/
theorem affineObservation_exactMinorMatrix_nonsingular {dimension width : Nat} {rows : List RelationEquation}
    {family : AffineRelationFamily} (h : buildAffineRelationFamily width rows = some family)
    (observations : Fin dimension → List ℝ)
    (hspan : Submodule.span ℝ {x | ∃ z : List Int, z.length = width ∧ satisfiesEquations rows z 0 ∧
      x = fun i => realObservationDot z (observations i)} = ⊤) :
    ∃ indices ∈ logarithmicMinorSelections dimension family.2.2.length,
      (exactCandidateMinorMatrix family indices observations).det ≠ 0 := by
  obtain ⟨indices, hindices, hlen, hdet⟩ := affineObservation_has_searched_minor h observations hspan
  refine ⟨indices, hindices, ?_⟩
  have he : exactCandidateMinorMatrix family indices observations =
      (show Matrix (Fin dimension) (Fin dimension) ℝ from fun i j =>
        realObservationDot (family.2.2[indices[Fin.cast hlen.symm j]]?.getD []) (observations i)) := by
    ext i j
    have hj : j.val < indices.length := hlen.symm ▸ j.isLt
    simp only [exactCandidateMinorMatrix, List.getElem?_eq_getElem hj, Option.getD_some, Fin.val_cast]
    rfl
  rw [he]
  exact hdet

/-- Changing the finite index type by its proved length equality preserves
the determinant of the exact selected minor. -/
theorem exactCandidateMinorMatrix_det_cast {a b : Nat} (h : a = b)
    (family : AffineRelationFamily) (indices : List Nat) (values : Nat → List ℝ) :
    (exactCandidateMinorMatrix family indices (fun i : Fin a => values i.val)).det =
      (exactCandidateMinorMatrix family indices (fun i : Fin b => values i.val)).det := by
  subst b
  rfl

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
