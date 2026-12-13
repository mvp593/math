/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import InterchangeEffectivePivot
import InterchangeExplicitCode

/-! Concrete data for recursive finite star elimination. The output lists and
diagonal are defined recursively; the accompanying theorem checks their exact
matrix specification and 3r batch ledger. -/

namespace OAI
namespace Computability
namespace NearSquareRoot
namespace Interchange

open Matrix Matrix.TransvectionStruct Sum IntegerMultiplication.Port

abbrev BatchList (I : Type*) := List (List (TransvectionStruct I ℚ))

structure ReductionOutput (I : Type*) where
  left : BatchList I
  right : BatchList I
  diagonal : I → ℚ

/-- Every rational coefficient in the concrete reduction output, preserving
occurrences: transvection scalars followed by the final diagonal entries. -/
def ReductionOutput.coefficientStream {r : ℕ} (o : ReductionOutput (Fin r)) : List ℚ :=
  (o.left.flatten.map TransvectionStruct.c) ++
    (o.right.flatten.map TransvectionStruct.c) ++
      (List.finRange r).map o.diagonal

/-- Deterministic finite coefficient code for exactly the emitted stream. -/
def ReductionOutput.coefficientCode {r : ℕ} (W : ℕ)
    (o : ReductionOutput (Fin r)) :
    ℚ → Pinpoint (listCoefficientPrime W o.coefficientStream).n :=
  listCoefficientTable W o.coefficientStream

theorem ReductionOutput.coefficientCode_spec {r : ℕ} (W : ℕ)
    (o : ReductionOutput (Fin r)) :
    ∀ q ∈ o.coefficientStream,
      (o.coefficientCode W q = none ↔ q = 0) ∧
      ∀ f, Token q ((o.coefficientCode W q).stamp f) :=
  listCoefficientTable_spec W o.coefficientStream

theorem ReductionOutput.coefficientSelector_bound {r : ℕ} (W : ℕ)
    (o : ReductionOutput (Fin r)) :
    listCoefficientFloor W o.coefficientStream <
        (listCoefficientPrime W o.coefficientStream).n ∧
      (listCoefficientPrime W o.coefficientStream).n <
        Fifths.Modulus.rangeSize (listCoefficientFloor W o.coefficientStream) :=
  listCoefficientPrime_spec W o.coefficientStream

theorem ReductionOutput.diagonal_hasPinpoint {r : ℕ} (W : ℕ)
    (o : ReductionOutput (Fin r)) (i : Fin r) (hi : o.diagonal i ≠ 0) :
    ∃ s : Span (listCoefficientPrime W o.coefficientStream).n,
      o.coefficientCode W (o.diagonal i) = some s := by
  have hmem : o.diagonal i ∈ o.coefficientStream := by
    simp [ReductionOutput.coefficientStream]
  have hspec := o.coefficientCode_spec W (o.diagonal i) hmem
  cases hc : o.coefficientCode W (o.diagonal i) with
  | none => exact False.elim (hi (hspec.1.mp hc))
  | some s => exact ⟨s, rfl⟩

def ReductionOutput.Spec {I : Type*} [Fintype I] [DecidableEq I]
    (o : ReductionOutput I) (M : Matrix I I ℚ) (budget : ℕ) : Prop :=
  (∀ s ∈ o.left, IsStar s) ∧ (∀ s ∈ o.right, IsStar s) ∧
  o.left.length + o.right.length ≤ budget ∧
  (o.left.flatten.map toMatrix).prod * M * (o.right.flatten.map toMatrix).prod =
    Matrix.diagonal o.diagonal

abbrev PivotOutput (I : Type*) := BatchList I × BatchList I

def pivotedMatrix {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (o : PivotOutput (Fin r ⊕ Unit)) : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ :=
  (o.1.flatten.map toMatrix).prod * M * (o.2.flatten.map toMatrix).prod

def liftReductionOutput {r : ℕ} (inner : ReductionOutput (Fin r))
    (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (piv : PivotOutput (Fin r ⊕ Unit)) : ReductionOutput (Fin r ⊕ Unit) where
  left := inner.left.map (List.map (sumInl Unit)) ++ piv.1
  right := piv.2 ++ inner.right.map (List.map (sumInl Unit))
  diagonal := Sum.elim inner.diagonal (fun _ => (pivotedMatrix N piv) (inr ()) (inr ()))

def reindexReductionOutput {I J : Type*} (e : I ≃ J)
    (o : ReductionOutput J) : ReductionOutput I where
  left := o.left.map (List.map (reindexEquiv e.symm))
  right := o.right.map (List.map (reindexEquiv e.symm))
  diagonal := o.diagonal ∘ e

def finiteReductionOutput : (r : ℕ) → Matrix (Fin r) (Fin r) ℚ → ReductionOutput (Fin r)
  | 0, _ => ⟨[], [], fun _ => 1⟩
  | r+1, M =>
      let e := finSuccSumUnit r
      let M' := reindexAlgEquiv ℚ _ e M
      let piv := pivotBatchOutput M'
      let N := pivotedMatrix M' piv
      let inner := finiteReductionOutput r (toBlocks₁₁ N)
      reindexReductionOutput e (liftReductionOutput inner M' piv)

private theorem starMapConcrete {I J : Type*} {s : List (TransvectionStruct I ℚ)}
    (h : IsStar s) (f : TransvectionStruct I ℚ → TransvectionStruct J ℚ) (g : I → J)
    (hi : ∀ x, (f x).i = g x.i) (hj : ∀ x, (f x).j = g x.j) : IsStar (s.map f) := by
  obtain ⟨i,hi'⟩ | ⟨i,hj'⟩ := h
  · left
    refine ⟨g i, ?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rw [hi,hi' y hy]
  · right
    refine ⟨g i, ?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rw [hj,hj' y hy]

private theorem starsMapConcrete {I J : Type*} {L : BatchList I}
    (h : ∀ s ∈ L, IsStar s) (f : TransvectionStruct I ℚ → TransvectionStruct J ℚ)
    (g : I → J) (hi : ∀ x, (f x).i = g x.i) (hj : ∀ x, (f x).j = g x.j) :
    ∀ s ∈ L.map (List.map f), IsStar s := by
  intro s hs
  obtain ⟨s₀,hs₀,rfl⟩ := List.mem_map.mp hs
  exact starMapConcrete (h s₀ hs₀) f g hi hj

private theorem liftReductionOutput_spec {r : ℕ}
    (inner : ReductionOutput (Fin r)) (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (piv : PivotOutput (Fin r ⊕ Unit))
    (hpiv :
      (∀ s ∈ piv.1, IsStar s) ∧ (∀ s ∈ piv.2, IsStar s) ∧
      piv.1.length + piv.2.length ≤ 3 ∧ IsTwoBlockDiagonal (pivotedMatrix N piv))
    (hinner : inner.Spec (toBlocks₁₁ (pivotedMatrix N piv)) (3*r)) :
    (liftReductionOutput inner N piv).Spec N (3*(r+1)) := by
  let c := (pivotedMatrix N piv) (inr ()) (inr ())
  let lift := List.map (sumInl Unit : TransvectionStruct (Fin r) ℚ → _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun s hs => (List.mem_append.mp hs).elim
      (starsMapConcrete hinner.1 _ Sum.inl (fun _ => rfl) (fun _ => rfl) _) (hpiv.1 _)
  · exact fun s hs => (List.mem_append.mp hs).elim (hpiv.2.1 _)
      (starsMapConcrete hinner.2.1 _ Sum.inl (fun _ => rfl) (fun _ => rfl) _)
  · simp only [liftReductionOutput, List.length_append, List.length_map]
    have hb := hinner.2.2.1
    have hp := hpiv.2.2.1
    omega
  · suffices (inner.left.flatten.map (toMatrix ∘ sumInl Unit)).prod *
          pivotedMatrix N piv *
          (inner.right.flatten.map (toMatrix ∘ sumInl Unit)).prod =
          Matrix.diagonal (Sum.elim inner.diagonal (fun _ => c)) by
      simpa only [liftReductionOutput, c, List.flatten_append, ← List.map_flatten,
        List.map_append, List.map_map, List.prod_append, pivotedMatrix,
        Matrix.mul_assoc] using this
    have hblocks : pivotedMatrix N piv =
        fromBlocks (toBlocks₁₁ (pivotedMatrix N piv)) 0 0 (Matrix.diagonal fun _ => c) := by
      conv_lhs => rw [← fromBlocks_toBlocks (pivotedMatrix N piv)]
      rw [show toBlocks₁₂ (pivotedMatrix N piv) = 0 from hpiv.2.2.2.1,
        show toBlocks₂₁ (pivotedMatrix N piv) = 0 from hpiv.2.2.2.2]
      rfl
    calc
      _ = fromBlocks ((inner.left.flatten.map toMatrix).prod *
          toBlocks₁₁ (pivotedMatrix N piv) *
          (inner.right.flatten.map toMatrix).prod) 0 0 (Matrix.diagonal fun _ => c) := by
        conv_lhs => rw [hblocks]
        rw [sumInl_toMatrix_prod_mul, mul_sumInl_toMatrix_prod]
      _ = _ := by rw [hinner.2.2.2]; simp [c]

private theorem reindexReductionOutput_spec {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (o : ReductionOutput J)
    (M : Matrix I I ℚ) (k : ℕ)
    (h : o.Spec (reindexAlgEquiv ℚ _ e M) k) :
    (reindexReductionOutput e o).Spec M k := by
  refine ⟨?_, ?_, by simpa only [reindexReductionOutput, List.length_map] using h.2.2.1, ?_⟩
  · exact starsMapConcrete h.1 _ e.symm (fun _ => rfl) (fun _ => rfl)
  · exact starsMapConcrete h.2.1 _ e.symm (fun _ => rfl) (fun _ => rfl)
  · have he : M = reindexAlgEquiv ℚ _ e.symm (reindexAlgEquiv ℚ _ e M) := by simp
    rw [he]
    simp_rw [reindexReductionOutput, ← List.map_flatten, List.map_map,
      toMatrix_reindexEquiv_prod, ← map_mul, h.2.2.2]
    simp

theorem finiteReductionOutput_spec (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) :
    (finiteReductionOutput r M).Spec M (3*r) := by
  induction r with
  | zero =>
    refine ⟨by simp [finiteReductionOutput], by simp [finiteReductionOutput],
      by simp [finiteReductionOutput], ?_⟩
    have : Subsingleton (Fin 0) := inferInstance
    apply Subsingleton.elim
  | succ r ih =>
    let e := finSuccSumUnit r
    let M' := reindexAlgEquiv ℚ _ e M
    let piv := pivotBatchOutput M'
    let N := pivotedMatrix M' piv
    let inner := finiteReductionOutput r (toBlocks₁₁ N)
    have hpiv : (∀ s ∈ piv.1, IsStar s) ∧ (∀ s ∈ piv.2, IsStar s) ∧
        piv.1.length + piv.2.length ≤ 3 ∧ IsTwoBlockDiagonal (pivotedMatrix M' piv) := by
      simpa [piv, pivotedMatrix] using pivotBatchOutput_spec M'
    have hinner := ih (toBlocks₁₁ N)
    have hlift := liftReductionOutput_spec inner M' piv hpiv hinner
    have hout := reindexReductionOutput_spec e (liftReductionOutput inner M' piv) M
      (3*(r+1)) hlift
    simpa [finiteReductionOutput, e, M', piv, N, inner] using hout

end Interchange
end NearSquareRoot
end Computability
end OAI
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
