import GridControls
import GridNonvacuity

namespace GridRefinement
open UnitDistanceGrid

private abbrev AnchorIndex := Fin 7 ⊕ (Fin 4 × Fin 2)
private abbrev AnchorPolynomial := MvPolynomial AnchorIndex ℚ
private abbrev AnchorField := FractionRing AnchorPolynomial

private noncomputable def anchorSymbol (i : AnchorIndex) : AnchorField :=
  algebraMap AnchorPolynomial AnchorField (MvPolynomial.X i)

private noncomputable def anchorPosition (j : Fin 4) : AnchorField × AnchorField :=
  (anchorSymbol (.inr (j,0)), anchorSymbol (.inr (j,1)))

private noncomputable def anchorCoefficients : IntermediateField ℚ AnchorField :=
  IntermediateField.adjoin ℚ (Set.range (fun i : Fin 4 × Fin 2 => anchorSymbol (.inr i)))

private theorem anchor_separation_nonisotropic :
    dot (anchorPosition 1 - anchorPosition 0) (anchorPosition 1 - anchorPosition 0) ≠ 0 := by
  classical
  let p : AnchorPolynomial := MvPolynomial.X (.inr (1,0)) - MvPolynomial.X (.inr (0,0))
  let q : AnchorPolynomial := MvPolynomial.X (.inr (1,1)) - MvPolynomial.X (.inr (0,1))
  intro hz
  have hq : algebraMap AnchorPolynomial AnchorField (p*p+q*q) = 0 := by
    simpa [p,q,anchorPosition,anchorSymbol,dot] using hz
  have h := (IsFractionRing.injective AnchorPolynomial AnchorField) (hq.trans (map_zero _).symm)
  let f : AnchorIndex → ℚ := fun i => if i = .inr (1,0) then 1 else 0
  have he := congrArg (MvPolynomial.aeval f) h
  norm_num [p,q,f] at he

/-- With generic anchor positions adjoined to the coefficient field, the
seven coordinates of the normalized anchor data can still be independent.
Every universal gauge representative of these data requires seven
additional generators, even allowing algebraic extensions. -/
theorem sharp_four_anchor_budget :
    ∃ x : Fin 7 → AnchorField, AlgebraicIndependent anchorCoefficients x ∧
      ∀ (q : ℕ) (g : Fin q → AnchorField) (c ω β : AnchorField) (t : AnchorField × AnchorField),
        c ≠ 0 →
        let K := (algebraicClosure (Generated anchorCoefficients.toSubfield g) AnchorField).toSubfield
        let v := anchorPosition 1 - anchorPosition 0
        let W := fun j => UnitDistanceGrid.gauge c ω t (anchorPosition j) (normalizedVelocity v x j)
        (∀ j, (W j).1 ∈ K ∧ (W j).2 ∈ K ∧ c * (normalizedLog x j - β) ∈ K) →
        7 ≤ q := by
  let a := fun j : Fin 4 × Fin 2 => anchorSymbol (.inr j)
  let x := fun i : Fin 7 => anchorSymbol (.inl i)
  have hQ : AlgebraicIndependent ℚ (Sum.elim x a) := by
    convert (MvPolynomial.algebraicIndependent_X AnchorIndex ℚ).map'
      (f := IsScalarTower.toAlgHom ℚ AnchorPolynomial AnchorField)
      (IsFractionRing.injective AnchorPolynomial AnchorField) using 1
    funext i
    cases i <;> rfl
  have hx : AlgebraicIndependent anchorCoefficients x :=
    IntermediateField.algebraicIndependent_adjoin_iff.mpr (AlgebraicIndependent.sumElim_iff.mp hQ).2
  refine ⟨x, hx, ?_⟩
  intro q g c ω β t hc K v W hmem
  have hm (j : Fin 4 × Fin 2) : a j ∈ anchorCoefficients :=
    IntermediateField.subset_adjoin ℚ _ ⟨j,rfl⟩
  have hK (j : Fin 4 × Fin 2) : a j ∈ K := by
    have h := base_mem (B := anchorCoefficients.toSubfield) g (hm j)
    exact (algebraicClosure _ AnchorField).algebraMap_mem
      (⟨a j,h⟩ : Generated anchorCoefficients.toSubfield g)
  apply seven_generators_necessary anchorCoefficients.toSubfield x hx g
  exact normalized_data_recovered K x anchorPosition (fun j => ⟨hK (j,0), hK (j,1)⟩)
    c ω β t hc anchor_separation_nonisotropic hmem

/-- With a budget of one coefficient generator per row, adjoining just one
coordinate of every row destroys genericity over the resulting field. -/
theorem survival_can_fail_at_equality {F : Type*} [Field F]
    (B : Subfield F) {n : ℕ} (x : Fin n × Fin 2 → F) :
    ∃ g : Fin n → F, ∀ i : Fin n,
      ¬ AlgebraicIndependent (algebraicClosure (Generated B g) F) (fun j => x (i,j)) := by
  refine ⟨fun i => x (i,0), ?_⟩
  intro i hi
  have hg : x (i,0) ∈ Generated B (fun j => x (j,0)) := gen_mem _ i
  have ha : x (i,0) ∈ algebraicClosure (Generated B (fun j => x (j,0))) F :=
    (algebraicClosure _ F).algebraMap_mem (⟨x (i,0),hg⟩ : Generated B (fun j => x (j,0)))
  exact hi.transcendental 0 (isAlgebraic_algebraMap
    (⟨x (i,0),ha⟩ : algebraicClosure (Generated B (fun j => x (j,0))) F))

/-- With only the first three independent rows, the rank-two method has a
soluble square system for every right-hand side. A further equation is
required for the independent sign-change contradiction. -/
theorem three_anchor_system_soluble {F : Type*} [Field F]
    (M : Matrix (Fin 3) (Fin 3) F) (hM : M.det ≠ 0) (b : Fin 3 → F) :
    ∃ x : Fin 3 → F, M.mulVec x = b := by
  refine ⟨M⁻¹.mulVec b, ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM),
    Matrix.one_mulVec]

/-- The lower control for the three-equation, then sign-change method with
universal gauge normalization and the strict subadditivity argument. -/
theorem bound_at_least_thirty_two {v : ℕ} (h : Bound.{u} v) : 32 ≤ v := by
  obtain ⟨n,m,_,_,hm,hv,_⟩ := h
  rcases hm with ⟨hj, hn⟩
  have hn' : 8 ≤ n := by omega
  have hcard : 32 ≤ Fintype.card (Fin n × Fin m) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul hn' hj
  exact hcard.trans hv

theorem not_bound_thirty_one : ¬ Bound.{u} 31 := by
  intro h
  have := bound_at_least_thirty_two h
  omega

end GridRefinement
