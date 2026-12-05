import Submission.UnitDistanceStatement

namespace GridRefinement
universe u

open Polynomial

private abbrev GridIndex (n m : ℕ) := (Fin n × Fin 2) ⊕ (Fin m × Fin 2)
private abbrev GridPolynomial (n m : ℕ) := MvPolynomial (GridIndex n m) ℚ
private abbrev GridField (n m : ℕ) := FractionRing (GridPolynomial n m)
private abbrev GridClosure (n m : ℕ) := AlgebraicClosure (GridField n m)

private noncomputable def embedGridPolynomial {n m : ℕ} :
    GridPolynomial n m →ₐ[ℚ] GridClosure n m :=
  (IsScalarTower.toAlgHom ℚ (GridField n m) (GridClosure n m)).comp
    (IsScalarTower.toAlgHom ℚ (GridPolynomial n m) (GridField n m))

private lemma embedGridPolynomial_injective {n m : ℕ} :
    Function.Injective (embedGridPolynomial (n := n) (m := m)) :=
  (algebraMap (GridField n m) (GridClosure n m)).injective.comp
    (IsFractionRing.injective (GridPolynomial n m) (GridField n m))

private lemma transcendental_edge_distance {n m : ℕ} (i : Fin n) (j : Fin m) :
    Transcendental ℚ (embedGridPolynomial
      ((MvPolynomial.X (.inl (i,0)) - MvPolynomial.X (.inr (j,0))) *
       (MvPolynomial.X (.inl (i,1)) - MvPolynomial.X (.inr (j,1))))) := by
  classical
  let x : GridIndex n m → ℚ[X] := fun s =>
    if s = .inl (i,0) then X else if s = .inl (i,1) then 1 else 0
  intro h
  have hp := (isAlgebraic_algHom_iff _ embedGridPolynomial_injective).mp h
  apply transcendental_X ℚ
  -- Specializing the four coordinates to X, 1, 0, 0 sends the distance to X.
  obtain ⟨q, hq, he⟩ := hp
  refine ⟨q, hq, ?_⟩
  have hmap := congrArg (MvPolynomial.aeval x) he
  rw [← Polynomial.aeval_algHom_apply, map_zero] at hmap
  simpa [x] using hmap

private lemma exists_transcendental_label {F : Type*} [Field F] [CharZero F]
    [IsAlgClosed F] (d : F) (hd : Transcendental ℚ d) :
    ∃ l : F, Transcendental ℚ l ∧ d = 2 - l - l⁻¹ := by
  let p : F[X] := X^2 - C (2-d) * X + 1
  have hp : p.natDegree = 2 := by
    have hlow : (-(C (2-d) * X) + 1 : F[X]).natDegree < (X^2 : F[X]).natDegree := by
      rw [natDegree_pow, natDegree_X, mul_one]
      refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
      · rw [natDegree_neg]
        exact lt_of_le_of_lt natDegree_mul_le (by simp)
      · simp
    rw [show p = X^2 + (-(C (2-d) * X) + 1) by unfold p; ring,
      natDegree_add_eq_left_of_natDegree_lt hlow, natDegree_pow, natDegree_X, mul_one]
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root p (by
    rw [degree_eq_natDegree (by intro h; simp [h] at hp), hp]; decide)
  have he : l^2 - (2-d)*l + 1 = 0 := by
    simpa [p, IsRoot] using hl
  have hn : l ≠ 0 := by intro h; simp [h] at he
  have hd' : d = 2 - l - l⁻¹ := by
    field_simp [hn]
    linear_combination he
  refine ⟨l, ?_, hd'⟩
  intro halg
  apply hd
  rw [hd']
  simpa using ((isAlgebraic_algebraMap (2 : ℚ)).sub halg).sub halg.inv

/-- A single model satisfies every hypothesis of the plane-plane statement for the chosen shape at once.
The labels are roots of their individual distance quadratics. -/
theorem grid_hypotheses_satisfiable (n m : ℕ) :
    ∃ (B : Subfield (GridClosure n m)) (I : GridClosure n m) (P : GridPositions (GridClosure n m) n m)
      (labels : Fin n → Fin m → GridClosure n m),
      I^2 = -1 ∧ GeneralPosition B P ∧
      (∀ i j, Transcendental ℚ (labels i j)) ∧
      (∀ i j, (P.z i-P.a j)*(P.w i-P.b j) = 2-labels i j-(labels i j)⁻¹) := by
  let v : GridIndex n m → GridClosure n m := embedGridPolynomial ∘ MvPolynomial.X
  let P : GridPositions (GridClosure n m) n m :=
    ⟨fun i => v (.inl (i,0)), fun i => v (.inl (i,1)),
     fun j => v (.inr (j,0)), fun j => v (.inr (j,1))⟩
  let B : Subfield (GridClosure n m) := (⊥ : IntermediateField ℚ (GridClosure n m)).toSubfield
  have : Algebra.IsAlgebraic ℚ B := ⟨fun ⟨x,hx⟩ => by
    obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp hx
    have he : algebraMap ℚ B q = ⟨x,hx⟩ := Subtype.ext hq
    rw [← he]
    exact isAlgebraic_algebraMap q⟩
  have hv : AlgebraicIndependent ℚ v :=
    (MvPolynomial.algebraicIndependent_X (GridIndex n m) ℚ).map' embedGridPolynomial_injective
  have hP : GeneralPosition B P := by
    refine .planePlane ?_
    convert hv.extendScalars B using 1
    funext s
    rcases s with ⟨i,q⟩ | ⟨i,q⟩ <;> fin_cases q <;> rfl
  have hdist (i : Fin n) (j : Fin m) :
      Transcendental ℚ ((P.z i-P.a j)*(P.w i-P.b j)) := by
    simpa only [P, v, Function.comp_apply, map_mul, map_sub] using
      transcendental_edge_distance i j
  choose labels htrans he using fun (i : Fin n) (j : Fin m) =>
    exists_transcendental_label _ (hdist i j)
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : GridClosure n m) (n := 2) (by decide)
  exact ⟨B,I,P,labels,hI,hP,htrans,he⟩

/-- A single row or a single column makes every rectangle relation automatic. -/
theorem rectangular_of_single_side {k F : Type u} [Field k] [Field F] [Algebra k F]
    {n m : ℕ} [NeZero n] [NeZero m] (labels : Fin n → Fin m → F)
    (h : n = 1 ∨ m = 1) : Rectangular (k := k) labels := by
  intro i j
  refine ⟨1, ?_⟩
  rw [map_one, mul_one]
  rcases h with hn | hm
  · subst n
    rw [Subsingleton.elim i 0]
    exact mul_comm _ _
  · subst m
    rw [Subsingleton.elim j 0]

/-- A genuine countermodel to the scored obstruction at each one-sided shape. -/
theorem no_grid_obstruction_of_single_side {n m : ℕ} [NeZero n] [NeZero m]
    (h : n = 1 ∨ m = 1) : ¬ UniversalGridObstruction.{0} n m := by
  intro obs
  obtain ⟨B,I,P,labels,hI,hpos,htrans,hdist⟩ := grid_hypotheses_satisfiable n m
  exact obs ℚ (GridClosure n m) B I hI P hpos labels htrans hdist
    (rectangular_of_single_side labels h)

/-- Every positive grid with at most three edges has a single row or column. -/
theorem not_bound_three : ¬ Bound.{0} 3 := by
  rintro ⟨n,m,hn,hm,hsize,obs⟩
  by_cases hl : n = 1
  · exact no_grid_obstruction_of_single_side (Or.inl hl) obs
  by_cases hr : m = 1
  · exact no_grid_obstruction_of_single_side (Or.inr hr) obs
  have hnl : 2 ≤ n := by have := hn.out; omega
  have hml : 2 ≤ m := by have := hm.out; omega
  have h := Nat.mul_le_mul hnl hml
  simp only [Fintype.card_prod, Fintype.card_fin] at hsize
  omega

end GridRefinement
