import TrustedStatement

namespace GridRefinement

open Polynomial

private abbrev GridIndex := (Fin 8 × Fin 2) ⊕ (Fin 4 × Fin 2)
private abbrev GridPolynomial := MvPolynomial GridIndex ℚ
private abbrev GridField := FractionRing GridPolynomial
private abbrev GridClosure := AlgebraicClosure GridField

private noncomputable def embedGridPolynomial : GridPolynomial →ₐ[ℚ] GridClosure :=
  (IsScalarTower.toAlgHom ℚ GridField GridClosure).comp
    (IsScalarTower.toAlgHom ℚ GridPolynomial GridField)

private lemma embedGridPolynomial_injective : Function.Injective embedGridPolynomial :=
  (algebraMap GridField GridClosure).injective.comp
    (IsFractionRing.injective GridPolynomial GridField)

private lemma transcendental_edge_distance (i : Fin 8) (j : Fin 4) :
    Transcendental ℚ (embedGridPolynomial
      ((MvPolynomial.X (.inl (i,0)) - MvPolynomial.X (.inr (j,0))) *
       (MvPolynomial.X (.inl (i,1)) - MvPolynomial.X (.inr (j,1))))) := by
  classical
  let x : GridIndex → ℚ[X] := fun s =>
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

/-- A single model satisfies every hypothesis of the 8×4 statement at once.
The labels are roots of their individual distance quadratics. -/
theorem grid_hypotheses_satisfiable :
    ∃ (B : Subfield GridClosure) (I : GridClosure) (P : GridPositions GridClosure 8 4)
      (labels : Fin 8 → Fin 4 → GridClosure),
      I^2 = -1 ∧ GeneralPosition B P ∧
      (∀ i j, Transcendental ℚ (labels i j)) ∧
      (∀ i j, (P.z i-P.a j)*(P.w i-P.b j) = 2-labels i j-(labels i j)⁻¹) := by
  let v : GridIndex → GridClosure := embedGridPolynomial ∘ MvPolynomial.X
  let P : GridPositions GridClosure 8 4 :=
    ⟨fun i => v (.inl (i,0)), fun i => v (.inl (i,1)),
     fun j => v (.inr (j,0)), fun j => v (.inr (j,1))⟩
  let B : Subfield GridClosure := (⊥ : IntermediateField ℚ GridClosure).toSubfield
  have : Algebra.IsAlgebraic ℚ B := ⟨fun ⟨x,hx⟩ => by
    obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp hx
    have he : algebraMap ℚ B q = ⟨x,hx⟩ := Subtype.ext hq
    rw [← he]
    exact isAlgebraic_algebraMap q⟩
  have hv : AlgebraicIndependent ℚ v :=
    (MvPolynomial.algebraicIndependent_X GridIndex ℚ).map' embedGridPolynomial_injective
  have hP : GeneralPosition B P := by
    refine .planePlane ?_
    convert hv.extendScalars B using 1
    funext s
    rcases s with ⟨i,q⟩ | ⟨i,q⟩ <;> fin_cases q <;> rfl
  have hdist (i : Fin 8) (j : Fin 4) :
      Transcendental ℚ ((P.z i-P.a j)*(P.w i-P.b j)) := by
    simpa only [P, v, Function.comp_apply, map_mul, map_sub] using
      transcendental_edge_distance i j
  choose labels htrans he using fun (i : Fin 8) (j : Fin 4) =>
    exists_transcendental_label _ (hdist i j)
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : GridClosure) (n := 2) (by decide)
  exact ⟨B,I,P,labels,hI,hP,htrans,he⟩

end GridRefinement
