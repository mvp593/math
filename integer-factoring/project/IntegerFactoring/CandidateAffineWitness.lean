/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.AffineObservationAccuracy
import IntegerFactoring.CandidateMarking
import IntegerFactoring.ReconstructionAccuracy
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Span.Basic

namespace IntegerFactoring

open scoped BigOperators

theorem relationDot_ofFn {width : Nat} (a z : Fin width → Int) :
    relationDot (List.ofFn a) (List.ofFn z) = ∑ i, a i * z i := by
  induction width with
  | zero => simp [relationDot]
  | succ width ih => simp only [List.ofFn_succ, relationDot, Fin.sum_univ_succ, ih]

theorem realObservationDot_ofFn {width : Nat} (z : Fin width → Int) (observation : Fin width → ℝ) :
    realObservationDot (List.ofFn z) (List.ofFn observation) = ∑ i, (z i : ℝ) * observation i := by
  induction width with
  | zero => simp [realObservationDot]
  | succ width ih =>
    simp only [List.ofFn_succ]
    change (z 0 : ℝ) * observation 0 +
      realObservationDot (List.ofFn (z ∘ Fin.succ)) (List.ofFn (observation ∘ Fin.succ)) = _
    simp only [ih, Fin.sum_univ_succ, Function.comp_apply]

/-- An exact rational witness suffices for the executable finite stage.
The intermediate integer point uses the same denominator clearing as the
reconstruction stage. -/
theorem candidateFiniteFamily_of_rational_marked_solution {n target : Nat}
    {fields : List Int × List Int} {marks : List RelationColumn} {rows : List RelationEquation}
    (hm : candidateMarkedRows n target fields = some (marks, rows))
    (values : List ℚ) (hw : values.length = marks.length)
    (hsol : ∀ row ∈ rows, rationalRelationDot row.1 values = row.2) :
    ∃ family, candidateFiniteFamily n target fields = some (marks, family) := by
  let xs := values.map fun q => (q.num, q.den)
  obtain ⟨hpos, hlen, hs⟩ := clearRationalRelation values hsol
  exact candidateFiniteFamily_of_marked_solution hm
    (Int.ofNat (commonDenominator xs), clearedFractionCoefficients xs)
    (Int.ofNat_ne_zero.mpr hpos.ne') (hlen.trans hw) hs

private theorem rationalRelationDot_neg (coeffs : List Int) (values : List ℚ) :
    rationalRelationDot coeffs (values.map Neg.neg) = -rationalRelationDot coeffs values := by
  induction coeffs generalizing values with
  | nil => simp [rationalRelationDot]
  | cons a coeffs ih =>
    cases values with
    | nil => simp [rationalRelationDot]
    | cons v values =>
      simp only [List.map_cons, rationalRelationDot, ih, mul_neg, neg_add]

/-- Negating the upstream affine point gives the sign convention used by
the executable finite equations. -/
theorem candidateFiniteFamily_of_negative_rhs_solution {n target : Nat}
    {fields : List Int × List Int} {marks : List RelationColumn} {rows : List RelationEquation}
    (hm : candidateMarkedRows n target fields = some (marks, rows))
    (values : List ℚ) (hw : values.length = marks.length)
    (hsol : ∀ row ∈ rows, rationalRelationDot row.1 values = -(row.2 : ℚ)) :
    ∃ family, candidateFiniteFamily n target fields = some (marks, family) := by
  apply candidateFiniteFamily_of_rational_marked_solution hm (values.map Neg.neg)
    ((List.length_map Neg.neg).trans hw)
  intro row hr
  rw [rationalRelationDot_neg, hsol row hr, neg_neg]

private theorem realObservationDot_scale (a : Int) (zs : List Int) (values : List ℝ) :
    realObservationDot (zs.map (a * ·)) values = (a : ℝ) * realObservationDot zs values := by
  induction zs generalizing values with
  | nil => simp [realObservationDot]
  | cons z zs ih =>
    cases values with
    | nil => simp [realObservationDot]
    | cons x xs =>
      change ((a * z : Int) : ℝ) * x + realObservationDot (zs.map (a * ·)) xs =
        (a : ℝ) * ((z : ℝ) * x + realObservationDot zs xs)
      rw [ih, Int.cast_mul, mul_add, mul_assoc]

private theorem realObservationDot_cross (a b : Int) (zs ws : List Int) (values : List ℝ) :
    realObservationDot (crossCoefficients a b zs ws) values =
      (a : ℝ) * realObservationDot zs values - (b : ℝ) * realObservationDot ws values := by
  induction zs generalizing ws values with
  | nil =>
    cases ws with
    | nil => simp [crossCoefficients, realObservationDot]
    | cons w ws =>
      have hc : crossCoefficients a b [] (w :: ws) = (w :: ws).map ((-b) * ·) := by
        unfold crossCoefficients
        exact List.map_congr_left (fun y _ => (Int.neg_mul b y).symm)
      rw [hc, realObservationDot_scale, Int.cast_neg, neg_mul]
      simp [realObservationDot]
  | cons z zs ih =>
    cases ws with
    | nil =>
      change realObservationDot ((z :: zs).map (a * ·)) values = _
      rw [realObservationDot_scale]
      simp [realObservationDot]
    | cons w ws =>
      cases values with
      | nil => simp [realObservationDot]
      | cons x xs =>
        change ((a * z - b * w : Int) : ℝ) * x +
          realObservationDot (crossCoefficients a b zs ws) xs =
          (a : ℝ) * ((z : ℝ) * x + realObservationDot zs xs) -
          (b : ℝ) * ((w : ℝ) * x + realObservationDot ws xs)
        rw [ih, Int.cast_sub, Int.cast_mul, Int.cast_mul]
        ring

private theorem realObservationDot_zero (width : Nat) (values : List ℝ) :
    realObservationDot (List.replicate width 0) values = 0 := by
  induction width generalizing values with
  | zero => simp [realObservationDot]
  | succ width ih =>
    cases values with
    | nil => simp [realObservationDot]
    | cons x xs =>
      change ((0 : Int) : ℝ) * x + realObservationDot (List.replicate width 0) xs = 0
      simp [ih]

private theorem observation_combination_mem {ι : Type*} (observations : ι → List ℝ)
    (S : Submodule ℝ (ι → ℝ)) (width : Nat) (args : List Int) (directions : List (List Int))
    (h : ∀ z ∈ directions, (fun i => realObservationDot z (observations i)) ∈ S) :
    (fun i => realObservationDot (combineRelationDirections width args directions) (observations i)) ∈ S := by
  induction directions generalizing args with
  | nil =>
    cases args <;>
      simpa only [combineRelationDirections, realObservationDot_zero, Pi.zero_def] using S.zero_mem
  | cons direction rest ih =>
    cases args with
    | nil =>
      simpa only [combineRelationDirections, realObservationDot_zero, Pi.zero_def] using S.zero_mem
    | cons a args =>
      have hv := h direction List.mem_cons_self
      have ht := ih args (fun v hv => h v (List.mem_cons_of_mem _ hv))
      have hz := S.add_mem (S.smul_mem (a : ℝ) hv) ht
      convert hz using 1
      funext i
      change realObservationDot (crossCoefficients a (-1) direction
        (combineRelationDirections width args rest)) (observations i) =
        (a : ℝ) * realObservationDot direction (observations i) +
          realObservationDot (combineRelationDirections width args rest) (observations i)
      simp [realObservationDot_cross]

/-- The direction numerators produced by the actual affine elimination
span the same real observations as all integer vectors in the finite
kernel. This transfers a rank witness through the executable elimination. -/
theorem affineDirectionObservations_span {ι : Type*} {width : Nat} {rows : List RelationEquation}
    {family : AffineRelationFamily} (h : buildAffineRelationFamily width rows = some family)
    (observations : ι → List ℝ) :
    let observe (z : List Int) := fun i => realObservationDot z (observations i)
    Submodule.span ℝ (Set.range (fun j : Fin family.2.2.length => observe family.2.2[j])) =
      Submodule.span ℝ {x | ∃ z : List Int, z.length = width ∧ satisfiesEquations rows z 0 ∧ x = observe z} := by
  let observe (z : List Int) := fun i => realObservationDot z (observations i)
  let S := Submodule.span ℝ (Set.range (fun j : Fin family.2.2.length => observe family.2.2[j]))
  obtain ⟨hn, _, _, hd⟩ := buildAffineRelationFamily_sound h
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hj := hd family.2.2[j] (List.getElem_mem j.isLt)
    exact Submodule.subset_span ⟨_, hj.1, hj.2, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨z, hw, hz, rfl⟩
    obtain ⟨args, _, hc⟩ := buildAffineRelationFamily_homogeneous h z hw hz
    have hs : ∀ v ∈ family.2.2, observe v ∈ S := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact Submodule.subset_span (Set.mem_range_self (⟨j, hj⟩ : Fin family.2.2.length))
    have hmem := observation_combination_mem observations S width args family.2.2 hs
    rw [hc] at hmem
    have he : observe (z.map (family.1 * ·)) = (family.1 : ℝ) • observe z := by
      funext i
      exact realObservationDot_scale family.1 z (observations i)
    change observe (z.map (family.1 * ·)) ∈ S at hmem
    rw [he] at hmem
    have hunit : (family.1 : ℝ) ≠ 0 := by exact_mod_cast hn
    change observe z ∈ S
    simpa only [smul_smul, inv_mul_cancel₀ hunit, one_smul] using
      S.smul_mem (family.1 : ℝ)⁻¹ hmem

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
