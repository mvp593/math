/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceField
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField

namespace Quartic
noncomputable section

/-- The coefficient `D = 11 - 6√2` in the source elliptic curve. -/
def sourceD : SourceField := 11 - 6 * sourceRho

/-- The source Weierstrass model `y² = x³ - D x`. -/
def sourceCurve : WeierstrassCurve SourceField := ⟨0, 0, 0, -sourceD, 0⟩

/-- Coordinates of the point `R = (1 + √2, 2√2)` used in the source expression `P = 2R`. -/
def sourceRX : SourceField := 1 + sourceRho

def sourceRY : SourceField := 2 * sourceRho

/-- The x-coordinate of the distinguished source point. -/
def sourcePX : SourceField := (57 - 28 * sourceRho) / 8

/-- The y-coordinate of the distinguished source point. -/
def sourcePY : SourceField := (-660 + 417 * sourceRho) / 32

theorem sourceD_ne_zero : sourceD ≠ 0 := by
  have h : sourceD * ((11 + 6 * sourceRho) / 49) = 1 := by
    dsimp [sourceD]
    have hr : sourceRho ^ 2 = (2 : SourceField) := sourceRho_sq
    field_simp
    calc
      (11 - 6 * sourceRho) * (11 + 6 * sourceRho) =
          121 - 36 * sourceRho ^ 2 := by ring
      _ = 49 := by rw [hr]; norm_num
  intro hz
  rw [hz, zero_mul] at h
  norm_num at h

theorem sourceRPoint_on_curve :
    WeierstrassCurve.Affine.Equation sourceCurve sourceRX sourceRY := by
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [sourceCurve, sourceRX, sourceRY, sourceD]
  have hr : sourceRho ^ 2 = (2 : SourceField) := sourceRho_sq
  have hr3 : sourceRho ^ 3 = 2 * sourceRho := by calc
    sourceRho ^ 3 = sourceRho ^ 2 * sourceRho := by ring
    _ = 2 * sourceRho := by rw [hr]
  ring_nf
  rw [hr3, hr]
  ring

theorem sourceR_slope :
    WeierstrassCurve.Affine.slope sourceCurve sourceRX sourceRX sourceRY sourceRY =
      3 - sourceRho / 4 := by
  have hne : sourceRY ≠ WeierstrassCurve.Affine.negY sourceCurve sourceRX sourceRY := by
    dsimp [sourceRY, sourceCurve]
    intro h
    have hz : (4 : SourceField) * sourceRho = 0 := by linear_combination h
    have := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    exact sourceRho_ne_zero this
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
  dsimp [sourceCurve, sourceRX, sourceRY, sourceD]
  field_simp [sourceRho_ne_zero]
  ring_nf
  rw [sourceRho_sq]
  ring

theorem sourceR_double_x :
    WeierstrassCurve.Affine.addX sourceCurve sourceRX sourceRX
      (WeierstrassCurve.Affine.slope sourceCurve sourceRX sourceRX sourceRY sourceRY) = sourcePX := by
  rw [sourceR_slope]
  dsimp [sourceCurve, sourceRX, sourcePX, sourceD, WeierstrassCurve.Affine.addX]
  ring_nf
  rw [sourceRho_sq]
  ring

theorem sourceR_double_y :
    WeierstrassCurve.Affine.addY sourceCurve sourceRX sourceRX sourceRY
      (WeierstrassCurve.Affine.slope sourceCurve sourceRX sourceRX sourceRY sourceRY) = sourcePY := by
  rw [sourceR_slope]
  dsimp [sourceCurve, sourceRX, sourceRY, sourcePX, sourcePY, sourceD,
    WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX]
  have hr3 : sourceRho ^ 3 = 2 * sourceRho := by calc
    sourceRho ^ 3 = sourceRho ^ 2 * sourceRho := by ring
    _ = 2 * sourceRho := by rw [sourceRho_sq]
  ring_nf
  rw [hr3, sourceRho_sq]
  ring

theorem sourcePoint_on_curve :
    WeierstrassCurve.Affine.Equation sourceCurve sourcePX sourcePY := by
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [sourceCurve, sourcePX, sourcePY, sourceD]
  have hr : sourceRho ^ 2 = (2 : SourceField) := sourceRho_sq
  have hr3 : sourceRho ^ 3 = 2 * sourceRho := by
    calc
      sourceRho ^ 3 = sourceRho ^ 2 * sourceRho := by ring
      _ = 2 * sourceRho := by rw [hr]
  field_simp
  ring_nf
  rw [hr3, hr]
  field_simp <;> ring

theorem sourceCurve_discriminant_ne_zero : sourceCurve.Δ ≠ 0 := by
  have hΔ : sourceCurve.Δ = 64 * sourceD ^ 3 := by
    rw [sourceCurve, WeierstrassCurve.Δ]
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 sourceD_ne_zero)

theorem sourceCurve_isElliptic : WeierstrassCurve.IsElliptic sourceCurve := by
  rw [WeierstrassCurve.isElliptic_iff]
  exact isUnit_iff_ne_zero.mpr sourceCurve_discriminant_ne_zero

theorem sourceCurve_twoTorsionPolynomial_eval (x : SourceField) :
    sourceCurve.twoTorsionPolynomial.toPoly.eval x =
      4 * x * (x - (3 - sourceRho)) * (x + (3 - sourceRho)) := by
  rw [WeierstrassCurve.eval_toPoly_twoTorsionPolynomial]
  dsimp [sourceCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, sourceD]
  have hr : sourceRho ^ 2 = (2 : SourceField) := sourceRho_sq
  ring_nf
  rw [hr]
  ring

theorem sourceCurve_twoTorsionPolynomial_isRoot_iff (x : SourceField) :
    sourceCurve.twoTorsionPolynomial.toPoly.IsRoot x ↔
      x = 0 ∨ x = 3 - sourceRho ∨ x = -(3 - sourceRho) := by
  rw [Polynomial.IsRoot.def, sourceCurve_twoTorsionPolynomial_eval]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h4 | hx
        · norm_num at h4
        · exact Or.inl hx
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))
  · rintro (hx | hx | hx)
    · subst x
      simp
    · rw [hx]
      simp
    · rw [hx]
      simp

theorem sourceRho_ne_three : sourceRho ≠ 3 := by
  intro h
  have hsq : sourceRho ^ 2 = (3 : SourceField) ^ 2 :=
    congrArg (fun z : SourceField => z ^ 2) h
  rw [sourceRho_sq] at hsq
  norm_num at hsq

theorem sourceCurve_twoTorsion_root_values_distinct :
    0 ≠ 3 - sourceRho ∧ 0 ≠ -(3 - sourceRho) ∧
      3 - sourceRho ≠ -(3 - sourceRho) := by
  have ha : 3 - sourceRho ≠ 0 := by
    intro h
    exact sourceRho_ne_three (sub_eq_zero.mp h).symm
  refine ⟨Ne.symm ha, Ne.symm (neg_ne_zero.mpr ha), ?_⟩
  intro heq
  have hzero : (2 : SourceField) * (3 - sourceRho) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hzero with htwo | hroot
  · norm_num at htwo
  · exact ha hroot

theorem sourceCurve_affine_double_zero_iff {x y : SourceField}
    (hns : WeierstrassCurve.Affine.Nonsingular sourceCurve x y) :
    WeierstrassCurve.Affine.Point.some (W' := sourceCurve) x y hns +
      WeierstrassCurve.Affine.Point.some (W' := sourceCurve) x y hns = 0 ↔ y = 0 := by
  constructor
  · intro hP
    have hy : y = WeierstrassCurve.Affine.negY sourceCurve x y := by
      by_contra hne
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne] at hP
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ hP
    dsimp [sourceCurve, WeierstrassCurve.Affine.negY] at hy
    have htwo : (2 : SourceField) * y = 0 := by linear_combination hy
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  · intro hy
    apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
    rw [hy]
    simp [sourceCurve, WeierstrassCurve.Affine.negY]

theorem sourceCurve_twoTorsion_affine_coordinates {x y : SourceField}
    (hns : WeierstrassCurve.Affine.Nonsingular sourceCurve x y)
    (hP : WeierstrassCurve.Affine.Point.some (W' := sourceCurve) x y hns +
      WeierstrassCurve.Affine.Point.some (W' := sourceCurve) x y hns = 0) :
    y = 0 ∧ (x = 0 ∨ x = 3 - sourceRho ∨ x = -(3 - sourceRho)) := by
  have hxroot :=
    WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hns hP
  exact ⟨(sourceCurve_affine_double_zero_iff hns).mp hP,
    (sourceCurve_twoTorsionPolynomial_isRoot_iff x).mp hxroot⟩

theorem sourceCurve_affine_twoTorsion_exists_of_root {x : SourceField}
    (hx : sourceCurve.twoTorsionPolynomial.toPoly.IsRoot x) :
    ∃ hns : WeierstrassCurve.Affine.Nonsingular sourceCurve x 0,
      WeierstrassCurve.Affine.Point.some (W' := sourceCurve) x 0 hns +
        WeierstrassCurve.Affine.Point.some (W' := sourceCurve) x 0 hns = 0 := by
  have h2 : NeZero (2 : SourceField) := ⟨by norm_num⟩
  obtain ⟨y, hns, hP⟩ :=
    (WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_iff h2
      sourceCurve_discriminant_ne_zero x).mp hx
  have hy := (sourceCurve_affine_double_zero_iff hns).mp hP
  subst y
  exact ⟨hns, hP⟩

def sourceCurveAffineTwoTorsionCoordinates : Set (SourceField × SourceField) :=
  {xy | ∃ hns : WeierstrassCurve.Affine.Nonsingular sourceCurve xy.1 xy.2,
    WeierstrassCurve.Affine.Point.some (W' := sourceCurve) xy.1 xy.2 hns +
      WeierstrassCurve.Affine.Point.some (W' := sourceCurve) xy.1 xy.2 hns = 0}

theorem sourceCurve_affine_twoTorsion_coordinates_iff (x y : SourceField) :
    (x, y) ∈ sourceCurveAffineTwoTorsionCoordinates ↔
      y = 0 ∧ (x = 0 ∨ x = 3 - sourceRho ∨ x = -(3 - sourceRho)) := by
  constructor
  · rintro ⟨hns, hP⟩
    exact sourceCurve_twoTorsion_affine_coordinates hns hP
  · rintro ⟨rfl, hx⟩
    exact sourceCurve_affine_twoTorsion_exists_of_root
      ((sourceCurve_twoTorsionPolynomial_isRoot_iff x).mpr hx)

theorem sourceCurveAffineTwoTorsionCoordinates_eq :
    sourceCurveAffineTwoTorsionCoordinates =
      {(0, 0), (3 - sourceRho, 0), (-(3 - sourceRho), 0)} := by
  ext xy
  rcases xy with ⟨x, y⟩
  rw [sourceCurve_affine_twoTorsion_coordinates_iff]
  aesop

theorem sourceCurveAffineTwoTorsionCoordinates_finite :
    sourceCurveAffineTwoTorsionCoordinates.Finite := by
  rw [sourceCurveAffineTwoTorsionCoordinates_eq]
  simp

theorem sourceCurveAffineTwoTorsionCoordinates_ncard :
    sourceCurveAffineTwoTorsionCoordinates.ncard = 3 := by
  rw [sourceCurveAffineTwoTorsionCoordinates_eq]
  have ha : 3 - sourceRho ≠ 0 := by
    intro h
    exact sourceRho_ne_three (sub_eq_zero.mp h).symm
  have hneg : -(3 - sourceRho) ≠ 0 := neg_ne_zero.mpr ha
  have hminus : sourceRho - 3 ≠ 0 := by simpa using hneg
  have hm : 3 - sourceRho ≠ -(3 - sourceRho) :=
    sourceCurve_twoTorsion_root_values_distinct.2.2
  have h0 : ((0 : SourceField), (0 : SourceField)) ∉
      ({(3 - sourceRho, (0 : SourceField)), (-(3 - sourceRho), (0 : SourceField))} :
        Set (SourceField × SourceField)) := by
    simp [Prod.mk.injEq, Ne.symm ha, Ne.symm hminus]
  have hm' : 3 - sourceRho ≠ sourceRho - 3 := by simpa using hm
  have h1 : (3 - sourceRho, (0 : SourceField)) ∉
      ({(-(3 - sourceRho), (0 : SourceField))} : Set (SourceField × SourceField)) := by
    simp [Prod.mk.injEq, hm']
  rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1]
  simp

instance sourceCurve_isElliptic_inst : WeierstrassCurve.IsElliptic sourceCurve :=
  sourceCurve_isElliptic

/-- The affine halving point appearing in the source's formula `P = 2R`. -/
noncomputable def sourceRPoint : WeierstrassCurve.Affine.Point sourceCurve :=
  WeierstrassCurve.Affine.Point.mk sourceRPoint_on_curve

/-- The distinguished rational point on the source elliptic curve. -/
noncomputable def sourcePoint : WeierstrassCurve.Affine.Point sourceCurve :=
  WeierstrassCurve.Affine.Point.mk sourcePoint_on_curve

theorem sourcePoint_eq_double : sourcePoint = sourceRPoint + sourceRPoint := by
  have hne : sourceRY ≠ WeierstrassCurve.Affine.negY sourceCurve sourceRX sourceRY := by
    dsimp [sourceRY, sourceCurve]
    intro h
    have hz : (4 : SourceField) * sourceRho = 0 := by linear_combination h
    exact sourceRho_ne_zero ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  simp only [sourcePoint, sourceRPoint, WeierstrassCurve.Affine.Point.mk,
    WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne,
    sourceR_double_x, sourceR_double_y]

theorem sourcePoint_xRep : sourcePoint.xRep = ![sourcePX, 1] := by
  simp [sourcePoint, WeierstrassCurve.Affine.Point.mk,
    WeierstrassCurve.Affine.Point.xRep]

theorem sourcePoint_ne_zero : sourcePoint ≠ 0 := by
  intro h
  have hx := congrArg (fun Q : WeierstrassCurve.Affine.Point sourceCurve => Q.xRep) h
  rw [sourcePoint_xRep] at hx
  have hcoord := congrArg (fun v : Fin 2 → SourceField => v 1) hx
  norm_num at hcoord

theorem sourcePY_ne_zero : sourcePY ≠ 0 := by
  have hrepr : sourcePY =
      algebraMap ℚ SourceField ((-660 : ℚ) / 32) +
        algebraMap ℚ SourceField ((417 : ℚ) / 32) * sourceRho := by
    dsimp [sourcePY]
    push_cast
    field_simp
    norm_num
    ring
  rw [hrepr]
  have hchart := (sourceField_chart_ne_zero_iff ((-660 : ℚ) / 32) ((417 : ℚ) / 32)).2
    (Or.inr (by norm_num))
  simpa [Algebra.smul_def] using hchart

theorem sourcePoint_not_two_torsion : (2 : ℤ) • sourcePoint ≠ 0 := by
  intro hdouble
  have hsum : sourcePoint + sourcePoint = 0 := by
    simpa [two_zsmul] using hdouble
  have hns : WeierstrassCurve.Affine.Nonsingular sourceCurve sourcePX sourcePY :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp sourcePoint_on_curve
  have hY : sourcePY = 0 := by
    simpa [sourcePoint] using
      (sourceCurve_affine_double_zero_iff hns).mp hsum
  exact sourcePY_ne_zero hY

theorem sourcePoint_naiveHeight_eq :
    sourcePoint.naiveHeight = Height.logHeight ![sourcePX, 1] := by
  rw [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight, sourcePoint_xRep]

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
