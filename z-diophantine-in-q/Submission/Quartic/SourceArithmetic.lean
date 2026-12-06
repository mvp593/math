/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceCurve
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField

namespace Quartic
noncomputable section

/-- The source's group-generation assertion `2E(K) = ℤP`, represented
as equality of the two point sets in the checked Mathlib model. It is
stated here separately from its proof. -/
def sourceEllipticGroupPremise : Prop := by
  classical
  exact Set.range (fun Q : WeierstrassCurve.Affine.Point sourceCurve => (2 : ℤ) • Q) =
    Set.range (fun n : ℤ => n • sourcePoint)

/-- A relative-height consequence of the source's absolute logarithmic
height lower bound for every nonzero multiple of the distinguished point.
The proof of the absolute bound is in `Quartic.SourcePointHeight`. -/
def sourcePointHeightPremise : Prop :=
  ∀ n : ℤ, n ≠ 0 →
    Height.logHeight (n • sourcePoint).xRep ≥ (n : ℝ) ^ 2 - 6

/-- The first arithmetic input from the source packages the group equality
and point-height estimate. -/
def sourceIndexAndHeightPremises : Prop :=
  sourceEllipticGroupPremise ∧ sourcePointHeightPremise

theorem sourcePoint_index_of_group_premise (h : sourceEllipticGroupPremise)
    (Q : WeierstrassCurve.Affine.Point sourceCurve) :
    ∃ n : ℤ, (2 : ℤ) • Q = n • sourcePoint := by
  have hm : (2 : ℤ) • Q ∈ Set.range (fun n : ℤ => n • sourcePoint) := by
    rw [← h]
    exact ⟨Q, rfl⟩
  obtain ⟨n, hn⟩ := Set.mem_range.mp hm
  exact ⟨n, hn.symm⟩

/-- The source states its height estimate using the projective logarithmic
height of the x-coordinate. This is exactly Mathlib's naive point height. -/
theorem sourcePoint_height_lower_bound_of_premises (h : sourcePointHeightPremise)
    (n : ℤ) (hn : n ≠ 0) :
    (n • sourcePoint).naiveHeight ≥ (n : ℝ) ^ 2 - 6 := by
  simpa [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight] using h n hn

theorem sourcePoint_logHeight_lower_bound_of_premises
    (h : sourcePointHeightPremise) (n : ℤ) (hn : n ≠ 0) :
    Height.logHeight (n • sourcePoint).xRep ≥ (n : ℝ) ^ 2 - 6 := h n hn

/-- The x-coordinate of twice the distinguished point, expressed by the
standard tangent formula. This is a checked coordinate starting point for
explicit denominator calculations on higher multiples. -/
theorem sourcePoint_double_xRep_zero :
    ((2 : ℤ) • sourcePoint).xRep 0 =
      (sourcePX ^ 4 - sourceCurve.b₄ * sourcePX ^ 2 -
        2 * sourceCurve.b₆ * sourcePX - sourceCurve.b₈) /
        (4 * sourcePX ^ 3 + sourceCurve.b₂ * sourcePX ^ 2 +
          2 * sourceCurve.b₄ * sourcePX + sourceCurve.b₆) := by
  have hns : WeierstrassCurve.Affine.Nonsingular sourceCurve sourcePX sourcePY :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp sourcePoint_on_curve
  have hp : sourcePoint = WeierstrassCurve.Affine.Point.some sourcePX sourcePY hns := by
    simp [sourcePoint, WeierstrassCurve.Affine.Point.mk]
  have hne : sourcePY ≠ WeierstrassCurve.Affine.negY sourceCurve sourcePX sourcePY := by
    intro hy
    have hz : sourcePoint + sourcePoint = 0 := by
      rw [hp]
      exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy
    have htwo : (2 : ℤ) • sourcePoint = 0 := by
      simpa [two_zsmul] using hz
    exact sourcePoint_not_two_torsion htwo
  rw [two_zsmul, hp]
  rw [WeierstrassCurve.Affine.Point.xRep_add_self_of_Y_ne hns hne]
  rfl

/-- Exact quadratic-field coordinates of the doubled source point. This
finite calculation provides the first explicit multiple coordinate for
checking algebraic denominator growth. -/
theorem sourcePoint_double_xRep_explicit :
    ((2 : ℤ) • sourcePoint).xRep 0 =
      (8226963211 : ℚ) / 2285245536 +
        ((-1063929023 : ℚ) / 1713934152) * sourceRho := by
  rw [sourcePoint_double_xRep_zero]
  dsimp [sourcePX, sourceCurve, sourceD, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.b₂]
  have hr3 : sourceRho ^ 3 = 2 * sourceRho := by
    calc
      sourceRho ^ 3 = sourceRho ^ 2 * sourceRho := by ring
      _ = 2 * sourceRho := by rw [sourceRho_sq]
  have hr4 : sourceRho ^ 4 = 4 := by
    calc
      sourceRho ^ 4 = sourceRho ^ 2 * sourceRho ^ 2 := by ring
      _ = 4 := by rw [sourceRho_sq]; norm_num
  have hden :
      (57 - 28 * sourceRho) *
          ((57 - 28 * sourceRho) * ((57 - 28 * sourceRho) * 4 +
              8 * 0 * (0 + 4)) +
            8 ^ 2 * 2 * (-(2 * (11 - sourceRho * 6)) + 0 ^ 2)) +
        8 ^ 3 * 0 * (0 + 4) ≠ 0 := by
    have hform :
        (57 - 28 * sourceRho) *
            ((57 - 28 * sourceRho) * ((57 - 28 * sourceRho) * 4 +
                8 * 0 * (0 + 4)) +
              8 ^ 2 * 2 * (-(2 * (11 - sourceRho * 6)) + 0 ^ 2)) +
          8 ^ 3 * 0 * (0 + 4) = (1566756 : SourceField) - 1100880 * sourceRho := by
      ring_nf
      rw [hr3, sourceRho_sq]
      ring
    rw [hform]
    have hchart : (algebraMap ℚ SourceField 1566756 +
        (-1100880 : ℚ) • sourceRho) ≠ 0 :=
      (sourceField_chart_ne_zero_iff 1566756 (-1100880)).2 (Or.inl (by norm_num))
    simpa [Algebra.smul_def, sub_eq_add_neg] using hchart
  field_simp [hden]
  ring_nf
  rw [hr3, hr4, sourceRho_sq]
  ring

/-- A nonintegral rational trace obstructs integrality of the source-field
 element: an integral element has natural algebraic denominator one, while
its trace denominator is bounded by that denominator. -/
theorem sourceField_not_integral_of_trace_denominator_gt_one (x : SourceField)
    (htrace : 1 < (Algebra.trace ℚ SourceField x).den) :
    ¬ IsIntegral ℤ x := by
  intro hx
  have htraceIntegral : IsIntegral ℤ (Algebra.trace ℚ SourceField x) :=
    Algebra.isIntegral_trace hx
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral htraceIntegral
  have hden : (Algebra.trace ℚ SourceField x).den = 1 := by
    rw [← hz]
    simp
  omega

/-- The doubled point's x-coordinate is not an algebraic integer: its
field trace is the nonintegral rational `2 * 8226963211/2285245536`. -/
theorem sourcePoint_double_xRep_not_integral :
    ¬ @IsIntegral ℤ SourceField _ _ (Ring.toIntAlgebra SourceField)
      (((2 : ℤ) • sourcePoint).xRep 0) := by
  apply sourceField_not_integral_of_trace_denominator_gt_one
  have hvalue : Algebra.trace ℚ SourceField
      (((2 : ℤ) • sourcePoint).xRep 0) =
      2 * ((8226963211 : ℚ) / 2285245536) := by
    rw [sourcePoint_double_xRep_explicit]
    have hc : (8226963211 : ℚ) / 2285245536 +
        ((-1063929023 : ℚ) / 1713934152) * sourceRho =
        algebraMap ℚ SourceField ((8226963211 : ℚ) / 2285245536) +
        ((-1063929023 : ℚ) / 1713934152) • sourceRho := by
      simp [Algebra.smul_def]
    rw [hc, sourceTrace_chart]
  rw [hvalue]
  norm_num

/-- The source point's x-coordinate is not an algebraic integer: its field
trace is `57/4`. -/
theorem sourcePoint_xRep_zero_not_integral :
    ¬ @IsIntegral ℤ SourceField _ _ (Ring.toIntAlgebra SourceField)
      (sourcePoint.xRep 0) := by
  apply sourceField_not_integral_of_trace_denominator_gt_one
  have hvalue : Algebra.trace ℚ SourceField (sourcePoint.xRep 0) =
      (57 : ℚ) / 4 := by
    rw [sourcePoint_xRep]
    change Algebra.trace ℚ SourceField sourcePX = _
    have hc : sourcePX = algebraMap ℚ SourceField ((57 : ℚ) / 8) +
        ((-28 : ℚ) / 8) • sourceRho := by
      dsimp [sourcePX]
      simp [Algebra.smul_def]
      ring
    rw [hc, sourceTrace_chart]
    norm_num
  rw [hvalue]
  norm_num

/-- For every element of the quadratic field, the denominator of its
rational trace is bounded by its natural algebraic denominator. Indeed, an
integral multiple of the element has integral trace; integrality in `ℚ`
forces the reduced denominator of the trace to divide that multiple. -/
theorem sourceField_trace_denominator_le_natDenominator (x : SourceField) :
    (Algebra.trace ℚ SourceField x).den ≤ Algebra.natDenominator x := by
  let q : ℚ := Algebra.trace ℚ SourceField x
  let d : ℕ := Algebra.natDenominator x
  have hxi : IsIntegral ℤ (d • x) := by
    exact (Algebra.natDenominator_dvd_iff).mp
      (dvd_rfl : Algebra.natDenominator x ∣ d)
  have htrace : IsIntegral ℤ (Algebra.trace ℚ SourceField (d • x)) :=
    Algebra.isIntegral_trace hxi
  have hscaled : Algebra.trace ℚ SourceField (d • x) = (d : ℚ) * q := by
    rw [map_nsmul]
    simp [q]
  rw [hscaled] at htrace
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral htrace
  have hone : ((d : ℚ) * q).den = 1 := by
    rw [← hz]
    simp
  have hform : (d : ℚ) * q = ((d : ℤ) * q.num : ℚ) / q.den := by
    calc
      (d : ℚ) * q = (d : ℚ) * ((q.num : ℚ) / q.den) :=
        congrArg (fun v : ℚ => (d : ℚ) * v) (Rat.num_div_den q).symm
      _ = ((d : ℤ) * q.num : ℚ) / q.den := by push_cast; ring
  rw [hform] at hone
  push_cast at hone
  have heq : (d : ℚ) * (q.num : ℚ) / q.den =
      (((d : ℤ) * q.num : ℤ) : ℚ) / (q.den : ℤ) := by
    push_cast
    ring
  rw [heq] at hone
  have hdivI : (q.den : ℤ) ∣ (d : ℤ) * q.num :=
    (Rat.den_div_intCast_eq_one_iff ((d : ℤ) * q.num) (q.den : ℤ)
      (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt q.den_pos))).mp hone
  have hdiv : q.den ∣ d * q.num.natAbs := by
    have hdiv' := (Int.natCast_dvd).mp hdivI
    simpa [Int.natAbs_mul] using hdiv'
  have hcop : Nat.Coprime q.den q.num.natAbs := (Rat.reduced q).symm
  have hdvd : q.den ∣ d := (Nat.Coprime.dvd_mul_right hcop).mp hdiv
  have hxalg : IsAlgebraic ℤ x :=
    IsFractionRing.isAlgebraic_iff ℤ _ _ |>.mpr (.of_finite ℚ x)
  have hdpos : 0 < d := by
    dsimp [d]
    exact Nat.pos_of_ne_zero (IsAlgebraic.natDenominator_ne_zero hxalg)
  exact Nat.le_of_dvd hdpos hdvd

/-- The source point's x-coordinate has algebraic natural denominator at
least the reduced denominator of its rational trace. -/
theorem sourcePoint_xRep_zero_natDenominator_lower_bound :
    4 ≤ Algebra.natDenominator (sourcePoint.xRep 0) := by
  have hvalue : Algebra.trace ℚ SourceField (sourcePoint.xRep 0) =
      (57 : ℚ) / 4 := by
    rw [sourcePoint_xRep]
    change Algebra.trace ℚ SourceField sourcePX = _
    have hc : sourcePX = algebraMap ℚ SourceField ((57 : ℚ) / 8) +
        ((-28 : ℚ) / 8) • sourceRho := by
      dsimp [sourcePX]
      simp [Algebra.smul_def]
      ring
    rw [hc, sourceTrace_chart]
    norm_num
  have hden : 4 ≤ (Algebra.trace ℚ SourceField (sourcePoint.xRep 0)).den := by
    rw [hvalue]
    norm_num
  exact hden.trans (sourceField_trace_denominator_le_natDenominator _)

/-- The natural algebraic denominator of `x(2P)` is at least the
reduced denominator of its rational trace, an explicit large integer. -/
theorem sourcePoint_double_natDenominator_lower_bound :
    1142622768 ≤ Algebra.natDenominator (((2 : ℤ) • sourcePoint).xRep 0) := by
  have hvalue : Algebra.trace ℚ SourceField (((2 : ℤ) • sourcePoint).xRep 0) =
      (8226963211 : ℚ) / 1142622768 := by
    rw [sourcePoint_double_xRep_explicit]
    have hc : (8226963211 : ℚ) / 2285245536 +
        ((-1063929023 : ℚ) / 1713934152) * sourceRho =
        algebraMap ℚ SourceField ((8226963211 : ℚ) / 2285245536) +
        ((-1063929023 : ℚ) / 1713934152) • sourceRho := by
      simp [Algebra.smul_def]
    rw [hc, sourceTrace_chart]
    norm_num
  have hden : 1142622768 ≤
      (Algebra.trace ℚ SourceField (((2 : ℤ) • sourcePoint).xRep 0)).den := by
    rw [hvalue]
    norm_num
  exact hden.trans (sourceField_trace_denominator_le_natDenominator _)

theorem sourceLogHeight_one_ge_log_natDenominator (x : SourceField) :
    Real.log (Algebra.natDenominator x : ℝ) ≤ Height.logHeight₁ x := by
  rw [Height.logHeight₁_eq_log_mulHeight₁]
  apply Real.log_le_log
  · have hx : IsAlgebraic ℤ x :=
      IsFractionRing.isAlgebraic_iff ℤ _ _ |>.mpr (.of_finite ℚ x)
    exact_mod_cast Nat.pos_of_ne_zero (IsAlgebraic.natDenominator_ne_zero hx)
  · exact_mod_cast NumberField.natDenominator_le_mulHeight₁ x

/-- A nonintegral source coordinate cannot have natural algebraic
 denominator one. -/
theorem sourcePoint_natDenominator_ne_one_of_not_integral (n : ℤ)
    (hnot : ¬ @IsIntegral ℤ SourceField _ _ (Ring.toIntAlgebra SourceField)
      ((n • sourcePoint).xRep 0)) :
    Algebra.natDenominator ((n • sourcePoint).xRep 0) ≠ 1 := by
  intro hden
  have hdvd : Algebra.natDenominator ((n • sourcePoint).xRep 0) ∣ 1 := by
    rw [hden]
  have hint := (Algebra.natDenominator_dvd_iff).mp hdvd
  exact hnot (by simpa using hint)

/-- If the natural algebraic denominator of a source coordinate is not
one, it is strictly larger than one. -/
theorem sourcePoint_natDenominator_gt_one (n : ℤ)
    (hne : Algebra.natDenominator ((n • sourcePoint).xRep 0) ≠ 1) :
    1 < Algebra.natDenominator ((n • sourcePoint).xRep 0) := by
  have hx : IsAlgebraic ℤ ((n • sourcePoint).xRep 0) :=
    IsFractionRing.isAlgebraic_iff ℤ _ _ |>.mpr (.of_finite ℚ _)
  exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨IsAlgebraic.natDenominator_ne_zero hx, hne⟩

theorem sourcePoint_height_ge_log_x_denominator (n : ℤ) :
    Real.log (Algebra.natDenominator ((n • sourcePoint).xRep 0) : ℝ) ≤
      Height.logHeight (n • sourcePoint).xRep := by
  rw [← WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight,
    WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight₁]
  exact sourceLogHeight_one_ge_log_natDenominator _

/-- The preceding exact denominator bound yields an explicit logarithmic
height lower bound for the doubled point. -/
theorem sourcePoint_double_logHeight_lower_bound :
    Real.log 1142622768 ≤ Height.logHeight (((2 : ℤ) • sourcePoint).xRep) := by
  have hdenReal : (1142622768 : ℝ) ≤
      (Algebra.natDenominator (((2 : ℤ) • sourcePoint).xRep 0) : ℝ) := by
    exact_mod_cast sourcePoint_double_natDenominator_lower_bound
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1142622768) hdenReal
  exact hlog.trans (sourcePoint_height_ge_log_x_denominator 2)

theorem sourcePoint_logHeight_pos_of_not_integral (n : ℤ)
    (hnot : ¬ @IsIntegral ℤ SourceField _ _ (Ring.toIntAlgebra SourceField)
      ((n • sourcePoint).xRep 0)) :
    0 < Height.logHeight (n • sourcePoint).xRep := by
  have hden := sourcePoint_natDenominator_gt_one n
    (sourcePoint_natDenominator_ne_one_of_not_integral n hnot)
  have hdenReal : (1 : ℝ) <
      (Algebra.natDenominator ((n • sourcePoint).xRep 0) : ℝ) := by
    exact_mod_cast hden
  have hlog : 0 < Real.log
      (Algebra.natDenominator ((n • sourcePoint).xRep 0) : ℝ) := Real.log_pos hdenReal
  exact hlog.trans_le (sourcePoint_height_ge_log_x_denominator n)

/-- Nonintegrality gives the uniform explicit lower bound `log 2` for
this algebraic height, since the natural denominator is an integer greater
than one. This is still only a constant bound, not the required quadratic
growth as the multiple varies. -/
theorem sourcePoint_logHeight_ge_log_two_of_not_integral (n : ℤ)
    (hnot : ¬ @IsIntegral ℤ SourceField _ _ (Ring.toIntAlgebra SourceField)
      ((n • sourcePoint).xRep 0)) :
    Real.log 2 ≤ Height.logHeight (n • sourcePoint).xRep := by
  have hden := sourcePoint_natDenominator_gt_one n
    (sourcePoint_natDenominator_ne_one_of_not_integral n hnot)
  have hdenNat : 2 ≤ Algebra.natDenominator ((n • sourcePoint).xRep 0) := by omega
  have hdenReal : (2 : ℝ) ≤
      (Algebra.natDenominator ((n • sourcePoint).xRep 0) : ℝ) := by
    exact_mod_cast hdenNat
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hdenReal
  exact hlog.trans (sourcePoint_height_ge_log_x_denominator n)

theorem sourcePoint_height_lower_bound_of_natDenominator (n : ℤ)
    (hden : Real.exp ((n : ℝ) ^ 2 - 6) ≤
      (Algebra.natDenominator ((n • sourcePoint).xRep 0) : ℝ)) :
    Height.logHeight (n • sourcePoint).xRep ≥ (n : ℝ) ^ 2 - 6 := by
  have hden' :
      Real.exp ((n : ℝ) ^ 2 - 6) ≤
        (Algebra.natDenominator ((n • sourcePoint).xRep 0) : ℝ) := hden
  have hlog := Real.log_le_log (Real.exp_pos _) hden'
  rw [Real.log_exp] at hlog
  exact hlog.trans (sourcePoint_height_ge_log_x_denominator n)

/-- The first four nonzero multiples satisfy the source height inequality
unconditionally: their right-hand side is nonpositive, while projective
logarithmic height is nonnegative. This isolates the genuinely arithmetic
part of the height premise to indices of absolute value at least three. -/
theorem sourcePoint_height_lower_bound_small_index (n : ℤ) (hn : |n| ≤ 2) :
    Height.logHeight (n • sourcePoint).xRep ≥ (n : ℝ) ^ 2 - 6 := by
  have hheight := Height.logHeight_nonneg (n • sourcePoint).xRep
  have hn' : |(n : ℝ)| ≤ 2 := by exact_mod_cast hn
  have habs : 0 ≤ |(n : ℝ)| := abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hn' habs
  have hsquare : (n : ℝ) ^ 2 ≤ 4 := by
    nlinarith [sq_abs (n : ℝ), hmul]
  linarith

/-- The logarithmic height is unchanged under sign reversal of the elliptic
multiple, since negation preserves its x-coordinate. -/
theorem sourcePoint_height_neg_index (n : ℤ) :
    Height.logHeight ((-n) • sourcePoint).xRep =
      Height.logHeight (n • sourcePoint).xRep := by
  have hpoint : (-n) • sourcePoint = -(n • sourcePoint) := by simp
  rw [hpoint, WeierstrassCurve.Affine.Point.xRep_neg]

/-- All indices below three satisfy the source height estimate from
nonnegativity alone, so the genuinely arithmetic part of the premise is
exactly its restriction to indices of absolute value at least three. -/
theorem sourcePointHeightPremise_iff_large_index :
    sourcePointHeightPremise ↔
      ∀ n : ℤ, 3 ≤ |n| →
        Height.logHeight (n • sourcePoint).xRep ≥ (n : ℝ) ^ 2 - 6 := by
  constructor
  · intro h n hn
    have hn0 : n ≠ 0 := by
      intro hz
      subst n
      norm_num at hn
    exact h n hn0
  · intro h n hn
    by_cases hs : |n| ≤ 2
    · exact sourcePoint_height_lower_bound_small_index n hs
    · exact h n (by omega)

theorem sourcePointHeightPremise_iff_positive_large_index :
    sourcePointHeightPremise ↔
      ∀ n : ℤ, 3 ≤ n →
        Height.logHeight (n • sourcePoint).xRep ≥ (n : ℝ) ^ 2 - 6 := by
  rw [sourcePointHeightPremise_iff_large_index]
  constructor
  · intro h n hn
    exact h n (by simpa [abs_of_nonneg (show 0 ≤ n by omega)] using hn)
  · intro h n hn
    by_cases hnonneg : 0 ≤ n
    · exact h n (by simpa [abs_of_nonneg hnonneg] using hn)
    · have hneg : n < 0 := by omega
      have hpos : 3 ≤ -n := by simpa [abs_of_neg hneg] using hn
      have hbound := h (-n) hpos
      have hcast : ((-n : ℤ) : ℝ) = -(n : ℝ) := by norm_num
      rw [hcast] at hbound
      have hsq : (-(n : ℝ)) ^ 2 = (n : ℝ) ^ 2 := by ring
      rw [hsq] at hbound
      rw [← sourcePoint_height_neg_index n]
      exact hbound

/-- The height-growth clause in the source's first arithmetic premise already
forces the distinguished point to have infinite order. -/
theorem sourcePoint_not_torsion_of_height_premise
    (h : sourcePointHeightPremise) (d : ℤ) (hd : d ≠ 0) :
    d • sourcePoint ≠ 0 := by
  intro hzero
  let n : ℤ := 3 * d
  have hn : n ≠ 0 := by
    dsimp [n]
    exact mul_ne_zero (by norm_num) hd
  have hmul : n • sourcePoint = 0 := by
    have hn_eq : n = d + d + d := by dsimp [n]; ring
    rw [hn_eq, add_zsmul, add_zsmul, hzero]
    rfl
  have hheight := sourcePoint_height_lower_bound_of_premises h n hn
  rw [hmul] at hheight
  have hdl : d ≤ -1 ∨ 1 ≤ d := by omega
  have hdsq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
    rcases hdl with hneg | hpos
    · have hneg' : (d : ℝ) ≤ -1 := by exact_mod_cast hneg
      nlinarith
    · have hpos' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hpos
      nlinarith
  have hnc : (n : ℝ) = 3 * (d : ℝ) := by simp [n]
  have hlarge : (n : ℝ) ^ 2 - 6 ≥ 3 := by rw [hnc]; nlinarith
  have hzeroHeight :
      (0 : WeierstrassCurve.Affine.Point sourceCurve).naiveHeight = 0 := by
    simp [WeierstrassCurve.Affine.Point.naiveHeight]
  rw [hzeroHeight] at hheight
  linarith

/-- Under the first source premise, integer multiples of the distinguished
point are unique; the height clause rules out a nonzero period. -/
theorem sourcePoint_zsmul_injective_of_premises
    (h : sourcePointHeightPremise) :
    Function.Injective (fun n : ℤ => n • sourcePoint) := by
  intro m n hmn
  change m • sourcePoint = n • sourcePoint at hmn
  have hdiff : (m - n) • sourcePoint = 0 := by
    rw [sub_zsmul, hmn, ← sub_eq_add_neg, sub_self]
  have hindex : m - n = 0 := by
    by_contra hne
    exact sourcePoint_not_torsion_of_height_premise h (m - n) hne hdiff
  omega

theorem sourcePoint_index_existsUnique_of_premises
    (h : sourceIndexAndHeightPremises)
    (Q : WeierstrassCurve.Affine.Point sourceCurve) :
    ∃! n : ℤ, (2 : ℤ) • Q = n • sourcePoint := by
  obtain ⟨n, hn⟩ := sourcePoint_index_of_group_premise h.1 Q
  refine ⟨n, hn, ?_⟩
  intro m hm
  exact (sourcePoint_zsmul_injective_of_premises h.2) (hm.symm.trans hn)

/-- The unique integer index assigned to a curve point by `2E(K)=ℤP`. -/
noncomputable def sourcePointIndex (h : sourceIndexAndHeightPremises)
    (Q : WeierstrassCurve.Affine.Point sourceCurve) : ℤ :=
  Classical.choose (sourcePoint_index_existsUnique_of_premises h Q).exists

theorem sourcePointIndex_spec (h : sourceIndexAndHeightPremises)
    (Q : WeierstrassCurve.Affine.Point sourceCurve) :
    (2 : ℤ) • Q = sourcePointIndex h Q • sourcePoint :=
  (sourcePoint_index_existsUnique_of_premises h Q).exists.choose_spec

theorem sourcePointIndex_add (h : sourceIndexAndHeightPremises)
    (Q R : WeierstrassCurve.Affine.Point sourceCurve) :
    sourcePointIndex h (Q + R) = sourcePointIndex h Q + sourcePointIndex h R := by
  have hsum : (2 : ℤ) • (Q + R) =
      (sourcePointIndex h Q + sourcePointIndex h R) • sourcePoint := by
    calc
      (2 : ℤ) • (Q + R) = (2 : ℤ) • Q + (2 : ℤ) • R := zsmul_add Q R (2 : ℤ)
      _ = sourcePointIndex h Q • sourcePoint +
          sourcePointIndex h R • sourcePoint := by
        rw [sourcePointIndex_spec, sourcePointIndex_spec]
      _ = (sourcePointIndex h Q + sourcePointIndex h R) • sourcePoint :=
        (add_zsmul _ _ _).symm
  exact sourcePoint_zsmul_injective_of_premises h.2
    ((sourcePointIndex_spec h (Q + R)).symm.trans hsum)

theorem sourcePointIndex_zero (h : sourceIndexAndHeightPremises) :
    sourcePointIndex h (0 : WeierstrassCurve.Affine.Point sourceCurve) = 0 := by
  have hadd := sourcePointIndex_add h (0 : WeierstrassCurve.Affine.Point sourceCurve) 0
  have h00 : (0 : WeierstrassCurve.Affine.Point sourceCurve) + 0 = 0 := add_zero (0 : WeierstrassCurve.Affine.Point sourceCurve)
  rw [h00] at hadd
  have heq : sourcePointIndex h 0 + sourcePointIndex h 0 =
      sourcePointIndex h 0 + 0 := by
    rw [add_zero]
    exact hadd.symm
  exact add_left_cancel heq

theorem sourcePointIndex_zero_iff_two_smul_eq_zero
    (h : sourceIndexAndHeightPremises) (Q : WeierstrassCurve.Affine.Point sourceCurve) :
    sourcePointIndex h Q = 0 ↔ (2 : ℤ) • Q = 0 := by
  have hspec := sourcePointIndex_spec h Q
  constructor
  · intro hidx
    rw [hidx] at hspec
    exact hspec.trans (zero_zsmul sourcePoint)
  · intro hdouble
    apply sourcePoint_zsmul_injective_of_premises h.2
    calc
      sourcePointIndex h Q • sourcePoint = (2 : ℤ) • Q := hspec.symm
      _ = 0 := hdouble
      _ = (0 : ℤ) • sourcePoint := (zero_zsmul sourcePoint).symm

theorem sourcePointIndex_kernel_eq_two_torsion
    (h : sourceIndexAndHeightPremises) :
    {Q : WeierstrassCurve.Affine.Point sourceCurve | sourcePointIndex h Q = 0} =
      {Q | (2 : ℤ) • Q = 0} := by
  ext Q
  exact sourcePointIndex_zero_iff_two_smul_eq_zero h Q

theorem sourcePointIndex_kernel_coordinates
    (h : sourceIndexAndHeightPremises) (Q : WeierstrassCurve.Affine.Point sourceCurve)
    (hQ : sourcePointIndex h Q = 0) :
    Q = 0 ∨ ∃ x : SourceField,
      (x = 0 ∨ x = 3 - sourceRho ∨ x = -(3 - sourceRho)) ∧
      ∃ hn : WeierstrassCurve.Affine.Nonsingular sourceCurve x 0,
        Q = WeierstrassCurve.Affine.Point.some (W' := sourceCurve) x 0 hn := by
  have hdouble := (sourcePointIndex_zero_iff_two_smul_eq_zero h Q).mp hQ
  cases Q with
  | zero => exact Or.inl rfl
  | some x y hn =>
    right
    have hP : WeierstrassCurve.Affine.Point.some (W' := sourceCurve) x y hn +
        WeierstrassCurve.Affine.Point.some (W' := sourceCurve) x y hn = 0 := by
      simpa only [two_zsmul] using hdouble
    obtain ⟨hy, hx⟩ := sourceCurve_twoTorsion_affine_coordinates hn hP
    subst y
    exact ⟨x, hx, hn, rfl⟩

theorem sourcePointIndex_eq_iff_two_smul_eq
    (h : sourceIndexAndHeightPremises)
    (Q R : WeierstrassCurve.Affine.Point sourceCurve) :
    sourcePointIndex h Q = sourcePointIndex h R ↔
      (2 : ℤ) • Q = (2 : ℤ) • R := by
  have hQ := sourcePointIndex_spec h Q
  have hR := sourcePointIndex_spec h R
  constructor
  · intro hi
    calc
      (2 : ℤ) • Q = sourcePointIndex h Q • sourcePoint := hQ
      _ = sourcePointIndex h R • sourcePoint := by rw [hi]
      _ = (2 : ℤ) • R := hR.symm
  · intro hdouble
    apply sourcePoint_zsmul_injective_of_premises h.2
    calc
      sourcePointIndex h Q • sourcePoint = (2 : ℤ) • Q := hQ.symm
      _ = (2 : ℤ) • R := hdouble
      _ = sourcePointIndex h R • sourcePoint := hR

noncomputable def sourcePointIndexHom (h : sourceIndexAndHeightPremises) :
    WeierstrassCurve.Affine.Point sourceCurve →+ ℤ where
  toFun := sourcePointIndex h
  map_zero' := sourcePointIndex_zero h
  map_add' := sourcePointIndex_add h

theorem sourcePointIndexHom_zsmul (h : sourceIndexAndHeightPremises) (n : ℤ)
    (Q : WeierstrassCurve.Affine.Point sourceCurve) :
    sourcePointIndex h (n • Q) = n * sourcePointIndex h Q := by
  simpa [sourcePointIndexHom] using map_zsmul (sourcePointIndexHom h) n Q

theorem sourcePointIndex_sourcePoint (h : sourceIndexAndHeightPremises) :
    sourcePointIndex h sourcePoint = 2 := by
  apply sourcePoint_zsmul_injective_of_premises h.2
  exact (sourcePointIndex_spec h sourcePoint).symm

theorem sourcePointIndex_sourceRPoint (h : sourceIndexAndHeightPremises) :
    sourcePointIndex h sourceRPoint = 1 := by
  have hdouble : (2 : ℤ) • sourceRPoint = sourcePoint := by
    calc
      (2 : ℤ) • sourceRPoint = sourceRPoint + sourceRPoint := two_zsmul _
      _ = sourcePoint := sourcePoint_eq_double.symm
  apply sourcePoint_zsmul_injective_of_premises h.2
  calc
    sourcePointIndex h sourceRPoint • sourcePoint = (2 : ℤ) • sourceRPoint :=
      (sourcePointIndex_spec h sourceRPoint).symm
    _ = sourcePoint := hdouble
    _ = (1 : ℤ) • sourcePoint := by simp

theorem sourcePointIndex_integer_multiple (h : sourceIndexAndHeightPremises) (n : ℤ) :
    sourcePointIndex h (n • sourcePoint) = n * 2 := by
  rw [sourcePointIndexHom_zsmul, sourcePointIndex_sourcePoint]

theorem sourcePointIndex_sourceRMultiple (h : sourceIndexAndHeightPremises) (n : ℤ) :
    sourcePointIndex h (n • sourceRPoint) = n := by
  rw [sourcePointIndexHom_zsmul, sourcePointIndex_sourceRPoint]
  ring

/-- Every source curve point is the indexed multiple of the half-generator
`R` plus a rational two-torsion point. This is the group-theoretic chart
reduction used by the source's point classification. -/
theorem sourcePoint_decompose_index (h : sourceIndexAndHeightPremises)
    (Q : WeierstrassCurve.Affine.Point sourceCurve) :
    ∃ T : WeierstrassCurve.Affine.Point sourceCurve,
      (2 : ℤ) • T = 0 ∧
      Q = sourcePointIndex h Q • sourceRPoint + T := by
  let n : ℤ := sourcePointIndex h Q
  let T : WeierstrassCurve.Affine.Point sourceCurve := Q - n • sourceRPoint
  have h2Q : (2 : ℤ) • Q = n • sourcePoint := by
    simpa [n] using sourcePointIndex_spec h Q
  have h2R : (2 : ℤ) • (n • sourceRPoint) = n • sourcePoint := by
    calc
      (2 : ℤ) • (n • sourceRPoint) = n • sourceRPoint + n • sourceRPoint :=
        two_zsmul _
      _ = n • (sourceRPoint + sourceRPoint) := (zsmul_add sourceRPoint sourceRPoint n).symm
      _ = n • sourcePoint := by rw [sourcePoint_eq_double.symm]
  have hT : (2 : ℤ) • T = 0 := by
    dsimp [T]
    rw [show (2 : ℤ) • (Q - n • sourceRPoint) =
        (2 : ℤ) • Q - (2 : ℤ) • (n • sourceRPoint) by exact zsmul_sub Q (n • sourceRPoint) 2,
      h2Q, h2R, sub_self]
  refine ⟨T, hT, ?_⟩
  dsimp [T, n]
  abel

/-- The same decomposition, with the torsion correction expanded into the
identity or one of the three explicit affine two-torsion charts. -/
theorem sourcePoint_decompose_index_coordinates
    (h : sourceIndexAndHeightPremises)
    (Q : WeierstrassCurve.Affine.Point sourceCurve) :
    ∃ T : WeierstrassCurve.Affine.Point sourceCurve,
      Q = sourcePointIndex h Q • sourceRPoint + T ∧
      (T = 0 ∨ ∃ x : SourceField,
        (x = 0 ∨ x = 3 - sourceRho ∨ x = -(3 - sourceRho)) ∧
        ∃ hn : WeierstrassCurve.Affine.Nonsingular sourceCurve x 0,
          T = WeierstrassCurve.Affine.Point.some (W' := sourceCurve) x 0 hn) := by
  obtain ⟨T, hT, hdecomp⟩ := sourcePoint_decompose_index h Q
  have hindex : sourcePointIndex h T = 0 :=
    (sourcePointIndex_zero_iff_two_smul_eq_zero h T).2 hT
  exact ⟨T, hdecomp, sourcePointIndex_kernel_coordinates h T hindex⟩

theorem sourcePointIndex_surjective (h : sourceIndexAndHeightPremises) :
    Function.Surjective (sourcePointIndex h) := by
  intro n
  have hnmem : n • sourcePoint ∈
      Set.range (fun Q : WeierstrassCurve.Affine.Point sourceCurve => (2 : ℤ) • Q) := by
    rw [h.1]
    exact ⟨n, rfl⟩
  obtain ⟨Q, hQ⟩ := Set.mem_range.mp hnmem
  change (2 : ℤ) • Q = n • sourcePoint at hQ
  refine ⟨Q, ?_⟩
  apply sourcePoint_zsmul_injective_of_premises h.2
  exact (sourcePointIndex_spec h Q).symm.trans hQ

theorem sourcePointIndexHom_surjective (h : sourceIndexAndHeightPremises) :
    Function.Surjective (sourcePointIndexHom h) :=
  sourcePointIndex_surjective h

/-- Under the stated source group-generation and height hypotheses, the
index map is onto and has precisely the rational two-torsion points in its
kernel. In particular it identifies points modulo that kernel with `ℤ`. -/
theorem sourcePointIndexHom_surjective_ker
    (h : sourceIndexAndHeightPremises) :
    Function.Surjective (sourcePointIndexHom h) ∧
      {Q : WeierstrassCurve.Affine.Point sourceCurve |
        sourcePointIndexHom h Q = 0} =
        {Q : WeierstrassCurve.Affine.Point sourceCurve | (2 : ℤ) • Q = 0} := by
  constructor
  · exact sourcePointIndexHom_surjective h
  · ext Q
    change sourcePointIndex h Q = 0 ↔ (2 : ℤ) • Q = 0
    exact sourcePointIndex_zero_iff_two_smul_eq_zero h Q

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
