/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceReferenceCoordinates
import Quartic.FixedDifferenceTranslate
import Quartic.FixedDifferenceConverse

namespace Quartic
open FixedDifference SourceReferenceReflection
open WeierstrassCurve.Affine

local notation "a" => sourcePX
local notation "b" => sourcePY
local notation "d" => sourceD

private theorem ref_negY (x y : SourceField) : negY sourceCurve x y = -y := by
  simp [negY, sourceCurve]

private theorem ref_negativePoint (hn : Nonsingular sourceCurve a (-b)) :
    -sourcePoint = Point.some a (-b) hn := by
  simp only [sourcePoint, Point.mk, Point.neg_some, ref_negY]

private theorem ref_addX (x₁ x₂ m : SourceField) :
    addX sourceCurve x₁ x₂ m = m^2-x₁-x₂ := by
  simp [addX, sourceCurve]

private theorem ref_addY (x₁ x₂ y₁ m : SourceField) :
    addY sourceCurve x₁ x₂ y₁ m = -(m*(addX sourceCurve x₁ x₂ m-x₁)+y₁) := by
  rw [addY, ref_negY, negAddY]

/-- The reconstructed second point is the translate by `-sourcePoint`.
The exceptional equal-abscissa case uses the tangent, not the chord. -/
theorem sourceReference_group_sub {f g S T : SourceField}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hH : Equation sourceCurve f⁻¹ (S/f)) (hJ : Equation sourceCurve g⁻¹ (T/g))
    (h₁ : Lf a b d T*f = Qf a b d S T) (h₂ : Lg a b d S*g = Qg a b d S T)
    (hr : R a b d S T f g = 0) :
    (Point.mk hJ : Point sourceCurve) = Point.mk hH-sourcePoint := by
  have hn : Nonsingular sourceCurve a (-b) := by
    have hn' := equation_iff_nonsingular.mp sourcePoint_on_curve
    have hp := (nonsingular_neg (W' := sourceCurve) a b).mpr hn'
    rwa [ref_negY] at hp
  obtain ⟨hc, _, hline, hX⟩ := coordinates sourceReferencePX_ne sourcePY_ne_zero
    sourceD_ne_zero sourceReferencePlus_ne sourceReferenceDisc_ne sourceReferencePoint_eqn h₁ h₂ hr
  rw [sub_eq_add_neg, ref_negativePoint hn]
  by_cases hx : f⁻¹ = a
  · have hff : a*f = 1 := hx ▸ inv_mul_cancel₀ hf
    have hphi := (FixedDifference.reconstruct sourceReferencePX_ne sourcePY_ne_zero sourceD_ne_zero
      sourceReferencePlus_ne sourceReferenceDisc_ne sourceReferencePoint_eqn h₁ h₂ hr).1
    obtain ⟨hy, hX', hY⟩ := tangent_coordinates sourcePY_ne_zero sourceD_ne_zero hf hg
      hff sourceReferencePoint_eqn hphi hr hX
    have hnn : -b ≠ negY sourceCurve a (-b) := by
      rw [ref_negY, neg_neg]
      intro hz
      exact sourcePY_ne_zero (by linear_combination -hz / 2)
    have hsl : slope sourceCurve a a (-b) (-b) = (3*a^2-d)/(-2*b) := by
      rw [slope_of_Y_ne rfl hnn, ref_negY, neg_neg]
      simp only [sourceCurve, mul_zero, zero_mul, add_zero, sub_zero]
      congr 1 <;> ring
    have heq : (Point.mk hH : Point sourceCurve) = Point.some a (-b) hn := by
      simpa only [Point.mk, Point.some.injEq] using And.intro hx hy
    rw [heq, Point.add_self_of_Y_ne hnn, Point.mk, Point.some.injEq, hsl, ref_addY]
    have hXA : g⁻¹ = addX sourceCurve a a ((3*a^2-d)/(-2*b)) := by
      rw [ref_addX]
      exact hX'
    exact ⟨hXA, by rw [← hXA]; simpa only [sub_eq_add_neg] using hY⟩
  · have hxf : f⁻¹-a = (1-a*f)/f := by field_simp
    have hu : 1-a*f ≠ 0 := by
      intro h
      exact hx (sub_eq_zero.mp (by rw [hxf, h, zero_div]))
    obtain ⟨hX', hY⟩ := chord_coordinates sourceReferencePX_ne hf hg hu
      sourceReferencePoint_eqn hc hline hX
    let m := (S+b*f)/(1-a*f)
    have hsl : slope sourceCurve f⁻¹ a (S/f) (-b) = m := by
      rw [slope_of_X_ne hx, hxf]
      have he : S/f-(-b) = (S+b*f)/f := by field_simp; ring
      rw [he]
      dsimp [m]
      field_simp
    rw [Point.mk, Point.mk, Point.add_of_X_ne hx, Point.some.injEq, hsl, ref_addY]
    have hXA : g⁻¹ = addX sourceCurve f⁻¹ a m := by
      rw [ref_addX]
      exact hX'
    exact ⟨hXA, by rw [← hXA]; exact hY⟩

/-- The exact reference rows provide finite `H` and `H-P` and the square
of the reciprocal abscissa of `H-P`, including the tangent case. -/
theorem sourceReferenceRows_translate (c : ℚ) (x : Fin 258 → ℚ) (h : OldRows c x) :
    let f := sourceRefF x
    let S := sourceRefS x
    let T := sourceRefT x
    let g := refTranslatedReciprocal T S f
    f ≠ 0 ∧ g ≠ 0 ∧ ∃ (hH : Equation sourceCurve f⁻¹ (S/f))
      (hJ : Equation sourceCurve g⁻¹ (T/g)),
      (Point.mk hJ : Point sourceCurve) = Point.mk hH-sourcePoint ∧ sourceRefW x = g^2 := by
  obtain ⟨⟨hf, hH⟩, ⟨hg, hJ⟩, hw, _, _⟩ := sourceReferenceRows_coordinates c x h
  obtain ⟨_, h₁, h₂, hr, _⟩ := sourceReferenceRows_quadrics c x h
  exact ⟨hf, hg, hH, hJ, sourceReference_group_sub hf hg hH hJ h₁ h₂ hr, hw⟩

/-- Every finite pair `H,H-P` with nonzero abscissas gives the three
uncompressed reference quadrics. At equal abscissas, `H=P` would give the
point at infinity, and `H=-P` is handled by the tangent slope. -/
theorem sourceReference_quadrics_of_sub {x y X Y : SourceField}
    (hx₀ : x ≠ 0) (hX₀ : X ≠ 0)
    (hH : Equation sourceCurve x y) (hJ : Equation sourceCurve X Y)
    (ht : (Point.mk hJ : Point sourceCurve) = Point.mk hH-sourcePoint) :
    Lf a b d (Y/X)*x⁻¹ = Qf a b d (y/x) (Y/X) ∧
    Lg a b d (y/x)*X⁻¹ = Qg a b d (y/x) (Y/X) ∧
      R a b d (y/x) (Y/X) x⁻¹ X⁻¹ = 0 := by
  have hc : y^2 = x^3-d*x := by
    rw [equation_iff] at hH
    dsimp only [sourceCurve] at hH
    simp only [zero_mul, add_zero] at hH
    linear_combination hH
  have hn : Nonsingular sourceCurve a (-b) := by
    have hp := (nonsingular_neg (W' := sourceCurve) a b).mpr
      (equation_iff_nonsingular.mp sourcePoint_on_curve)
    rwa [ref_negY] at hp
  have ht' := ht
  rw [sub_eq_add_neg, ref_negativePoint hn] at ht'
  by_cases hx : x = a
  · have hy : y = -b := by
      have hz : (y-b)*(y+b) = 0 := by
        rw [hx] at hc
        linear_combination hc-sourceReferencePoint_eqn
      rcases mul_eq_zero.mp hz with hpos | hneg
      · have hi : (Point.mk hH : Point sourceCurve) = sourcePoint := by
          simpa only [sourcePoint, Point.mk, Point.some.injEq] using
            And.intro hx (sub_eq_zero.mp hpos)
        rw [hi, sub_self] at ht
        simp [Point.mk] at ht
      · exact eq_neg_of_add_eq_zero_left hneg
    have hp : (Point.mk hH : Point sourceCurve) = Point.some a (-b) hn := by
      simpa only [Point.mk, Point.some.injEq] using And.intro hx hy
    have hnn : -b ≠ negY sourceCurve a (-b) := by
      rw [ref_negY, neg_neg]
      intro hz
      exact sourcePY_ne_zero (by linear_combination -hz / 2)
    let m := (3*a^2-d)/(-2*b)
    have hsl : slope sourceCurve a a (-b) (-b) = m := by
      rw [slope_of_Y_ne rfl hnn, ref_negY, neg_neg]
      simp only [m, sourceCurve, mul_zero, zero_mul, add_zero, sub_zero]
      congr 1 <;> ring
    rw [hp, Point.add_self_of_Y_ne hnn, Point.mk, Point.some.injEq, hsl, ref_addY] at ht'
    obtain ⟨hX, hY⟩ := ht'
    have hs : m^2*(x-a)-2*b*m = x^2+a*x+a^2-d := by
      have hm : m*(-2*b) = 3*a^2-d :=
        div_mul_cancel₀ _ (mul_ne_zero (by norm_num) sourcePY_ne_zero)
      rw [hx]
      linear_combination hm
    exact quadrics_of_slope hx₀ hX₀ sourceReferencePoint_eqn hs (by rw [hx, hy]; ring)
      (by rw [hX, ref_addX, hx]) (by rw [hx, hy, hY, ← hX])
  · let m := (y-(-b))/(x-a)
    have hsl : slope sourceCurve x a y (-b) = m := slope_of_X_ne hx
    have hy : y = m*(x-a)-b := by
      dsimp [m]
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
      ring
    have hs := slope_relation_of_chord hx sourceReferencePoint_eqn hy hc
    rw [Point.mk, Point.mk, Point.add_of_X_ne hx, Point.some.injEq, hsl, ref_addY] at ht'
    obtain ⟨hX, hY⟩ := ht'
    exact quadrics_of_slope hx₀ hX₀ sourceReferencePoint_eqn hs hy (hX.trans (ref_addX _ _ _))
      (by rwa [← hX] at hY)

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
