/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceCurve
import ZInQKernel.Model.Field.CurveC

namespace Quartic

open WeierstrassCurve

noncomputable section

/-- The two presentations of `ℚ(√2)` use the same root. -/
def sourceFieldEquiv : ZInQ.K0 ≃ₐ[ℚ] SourceField := by
  have hr : sourceRho * sourceRho = (2 : ℚ) • (1 : SourceField) + (0 : ℚ) • sourceRho := by
    rw [← pow_two, sourceRho_sq]
    norm_num [Algebra.smul_def]
  let f : ZInQ.K0 →ₐ[ℚ] SourceField := QuadraticAlgebra.lift ⟨sourceRho, hr⟩
  refine AlgEquiv.ofBijective f ⟨f.injective, ?_⟩
  exact (QuadraticAlgebra.lift_surjective_iff hr).mpr AdjoinRoot.adjoinRoot_eq_top

@[simp] theorem sourceFieldEquiv_sqrt2 : sourceFieldEquiv ZInQ.sqrt2 = sourceRho := by
  change (0 : ℚ) • (1 : SourceField) + (1 : ℚ) • sourceRho = sourceRho
  simp

theorem sourceFieldEquiv_curve : ZInQ.curveC.map sourceFieldEquiv.toRingHom = sourceCurve := by
  have hd : ZInQ.delta ^ 2 = 11 - 6 * ZInQ.sqrt2 := by
    rw [ZInQ.delta_sq]
    ext <;> norm_num [ZInQ.sqrt2]
  simp [ZInQ.curveC, ZInQ.shortCurve, sourceCurve, sourceD, WeierstrassCurve.map, hd,
    show sourceFieldEquiv (6 : ZInQ.K0) = 6 from map_natCast sourceFieldEquiv 6,
    show sourceFieldEquiv (11 : ZInQ.K0) = 11 from map_natCast sourceFieldEquiv 11]

private def sourcePointBaseChangeEquiv :
    ZInQ.curveC.toAffine.Point ≃+ (ZInQ.curveC.map sourceFieldEquiv.toRingHom).toAffine.Point := by
  letI : Algebra ZInQ.K0 SourceField := sourceFieldEquiv.toRingHom.toAlgebra
  let f := Affine.Point.map (W' := ZInQ.curveC.toAffine) (Algebra.ofId ZInQ.K0 SourceField)
  have hsurj : Function.Surjective f := by
    rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, rfl⟩
    · obtain ⟨a, rfl⟩ := sourceFieldEquiv.surjective x
      obtain ⟨b, rfl⟩ := sourceFieldEquiv.surjective y
      have h' : (ZInQ.curveC.baseChange ZInQ.K0).toAffine.Nonsingular a b :=
        (Affine.baseChange_nonsingular _ (Algebra.ofId ZInQ.K0 SourceField).injective ..).mp h
      exact ⟨.some a b h', rfl⟩
  exact AddEquiv.ofBijective f ⟨Affine.Point.map_injective _, hsurj⟩

private def sourcePointEquivFor (W : WeierstrassCurve SourceField)
    (he : ZInQ.curveC.map sourceFieldEquiv.toRingHom = W) :
    ZInQ.curveC.toAffine.Point ≃+ W.toAffine.Point :=
  he ▸ sourcePointBaseChangeEquiv

private theorem sourcePointEquivFor_some (W : WeierstrassCurve SourceField)
    (he : ZInQ.curveC.map sourceFieldEquiv.toRingHom = W) {a b : ZInQ.K0}
    (h : ZInQ.curveC.toAffine.Nonsingular a b)
    (h' : W.toAffine.Nonsingular (sourceFieldEquiv a) (sourceFieldEquiv b)) :
    sourcePointEquivFor W he (.some a b h) = .some _ _ h' := by
  subst W
  rfl

/-- Base changing from the quadratic-algebra presentation of `ℚ(√2)` to the
adjoined-root presentation induces an isomorphism of the point groups. -/
def sourcePointEquiv : ZInQ.curveC.toAffine.Point ≃+ sourceCurve.toAffine.Point :=
  sourcePointEquivFor sourceCurve sourceFieldEquiv_curve

theorem sourcePointEquiv_some {a b : ZInQ.K0} (h : ZInQ.curveC.toAffine.Nonsingular a b) :
    sourcePointEquiv (.some a b h) =
      .some (sourceFieldEquiv a) (sourceFieldEquiv b) (by
        rw [← sourceFieldEquiv_curve]
        exact (Affine.map_nonsingular _ sourceFieldEquiv.injective a b).mpr h) :=
  sourcePointEquivFor_some _ _ h _

@[simp] theorem sourcePointEquiv_R : sourcePointEquiv ZInQ.pointR = sourceRPoint := by
  unfold ZInQ.pointR sourceRPoint Affine.Point.mk
  rw [sourcePointEquiv_some]
  have he : ZInQ.epsilon = 1 + ZInQ.sqrt2 := by
    ext <;> norm_num [ZInQ.epsilon, ZInQ.sqrt2]
  simp [sourceRX, sourceRY, he,
    show sourceFieldEquiv (2 : ZInQ.K0) = 2 from map_natCast sourceFieldEquiv 2]

@[simp] theorem sourcePointEquiv_P :
    sourcePointEquiv (2 • ZInQ.pointR) = sourcePoint := by
  rw [map_nsmul, sourcePointEquiv_R, two_nsmul, sourcePoint_eq_double]

end

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
