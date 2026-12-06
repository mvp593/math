/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePointHeight
import ZInQKernel.Model.Generator.Certificate

namespace Quartic

/-- Transport the checked equality `2C(ℚ(√2)) = ℤ(2R)` to the source model. -/
theorem sourceEllipticGroupPremise_proved : sourceEllipticGroupPremise := by
  change Set.range (fun Q : sourceCurve.toAffine.Point => (2 : ℤ) • Q) =
    Set.range (fun n : ℤ => n • sourcePoint)
  ext X
  constructor
  · rintro ⟨Q, rfl⟩
    obtain ⟨Q', rfl⟩ := sourcePointEquiv.surjective Q
    have h : 2 • Q' ∈ AddSubgroup.zmultiples (2 • ZInQ.pointR) := by
      rw [← ZInQ.two_nsmul_range_C_eq_zmultiples]
      exact ⟨Q', rfl⟩
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    refine ⟨n, ?_⟩
    change n • sourcePoint = (2 : ℤ) • sourcePointEquiv Q'
    calc
      n • sourcePoint = sourcePointEquiv (n • ((2 : ℕ) • ZInQ.pointR)) := by
        rw [map_zsmul, sourcePointEquiv_P]
      _ = sourcePointEquiv ((2 : ℕ) • Q') := congrArg sourcePointEquiv hn
      _ = (2 : ℤ) • sourcePointEquiv Q' := by rw [map_nsmul, two_nsmul, two_zsmul]
  · rintro ⟨n, rfl⟩
    refine ⟨n • sourceRPoint, ?_⟩
    change (2 : ℤ) • (n • sourceRPoint) = n • sourcePoint
    have hRP : (2 : ℤ) • sourceRPoint = sourcePoint :=
      (two_zsmul sourceRPoint).trans sourcePoint_eq_double.symm
    calc
      (2 : ℤ) • (n • sourceRPoint) = (2 * n) • sourceRPoint := (mul_zsmul sourceRPoint 2 n).symm
      _ = (n * 2) • sourceRPoint := congrArg (fun z : ℤ => z • sourceRPoint) (mul_comm 2 n)
      _ = n • ((2 : ℤ) • sourceRPoint) := mul_zsmul sourceRPoint n 2
      _ = n • sourcePoint := congrArg (fun X => n • X) hRP

theorem sourceIndexAndHeightPremises_proved : sourceIndexAndHeightPremises :=
  ⟨sourceEllipticGroupPremise_proved, sourcePointHeightPremise_proved⟩

/-- The signed source index of a doubled point exists and is unique. -/
theorem sourcePoint_existsUnique_index (Q : sourceCurve.toAffine.Point) :
    ∃! n : ℤ, (2 : ℤ) • Q = n • sourcePoint := by
  obtain ⟨n, hn⟩ := sourcePoint_index_of_group_premise sourceEllipticGroupPremise_proved Q
  exact ⟨n, hn, fun m hm => sourcePoint_zsmul_injective (hm.symm.trans hn)⟩

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
