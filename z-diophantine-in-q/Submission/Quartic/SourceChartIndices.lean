/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceBasicCharts
import Quartic.SourceEllipticGroup

/-! The square-abscissa charts impose membership in the doubled group, not
just in the affine curve. We use the checked Kummer map on the same model. -/
namespace Quartic
open WeierstrassCurve ZInQ ZInQ.Descent

private theorem kummerC_two_torsion_eq_one {T : curveC.toAffine.Point}
    (hT : (2 : ℕ) • T = 0) (hK : kummer (-delta ^ 2) T = 1) : T = 0 := by
  have hd : sqc delta = sqc genD := by
    rw [delta_eq_epsilon_pow_four_mul_genD,
      show epsilon ^ 4 * genD = genD * (epsilon ^ 2) ^ 2 by ring,
      sqc_mul_sq _ (pow_ne_zero _ epsilon_ne_zero)]
  have hnd : sqc (-delta) = sqc (-genD) := by
    rw [delta_eq_epsilon_pow_four_mul_genD,
      show -(epsilon ^ 4 * genD) = -genD * (epsilon ^ 2) ^ 2 by ring,
      sqc_mul_sq _ (pow_ne_zero _ epsilon_ne_zero)]
  rcases (curveC_two_torsion T).mp hT with rfl | rfl | rfl | rfl
  · rfl
  · rw [show kummer (-delta ^ 2) cT0 = sqc (-delta ^ 2) from kummer_some_zero _ _,
      show -delta ^ 2 = -1 * delta ^ 2 by ring, sqc_mul_sq _ delta_ne_zero] at hK
    exact (sqc_neg_one_ne_one hK).elim
  · rw [show kummer (-delta ^ 2) cTdelta = sqc delta from
      kummer_some_of_ne _ _ delta_ne_zero, hd] at hK
    exact (sqc_genD_ne_one hK).elim
  · rw [show kummer (-delta ^ 2) cTnegdelta = sqc (-delta) from
      kummer_some_of_ne _ _ (neg_ne_zero.mpr delta_ne_zero), hnd] at hK
    exact (sqc_neg_genD_ne_one hK).elim

/-- On this particular curve the Kummer kernel is precisely the doubled group. -/
private theorem kummerC_eq_one_iff (Q : curveC.toAffine.Point) :
    kummer (-delta ^ 2) Q = 1 ↔ ∃ n : ℤ, Q = n • ((2 : ℕ) • pointR) := by
  constructor
  · intro hQ
    let f := nsmulAddMonoidHom (α := curveC.toAffine.Point) 2
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (show f Q ∈ AddSubgroup.zmultiples (2 • pointR) by
        rw [← two_nsmul_range_C_eq_zmultiples]
        exact ⟨Q, rfl⟩)
    let T := Q - n • pointR
    have hT : (2 : ℕ) • T = 0 := by
      change f (Q - n • pointR) = 0
      rw [map_sub, map_zsmul]
      exact sub_eq_zero.mpr hn.symm
    have hQT : Q = n • pointR + T := by simp [T]
    have hKadd : kummer (-delta ^ 2) (n • pointR + T) =
        kummer (-delta ^ 2) (n • pointR) * kummer (-delta ^ 2) T :=
      kummer_add (b := -delta ^ 2) (n • pointR) T
    have hKsmul : kummer (-delta ^ 2) (n • pointR) = sqc epsilon ^ n :=
      (kummer_zsmul (b := -delta ^ 2) n pointR).trans (congrArg (· ^ n) kummerC_pointR)
    have hk : sqc epsilon ^ n * kummer (-delta ^ 2) T = 1 := by
      rwa [hQT, hKadd, hKsmul] at hQ
    have he : Even n := by
      by_contra hne
      obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.mp hne
      have hpow : sqc epsilon ^ (2 * k + 1 : ℤ) = sqc epsilon := by
        rw [show 2 * k + 1 = k + k + 1 by omega, zpow_add, zpow_add,
          SqClass.mul_self, zpow_one, one_mul]
      rw [hpow] at hk
      have hK : kummer (-delta ^ 2) T = sqc epsilon := by
        apply mul_left_cancel (a := sqc epsilon)
        rw [hk, SqClass.mul_self]
      have hs := congrArg (fun c => (sqcInvariant c).2) hK
      rw [sqcInvariant_epsilon] at hs
      rcases kummerC_two_torsion_signs hT with h | h <;> rw [h] at hs <;> revert hs <;> decide
    obtain ⟨k, rfl⟩ := he
    rw [zpow_add, SqClass.mul_self, one_mul] at hk
    have hT0 := kummerC_two_torsion_eq_one hT hk
    refine ⟨k, ?_⟩
    calc
      Q = (k + k) • pointR + T := hQT
      _ = (k + k) • pointR := by rw [hT0, add_zero]
      _ = (2 : ℕ) • (k • pointR) := (add_zsmul pointR k k).trans (two_nsmul _).symm
      _ = k • ((2 : ℕ) • pointR) := (map_zsmul f k pointR)
  · rintro ⟨n, rfl⟩
    apply (kummer_zsmul (b := -delta ^ 2) n ((2 : ℕ) • pointR)).trans
    have h2 : kummer (-delta ^ 2) ((2 : ℕ) • pointR) = 1 :=
      kummer_two_nsmul (b := -delta ^ 2) pointR
    rw [h2, one_zpow]

/-- A finite nonzero abscissa is a square exactly on the multiples of `P`. -/
theorem sourceChart_isSquare_iff {x y : SourceField}
    (h : sourceCurve.toAffine.Nonsingular x y) (hx : x ≠ 0) :
    IsSquare x ↔ ∃ n : ℤ, (Affine.Point.some x y h : sourceCurve.toAffine.Point) =
      n • sourcePoint := by
  obtain ⟨a, rfl⟩ := sourceFieldEquiv.surjective x
  obtain ⟨b, rfl⟩ := sourceFieldEquiv.surjective y
  have hab : ZInQ.curveC.toAffine.Nonsingular a b := by
    apply (Affine.map_nonsingular ZInQ.curveC.toAffine (f := sourceFieldEquiv.toRingHom)
      sourceFieldEquiv.injective a b).mp
    change (ZInQ.curveC.map sourceFieldEquiv.toRingHom).toAffine.Nonsingular
      (sourceFieldEquiv a) (sourceFieldEquiv b)
    rw [sourceFieldEquiv_curve]
    exact h
  have ha : a ≠ 0 := fun z => hx (by simp [z])
  have hc : IsSquare (sourceFieldEquiv a) ↔ IsSquare a := by
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨v, rfl⟩ := sourceFieldEquiv.surjective u
      exact ⟨v, sourceFieldEquiv.injective (by simpa only [map_mul] using hu)⟩
    · rintro ⟨v, rfl⟩
      exact ⟨sourceFieldEquiv v, map_mul ..⟩
  let U : curveC.toAffine.Point := .some a b hab
  have hK : kummer (-delta ^ 2) U = sqc a := kummer_some_of_ne (-delta ^ 2) hab ha
  refine hc.trans ((sqc_eq_one_iff ha).symm.trans ?_)
  rw [← hK]
  refine (kummerC_eq_one_iff U).trans ?_
  have hU : sourcePointEquiv U = .some (sourceFieldEquiv a) (sourceFieldEquiv b) h :=
    sourcePointEquiv_some hab
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    simpa only [hU, map_zsmul, sourcePointEquiv_P] using congrArg sourcePointEquiv hn
  · rintro ⟨n, hn⟩
    refine ⟨n, sourcePointEquiv.injective ?_⟩
    simpa only [hU, map_zsmul, sourcePointEquiv_P] using hn

/-- Each of the first sixteen exact rows participates in one of four charts;
this extracts the unique nonzero index from any one of the four charts. -/
theorem SourceBasicChart.Valid.point_existsUnique_index {a : SourceBasicChart} (h : a.Valid) :
    ∃! n : ℤ, h.point = n • sourcePoint ∧ n ≠ 0 := by
  have hns := Affine.equation_iff_nonsingular.mp h.on_curve
  obtain ⟨n, hn⟩ := (sourceChart_isSquare_iff hns h.x_ne_zero).mp ⟨a.H, by
    simpa only [pow_two] using h.h_sq.symm⟩
  have hn' : h.point = n • sourcePoint := hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    have hz : h.point = 0 := by simpa using hn'
    have hreps := congrArg (fun p : sourceCurve.toAffine.Point => p.xRep 1) hz
    rw [h.point_xRep, Affine.Point.xRep_zero] at hreps
    norm_num at hreps
  exact ⟨n, ⟨hn', hn0⟩, fun m hm => sourcePoint_zsmul_injective (hm.1.symm.trans hn')⟩

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
