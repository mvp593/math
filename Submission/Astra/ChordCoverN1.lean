/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ChordShapeN
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2600000
set_option Elab.async false
namespace Astra.Chord
open Set CatalanMeasure.GenD.Signed.RouteI OrdHf RowCert T4Instance FreeRowCap0 CapFields CapSourceData
  CatalanMeasure.Signed.ChebSquare RowCertMoved
noncomputable section
theorem okN20 : ∀ x ∈ Icc (((835674623 / 2147483648) : ℚ) : ℝ) (((6896403054357 / 17592186044416) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN20 (by decide +kernel)
theorem okN21 : ∀ x ∈ Icc (((102178799 / 268435456) : ℚ) : ℝ) (((835674623 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN21 (by decide +kernel)
theorem okN22 : ∀ x ∈ Icc (((1496700979 / 4294967296) : ℚ) : ℝ) (((102178799 / 268435456) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN22 (by decide +kernel)
theorem okN23 : ∀ x ∈ Icc (((1464025393 / 4294967296) : ℚ) : ℝ) (((1496700979 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN23 (by decide +kernel)
theorem okN24 : ∀ x ∈ Icc (((2976343721197 / 8796093022208) : ℚ) : ℝ) (((1464025393 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN24 (by decide +kernel)
theorem okN25 : ∀ x ∈ Icc (((1437822131 / 4294967296) : ℚ) : ℝ) (((2976343721197 / 8796093022208) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN25 (by decide +kernel)
theorem okN26 : ∀ x ∈ Icc (((1392391171 / 4294967296) : ℚ) : ℝ) (((1437822131 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN26 (by decide +kernel)
theorem okN27 : ∀ x ∈ Icc (((306143933 / 1073741824) : ℚ) : ℝ) (((1392391171 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN27 (by decide +kernel)
theorem okN28 : ∀ x ∈ Icc (((1185882733 / 4294967296) : ℚ) : ℝ) (((306143933 / 1073741824) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN28 (by decide +kernel)
theorem okN29 : ∀ x ∈ Icc (((4805667573359 / 17592186044416) : ℚ) : ℝ) (((1185882733 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN29 (by decide +kernel)
theorem okN30 : ∀ x ∈ Icc (((1163878919 / 4294967296) : ℚ) : ℝ) (((4805667573359 / 17592186044416) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN30 (by decide +kernel)
theorem okN31 : ∀ x ∈ Icc (((568093577 / 2147483648) : ℚ) : ℝ) (((1163878919 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN31 (by decide +kernel)
theorem okN32 : ∀ x ∈ Icc (((515926897 / 2147483648) : ℚ) : ℝ) (((568093577 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN32 (by decide +kernel)
theorem okN33 : ∀ x ∈ Icc (((1007303257 / 4294967296) : ℚ) : ℝ) (((515926897 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN33 (by decide +kernel)
theorem okN34 : ∀ x ∈ Icc (((511616124031 / 2199023255552) : ℚ) : ℝ) (((1007303257 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN34 (by decide +kernel)
theorem okN35 : ∀ x ∈ Icc (((495962441 / 2147483648) : ℚ) : ℝ) (((511616124031 / 2199023255552) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN35 (by decide +kernel)
theorem okN36 : ∀ x ∈ Icc (((242567359 / 1073741824) : ℚ) : ℝ) (((495962441 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN36 (by decide +kernel)
theorem okN37 : ∀ x ∈ Icc (((888273319 / 4294967296) : ℚ) : ℝ) (((242567359 / 1073741824) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN37 (by decide +kernel)
theorem okN38 : ∀ x ∈ Icc (((868880767 / 4294967296) : ℚ) : ℝ) (((888273319 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN38 (by decide +kernel)
theorem okN39 : ∀ x ∈ Icc (((3532845575111 / 17592186044416) : ℚ) : ℝ) (((868880767 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN39 (by decide +kernel)
#print axioms okN39
end
end Astra.Chord
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
