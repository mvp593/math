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
theorem okN40 : ∀ x ∈ Icc (((428667175 / 2147483648) : ℚ) : ℝ) (((3532845575111 / 17592186044416) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN40 (by decide +kernel)
theorem okN41 : ∀ x ∈ Icc (((210497425 / 1073741824) : ℚ) : ℝ) (((428667175 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN41 (by decide +kernel)
theorem okN42 : ∀ x ∈ Icc (((783308785 / 4294967296) : ℚ) : ℝ) (((210497425 / 1073741824) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN42 (by decide +kernel)
theorem okN43 : ∀ x ∈ Icc (((769289051 / 4294967296) : ℚ) : ℝ) (((783308785 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN43 (by decide +kernel)
theorem okN44 : ∀ x ∈ Icc (((3132095659693 / 17592186044416) : ℚ) : ℝ) (((769289051 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN44 (by decide +kernel)
theorem okN45 : ∀ x ∈ Icc (((378772205 / 2147483648) : ℚ) : ℝ) (((3132095659693 / 17592186044416) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN45 (by decide +kernel)
theorem okN46 : ∀ x ∈ Icc (((736558393 / 4294967296) : ℚ) : ℝ) (((378772205 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN46 (by decide +kernel)
theorem okN47 : ∀ x ∈ Icc (((164567295 / 1073741824) : ℚ) : ℝ) (((736558393 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN47 (by decide +kernel)
theorem okN48 : ∀ x ∈ Icc (((320016677 / 2147483648) : ℚ) : ℝ) (((164567295 / 1073741824) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN48 (by decide +kernel)
theorem okN49 : ∀ x ∈ Icc (((2597141326789 / 17592186044416) : ℚ) : ℝ) (((320016677 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN49 (by decide +kernel)
theorem okN50 : ∀ x ∈ Icc (((627737633 / 4294967296) : ℚ) : ℝ) (((2597141326789 / 17592186044416) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN50 (by decide +kernel)
theorem okN51 : ∀ x ∈ Icc (((609124063 / 4294967296) : ℚ) : ℝ) (((627737633 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN51 (by decide +kernel)
theorem okN52 : ∀ x ∈ Icc (((540027803 / 4294967296) : ℚ) : ℝ) (((609124063 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN52 (by decide +kernel)
theorem okN53 : ∀ x ∈ Icc (((262007495 / 2147483648) : ℚ) : ℝ) (((540027803 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN53 (by decide +kernel)
theorem okN54 : ∀ x ∈ Icc (((2124937635887 / 17592186044416) : ℚ) : ℝ) (((262007495 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN54 (by decide +kernel)
theorem okN55 : ∀ x ∈ Icc (((256802221 / 2147483648) : ℚ) : ℝ) (((2124937635887 / 17592186044416) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN55 (by decide +kernel)
theorem okN56 : ∀ x ∈ Icc (((249187565 / 2147483648) : ℚ) : ℝ) (((256802221 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN56 (by decide +kernel)
theorem okN57 : ∀ x ∈ Icc (((110460431 / 1073741824) : ℚ) : ℝ) (((249187565 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN57 (by decide +kernel)
theorem okN58 : ∀ x ∈ Icc (((107185077 / 1073741824) : ℚ) : ℝ) (((110460431 / 1073741824) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN58 (by decide +kernel)
theorem okN59 : ∀ x ∈ Icc (((108661779151 / 1099511627776) : ℚ) : ℝ) (((107185077 / 1073741824) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN59 (by decide +kernel)
#print axioms okN59
end
end Astra.Chord
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
