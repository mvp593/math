/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ChordShapeP
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2600000
set_option Elab.async false
namespace Astra.Chord
open Set CatalanMeasure.GenD.Signed.RouteI OrdHf RowCert T4Instance FreeRowCap0 CapFields CapSourceData
  CatalanMeasure.Signed.ChebSquare RowCertMoved
noncomputable section
theorem okP40 : ∀ x ∈ Icc (((428667175 / 2147483648) : ℚ) : ℝ) (((3532845575111 / 17592186044416) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP40 (by decide +kernel)
theorem okP41 : ∀ x ∈ Icc (((210497425 / 1073741824) : ℚ) : ℝ) (((428667175 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP41 (by decide +kernel)
theorem okP42 : ∀ x ∈ Icc (((783308785 / 4294967296) : ℚ) : ℝ) (((210497425 / 1073741824) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP42 (by decide +kernel)
theorem okP43 : ∀ x ∈ Icc (((769289051 / 4294967296) : ℚ) : ℝ) (((783308785 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP43 (by decide +kernel)
theorem okP44 : ∀ x ∈ Icc (((3132095659693 / 17592186044416) : ℚ) : ℝ) (((769289051 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP44 (by decide +kernel)
theorem okP45 : ∀ x ∈ Icc (((378772205 / 2147483648) : ℚ) : ℝ) (((3132095659693 / 17592186044416) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP45 (by decide +kernel)
theorem okP46 : ∀ x ∈ Icc (((736558393 / 4294967296) : ℚ) : ℝ) (((378772205 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP46 (by decide +kernel)
theorem okP47 : ∀ x ∈ Icc (((164567295 / 1073741824) : ℚ) : ℝ) (((736558393 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP47 (by decide +kernel)
theorem okP48 : ∀ x ∈ Icc (((320016677 / 2147483648) : ℚ) : ℝ) (((164567295 / 1073741824) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP48 (by decide +kernel)
theorem okP49 : ∀ x ∈ Icc (((2597141326789 / 17592186044416) : ℚ) : ℝ) (((320016677 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP49 (by decide +kernel)
theorem okP50 : ∀ x ∈ Icc (((627737633 / 4294967296) : ℚ) : ℝ) (((2597141326789 / 17592186044416) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP50 (by decide +kernel)
theorem okP51 : ∀ x ∈ Icc (((609124063 / 4294967296) : ℚ) : ℝ) (((627737633 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP51 (by decide +kernel)
theorem okP52 : ∀ x ∈ Icc (((540027803 / 4294967296) : ℚ) : ℝ) (((609124063 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP52 (by decide +kernel)
theorem okP53 : ∀ x ∈ Icc (((262007495 / 2147483648) : ℚ) : ℝ) (((540027803 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP53 (by decide +kernel)
theorem okP54 : ∀ x ∈ Icc (((2124937635887 / 17592186044416) : ℚ) : ℝ) (((262007495 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP54 (by decide +kernel)
theorem okP55 : ∀ x ∈ Icc (((256802221 / 2147483648) : ℚ) : ℝ) (((2124937635887 / 17592186044416) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP55 (by decide +kernel)
theorem okP56 : ∀ x ∈ Icc (((249187565 / 2147483648) : ℚ) : ℝ) (((256802221 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP56 (by decide +kernel)
theorem okP57 : ∀ x ∈ Icc (((110460431 / 1073741824) : ℚ) : ℝ) (((249187565 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP57 (by decide +kernel)
theorem okP58 : ∀ x ∈ Icc (((107185077 / 1073741824) : ℚ) : ℝ) (((110460431 / 1073741824) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP58 (by decide +kernel)
theorem okP59 : ∀ x ∈ Icc (((108661779151 / 1099511627776) : ℚ) : ℝ) (((107185077 / 1073741824) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP59 (by decide +kernel)
#print axioms okP59
end
end Astra.Chord
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
