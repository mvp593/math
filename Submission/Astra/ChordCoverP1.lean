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
theorem okP20 : ∀ x ∈ Icc (((835674623 / 2147483648) : ℚ) : ℝ) (((6896403054357 / 17592186044416) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP20 (by decide +kernel)
theorem okP21 : ∀ x ∈ Icc (((102178799 / 268435456) : ℚ) : ℝ) (((835674623 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP21 (by decide +kernel)
theorem okP22 : ∀ x ∈ Icc (((1496700979 / 4294967296) : ℚ) : ℝ) (((102178799 / 268435456) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP22 (by decide +kernel)
theorem okP23 : ∀ x ∈ Icc (((1464025393 / 4294967296) : ℚ) : ℝ) (((1496700979 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP23 (by decide +kernel)
theorem okP24 : ∀ x ∈ Icc (((2976343721197 / 8796093022208) : ℚ) : ℝ) (((1464025393 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP24 (by decide +kernel)
theorem okP25 : ∀ x ∈ Icc (((1437822131 / 4294967296) : ℚ) : ℝ) (((2976343721197 / 8796093022208) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP25 (by decide +kernel)
theorem okP26 : ∀ x ∈ Icc (((1392391171 / 4294967296) : ℚ) : ℝ) (((1437822131 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP26 (by decide +kernel)
theorem okP27 : ∀ x ∈ Icc (((306143933 / 1073741824) : ℚ) : ℝ) (((1392391171 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP27 (by decide +kernel)
theorem okP28 : ∀ x ∈ Icc (((1185882733 / 4294967296) : ℚ) : ℝ) (((306143933 / 1073741824) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP28 (by decide +kernel)
theorem okP29 : ∀ x ∈ Icc (((4805667573359 / 17592186044416) : ℚ) : ℝ) (((1185882733 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP29 (by decide +kernel)
theorem okP30 : ∀ x ∈ Icc (((1163878919 / 4294967296) : ℚ) : ℝ) (((4805667573359 / 17592186044416) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP30 (by decide +kernel)
theorem okP31 : ∀ x ∈ Icc (((568093577 / 2147483648) : ℚ) : ℝ) (((1163878919 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP31 (by decide +kernel)
theorem okP32 : ∀ x ∈ Icc (((515926897 / 2147483648) : ℚ) : ℝ) (((568093577 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP32 (by decide +kernel)
theorem okP33 : ∀ x ∈ Icc (((1007303257 / 4294967296) : ℚ) : ℝ) (((515926897 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP33 (by decide +kernel)
theorem okP34 : ∀ x ∈ Icc (((511616124031 / 2199023255552) : ℚ) : ℝ) (((1007303257 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP34 (by decide +kernel)
theorem okP35 : ∀ x ∈ Icc (((495962441 / 2147483648) : ℚ) : ℝ) (((511616124031 / 2199023255552) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP35 (by decide +kernel)
theorem okP36 : ∀ x ∈ Icc (((242567359 / 1073741824) : ℚ) : ℝ) (((495962441 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP36 (by decide +kernel)
theorem okP37 : ∀ x ∈ Icc (((888273319 / 4294967296) : ℚ) : ℝ) (((242567359 / 1073741824) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP37 (by decide +kernel)
theorem okP38 : ∀ x ∈ Icc (((868880767 / 4294967296) : ℚ) : ℝ) (((888273319 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP38 (by decide +kernel)
theorem okP39 : ∀ x ∈ Icc (((3532845575111 / 17592186044416) : ℚ) : ℝ) (((868880767 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP39 (by decide +kernel)
#print axioms okP39
end
end Astra.Chord
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
