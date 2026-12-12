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
theorem okP0 : ∀ x ∈ Icc (((2116113267 / 2147483648) : ℚ) : ℝ) (((1 / 1) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP0 (by decide +kernel)
theorem okP1 : ∀ x ∈ Icc (((4049449981 / 4294967296) : ℚ) : ℝ) (((2116113267 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP1 (by decide +kernel)
theorem okP2 : ∀ x ∈ Icc (((212121451 / 268435456) : ℚ) : ℝ) (((4049449981 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP2 (by decide +kernel)
theorem okP3 : ∀ x ∈ Icc (((3247369483 / 4294967296) : ℚ) : ℝ) (((212121451 / 268435456) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP3 (by decide +kernel)
theorem okP4 : ∀ x ∈ Icc (((3276730368397 / 4398046511104) : ℚ) : ℝ) (((3247369483 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP4 (by decide +kernel)
theorem okP5 : ∀ x ∈ Icc (((3163750915 / 4294967296) : ℚ) : ℝ) (((3276730368397 / 4398046511104) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP5 (by decide +kernel)
theorem okP6 : ∀ x ∈ Icc (((3057643771 / 4294967296) : ℚ) : ℝ) (((3163750915 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP6 (by decide +kernel)
theorem okP7 : ∀ x ∈ Icc (((2667628193 / 4294967296) : ℚ) : ℝ) (((3057643771 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP7 (by decide +kernel)
theorem okP8 : ∀ x ∈ Icc (((2578160211 / 4294967296) : ℚ) : ℝ) (((2667628193 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP8 (by decide +kernel)
theorem okP9 : ∀ x ∈ Icc (((1305092809445 / 2199023255552) : ℚ) : ℝ) (((2578160211 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP9 (by decide +kernel)
theorem okP10 : ∀ x ∈ Icc (((2523561925 / 4294967296) : ℚ) : ℝ) (((1305092809445 / 2199023255552) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP10 (by decide +kernel)
theorem okP11 : ∀ x ∈ Icc (((1224366847 / 2147483648) : ℚ) : ℝ) (((2523561925 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP11 (by decide +kernel)
theorem okP12 : ∀ x ∈ Icc (((1085480247 / 2147483648) : ℚ) : ℝ) (((1224366847 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP12 (by decide +kernel)
theorem okP13 : ∀ x ∈ Icc (((2106587541 / 4294967296) : ℚ) : ℝ) (((1085480247 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP13 (by decide +kernel)
theorem okP14 : ∀ x ∈ Icc (((8542441030865 / 17592186044416) : ℚ) : ℝ) (((2106587541 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP14 (by decide +kernel)
theorem okP15 : ∀ x ∈ Icc (((1031677783 / 2147483648) : ℚ) : ℝ) (((8542441030865 / 17592186044416) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP15 (by decide +kernel)
theorem okP16 : ∀ x ∈ Icc (((999079793 / 2147483648) : ℚ) : ℝ) (((1031677783 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP16 (by decide +kernel)
theorem okP17 : ∀ x ∈ Icc (((878667499 / 2147483648) : ℚ) : ℝ) (((999079793 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP17 (by decide +kernel)
theorem okP18 : ∀ x ∈ Icc (((850904185 / 2147483648) : ℚ) : ℝ) (((878667499 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP18 (by decide +kernel)
theorem okP19 : ∀ x ∈ Icc (((6896403054357 / 17592186044416) : ℚ) : ℝ) (((850904185 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP19 (by decide +kernel)
#print axioms okP19
end
end Astra.Chord
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
