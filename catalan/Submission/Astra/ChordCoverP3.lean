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
theorem okP60 : ∀ x ∈ Icc (((209129787 / 2147483648) : ℚ) : ℝ) (((108661779151 / 1099511627776) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP60 (by decide +kernel)
theorem okP61 : ∀ x ∈ Icc (((200098129 / 2147483648) : ℚ) : ℝ) (((209129787 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP61 (by decide +kernel)
theorem okP62 : ∀ x ∈ Icc (((335414287 / 4294967296) : ℚ) : ℝ) (((200098129 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP62 (by decide +kernel)
theorem okP63 : ∀ x ∈ Icc (((160464399 / 2147483648) : ℚ) : ℝ) (((335414287 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP63 (by decide +kernel)
theorem okP64 : ∀ x ∈ Icc (((1295321823375 / 17592186044416) : ℚ) : ℝ) (((160464399 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP64 (by decide +kernel)
theorem okP65 : ∀ x ∈ Icc (((309543579 / 4294967296) : ℚ) : ℝ) (((1295321823375 / 17592186044416) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP65 (by decide +kernel)
theorem okP66 : ∀ x ∈ Icc (((145145641 / 2147483648) : ℚ) : ℝ) (((309543579 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP66 (by decide +kernel)
theorem okP67 : ∀ x ∈ Icc (((224534339 / 4294967296) : ℚ) : ℝ) (((145145641 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP67 (by decide +kernel)
theorem okP68 : ∀ x ∈ Icc (((26321157 / 536870912) : ℚ) : ℝ) (((224534339 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP68 (by decide +kernel)
theorem okP69 : ∀ x ∈ Icc (((422113244307 / 8796093022208) : ℚ) : ℝ) (((26321157 / 536870912) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP69 (by decide +kernel)
theorem okP70 : ∀ x ∈ Icc (((197208741 / 4294967296) : ℚ) : ℝ) (((422113244307 / 8796093022208) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP70 (by decide +kernel)
theorem okP71 : ∀ x ∈ Icc (((172745825 / 4294967296) : ℚ) : ℝ) (((197208741 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP71 (by decide +kernel)
theorem okP72 : ∀ x ∈ Icc (((50851429 / 2147483648) : ℚ) : ℝ) (((172745825 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP72 (by decide +kernel)
theorem okP73 : ∀ x ∈ Icc (((44543523 / 2147483648) : ℚ) : ℝ) (((50851429 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP73 (by decide +kernel)
theorem okP74 : ∀ x ∈ Icc (((349141633395 / 17592186044416) : ℚ) : ℝ) (((44543523 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP74 (by decide +kernel)
theorem okP75 : ∀ x ∈ Icc (((36705201 / 2147483648) : ℚ) : ℝ) (((349141633395 / 17592186044416) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP75 (by decide +kernel)
theorem okP76 : ∀ x ∈ Icc (((46892709 / 4294967296) : ℚ) : ℝ) (((36705201 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP76 (by decide +kernel)
theorem okP77 : ∀ x ∈ Icc (((7807217 / 4294967296) : ℚ) : ℝ) (((46892709 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP77 (by decide +kernel)
theorem okP78 : ∀ x ∈ Icc (((4987053 / 4294967296) : ℚ) : ℝ) (((7807217 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP78 (by decide +kernel)
theorem okP79 : ∀ x ∈ Icc (((1 / 1000) : ℚ) : ℝ) (((4987053 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 :=
  piece CP csP cbP (fun x => reward x) (fun x => pay x) (fun x => rat x) smoothP pcP79 (by decide +kernel)
#print axioms okP79
end
end Astra.Chord
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
