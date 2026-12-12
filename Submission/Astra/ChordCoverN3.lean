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
theorem okN60 : ∀ x ∈ Icc (((209129787 / 2147483648) : ℚ) : ℝ) (((108661779151 / 1099511627776) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN60 (by decide +kernel)
theorem okN61 : ∀ x ∈ Icc (((200098129 / 2147483648) : ℚ) : ℝ) (((209129787 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN61 (by decide +kernel)
theorem okN62 : ∀ x ∈ Icc (((335414287 / 4294967296) : ℚ) : ℝ) (((200098129 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN62 (by decide +kernel)
theorem okN63 : ∀ x ∈ Icc (((160464399 / 2147483648) : ℚ) : ℝ) (((335414287 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN63 (by decide +kernel)
theorem okN64 : ∀ x ∈ Icc (((1295321823375 / 17592186044416) : ℚ) : ℝ) (((160464399 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN64 (by decide +kernel)
theorem okN65 : ∀ x ∈ Icc (((309543579 / 4294967296) : ℚ) : ℝ) (((1295321823375 / 17592186044416) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN65 (by decide +kernel)
theorem okN66 : ∀ x ∈ Icc (((145145641 / 2147483648) : ℚ) : ℝ) (((309543579 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN66 (by decide +kernel)
theorem okN67 : ∀ x ∈ Icc (((224534339 / 4294967296) : ℚ) : ℝ) (((145145641 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN67 (by decide +kernel)
theorem okN68 : ∀ x ∈ Icc (((26321157 / 536870912) : ℚ) : ℝ) (((224534339 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN68 (by decide +kernel)
theorem okN69 : ∀ x ∈ Icc (((422113244307 / 8796093022208) : ℚ) : ℝ) (((26321157 / 536870912) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN69 (by decide +kernel)
theorem okN70 : ∀ x ∈ Icc (((197208741 / 4294967296) : ℚ) : ℝ) (((422113244307 / 8796093022208) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN70 (by decide +kernel)
theorem okN71 : ∀ x ∈ Icc (((172745825 / 4294967296) : ℚ) : ℝ) (((197208741 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN71 (by decide +kernel)
theorem okN72 : ∀ x ∈ Icc (((50851429 / 2147483648) : ℚ) : ℝ) (((172745825 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN72 (by decide +kernel)
theorem okN73 : ∀ x ∈ Icc (((44543523 / 2147483648) : ℚ) : ℝ) (((50851429 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN73 (by decide +kernel)
theorem okN74 : ∀ x ∈ Icc (((349141633395 / 17592186044416) : ℚ) : ℝ) (((44543523 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN74 (by decide +kernel)
theorem okN75 : ∀ x ∈ Icc (((36705201 / 2147483648) : ℚ) : ℝ) (((349141633395 / 17592186044416) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN75 (by decide +kernel)
theorem okN76 : ∀ x ∈ Icc (((46892709 / 4294967296) : ℚ) : ℝ) (((36705201 / 2147483648) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN76 (by decide +kernel)
theorem okN77 : ∀ x ∈ Icc (((7807217 / 4294967296) : ℚ) : ℝ) (((46892709 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN77 (by decide +kernel)
theorem okN78 : ∀ x ∈ Icc (((4987053 / 4294967296) : ℚ) : ℝ) (((7807217 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN78 (by decide +kernel)
theorem okN79 : ∀ x ∈ Icc (((1 / 1000) : ℚ) : ℝ) (((4987053 / 4294967296) : ℚ) : ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 :=
  piece CN csN cbN (fun x => reward (-x)) (fun x => pay (-x)) (fun x => by rw [← Rat.cast_neg,rat]) smoothN pcN79 (by decide +kernel)
#print axioms okN79
end
end Astra.Chord
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
