/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ChordConvex
import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.All
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2600000
set_option Elab.async false
namespace Astra.Chord
open Set CatalanMeasure.GenD.Signed.RouteI OrdHf RowCert T4Instance FreeRowCap0 CapFields CapSourceData
  CatalanMeasure.Signed.ChebSquare RowCertMoved
noncomputable section

/-- The compensation polynomial, in the physical variable, before centering. -/
def coeff : List ℤ := [-195148706, 455680202, 7918876656, -29400304784, -82709722912, 387973986464, 290245121984, -2594323988096, 715079945216, 10874946980864, -10808447178752, -30630970908672, 47788215898112, 59150635507712, -120927272468480, -78208075300864, 195058586943488, 69425372987392, -204315738243072, -39478189096960, 134870680469504, 12971241635840, -51052019712000, -1869669728256, 8455616200704]
def reward (x : ℝ) := 5748/100000000 + evalZ coeff x / 2^40
def pay (u : ℚ) := 5748/100000000 + atQ coeff u / 2^40

theorem rat (u : ℚ) : reward u = pay u := by
  unfold reward pay
  rw [at_cast]; push_cast; rfl
theorem b2 (x : ℝ) : basis 2 x = 2*x*basis 1 x - basis 0 x := basis_add_two 0 x
theorem b3 (x : ℝ) : basis 3 x = 2*x*basis 2 x - basis 1 x := basis_add_two 1 x
theorem b4 (x : ℝ) : basis 4 x = 2*x*basis 3 x - basis 2 x := basis_add_two 2 x
theorem b5 (x : ℝ) : basis 5 x = 2*x*basis 4 x - basis 3 x := basis_add_two 3 x
theorem b6 (x : ℝ) : basis 6 x = 2*x*basis 5 x - basis 4 x := basis_add_two 4 x
theorem b7 (x : ℝ) : basis 7 x = 2*x*basis 6 x - basis 5 x := basis_add_two 5 x
end
end Astra.Chord
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
