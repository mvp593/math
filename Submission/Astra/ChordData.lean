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
def coeff : List ℤ := [-103779994, 154901766, 2822643308, -8515307168, -25353623408, 73696361440, 108029334080, -266882018688, -259351177984, 505034393088, 368783067136, -533602150400, -303321956352, 300499730432, 131897245696, -70391595008, -23432396800]
def reward (x : ℝ) := 4705/100000000 + evalZ coeff x / 2^40
def pay (u : ℚ) := 4705/100000000 + atQ coeff u / 2^40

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
