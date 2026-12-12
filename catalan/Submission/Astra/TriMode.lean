/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CatalanMeasure.GenD.Signed.RouteI.ShiftedContourDefs
namespace Astra.Tri
open CatalanMeasure.GenD.Signed.RouteI.ShiftedContour
inductive Mode where | low | med deriving DecidableEq
def A : Mode → ℤ | .low => 2525 | .med => 2585
def M : Mode → ℤ | .low => 16600 | .med => 14900
def rate : Mode → ℚ | .low => 972/100 | .med => 961/100
end Astra.Tri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
