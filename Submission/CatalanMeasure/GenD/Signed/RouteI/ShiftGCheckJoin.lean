/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.RouteI.T4Instance

@[expose] public section

namespace CatalanMeasure.GenD.Signed.RouteI.T4Instance

/-- Join the kernel certificates of the two dyadic children without evaluating
    `cellOK` at the parent. This preserves both fuel and the checked interval. -/
theorem checkZ_join {p : List ℤ} {f s : ℕ} {m : ℤ}
    (left : checkZ p f (2 * m) (s + 1) = true)
    (right : checkZ p f (2 * m + 1) (s + 1) = true) :
    checkZ p (f + 1) m s = true := by
  simp only [checkZ, left, right, Bool.and_true, Bool.or_true]

end CatalanMeasure.GenD.Signed.RouteI.T4Instance
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
