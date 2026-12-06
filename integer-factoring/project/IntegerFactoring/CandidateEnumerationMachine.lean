/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateEnumeration
import ToTuring.Lib.List3

namespace IntegerFactoring

open Groundwork

theorem cartesian_polyT {α β γ : Type} [Enc α] [Enc β] [Enc γ]
    {xs : α → List β} {ys : α → List γ} (hx : PolyT xs) (hy : PolyT ys) :
    PolyT (fun p => cartesian (xs p) (ys p)) := by
  apply (PolyT.product hx hy).congr
  intro p
  induction xs p with
  | nil => rfl
  | cons a rest ih =>
    change (ys p).map (Prod.mk a) ++ rest.product (ys p) =
      (ys p).map (Prod.mk a) ++ cartesian rest (ys p)
    rw [ih]

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
