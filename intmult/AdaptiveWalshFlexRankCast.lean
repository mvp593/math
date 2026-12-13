/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPivotSort
import AdaptiveWalshFlexCutsReady

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 480000
variable {X : Type} {r : Regime X} {P : X → Parent} {f : (i : X) → Rect (P i).k}

theorem span_eq {k : ℕ} (g : Rect k) : spanSize g = (mask g).card := by
  apply Nat.add_right_cancel (m:=((mask g)ᶜ).card)
  have e := (Finset.card_add_card_compl (mask g)).symm
  rw [Fintype.card_fin] at e
  exact (cuts g).dim_eq.trans e

def rankCast {n m : ℕ} (e : n = m) : Bits n ≃ₗ[ZMod 2] Bits m :=
  LinearEquiv.piCongrLeft' (ZMod 2) (fun _ : Fin n => ZMod 2) (finCongr e)

theorem rankCast_iff {n m : X → ℕ} (e : ∀ i, n i = m i) (x : (i : X) → Bits (n i)) :
    VectorAt r x ↔ VectorAt r (n:=m) (fun i => rankCast (e i) (x i)) := by
  obtain rfl := funext e
  rfl

def recut {k : ℕ} (g : Rect k) : Cut (extentD k) (spanSize g) (cuts g).c :=
  (walshFreeSplitCoordinates g.val).trans
    ((rankCast (span_eq g).symm).prodCongr (LinearEquiv.refl _ (Bits ((mask g)ᶜ).card)))

theorem recut_at (a : Environment r P) (w : MaskAt r (d:=fun i => 1+widthTail (P i).k)
    (fun i => mask (f i))) :
    CutAt r (d:=fun i => extentD (P i).k) (h:=fun i => spanSize (f i)) (c:=fun i => (cuts (f i)).c)
      (fun i => recut (f i)) := by
  intro x
  refine (pivot_split (f:=f) a w x).trans (and_congr ?_ Iff.rfl)
  exact rankCast_iff (n:=fun i => (mask (f i)).card) (m:=fun i => spanSize (f i))
    (fun i => (span_eq (f i)).symm) (fun i => (walshFreeSplitCoordinates (f i).val (x i)).1)

#print axioms recut_at
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
