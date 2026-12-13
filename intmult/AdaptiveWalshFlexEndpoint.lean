/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeFilm

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
open private p axes_eq from AdaptiveWalshSharedPencil
open private addrPush inputChart from AdaptiveWalshChargedRectangleExecution
noncomputable section
set_option maxHeartbeats 380000
variable {k h a b : ℕ}

private def move (e : a = b) (s : Signed a) : Signed b := e ▸ s

private theorem move_act (e : a = b) (l : Bits a ≃ₗ[ZMod 2] Bits a)
    (x : Addr b h → Record k) (z : Addr b h) :
    let u := Equiv.cast (congrArg (fun n => Addr n h) e)
    (move e ⟨l,fun _ => 0⟩).act x z = x (u (addrPush l.toEquiv (u.symm z))) := by
  subst b
  have eq : (Signed.mk l (fun _ => 0)).sign z = 1 := by
    simp [Signed.sign,freeBridgeSign]
  rw [move,Signed.act,ite_eq_left eq]
  rfl

private def relative (j : Fin (p k+1)) (v : WalshFilmLabel k) :
    Bits (WalshFilmAxes k (p k)) ≃ₗ[ZMod 2] Bits (WalshFilmAxes k (p k)) :=
  let g := walshRoutingGeometry (walshHalfLabels k) (walshAlphabetExponent k)
  (Charged.chart g j v).trans (Charged.chart g (0 : Fin (p k+1)) (fun _ _ => false)).symm

/-- The charged input and output use the same signed-column router as
all the free wings, with zero phase and mutually inverse addresses. -/
def port (j : Fin (p k+1)) (out : Bool) (v : WalshFilmLabel k) : Signed (A k) :=
  move (axes_eq k) ⟨if out then relative j v else (relative j v).symm,fun _ => 0⟩

theorem port_act (j : Fin (p k+1)) (out : Bool) (v : WalshFilmLabel k)
    (x : Addr (A k) h → Record k) (z : Addr (A k) h) :
    (port j out v).act x z = x (endpoint j v out z) := by
  unfold port
  rw [move_act]
  cases out <;> rfl

#print axioms port_act
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
