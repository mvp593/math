/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexModel
import AdaptiveWalshFlexCircuit
import AdaptiveWalshFlexInstall

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical Filter AstraPredict Route Pencil AstraWeighted Recenter
noncomputable section
set_option maxHeartbeats 440000
variable {d : Budget} {N : ℕ} {ops : ∀ p : Parent, Ops p}

def track {p : Parent} (o : Ops p) (a : Casts p) (x : p.Bank) : Route.Path p :=
  let c := circuit (Pencil.wire o a) x
  { x := x, px := c.px x, ppx := c.ppx x, pppx := c.pppx x, z := c.z, fz := c.fz, pz := c.pz
    first := Forecast.wrap p x (driver o a.input)
    second := Forecast.wrap p (c.px x) (driver o a.px)
    third := Forecast.wrap p (c.ppx x) (driver o a.ppx)
    fourth := Forecast.wrap p c.z (driver o a.z)
    middle := c.middle
    order := c.order
    e1 := Model.output o a.input .input x
    e2 := Model.output o a.px .px _
    e3 := Model.output o a.ppx .ppx _
    e4 := Model.output o a.z .z _ }

theorem adapter (point : PointMachine) (bound : d.Boundary)
    (ok : Board.Kernels N ops d.scan d.scratch) {I : Type} (P : I → Parent)
    (a : (i : I) → Casts (P i)) (x : (i : I) → (P i).Bank) :
    d.Pipe P (fun i => Route.request (P i) (x i))
      (fun i => Route.request (P i) (Recenter.normalized (Pencil.wire (ops (P i)) (a i)) (x i)))
      (fun i => (circuit (Pencil.wire (ops (P i)) (a i)) (enterCore (x i))).ordered (enterCore (x i))) := by
  obtain ⟨op,L,run⟩ := ok.install d.scan_le d.scratch_le (fun _ => min_le_left ..)
  have one (c : (i : I) → Calls (P i)) (src : CoreSource) (s : (i : I) → (P i).Bank) :
      d.Pass P (fun i => Forecast.wrap (P i) (s i) (driver (ops (P i)) (c i))) src s
        (fun i => Lookup.evaluate (P i) (driver (ops (P i)) (c i)) src (s i)) := by
    refine d.predict P op L _ src s _ ?_ (fun i => Model.output _ _ _ _)
    filter_upwards [run] with k r i g
    exact r _ g _ _ _
  let y i := enterCore (x i)
  let b i := track (ops (P i)) (a i) (y i)
  let w i := Pencil.wire (ops (P i)) (a i)
  have mid : StrokeMiddle P b := Recenter.middle P w y (point P w y)
  have four : d.Four P b := ⟨one (fun i => (a i).input) .input y,
    one (fun i => (a i).px) .px (fun i => (b i).px),
    one (fun i => (a i).ppx) .ppx (fun i => (b i).ppx),
    one (fun i => (a i).z) .z (fun i => (b i).z)⟩
  exact ((four.core mid).before (bound P x).1).after (bound P (fun i => (b i).corrected)).2

#print axioms adapter
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
