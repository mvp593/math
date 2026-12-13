/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshInverseMarkedActual

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private asRecord from AdaptiveWalshMomentPacket

theorem walshInverseMarkedActual_row {a W k : ℕ} (part second : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ)^(16*k))
    (i : Fin (walshRepairChecks k)) :
    let q := fun m => walshInverseSolverPick second i (walshInverseSolverOutput part hw parent width x sign m)
    (List.ofFn (fun n : Fin (laneCount a W s) =>
      (tally (componentBits k),tally (fractionBits k),tally (9*k),q n.val))).map walshInverseMarkedPrep =
      List.ofFn (fun n : Fin (laneCount a W s) => Dusk.mark (asRecord width
        (walshInverseEncodeRow width (fun m => walshInverseScaledFraction k (q m)) n.val))) := by
  intro q
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext n
  exact walshInverseMarkedActual_at part second hw parent hacc hpos hd hdepth hvol width x sign hx hsrc i n

/-- Reference ABI for a prepared degree stream; the solver is not run by this pass. -/
def walshInverseDegreePrepStream (k N : ℕ) (q : ℕ → HermiteFraction) : List WalshInversePrepInput :=
  List.ofFn fun n : Fin N => (tally (componentBits k),tally (fractionBits k),tally (9*k),q n.val)

structure WalshInverseDegreePrepJob where
  k : ℕ
  N : ℕ
  q : ℕ → HermiteFraction
  B : ℕ
  fits : ∀ r ∈ walshInverseDegreePrepStream k N q, size r ≤ B

theorem walshInverseDegreePrepJob_bounded :
    ∃ C e : ℕ,
      let rows (p : WalshInverseDegreePrepJob) := walshInverseDegreePrepStream p.k p.N p.q
      let out (p : WalshInverseDegreePrepJob) := (rows p).map walshInverseMarkedPrep
      let b (p : WalshInverseDegreePrepJob) := C*(p.B+1)^e
      BoundedTask (fun p => size (rows p) + size (out p) + p.N*b p)
        (fun p => size (rows p) + size (out p) + b p)
        (fun p => send (rows p)) (fun p => send (out p)) := by
  obtain ⟨C,e,h⟩ := walshInverseMarkedStream_bounded
  let lift (p : WalshInverseDegreePrepJob) : { q : List WalshInversePrepInput × ℕ //
      ∀ r ∈ q.1, size r ≤ q.2 } :=
    ⟨(walshInverseDegreePrepStream p.k p.N p.q,p.B),p.fits⟩
  refine ⟨C+1,e+1,(h.on lift).conform ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  intro p
  change _ + (walshInverseDegreePrepStream p.k p.N p.q).length * _ = _
  simp [lift, walshInverseDegreePrepStream]

#print axioms walshInverseDegreePrepJob_bounded
#print axioms walshInverseMarkedActual_row
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
