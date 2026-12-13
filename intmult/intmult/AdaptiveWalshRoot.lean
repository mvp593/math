/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.PhysicalWalshPieceExecution

/-! # The finite grouped-root stream interface for a Walsh piece sweep -/

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

/-- The exact bounded-task ABI needed to run the selected Walsh pieces over a
padded `2^k`-record root. The `raw` premise is the single recursive invocation
on every admissible shape, with buffers in the same wire format as the pinned
node compiler. `roundedSweep` converts it to the root stream expected by the
grouped Walsh wrapper and charges schedule generation, stream volume and every
recursive invocation in the resulting time and workspace ledgers. -/
theorem roundedWalshRootSweep {I : Type}
    {a W : ℕ} (hw : 0 < W) (p : KernelPass.Plan (a+1) W W)
    (ha : 1 < a+1) (b : I → PhysicalWalsh.Pieces.Root)
    (capacity : ∀ i, (b i).size (a:=a) (W:=W) ≤ 2^((b i).w+1))
    (fits : ∀ i, (b i).Feasible hw p ha)
    (T S : PhysicalWalshNode.Shape → ℕ)
    (raw : BoundedTask
      (fun v : PhysicalWalsh.Pieces.Admissible hw p => T v.val.shape)
      (fun v => S v.val.shape)
      (fun v => PhysicalWalshNode.buffer (a+1) v.val.shape v.val.row)
      (fun v => PhysicalWalshNode.buffer (a+1) v.val.shape
        (PhysicalWalshNode.run hw p v.val.shape v.val.row)))
    (clockAt : I → ℕ → ℕ) (arena : I → ℕ)
    (times : ∀ i (j : Fin ((b i).pieces (a:=a) hw).length),
      T (((b i).pieces hw).get j) ≤
        clockAt i (((b i).pieces hw).get j).level)
    (spaces : ∀ i (j : Fin ((b i).pieces (a:=a) hw).length),
      S (((b i).pieces hw).get j) ≤ arena i)
    (volume : ∀ i,
      (b i).size (a:=a) (W:=W) * (4*((b i).w+1)+4)+1 ≤ arena i) :
    ∃ d C : ℕ,
      let G i := C*((b i).k+(b i).s+(b i).w+1)^d+arena i
      let time i := 2*(G i+1) + ∑ j : Fin (walshPieceDigits (a+1) (b i).s).length,
        (walshPieceDigits (a+1) (b i).s).get j * (clockAt i j+G i+1)
      BoundedTask time G
        (fun i => send (((tally (b i).k,tally (b i).s),tally ((b i).w+1)),
          PhysicalWalsh.Pieces.words ((b i).size (a:=a) (W:=W)) (b i).row))
        (fun i => send ((b i).stream hw p ((b i).pieces (a:=a) hw).length)) := by
  exact PhysicalWalsh.Pieces.roundedSweep hw p ha b capacity fits T S raw
    clockAt arena times spaces volume

end AdaptiveTape

#print axioms AdaptiveTape.roundedWalshRootSweep
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
