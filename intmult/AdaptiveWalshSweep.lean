/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRoot
import OAI.Computability.NearSquareRoot.PhysicalWalshPieceBudget

/-! # The piece-rate interface feeds the grouped root stream

The selected node's charged per-admissible command can be lifted to the
finite Walsh schedule using the exact common arena from the pinned geometry
proof. This includes both the complete marked stream and the recursive stack
overhead at every visited piece.
-/

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

theorem roundedWalshPieceBoundsToRoot {I : Type}
    {a W : ℕ} (hw : 0 < W) (p : KernelPass.Plan (a+1) W W)
    (ha : 1 < a+1) (b : I → PhysicalWalsh.Pieces.Root)
    (capacity : ∀ i, (b i).size (a:=a) (W:=W) ≤ 2^((b i).w+1))
    (fits : ∀ i, (b i).Feasible hw p ha)
    (ρ c : ℝ) (L P : ℕ → ℝ) (hP : ∀ w, 0 ≤ P w)
    (B : ℝ)
    (raw : BoundedTask
      (fun v : PhysicalWalshNode.Admitted hw p =>
        PhysicalWalshNode.pieceTimeBound (a+1) p.calls ρ B L P v.val.shape)
      (fun v => PhysicalWalshNode.pieceSpaceBound (a+1) c P v.val.shape)
      (PhysicalWalshNode.rawInput hw p) (PhysicalWalshNode.rawOutput hw p)) :
    ∃ d' C' : ℕ,
      let G i := C' * ((b i).k+(b i).s+(b i).w+1)^d' +
        PhysicalWalsh.Pieces.sweepArena (a+1) W c P (b i).k (b i).s (b i).w
      let time i := 2*(G i+1) + ∑ j : Fin (walshPieceDigits (a+1) (b i).s).length,
        (walshPieceDigits (a+1) (b i).s).get j *
          (PhysicalWalsh.Pieces.stageClock (a+1) W p.calls ρ B L P
            (b i).k (b i).s (b i).w j + G i+1)
      BoundedTask time G
        (fun i => PhysicalWalsh.Pieces.input (a:=a) (W:=W) (b i))
        (fun i => PhysicalWalsh.Pieces.output hw p (b i)) := by
  exact roundedWalshRootSweep hw p ha b capacity fits
    (PhysicalWalshNode.pieceTimeBound (a+1) p.calls ρ B L P)
    (PhysicalWalshNode.pieceSpaceBound (a+1) c P)
    raw
    (fun i j => PhysicalWalsh.Pieces.stageClock (a+1) W p.calls ρ B L P
      (b i).k (b i).s (b i).w j)
    (fun i => PhysicalWalsh.Pieces.sweepArena (a+1) W c P
      (b i).k (b i).s (b i).w)
    (by
      intro i j
      exact (PhysicalWalsh.Pieces.stageClock_at hw ha (b i) j p.calls ρ B L P).le)
    (by
      intro i j
      exact PhysicalWalsh.Pieces.sweepArena_at hw ha (b i) j c P hP)
    (by
      intro i
      exact le_max_left ..)

/-- The direct consumer-facing form for the selector: `compileRoutedTotalWith`
returns `EffectiveBoundedTask.Runs`, whose `.task` field is precisely the
single bounded command needed by the finite sweep. -/
theorem roundedWalshEffectivePieceBoundsToRoot {I : Type}
    {a W : ℕ} (hw : 0 < W) (p : KernelPass.Plan (a+1) W W)
    (ha : 1 < a+1) (b : I → PhysicalWalsh.Pieces.Root)
    (capacity : ∀ i, (b i).size (a:=a) (W:=W) ≤ 2^((b i).w+1))
    (fits : ∀ i, (b i).Feasible hw p ha)
    (ρ c : ℝ) (L P : ℕ → ℝ) (hP : ∀ w, 0 ≤ P w)
    (B : ℝ)
    (cmd : Cmd)
    (raw : EffectiveBoundedTask.Runs cmd
      (fun v : PhysicalWalshNode.Admitted hw p =>
        PhysicalWalshNode.pieceTimeBound (a+1) p.calls ρ B L P v.val.shape)
      (fun v => PhysicalWalshNode.pieceSpaceBound (a+1) c P v.val.shape)
      (PhysicalWalshNode.rawInput hw p) (PhysicalWalshNode.rawOutput hw p)) :
    ∃ d' C' : ℕ,
      let G i := C' * ((b i).k+(b i).s+(b i).w+1)^d' +
        PhysicalWalsh.Pieces.sweepArena (a+1) W c P (b i).k (b i).s (b i).w
      let time i := 2*(G i+1) + ∑ j : Fin (walshPieceDigits (a+1) (b i).s).length,
        (walshPieceDigits (a+1) (b i).s).get j *
          (PhysicalWalsh.Pieces.stageClock (a+1) W p.calls ρ B L P
            (b i).k (b i).s (b i).w j + G i+1)
      BoundedTask time G
        (fun i => PhysicalWalsh.Pieces.input (a:=a) (W:=W) (b i))
        (fun i => PhysicalWalsh.Pieces.output hw p (b i)) := by
  exact roundedWalshPieceBoundsToRoot hw p ha b capacity fits ρ c L P hP B raw.task

end AdaptiveTape

#print axioms AdaptiveTape.roundedWalshPieceBoundsToRoot
#print axioms AdaptiveTape.roundedWalshEffectivePieceBoundsToRoot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
