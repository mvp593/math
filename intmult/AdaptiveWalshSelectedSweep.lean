/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSelected
import AdaptiveWalshSweep
import OAI.Computability.NearSquareRoot.PrecisionEffectiveTemplate

/-! # Selected precision guards the exact finite physical Walsh schedule -/

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax

set_option maxHeartbeats 1000000

/-- For a family of actual record arrays, the selected template's grouped
precision certificate supplies every sequential-feasibility guard. Given the
per-admissible charged node task, the pinned precision cutoff bounds the padded
root capacity, and the piece sweep produces the exact grouped root stream. The exponent is the
selector's own `num/den`, so the call-rate premise and node clock refer to the
same selected plan. -/
theorem selectedWalshRootSweep {num den : ℕ} {r : KernelPass.ComputableSyntax.Raw}
    (sel : PhysicalWalshCompile.Dispatch.Selected num den r) {I : Type}
    (k stage : I → ℕ) (x : ∀ i, ℕ → FixedPoint.Record (k i))
    (cutoff : ∀ i, rawPrecisionCutoff r ≤ k i)
    (stageLe : ∀ i, stage i ≤ k i)
    (norm : ∀ i, ‖FixedPoint.recordArray (fun j : Fin (2^(k i)) => x i j.val)‖ ≤
      (2:ℝ)^(13*(k i)))
    (c : ℝ) (L P : ℕ → ℝ) (hP : ∀ w, 0 ≤ P w) (B : ℝ) (cmd : Cmd)
    (raw : EffectiveBoundedTask.Runs cmd
      (fun v : PhysicalWalshNode.Admitted
          (by have := sel.wide; omega)
          sel.plan =>
        PhysicalWalshNode.pieceTimeBound
          ((PhysicalWalshCompile.Dispatch.dimensions r).1+1) sel.plan.calls
          ((num : ℝ)/den) B L P v.val.shape)
      (fun v => PhysicalWalshNode.pieceSpaceBound
        ((PhysicalWalshCompile.Dispatch.dimensions r).1+1) c P v.val.shape)
      (PhysicalWalshNode.rawInput
        (by have := sel.wide; omega)
        sel.plan)
      (PhysicalWalshNode.rawOutput
        (by have := sel.wide; omega)
        sel.plan)) :
    ∃ d C : ℕ,
      let a := (PhysicalWalshCompile.Dispatch.dimensions r).1
      let W := (PhysicalWalshCompile.Dispatch.dimensions r).2
      let hw : 0 < W := by have := sel.wide; omega
      let b i := PhysicalWalsh.Pieces.root (k i) (stage i) (x i)
      let G i := C*((b i).k+(b i).s+(b i).w+1)^d +
        PhysicalWalsh.Pieces.sweepArena (a+1) W c P (b i).k (b i).s (b i).w
      let time i := 2*(G i+1) + ∑ j : Fin (walshPieceDigits (a+1) (b i).s).length,
        (walshPieceDigits (a+1) (b i).s).get j *
          (PhysicalWalsh.Pieces.stageClock (a+1) W sel.plan.calls
            ((num : ℝ)/den) B L P (b i).k (b i).s (b i).w j + G i+1)
      BoundedTask time G
        (fun i => PhysicalWalsh.Pieces.input (a:=a) (W:=W) (b i))
        (fun i => PhysicalWalsh.Pieces.output hw sel.plan (b i)) := by
  let a := (PhysicalWalshCompile.Dispatch.dimensions r).1
  let W := (PhysicalWalshCompile.Dispatch.dimensions r).2
  let hw : 0 < W := by have := sel.wide; omega
  have ha : 1 < a+1 := by have := sel.large; omega
  let b : I → PhysicalWalsh.Pieces.Root := fun i =>
    PhysicalWalsh.Pieces.root (k i) (stage i) (x i)
  have fits : ∀ i, (b i).Feasible hw sel.plan ha := by
    intro i
    dsimp [b]
    exact selectedRootFeasible sel (k i) (stage i) (cutoff i) (stageLe i) (x i) (norm i)
  have capacity : ∀ i, (b i).size (a:=a) (W:=W) ≤ 2^((b i).w+1) := by
    intro i
    dsimp [b]
    exact selectedRootCapacity sel (k i) (stage i) (cutoff i) (stageLe i) (x i)
  exact roundedWalshEffectivePieceBoundsToRoot hw sel.plan ha b capacity fits
    ((num : ℝ)/den) c L P hP B cmd raw

end AdaptiveTape

#print axioms AdaptiveTape.selectedWalshRootSweep
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
