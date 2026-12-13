/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshLiveCheckVector

/-! # Original-ordinal dependencies of a level-one physical conversion

A terminal child uses a strided quartet in the original geometry. Recursing
through the axis list traces a sufficient original input footprint; this
statement does not claim that it is minimal or economical to materialize. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open PhysicalWalsh PhysicalWalshNode

/-- The four lane ordinals a terminal child reads to produce `n`. -/
def walshTerminalSlabRead (c : Shape) (n : ℕ) (j : Fin 4) : ℕ :=
  (n / c.suff / 4 * 4 + j.val) * c.suff + n % c.suff

/-- Pointwise dependency for the actual physical child, with the original
child shape and original absolute ordinals. -/
theorem walshTerminalSlab_child_agrees {a W : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) {s : Shape} (hone : s.level = 1)
    (axis : Fin (a+1)) (y z : Data s) (n : ℕ)
    (h : ∀ j, y (walshTerminalSlabRead (descend (a+1) W axis s) n j) =
      z (walshTerminalSlabRead (descend (a+1) W axis s) n j)) :
    run hw parent (descend (a+1) W axis s) y n =
      run hw parent (descend (a+1) W axis s) z n := by
  rw [run_base hw parent _ (Reached.descend_level_one hone axis)]
  exact congrFun (congrArg PhysicalWalshBase.transform (funext h)) _

/-- A sufficient footprint for one output; it is implicit rather than an
exponentially duplicated list of addresses. -/
def walshTerminalSlabDepends {a W : ℕ} (s : Shape) : List (Fin (a+1)) → ℕ → ℕ → Prop
  | [], n, m => m = n
  | axis :: rest, n, m => ∃ j : Fin 4, walshTerminalSlabDepends (W := W) s rest
    (walshTerminalSlabRead (descend (a+1) W axis s) n j) m

/-- A terminal conversion can retain the same output exactly by preserving all
original inputs in its traced footprint. Restricting merely to the requested
contiguous output interval does not ensure this hypothesis. -/
theorem walshTerminalSlab_axes_agree {a W : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) {s : Shape} (hone : s.level = 1)
    (axes : List (Fin (a+1))) (y z : Data s) (n : ℕ)
    (h : ∀ m, walshTerminalSlabDepends (W := W) s axes n m → y m = z m) :
    Reached.applyAxes hw parent s axes y n = Reached.applyAxes hw parent s axes z n := by
  induction axes generalizing n with
  | nil => exact h n rfl
  | cons axis rest ih =>
    change run hw parent (descend (a+1) W axis s) (Reached.applyAxes hw parent s rest y) n =
      run hw parent (descend (a+1) W axis s) (Reached.applyAxes hw parent s rest z) n
    apply walshTerminalSlab_child_agrees hw parent hone
    intro j
    exact ih _ (fun m hm => h m ⟨j, hm⟩)

/-- Even a singleton at a nonzero output ordinal omits a read of any terminal
child: choose a different digit from the original quartet. -/
theorem walshTerminalSlab_singleton_not_closed (c : Shape) (n : ℕ) :
    ∃ j : Fin 4, walshTerminalSlabRead c n j ≠ n := by
  have hp := c.suff_pos
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  simp only [walshTerminalSlabRead, Fin.val_zero, Nat.add_zero, Fin.val_one, Nat.add_mul,
    Nat.one_mul] at h0 h1
  omega

#print axioms walshTerminalSlab_child_agrees
#print axioms walshTerminalSlab_axes_agree
#print axioms walshTerminalSlab_singleton_not_closed
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
