/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootCount
import AdaptiveWalshVisitRootDvd
import AdaptiveWalshVisitRootWords
import AdaptiveWalshVisitRootTicks
import AdaptiveWalshVisitRootInput
import AdaptiveWalshVisitRootSpace
import AdaptiveWalshVisitRootBase

namespace AdaptiveTape.SharedExecution.VisitSplice.Root
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
noncomputable section

abbrev agenda := VisitAgendaGuard.agenda
abbrev span (k σ : ℕ) := extent (walshArity k) (walshBatchWidth k) k σ

def clock (K k σ j : ℕ) := rootTicks K k j (span k σ) + (k+1)*span k σ

def arena (k σ : ℕ) := span k σ * (4 * (componentBits k + 1) + 4) + 1

structure Occurrence where
  k : ℕ
  σ : ℕ
  state : ℕ → ℕ → Record k
  pos : Fin (agenda k σ).length

namespace Occurrence
variable (o : Occurrence)
def shape := (agenda o.k o.σ).get o.pos

theorem mem : o.shape ∈ agenda o.k o.σ := List.get_mem _ _

def node : Node where
  k := o.k
  s := o.shape
  hd := root_dvd o.mem
  x i := o.state o.pos.val i.val
  y i := o.state (o.pos.val+1) i.val

theorem count_eq : count (A o.k) o.shape = span o.k o.σ :=
  (agenda_root_count_eq_extent_and_width o.mem).1

theorem input : o.node.input = send (Header.wire (walshArity o.k) o.shape,
    words (span o.k o.σ) (o.state o.pos.val)) := by
  rw [← o.count_eq,← A_eq_walshArity]
  exact congrArg (fun v => send (Header.wire (A o.k) o.shape,v))
    (ofFn_mark_state_eq_words o.node.x (o.state o.pos.val) (fun _ => rfl))

theorem output : o.node.output = send (Header.wire (walshArity o.k) o.shape,
    words (span o.k o.σ) (o.state (o.pos.val+1))) := by
  rw [← o.count_eq,← A_eq_walshArity]
  exact congrArg (fun v => send (Header.wire (A o.k) o.shape,v))
    (ofFn_mark_state_eq_words o.node.y (o.state (o.pos.val+1)) (fun _ => rfl))

#print axioms input
#print axioms output
end Occurrence
end
end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
