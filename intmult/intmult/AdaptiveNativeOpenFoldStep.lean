/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartMap
import OAI.Computability.IntegerMultiplication.Code.FoldLeft

namespace AdaptiveTape.NativeAstraChart.OpenFold
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space
open InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 850000

def body (p : Cmd) := Task.sweepBody (Binder.lift 0 p)

/-- Move only the current instruction. The accumulator remains on stack zero;
all unconsumed instructions stay on stack one during the open callback. -/
theorem step {env : Env} {r : Deck} {ticket tail x y z : Tree} {base cap dep H K M : ℕ}
    {p : Cmd} (hr : DeckCap base r)
    (hc : base + 43*ticket.count + tail.count + x.count + 1 ≤ cap)
    (hd : 42*ticket.count + 2 ≤ dep)
    (h : BoundedFits (body p :: env) (Binder.lift 0 p)
      (pile 0 (.fork ticket x) (pile 1 tail r)) (pile 0 y (pile 1 tail r)) H cap M)
    (hm : M+1 ≤ dep)
    (g : BoundedFits (body p :: env) (body p) (pile 1 tail (pile 0 y r))
      (pile 0 z r) K cap dep) :
    BoundedFits (body p :: env) (body p) (pile 1 (.fork ticket tail) (pile 0 x r))
      (pile 0 z r) (H + K + 42*ticket.count + 12) cap dep := by
  have hi : DeckCap cap (pile 1 (.fork ticket tail) (pile 0 x r)) :=
    ((hr.pile _ _).pile _ _).mono (by change base + x.count + (ticket.count + tail.count + 1) ≤ _; omega)
  have hp : DeckCap cap (pile 0 (.fork ticket x) (pile 1 tail r)) :=
    ((hr.pile _ _).pile _ _).mono (by change base + tail.count + (ticket.count + x.count + 1) ≤ _; omega)
  have f : BoundedFits (body p :: env) (move 1 0 2)
      (pile 1 ticket (pile 0 x (pile 1 tail r))) (pile 0 ticket (pile 0 x (pile 1 tail r)))
      (42*ticket.count) cap (42*ticket.count) := by
    apply BoundedFits.of_fits (fits_move (by decide) (by decide) _ _ _) _ le_rfl
    intro i; exact (Nat.add_le_add_right ((((hr.pile 1 tail).pile 0 x).pile 1 ticket) i) _).trans (by omega)
  have gt := g.again0
  rw [pile_comm 1 tail r 0 y (by decide)] at gt
  have w := (BoundedFits.pack ticket x _ 0 _ (depth := 0) hp).join (h.join gt hm) (by omega)
  have full := f.join w (by omega)
  rw [← pile_comm 1 tail r 0 x (by decide)] at full
  exact (BoundedFits.pair (c := fun _ => .pass) full hi (by omega)).mono (by omega) le_rfl le_rfl

/-- The outer pair is split just once, moving the schedule but not the state. -/
def command (p : Cmd) := splitRoot 0 (fun _ => .pass) ((move 0 1 2).join (.tie (body p)))

theorem wrap {env : Env} {r : Deck} {l x z : Tree} {base cap dep H : ℕ}
    {p : Cmd} (hr : DeckCap base r) (hc : base + 43*l.count + x.count + 1 ≤ cap)
    (hd : 42*l.count + 1 ≤ dep)
    (g : BoundedFits (body p :: env) (body p) (pile 1 l (pile 0 x r))
      (pile 0 z r) H cap dep) :
    BoundedFits env (command p) (pile 0 (.fork l x) r) (pile 0 z r)
      (H + 42*l.count + 7) cap dep := by
  have hi : DeckCap cap (pile 0 (.fork l x) r) :=
    (hr.pile _ _).mono (by change base + (l.count + x.count + 1) ≤ _; omega)
  have f : BoundedFits env (move 0 1 2) (pile 0 l (pile 0 x r)) (pile 1 l (pile 0 x r))
      (42*l.count) cap (42*l.count) := by
    apply BoundedFits.of_fits (fits_move (by decide) (by decide) _ _ _) _ le_rfl
    intro i; exact (Nat.add_le_add_right (((hr.pile 0 x).pile 0 l) i) _).trans (by omega)
  exact (BoundedFits.pair (c := fun _ => .pass) (f.join g.tie hd) hi (by omega)).mono
    (by omega) le_rfl le_rfl

#print axioms step
#print axioms wrap
end
end AdaptiveTape.NativeAstraChart.OpenFold
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
