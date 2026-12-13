/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPieceRouteTask
import OAI.Computability.IntegerMultiplication.Bits.Word
import OAI.Computability.IntegerMultiplication.Code.Dup

/-! A uniform routed row command. Unlike a command specialized to a fixed
padding fraction, it reads the padding word from the tape. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

open OAI.Computability.IntegerMultiplication.Bits

/-- Generate the zero spectator fraction by padding the two short constants
with the unary coefficient width carried on the tape. -/
def walshSpectatorWire (w : Tally) : HermiteFraction :=
  ((false, resize (w, [])), resize (w, [true]))

theorem walshSpectatorWire_easy : Easy walshSpectatorWire := by
  unfold walshSpectatorWire
  fun_prop

theorem walshSpectatorWire_eq (W : ℕ) :
    walshSpectatorWire (tally W) = walshSpectatorCoefficient W := by
  have zeros (n : ℕ) : phrase n 0 = List.replicate n false := by
    induction n with
    | zero => rfl
    | succ n ih => simp [phrase, ih, List.replicate_succ]
  have pad0 : ∀ n, sized n [] = phrase n 0 := by simp [sized_eq, zeros]
  have pad1 (n : ℕ) : sized n [true] = phrase n 1 := by
    cases n with
    | zero => rfl
    | succ n => simp [sized_eq, phrase, zeros, List.take_replicate]
  exact congrArg₂ (fun x y => ((false, x), y) : Word → Word → HermiteFraction) (pad0 W) (pad1 W)

abbrev WalshDynamicRouteInput := HermiteFraction × (Tally × List HermiteFraction)

def walshDynamicCoeffRow (p : WalshDynamicRouteInput) : List HermiteFraction :=
  walshCoeffRow p.1 p.2

theorem walshDynamicCoeffRow_poly : Poly walshDynamicCoeffRow := by
  have firstPart : Easy (fun p : WalshDynamicRouteInput => (cutLists p.2).1) :=
    Easy.snd.compose ((easy_cut (X := HermiteFraction) Easy.identity).compose Easy.fst)
  have residual : Easy (fun p : WalshDynamicRouteInput =>
      (cutLists (ruler p.2.2, p.2.1)).2) := by
    have pair : Easy (fun p : WalshDynamicRouteInput => (ruler p.2.2, p.2.1)) :=
      Easy.pair (Easy.ruler (Easy.snd.compose Easy.snd)) (Easy.snd.compose Easy.fst)
    exact pair.compose ((easy_cut (X := Unit) Easy.identity).compose Easy.snd)
  have replicate : Poly (fun p : HermiteFraction × Tally => fill p.1 p.2) :=
    Poly.push hermiteFractionZero () (Easy.fst (X := HermiteFraction) (Y := Unit)).poly
  have pad : Poly (fun p : WalshDynamicRouteInput =>
      fill p.1 (cutLists (ruler p.2.2, p.2.1)).2) :=
    (Easy.pair Easy.fst residual).poly.compose replicate
  exact (firstPart.poly.pair pad).compose (easy_append Easy.fst Easy.snd).poly

theorem walshDynamicCoeffRow_bounded :
    ∃ C e : ℕ,
      let budget (p : WalshDynamicRouteInput) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p)
        (fun p => send p) (fun p => send (p, walshDynamicCoeffRow p)) := by
  have h := (Easy.identity (X := WalshDynamicRouteInput)).poly.pair walshDynamicCoeffRow_poly
  obtain ⟨_, hd, task⟩ := h
  obtain ⟨e, C, charge⟩ := hd
  exact ⟨C, e, BoundedTask.of_time (task.mono charge)⟩

/-- Count the actual padding copies, including the one copy of the pad used
by the replication command. No power of the record count is charged. -/
def walshCoeffRowBudget (p : WalshDynamicRouteInput) : ℕ :=
  size p + (p.2.1.length - p.2.2.length + 1) * (size p.1 + 1)

/-- Build the row by a linear scan and output-sensitive replication. The
input bank is returned verbatim; the pad is read from the tape. -/
theorem walshDynamicCoeffRow_linear :
    BoundedTask walshCoeffRowBudget walshCoeffRowBudget
      (fun p => send p) (fun p => send (p.2.2, walshDynamicCoeffRow p)) := by
  let P := WalshDynamicRouteInput
  let left (p : P) := ((cutLists (ruler p.2.2, p.2.1)).2, p.1)
  let right (p : P) := ((cutLists p.2).1, p.2.2)
  let pad (p : P) := List.replicate (left p).1.length p.1
  let prep (p : P) := (left p, right p)
  have residual : Easy (fun p : P => (cutLists (ruler p.2.2, p.2.1)).2) := by
    have args : Easy (fun p : P => (ruler p.2.2, p.2.1)) := by fun_prop
    exact (easy_cut args).sndCompose
  have prefixTask : Easy (fun p : P => (cutLists p.2).1) :=
    (easy_cut Easy.snd).fstCompose
  have arrange : Easy prep :=
    (residual.pair Easy.fst).pair (prefixTask.pair (by fun_prop))
  have copyPad := (generate.on left).left (fun p => send (right p))
  have first := Task.compose arrange copyPad
  let finish (p : List HermiteFraction × (List HermiteFraction × List HermiteFraction)) :=
    (p.2.2, p.2.1 ++ p.1)
  have done : Easy finish := by unfold finish; fun_prop
  have finishEq (p : P) : finish (pad p, right p) = (p.2.2, walshDynamicCoeffRow p) := by
    unfold finish pad left right walshDynamicCoeffRow walshCoeffRow
    rw [fill_eq]
  obtain ⟨C, sz⟩ := first.sizeBound
  have run := first.compose ((done.on (fun p => (pad p, right p))).conform
    (fun _ => rfl) (fun _ => rfl) (fun p => congrArg send (finishEq p)))
  apply (BoundedTask.of_time run).bound (C+3) (C+4)
  all_goals
    intro p
    let w := size p + ((left p).1.length+1) * size p.1
    let v := size (pad p, right p)
    let B := walshCoeffRowBudget p
    have len : (left p).1.length = p.2.1.length - p.2.2.length := by
      simp [left, cutLists, ruler_length]
    have hw : w ≤ B := by
      dsimp only [w, B, walshCoeffRowBudget]
      rw [len, Nat.mul_add, Nat.mul_one]
      omega
    have hp : size p ≤ B := Nat.le_add_right _ _
    have hv : v ≤ size p + C*(B+1) := (sz p).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left C (Nat.succ_le_succ hw)) _)
    first
    | change w + v + 1 ≤ (C+3)*(B+1)
    | change size p + (w + v) + 1 ≤ (C+4)*(B+1)
    all_goals rw [Nat.add_mul C]; omega

/-- One uniform tape program works across widths, rather than choosing a new
program for every spectator word. -/
theorem walshDynamicCoeffRow_spec (k m : ℕ) (e : WalshPieceEndpoints k) :
    walshDynamicCoeffRow (walshPieceSpectator k, (tally m, walshPieceBank k e)) =
      List.ofFn (walshPieceRecordCoeff k e m) := walshCoeffRow_spec k e m

end AdaptiveTape

#print axioms AdaptiveTape.walshDynamicCoeffRow_poly
#print axioms AdaptiveTape.walshDynamicCoeffRow_bounded
#print axioms AdaptiveTape.walshDynamicCoeffRow_spec
#print axioms AdaptiveTape.walshDynamicCoeffRow_linear
#print axioms AdaptiveTape.walshSpectatorWire_easy
#print axioms AdaptiveTape.walshSpectatorWire_eq
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
