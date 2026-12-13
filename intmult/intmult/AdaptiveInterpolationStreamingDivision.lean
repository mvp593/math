/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSignedReconstruct

/-! A binary division transition that pushes a quotient bit without scanning
the already emitted quotient. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

open private shortDivisionWordStep_easy from AdaptiveSignedReconstruct

private theorem regroupLeft {I : Type*} (x y z : I → Tree) :
    Task (fun i => (x i).count) (fun i => .fork (x i) (.fork (y i) (z i)))
      (fun i => .fork (.fork (x i) (y i)) (z i)) := by
  refine ⟨splitRoot 0 (fun _ => .pass)
    ((move 0 1 2).join (splitRoot 0 (fun _ => .pass)
      ((move 1 0 2).join ((pack 0).join (pack 0))))), 100, fun i env r => ?_⟩
  have out := fits_move (i := 0) (j := 1) (u := 2) (by decide) (by decide)
    (x i) env (pile 0 (.fork (y i) (z i)) r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at out
  have back := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide)
    (x i) env (pile 0 (y i) (pile 0 (z i) r))
  rw [pile_comm 1 _ _ 0 _ (by decide), pile_comm 1 _ r 0 _ (by decide)] at back
  have first := fits_pack (x i) (y i) (pile 0 (z i) r) 0 env
  have second := fits_pack (.fork (x i) (y i)) (z i) r 0 env
  exact (fits_pair (out.join (fits_pair (back.join (first.join second))))).mono (by
    beta_reduce
    omega)

private theorem regroupRight {I : Type*} (x y z : I → Tree) :
    Task (fun i => (x i).count) (fun i => .fork (.fork (x i) (y i)) (z i))
      (fun i => .fork (x i) (.fork (y i) (z i))) := by
  refine ⟨splitRoot 0 (fun _ => .pass) (splitRoot 0 (fun _ => .pass)
    ((move 0 1 2).join ((pack 0).join ((move 1 0 2).join (pack 0))))),
    100, fun i env r => ?_⟩
  have out := fits_move (i := 0) (j := 1) (u := 2) (by decide) (by decide)
    (x i) env (pile 0 (y i) (pile 0 (z i) r))
  rw [pile_comm 1 _ _ 0 _ (by decide), pile_comm 1 _ r 0 _ (by decide)] at out
  have first := fits_pack (y i) (z i) (pile 1 (x i) r) 0 env
  have back := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide)
    (x i) env (pile 0 (.fork (y i) (z i)) r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at back
  have second := fits_pack (x i) (.fork (y i) (z i)) r 0 env
  exact (fits_pair (fits_pair (out.join (first.join (back.join second))))).mono (by
    beta_reduce
    omega)

abbrev StreamingDivisionState := (Word × Word) × Word

def streamingDivisionStep (bit : Bool) (state : StreamingDivisionState) :
    StreamingDivisionState :=
  let result := shortDivisionWordStep bit state.1
  (result.2,result.1 :: state.2)

/-- Time depends on the short registers. Space includes the quotient already
on tape, which stays parked while the next quotient bit is computed. -/
theorem streamingDivisionStep_bounded :
    let t (p : Bool × StreamingDivisionState) :=
      1 + (size (p.1,p.2.1) + size (streamingDivisionStep p.1 p.2).1)
    BoundedTask t (fun p => size p + t p) send
      (fun p => send (streamingDivisionStep p.1 p.2)) := by
  let I := Bool × StreamingDivisionState
  let J := Bool × (Word × Word)
  let result (p : J) := Prod.swap (shortDivisionWordStep p.1 p.2)
  have compute : Easy result := shortDivisionWordStep_easy.compose Easy.exchange
  let short (p : I) : J := (p.1,p.2.1)
  let q (p : I) := send p.2.2
  have before := regroupLeft (fun p : I => send p.1) (fun p => send p.2.1) q
  have step := (compute.on short).left q
  have after := regroupRight (fun p : I => send (result (short p)).1)
    (fun p => send (result (short p)).2) q
  have whole := before.compose (step.compose after)
  apply BoundedTask.of_time
  exact whole.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

#print axioms streamingDivisionStep_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
