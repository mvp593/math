/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFlatAction

namespace AdaptiveTape.NativePairLoop

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open NativeTileSizes NativeTileStock AdaptiveTape.NativeTileClear

noncomputable section

/-- The tile bank's size is paid for by the initial state
`a.start = ((a.p, tileBank a.stock), _)`. -/
private theorem tileBank_size_le (a : Action) :
    size (tileBank a.stock) ≤ size a.wire + size a.start + 1 := by
  have h1 : size (a.p, tileBank a.stock) ≤ size a.start := by
    show size (a.p, tileBank a.stock) ≤
      size ((a.p, tileBank a.stock), zeros (tileBank a.stock).flatten.flatten)
    simp only [size_prod]
    omega
  have h2 : size (tileBank a.stock) ≤ size (a.p, tileBank a.stock) := by
    simp only [size_prod]
    omega
  have h3 : 1 ≤ size a.wire := size_pos _
  omega

/-- **Uniform minting, over all `a : Action`.** Both clocks are
`size a.wire + size a.start + 1`, from `send a.wire` (uniformly in `a`) to
`send a.input.val.2` (which is `send (a.fs, a.start)`).

Stage 1: `tileStock_bounded.on Action.stock`, first with right spectator
`send a.p` (on `(a.p, a.stock.val)`), then with right spectator
`send a.fs`, landing on `send (a.fs, (a.p, tileBank a.stock))`.
Stage 2: `init_easy` on `(a.p, tileBank a.stock)` under
`BoundedTask.of_time`, with right spectator `send a.fs`.
Compose and reprice by the uniform constant `10`. -/
theorem Action.mint_bounded :
    BoundedTask (fun a : Action => size a.wire + size a.start + 1)
      (fun a : Action => size a.wire + size a.start + 1)
      (fun a => send a.wire) (fun a => send a.input.val.2) := by
  have stB : BoundedTask
      (fun a : Action => size a.fs + (size a.p + size a.stock.val))
      (fun a : Action => (size a.stock.val + size a.p) + size a.fs)
      (fun a => send a.wire)
      (fun a => send (a.fs, (a.p, tileBank a.stock))) :=
    ((tileStock_bounded.on Action.stock).right
      (fun a => send a.p)).right (fun a => send a.fs)
  have stD : BoundedTask
      (fun a : Action => size a.fs + size (a.p, tileBank a.stock))
      (fun a : Action => size (a.fs, (a.p, tileBank a.stock)) +
        (size a.fs + size (a.p, tileBank a.stock)))
      (fun a => send (a.fs, (a.p, tileBank a.stock)))
      (fun a => send (a.fs, a.start)) :=
    BoundedTask.of_time
      ((init_easy.on (fun a : Action => (a.p, tileBank a.stock))).right
        (fun a => send a.fs))
  have hcomp := stB.compose stD
  refine (hcomp.bound 10 10 (fun a => ?_) (fun a => ?_)).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  all_goals
    have hb := tileBank_size_le ‹Action›
    simp only [Action.wire, Action.start, size_prod] at hb ⊢
    omega

#print axioms Action.mint_bounded

end

end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
