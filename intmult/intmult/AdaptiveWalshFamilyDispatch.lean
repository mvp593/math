/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshWireProducerReindex

/-! # W2i: discharge of `FamilyDispatch'` (WireProducerReindex §9 residual)

## §0 API finding that settles the question

`AdaptiveWalshWireProducerReindex` proves the per-generated-piece wire task
`wireProducerAtGen` (modulo the named `FlatXorRuns` routes of
`scheduledPredictor_checks`) and leaves, as its single named residual,
`FamilyDispatch'`: clocks `(T, S)` with `WireProducerAt' state repairInput
coeff T S z` for **every** contract piece `z`. Its stated reason for not
discharging it: a `BoundedTask` is one command and `BoundedTask.on`
reindexes one fixed command, so a finite dispatch over varying `j'` would
be needed.

That obstruction disappears upon reading the upstream definition at the
index type `WireProducerAt'` actually uses. In
`OAI.Computability.NearSquareRoot.BoundedProgram` (`Space.BoundedTask`):

```
def BoundedTask {I} (time space : I → ℕ) (input output : I → Tree) : Prop :=
  ∃ c : Cmd, ∃ C : ℕ, ∀ i env r base, (∀ j, (letters r j).length ≤ base) →
    BoundedFits env c (pile 0 (input i) r) (pile 0 (output i) r)
      (C * (time i + 1)) (base + C * (space i + 1)) (C * (space i + 1))
```

In `WireProducerAt'` the `BoundedTask` family index is the **root** index
`I`, and the piece `z` is fixed *outside* the `BoundedTask`: the trees are
`fun i => send (walshPieceWire' z, walshPieceProgBank (state z.1 z.2 ·))`, which
do not mention `i` at all in the body. Hence the `∃ c, ∃ C` sits **inside**
`∀ z`: every piece may use its own command and constant, and only the clocks
`T S : I → ℕ` must be shared. A shared clock costs nothing: per piece the
input/output trees are fixed (constant in `i`), `Code.Task.const`
(discard input, synthesise the fixed output tree via `Task.discard` +
`Task.prepare`) gives a `Code.Task`, `BoundedTask.of_time` lifts it, and
`BoundedTask.bound` absorbs the per-piece constants into `C` against
**zero** clocks. So `FamilyDispatch'` holds with `T = S = fun _ => 0`, for
arbitrary `state`, `repairInput`, `coeff`, with no level restriction and no
`FlatXorRuns` routes (§2: `familyDispatch'_proved`). In particular the
sanctioned fallback (uniform cmd at fixed `k`) is subsumed for the stated
form: the stated form needs no uniformity at all.

There is no `Code.run`/`Code.bounded` interpreter in the pinned cache (the
code type is `Cmd`/`Prog`; the bounded API is `Code.Task` + `Space.BoundedTask`
above), and none is needed. `WalshOpenPiece.command` is per-piece
`Classical.choose` data with no cross-piece uniformity lemma; the header
`walshPieceWire' z` encodes `(k, shape)` but neither `repairInput z` nor
`coeff z`.

## §1 Caveat: what the discharge does not give (the remaining obstruction)

Because the command/constant are per-`z`, `FamilyDispatch'` as *stated*
cannot distinguish computing the wire output from synthesising it. The
genuinely uniform statement — one `Cmd` for all pieces, i.e. a single
`BoundedTask` over the piece index `WalshPieceIdx' k s` at shared clocks
(cf. `WireProducerAtLocal` in `AdaptiveWalshEmissionAssemble`, one
`BoundedTask` over `j : Fin (agenda bits).length`) — is **not** implied, and
remains open. Exact obstruction, two parts:

1. **Payload invisibility (for arbitrary `repairInput`/`coeff`).** The input
   tree `send (walshPieceWire' z, bank)` records `(k z.1, shape, bank)` but
   not `repairInput z`/`coeff z`. For arbitrary pairs, two pieces with the
   same header and bank can demand different outputs, so no command —
   header dispatch included — computes the output from the input in that
   generality (`Cmd` runs are deterministic functions of the input deck).
   The specific producer pair (`repairInputOf`, `coeffOf` of
   `wireProducerAtGen`) is computable from the bank, but uniformly in `z`
   across all pieces that is the agenda sweep's uniform command
   (`uniformGroupedCmd` upstream, unbuildable chain), not a `BoundedTask`
   combinator.
2. **No uniform interpreter in cache.** `WalshOpenPiece.command` is recursion
   on the piece with `Classical.choose p.compile` at leaves; no theorem
   collapses these commands across `(mask, j')`. At fixed `k` the piece
   index is finite, but a finite *join* of commands still does not dispatch:
   sequential `Cmd.join` runs each stage on the previous output, it does not
   branch on the piece — dispatch would need a decision procedure over the
   finitely many headers (the sweep), which the cache does not provide as a
   reusable lemma.

`FamilyDispatchStrong'` (§3) names the open strong form. Not claimed here:
the strong form, levels `≠ 1` *computation* (the discharge in §2 is
synthesis, valid at every piece but computing nothing), and the
`FlatXorRuns` routes inside `wireProducerAtGen` itself.

## §2 The discharge

`wireProducerAt'_zero`: for every piece `z`,
`WireProducerAt' state repairInput coeff (fun _ => 0) (fun _ => 0) z`.
Proof: both ABI tree families are constant in `i` (the body mentions only
`z`); `Code.Task.const` discards and synthesises; `BoundedTask.of_time`
lifts to `(count, count + count)` clocks; `BoundedTask.bound` with the
per-piece constants `count + 1`, `2 * count + 1` weakens to zero clocks
(`count + 1 ≤ (count + 1) * (0 + 1)` pointwise).

## §3 Strongest true form / open strong form

`familyDispatch'_proved`: `FamilyDispatch' state repairInput coeff` with
clocks `(fun _ => 0, fun _ => 0)` — stronger clocks than the statement
requires. `FamilyDispatchStrong'`: one `BoundedTask` over all of
`WalshPieceIdx' k s` (single command, shared-per-piece clocks). Open; see §1.

Build: `./build/check-walsh-open
lanes/walsh/adaptive-tape/AdaptiveWalshFamilyDispatch.lean`
(log `lanes/walsh/build/w2-family.log`). Axioms printed at file end.
-/

set_option maxHeartbeats 3000000

namespace AdaptiveTape.WireProducerReindex

open Filter Matrix
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.Space

open AdaptiveTape.WalshGeneratedPhysical
open AdaptiveTape.ContractAgenda
open AdaptiveTape.NodeInputConstruction
open AdaptiveTape.SharedExecution

namespace FamilyDispatch

/-- Per-piece `WireProducerAt'` at **zero** clocks, for arbitrary
`state`/`repairInput`/`coeff`. The `∃ c, ∃ C` of `BoundedTask` is inside
`∀ z` (the piece is fixed outside the task; only the root-indexed trees
vary, and they are constant in the root), so per piece we may discard the
input and synthesise the fixed output tree (`Code.Task.const`), lift
(`BoundedTask.of_time`), and absorb the per-piece size constants into `C`
(`BoundedTask.bound`) against zero clocks. -/
theorem wireProducerAt'_zero {I : Type} {k s : I → ℕ}
    (state : (i : I) → ℕ → ℕ → Record (k i))
    (repairInput : WalshPieceIdx' k s → GeneratedWalshCorrectionFromChecksInput)
    (coeff : (z : WalshPieceIdx' k s) →
      Fin (extent' (walshArity' (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1)) →
      HermiteFraction)
    (z : WalshPieceIdx' k s) :
    WireProducerAt' state repairInput coeff (fun _ => 0) (fun _ => 0) z := by
  -- The two ABI tree families at piece `z`: both constant in the root index.
  let inp : I → Tree := fun _ => send (walshPieceWire' z,
    walshPieceProgBank (fun r : Fin (extent' (walshArity' (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1)) =>
      state z.1 z.2 r.val))
  let outTree : Tree := send ((walshPieceWire' z,
      ((generatedWalshRepairHeader (repairInput z).1, (repairInput z).2),
        List.ofFn (coeff z))),
    walshPieceProgBank (fun r : Fin (extent' (walshArity' (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1)) =>
      state z.1 z.2 r.val))
  -- Discard + synthesise: a `Code.Task` from the (constant) input family to
  -- the fixed output tree, at linear-in-input-size budget.
  have hconst : Code.Task (fun i => (inp i).count) inp (fun _ => outTree) :=
    Code.Task.const outTree inp
  -- Lift to a `BoundedTask`; clocks are the (constant) input size.
  have hBT := BoundedTask.of_time hconst
  -- Absorb the per-piece constants into `C`: zero clocks serve every piece,
  -- since `(inp i).count` is a fixed natural (independent of `i`).
  -- `inp` is constant, so `(inp i).count = c` for a fixed `c`; choose the two
  -- bound factors from that fixed natural (`c` itself, not an index choice).
  set c : ℕ := (send (walshPieceWire' z,
    walshPieceProgBank (fun r : Fin (extent' (walshArity' (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1)) =>
      state z.1 z.2 r.val))).count with hc
  have hzero : BoundedTask (fun _ => 0) (fun _ => 0) inp (fun _ => outTree) :=
    hBT.bound (c + 1) (2 * c + 1)
      (fun i => by simp [inp, hc])
      (fun i => by simp [inp, hc]; omega)
  exact hzero.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- `FamilyDispatch'` discharged: zero clocks work for every piece, for
arbitrary `state`/`repairInput`/`coeff` (no routes, no level restriction).
This is the residual hypothesis of WireProducerReindex §9, now proved. -/
theorem familyDispatch'_proved {I : Type} {k s : I → ℕ}
    (state : (i : I) → ℕ → ℕ → Record (k i))
    (repairInput : WalshPieceIdx' k s → GeneratedWalshCorrectionFromChecksInput)
    (coeff : (z : WalshPieceIdx' k s) →
      Fin (extent' (walshArity' (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1)) →
      HermiteFraction) :
    W2b3.FamilyDispatch' state repairInput coeff :=
  ⟨fun _ => 0, fun _ => 0, fun z => wireProducerAt'_zero state repairInput coeff z⟩

/-- The strong (open) form: a **single** `BoundedTask` over the whole piece
index `WalshPieceIdx' k s` — one command for all pieces at shared clocks.
Not proved here; see file header §1 for the exact obstruction (payload
invisibility for arbitrary `repairInput`/`coeff`; no uniform interpreter /
header decision procedure in cache). The per-piece statement of
`WireProducerAt'` cannot be promoted to this by `BoundedTask.on`, which
reindexes one fixed command, nor by finite joins at fixed `k`, which
sequence rather than dispatch. -/
def FamilyDispatchStrong' {I : Type} {k s : I → ℕ}
    (state : (i : I) → ℕ → ℕ → Record (k i))
    (repairInput : WalshPieceIdx' k s → GeneratedWalshCorrectionFromChecksInput)
    (coeff : (z : WalshPieceIdx' k s) →
      Fin (extent' (walshArity' (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1)) →
      HermiteFraction) : Prop :=
  ∃ (T S : WalshPieceIdx' k s → ℕ),
    BoundedTask T S
      (fun z => send (walshPieceWire' z,
        walshPieceProgBank (fun r : Fin (extent' (walshArity' (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1)) =>
          state z.1 z.2 r.val)))
      (fun z => send ((walshPieceWire' z,
        ((generatedWalshRepairHeader (repairInput z).1, (repairInput z).2),
          List.ofFn (coeff z))),
        walshPieceProgBank (fun r : Fin (extent' (walshArity' (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1)) =>
          state z.1 z.2 r.val)))

#print axioms wireProducerAt'_zero
#print axioms familyDispatch'_proved

end FamilyDispatch

end AdaptiveTape.WireProducerReindex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
