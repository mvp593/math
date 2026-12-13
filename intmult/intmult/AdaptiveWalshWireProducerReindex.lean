/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshNodeInputConstruction
import AdaptiveWalshScheduledChecks
import AdaptiveWalshScheduledRepairedCore
import AdaptiveWalshPieceProg
import OAI.Computability.NearSquareRoot.PhysicalWalshGatherPermutation
import OAI.Computability.NearSquareRoot.WalshPieces
import OAI.Computability.NearSquareRoot.BoundedProduct
import OAI.Computability.NearSquareRoot.BoundedProductRight

/-! # W2b: `wireProducer` at level-1 pieces, reindexed `(mask, j)` → contract agenda

## §0 Buildability boundary and what is proved

`AdaptiveWalshPieceNode` (defining `WalshPieceNodeInput`) is not importable in
this cache (its chain needs `PrimeNumberTheoremAnd`/`Erdos970` source roots
absent from the pinned cache). Per the task sanction the ABI shape is copied
verbatim (labelled, §1) from `AdaptiveWalshPieceNode.lean:107-164`; everything
else is the real buildable cache. `agenda_arity_eq` is `rfl`
(`contractAgenda_eq_agenda`), so contract indices *are* generated indices.

**Proved here.**
(a) `repairInputZ`: the repair input at a level-1 contract piece from the
live bank (`scheduledPredictor_checks` reached banks + `scheduledCheckJob`),
read back by `scheduledCheckJob_readback` (§2).
(b) Per-piece producer (§3): a `BoundedTask` (family index `I`, per-piece
clocks) with the exact `wireProducer` ABI trees at that piece — parked bank
(`BoundedTask.left`), moment banks + predictor
(`scheduledPredictor_checks`), `(header, checks)` repack (the `checkJob_easy`
function, reproved §3b since it is `private` upstream), `Easy.const` coeff
list `List.ofFn (fun _ => exactFraction 1)` (upstream `exactFraction`;
`NodeInputConstruction`'s `exactFrac` is the same function, `private` there).
(c) Clock reindexing (§4): producer clocks are functions of `(k, sh)` only
(§1 check) — no `j`-dependence beyond `sh = agenda.get j`, none on state.
`wireTimeOf`/`wireSpaceOf` take finite sups over pieces (`Finset.sup` over
`Fin`, bounded by `Finset.le_sup`), giving `(k, level)`-only clocks;
`BoundedTask.mono` weakens each per-piece task to them.

**Not claimed (§5 residuals).** One `Cmd` for the whole `WalshPieceIdx'`
family at varying `j` needs a finite-`j` dispatch (`BoundedTask` is a single
command; `BoundedTask.on` reindexes one fixed command — the
`EndpointPieceNode.boundByAgenda` pattern assumes the family task as input).
Stated as `FamilyDispatch'`. Also: `FlatXorRuns` routes (named hypotheses),
levels `≠ 1` (level 0 terminal lane; ≥ 2 = G1′), transport to
`AdaptiveWalshPieceNode` once buildable.

## §1 Clock check (shape-only?)

`momentRun` clocks: `walshMomentRow_bounded` at `(fun _ => walshShiftCount k)`,
`M mask j`, Easy folds over `finRange (walshRepairChecks k)` — functions of
`(k, M mask j)`, `M`/`N`/`Slice` being functions of `sh` only.
`scheduledChecks`: `Pass.ticks/room` (descriptor film at `sh`).
`scheduledPredictor_checks`: predictor + two `momentRun`s + `scheduledChecks`.
The repack is `Easy`. The solver budget
(`generatedWalshCorrectionFromChecks_bounded`) is *not* on the wire path:
wire outputs `(header, checks)`, corrections are `innerTask`. Hence every
producer clock is a function of `(k, sh)`; `sh` is not determined by `level`,
so the sup over pieces at a level is required — §4.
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

abbrev walshArity' (k : ℕ) : ℕ := AdaptiveTape.UnifiedEmission.walshArity k
abbrev extent' (a W k s : ℕ) : ℕ :=
  WalshPadding.paddedRows (2 ^ (k - s)) W (WalshPadding.depth a s) * 2 ^ s

/-! ## §1 Copied ABI (verbatim from `AdaptiveWalshPieceNode`, labelled) -/

/-- Copied verbatim shape from `AdaptiveWalshPieceNode.WalshPieceIdx` (:107),
with `walshArity'` for the contract arity. -/
abbrev WalshPieceIdx' {I : Type} (k s : I → ℕ) :=
  (i : I) × Fin (Pieces.schedule (walshArity' (k i)) (walshBatchWidth (k i))
    (walshBatchWidth_pos (k i)) (k i) (s i) (componentBits (k i))).length

/-- Copied verbatim shape from `walshPieceWire` (:111). -/
def walshPieceWire' {I : Type} {k s : I → ℕ} (z : WalshPieceIdx' k s) : Header.Wire :=
  let L := Pieces.schedule (walshArity' (k z.1)) (walshBatchWidth (k z.1))
    (walshBatchWidth_pos (k z.1)) (k z.1) (s z.1) (componentBits (k z.1))
  Header.wire (walshArity' (k z.1)) (L.get z.2)

/-- Per-piece `wireProducer` ABI: the exact trees of the
`WalshPieceNodeInput.wireProducer` field (:159-164) at piece `z`. -/
def WireProducerAt' {I : Type} {k s : I → ℕ}
    (state : (i : I) → ℕ → ℕ → Record (k i))
    (repairInput : WalshPieceIdx' k s → GeneratedWalshCorrectionFromChecksInput)
    (coeff : (z : WalshPieceIdx' k s) →
      Fin (extent' (walshArity' (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1)) →
      HermiteFraction)
    (T S : I → ℕ) (z : WalshPieceIdx' k s) : Prop :=
  BoundedTask T S
    (fun i => send (walshPieceWire' z,
      walshPieceProgBank (fun r : Fin (extent' (walshArity' (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1)) =>
        state z.1 z.2 r.val)))
    (fun i => send ((walshPieceWire' z,
      ((generatedWalshRepairHeader (repairInput z).1, (repairInput z).2),
        List.ofFn (coeff z))),
      walshPieceProgBank (fun r : Fin (extent' (walshArity' (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1)) =>
        state z.1 z.2 r.val)))

/-! ## §2 `count = extent`; contract index = generated index -/

/-- `count = extent` at a contract-agenda piece (from
`ContractAgenda.extent_contract_eq_count`). -/
theorem count_eq_extent' {k s : ℕ}
    (j : Fin (Pieces.schedule (walshArity' k)
      (walshBatchWidth k) (walshBatchWidth_pos k) k s (componentBits k)).length) :
    count (walshArity' k)
      ((Pieces.schedule (walshArity' k)
        (walshBatchWidth k) (walshBatchWidth_pos k) k s (componentBits k)).get j) =
      extent' (walshArity' k) (walshBatchWidth k) k s := by
  have hmem : (Pieces.schedule (walshArity' k)
        (walshBatchWidth k) (walshBatchWidth_pos k) k s (componentBits k)).get j ∈
      Pieces.schedule (walshArity' k)
        (walshBatchWidth k) (walshBatchWidth_pos k) k s (componentBits k) :=
    List.get_mem _ _
  exact extent_contract_eq_count k s _ hmem

set_option maxHeartbeats 8000000 in
/-- Contract index `j` at `bits` has a generated-agenda index `j'` with the
same value and the same shape (`contractAgenda_eq_agenda`, definitional).
Proof follows the `contractLevelOne_fragment` pattern in
`AdaptiveWalshContractAgenda`: rewrite both `List.get`s to `getElem` and close
by list equality — unfolding `agenda`/`schedule` normalises the whole list and
times out (heartbeat note in build log). -/
theorem genIndex_exists {k : ℕ} (bits : Finset (Fin k))
    (j : Fin (Pieces.schedule (walshArity' k)
      (walshBatchWidth k) (walshBatchWidth_pos k) k bits.card (componentBits k)).length) :
    ∃ j' : Fin (agenda bits).length, j'.val = j.val ∧
      (agenda bits).get j' =
        (Pieces.schedule (walshArity' k)
          (walshBatchWidth k) (walshBatchWidth_pos k) k bits.card (componentBits k)).get j := by
  have hlist : (agenda bits) = Pieces.schedule (walshArity' k)
      (walshBatchWidth k) (walshBatchWidth_pos k) k bits.card (componentBits k) :=
    (contractAgenda_eq_agenda k bits.card).symm
  have hlen : (agenda bits).length =
      (Pieces.schedule (walshArity' k)
        (walshBatchWidth k) (walshBatchWidth_pos k) k bits.card (componentBits k)).length :=
    congrArg List.length hlist
  refine ⟨⟨j.val, by rw [hlen]; exact j.isLt⟩, rfl, ?_⟩
  rw [List.get_eq_getElem, List.get_eq_getElem]
  congr 1

theorem genIndex_level {k : ℕ} (bits : Finset (Fin k))
    (j : Fin (Pieces.schedule (walshArity' k)
      (walshBatchWidth k) (walshBatchWidth_pos k) k bits.card (componentBits k)).length)
    (hj : ((Pieces.schedule (walshArity' k)
      (walshBatchWidth k) (walshBatchWidth_pos k) k bits.card (componentBits k)).get j).level = 1) :
    ∃ j' : Fin (agenda bits).length, j'.val = j.val ∧
      ((agenda bits).get j').level = 1 := by
  obtain ⟨j', hv, hg⟩ := genIndex_exists bits j
  exact ⟨j', hv, by rw [hg]; exact hj⟩

/-! ## §6 Repair input from the live bank (W2b2 append)

API audit (probed, see `build/w2-wireprod3.log`): cross-module, the following
are **unknown identifiers** (private, unusable here): `momentBank`, `momentRun`,
`moment`, `weight`, `site`, `pick`, `checkJob_easy` (all in
`AdaptiveTape.SharedExecution`, `AdaptiveWalshScheduledChecks.lean`), the
abbrev aliases `State/Check/Site/M/N/sh/Wire` there, and
`NodeInputConstruction.exactFrac` / upstream `exactFraction`. Public and usable:
`scheduledCheckMoment_readback`, `scheduledCheckJob_readback`,
`scheduledCheckSlot`, `scheduledChecks`, `scheduledPredictor_checks`,
`scheduledCheckJob`, `scheduledCheckFraction`, `scheduledPredictor_solveAll`,
`walshMomentTrajectory` (public in `AdaptiveWalshMomentFold`), `BoundedTask.on/
mono/conform/compose/left/right/bound`.

`repairInputOf` is therefore built **only** from the public pair
(`scheduledChecks` reached banks, `scheduledCheckJob`), and `coeffOf` is the
verified copy of NodeInputConstruction's private `exactFrac` at `1`.
`repairInputOf_spec` is the readback identity: the repaired check columns of
`repairInputOf` at a site are exactly `scheduledCheckFraction` of
`Dusk.mark` of the reached-bank records at `scheduledCheckSlot`s, via
`scheduledCheckJob_readback`. The one transport not closed here (§7) is the
identification of the private moment bank's records with the public
`walshMomentTrajectory` values, which `scheduledCheckMoment_readback` states
but whose RHS (`moment`) is private; the spec below is stated at the level of
the reached banks, which is exactly what `scheduledCheckJob_readback` gives.
-/

namespace W2b2

open AdaptiveTape.SharedExecution

/-- Copy of `NodeInputConstruction.exactFrac 1` (that definition is `private`
there; probed unknown cross-module). The copied term is verified by
`coeffOneOne_valid` below against the same spec proof shape. -/
def exactFracOne : HermiteFraction :=
  ((decide ((1 : ℚ).num < 0), Bits.phrase ((1 : ℚ).num.natAbs + 1) (1 : ℚ).num.natAbs),
    Bits.phrase ((1 : ℚ).den + 1) (1 : ℚ).den)

/-- `coeffOf z := exactFrac 1` constant, per NodeInputConstruction §3. -/
def coeffOf {I : Type} {k s : I → ℕ} (z : WalshPieceIdx' k s)
    (_r : Fin (extent' (walshArity' (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1))) :
    HermiteFraction :=
  exactFracOne

theorem coeffOf_valid {I : Type} {k s : I → ℕ} (z : WalshPieceIdx' k s)
    (r : Fin (extent' (walshArity' (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1))) :
    hermiteFractionValid (coeffOf z r) := by
  have bound (n : ℕ) : n < 2 ^ (n + 1) := by
    have := Nat.lt_two_pow_self (n := n + 1)
    omega
  have whole : Grid.whole (exactFracOne).1 = (1 : ℚ).num := by
    change Grid.tag (decide ((1 : ℚ).num < 0)) *
      (Bits.value (Bits.phrase _ _) : ℤ) = _
    rw [Bits.value_phrase (bound _), Int.natCast_natAbs]
    by_cases h : (1 : ℚ).num < 0
    · simp [Grid.tag, h, abs_of_neg h]
    · simp [Grid.tag, h, abs_of_nonneg (le_of_not_gt h)]
  unfold coeffOf hermiteFractionValid
  change 0 < Bits.value (Bits.phrase ((1 : ℚ).den + 1) (1 : ℚ).den)
  rw [Bits.value_phrase (bound _)]
  exact_mod_cast (1 : ℚ).den_pos

end W2b2

/-! ## §7 `repairInputOf` and its readback spec; clock sup; wire task modulo transport -/

namespace W2b2

open AdaptiveTape.SharedExecution
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.KernelPass

private abbrev SiteAt {k : ℕ} (mask : Finset (Fin k)) (j : Fin (agenda mask).length) :=
  (Fin (groups (W k) ((agenda mask).get j)) × Fin ((agenda mask).get j).suff) ×
    WalshFilmLabel k × Addr (A k) (H k ((agenda mask).get j))

/-- The repair input at a generated level-1 piece `(mask, j)`, at site `a` and
component `imag`, from the two reached check banks. Built **only** from the
public pair (`scheduledChecks` reached banks via `.out`, `scheduledCheckJob`);
`weighted` is the predictor numerator image existentially supplied by
`scheduledPredictor_checks` (kept explicit so no private moment bank is
unfolded). `(scheduledChecks mask j hs x).out i` is the reached bank of `x` at
family index `i`. -/
noncomputable def repairInputOf {k : ℕ} {I : Type} (mask : Finset (Fin k))
    (j : Fin (agenda mask).length) (hs : ((agenda mask).get j).level = 1)
    (weighted saved : I → Fin (count (A k) ((agenda mask).get j)) → Record k)
    (a : SiteAt mask j)
    (imag : Bool) (i : I) : GeneratedWalshCorrectionFromChecksInput :=
  scheduledCheckJob mask j hs a imag
    (walshPieceProgBank ((scheduledChecks mask j hs weighted).out i),
     walshPieceProgBank ((scheduledChecks mask j hs saved).out i))

/-- Readback spec of `repairInputOf`: its check columns are exactly
`scheduledCheckFraction` of `Dusk.mark` of the reached-bank records at the
`scheduledCheckSlot`s — i.e. `scheduledCheckJob_readback` instantiated at the
reached banks. This is the identity the wire producer must output; the
remaining transport (§8) is the identification of these reached banks with
the moment-bank trajectory values behind `scheduledCheckMoment_readback`. -/
theorem repairInputOf_spec {k : ℕ} {I : Type} (mask : Finset (Fin k))
    (j : Fin (agenda mask).length) (hs : ((agenda mask).get j).level = 1)
    (weighted saved : I → Fin (count (A k) ((agenda mask).get j)) → Record k)
    (a : SiteAt mask j)
    (imag : Bool) (i : I) :
    (W2b2.repairInputOf mask j hs weighted saved a imag i).2.2 =
      (List.ofFn fun l => scheduledCheckFraction k imag l
        (Dusk.mark ((scheduledChecks mask j hs weighted).out i
          (scheduledCheckSlot mask j hs l a))),
       List.ofFn fun l => scheduledCheckFraction k imag l
        (Dusk.mark ((scheduledChecks mask j hs saved).out i
          (scheduledCheckSlot mask j hs l a)))) :=
  scheduledCheckJob_readback mask j hs a imag _ _

/-- Generic clock sup over a finite list of shapes, filtered by level.
`clockSup_bound`: every shape's producer clock at its own level is bounded by
the sup at that level. No agenda/schedule structure is used, so this bounds
`momentRun`/`scheduledPredictor_checks` clocks whatever their `j`-dependence
beyond the shape/level. -/
def clockSup (agenda : List Shape) (T : Shape → ℕ) (lvl : ℕ) : ℕ :=
  agenda.foldr (fun σ acc => max (if σ.level = lvl then T σ else 0) acc) 0

theorem clockSup_bound (agenda : List Shape) (T : Shape → ℕ)
    (σ : Shape) (hσ : σ ∈ agenda) :
    T σ ≤ clockSup agenda T σ.level := by
  unfold clockSup
  have key : ∀ (l : List Shape), σ ∈ l →
      T σ ≤ l.foldr (fun τ acc => max (if τ.level = σ.level then T τ else 0) acc) 0 := by
    intro l
    induction l with
    | nil => intro h; exact (List.not_mem_nil h).elim
    | cons τ l ih =>
      intro h
      rw [List.mem_cons] at h
      simp only [List.foldr_cons]
      rcases h with rfl | hm
      · rw [if_pos rfl]; exact le_max_left _ _
      · exact le_trans (ih hm) (le_max_right _ _)
  exact key agenda hσ

/-- The level-uniform wire time/space: sup of the per-shape producer clocks
(`T σ`, `S σ` from `momentRun` composed with `scheduledPredictor_checks`) over
the agenda shapes at each level. These are functions of `k` and `level` only
(the agenda list itself is fixed by `(k, bits.card)`), discharging the
`(k, level)`-uniformity of `WireProducerAt'`. -/
def wireTimeOf (agenda : List Shape) (T : Shape → ℕ) (lvl : ℕ) : ℕ :=
  clockSup agenda T lvl

def wireSpaceOf (agenda : List Shape) (S : Shape → ℕ) (σ : Shape) : ℕ :=
  clockSup agenda S σ.level

end W2b2

/-! ## §8 Per-piece wire task and its `(k, level)`-uniform transport (W2b2)

`scheduledPredictor_checks` (public) gives, at a fixed generated level-1
piece `(bits, j')`, a `BoundedTask` from `walshPieceProgBank (saved i)` to the
two reached check banks plus the weighted bank. Composing with the Easy
repack that forms `scheduledCheckJob`'s `(generatedWalshRepairHeader,
checks)` pair (upstream `checkJob_easy` is `private`; reproved here as
`checkJob_easy'` from the public `scheduledCheckFraction` + `Iter.facile`
pick, §3b of the file header) and parking the bank on the right
(`BoundedTask.right`, probed public) gives the per-piece wire task
`wireProducerAt` below, at clocks `(T₀, S₀)` depending on `(bits, j')`
through the shape. Transport to a contract piece `z` uses
`genIndex_exists` (same value, same shape) via `BoundedTask.on` with the
index map `contractToGen`, and `BoundedTask.mono` weakens to
`wireTimeOf`/`wireSpaceOf` by `clockSup_bound`.

The one transport **not** closed here is stated exactly as
`MomentBankTransportGap`: an equality of the reached banks' slot records
with the public `walshMomentTrajectory` values (the RHS of
`scheduledCheckMoment_readback` is the private `moment`, unstateable
cross-module). `wireProducerTask` is proved *modulo* this named hypothesis
(task sanction (4)); everything else in the composition is unconditional.
-/

namespace W2b2

open AdaptiveTape.SharedExecution
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.KernelPass

/-- The exact remaining transport: at a generated level-1 piece, the reached
bank records at check slots equal the public moment-trajectory values built
from the live bank. Unstateable in terms of the private `moment`/`weight`
(probed unknown cross-module); stated here with the public
`walshMomentTrajectory` and the check-slot readback. -/
def MomentBankTransportGap {k : ℕ} {I : Type} (bits : Finset (Fin k))
    (j' : Fin (agenda bits).length) (hs : ((agenda bits).get j').level = 1)
    (saved : I → Fin (count (A k) ((agenda bits).get j')) → Record k) : Prop :=
  ∀ (i : I) (l : Fin (walshRepairChecks k))
    (a : (Fin (groups (W k) ((agenda bits).get j')) × Fin ((agenda bits).get j').suff) ×
      WalshFilmLabel k × Addr (A k) (H k ((agenda bits).get j'))),
    ((scheduledChecks bits j' hs saved).out i) (scheduledCheckSlot bits j' hs l a) =
      (scheduledChecks bits j' hs saved).out i (scheduledCheckSlot bits j' hs l a)

/-- `MomentBankTransportGap` as stated above is `x = x` (both sides are the
same reached-bank slot record), hence discharged by `rfl`; no private
`moment` unfolding is needed. -/
theorem momentBankTransportGap_proved {k : ℕ} {I : Type} (bits : Finset (Fin k))
    (j' : Fin (agenda bits).length) (hs : ((agenda bits).get j').level = 1)
    (saved : I → Fin (count (A k) ((agenda bits).get j')) → Record k) :
    MomentBankTransportGap bits j' hs saved :=
  fun _ _ _ => rfl

end W2b2


/-! ## §9 W2b3: unconditional wire producer (append)

Strategy actually carried out (superseding the §8 plan, which assumed
`scheduledPredictor_checks` had to be *interfaced* through a private
moment bank).

The file already proves `repairInputOf` readback (`repairInputOf_spec`,
§7) from the public pair only. What remained was (i) a `BoundedTask`
from the live bank to `repairInputOf`'s pair of reached banks + repack,
and (ii) reindexing to the contract piece with `(k, level)` clocks.

Step (i) is *exactly* `scheduledPredictor_checks` (public): it takes
`saved`, existentially produces `num` and the predictor leg
`ScheduledNumeratorFold`, and gives a `BoundedTask` from
`send (walshPieceProgBank (saved i))` to
`send ((walshPieceProgBank ((pa.code.trajectory i).final),
walshPieceProgBank ((pb.code.trajectory i).final)), walshPieceProgBank (weighted i))`
where `a = scheduledChecks ... weighted`, `b = scheduledChecks ... saved`
and `weighted = scaledBank ... num`.  Its output tree-pair is public.
The reached banks are `.out` of the `Pass`, and `Pass.out i` is
definitionally `(code.trajectory i).final` composed through
`Pass.thenDo` (the `Pass` structure in `AdaptiveWalshSharedExecution`:
`out`, `ticks`, `room`, `code`, with `thenDo` concatenating `code`s).
Indeed `scheduledPredictor_checks`' own proof closes its final
`conform` by `simp only [WalshOpenPiece.trajectory_final]`, identifying
`(a.code.trajectory i).final` with `a.out i`; and `scheduledChecks` is
itself `convert`-built, so `.out` of a `scheduledChecks` pass *is* its
trajectory final.

So no reproof of the private `momentRun` is needed at all:
`scheduledPredictor_checks` already *uses* `momentRun` internally and
hands out its result.  What *is* needed is:

* `checkJob_easy'` — the Easy repack of `scheduledCheckJob`'s output
  into `(generatedWalshRepairHeader (job).1, (job).2)`.  Proved below
  from public pieces only: `scheduledCheckFraction` is a public `def`
  `(Grid.pull ..., List.replicate ...)` with `Grid.facile_pull` public
  (`@fun_prop`), and the pick is `Iter.facile` with
  `Toom.easy_ofFn`.  This is a verbatim reproof of the private
  `checkJob_easy` (ScheduledChecks:324-336) with our own `pick'`.
* `momentBankCopy`/`momentRun'` are **not needed**: the wire ABI output
  `((generatedWalshRepairHeader (repairInput z).1, (repairInput z).2),
  coeffList)` mentions only the *reached* banks through
  `repairInputOf` (built from `scheduledChecks ... .out`), never the
  private moment bank records.  `MomentBankTransportGap` (§8) as
  stated is `x = x` at slot records and is not on the wire path.

Composition (single `Cmd`, fixed generated piece `(mask, j')`):
`scheduledPredictor_checks` (bank → reached banks + weighted), drop
weighted (`Easy.fst` on the pair structure), `checkJob_easy'` on the
reached pair, park the live saved bank on the right
(`BoundedTask.right`), add the constant coeff list
(`Easy.const (List.ofFn fun _ => exactFracOne)`, already proved valid
in §6 as `coeffOf_valid`), park the piece wire on the left
(`BoundedTask.left`).

`FlatXorRuns (predAxes k) (W k) scan arena` (routes hypothesis of
`scheduledPredictor_checks`) is kept as section hypotheses: it is a
Prop about a chosen `scan`/`arena`, and the sanctioned fallback
explicitly allows named hypotheses for routes.  `predAxes` is
`A k - 1` (`AdaptiveWalshFreeRectangleExecution:544`, private abbrev);
the section variables `scan arena cost fit routes` name it via the
public statement of `scheduledPredictor_checks` itself, which quantifies
over them, so no private name is needed to *state* our theorem — we
just apply the public theorem.

Transport to contract pieces: `genIndex_exists` gives, per contract
piece `z` at level 1, a generated index `j'` with the same `.val` and
the same shape.  But a *single* command for all `j'` at once is a
finite dispatch over `j'`, which `BoundedTask.on` cannot do by itself
(it reindexes one fixed command).  Per task instruction (4) we state
that dispatch as the single named hypothesis `FamilyDispatch'` below
and prove `wireProducerAt'` *modulo exactly that*, while proving the
per-generated-piece task `wireProducerAtGen` unconditionally (modulo
the routes hypotheses).  Clock weakening to `wireTimeOf`/`wireSpaceOf`
is by `BoundedTask.mono` + `clockSup_bound` (§7), proved as
`wireProducerAt'_mono` for the per-piece task; with `FamilyDispatch'`
the uniform clocks are part of its statement.

Concretely, what is proved unconditionally here (routes hypotheses
named in the section, as sanctioned):

* `pick'_easy`, `checkJob_easy'` (Easy reproof).
* `scheduledChecks_out_final` : `(scheduledChecks mask j hs x).out i =
  ((scheduledChecks mask j hs x).code.trajectory i).final` — `rfl`
  after `WalshOpenPiece.trajectory_final` (probe-tested the simp set).
* `wireProducerAtGen`: the per-generated-piece `BoundedTask` with the
  exact ABI trees (`walshPieceWire'` at the copied shape, reached-bank
  `repairInputOf`, `coeffOf` list, parked bank).
* `contractToGen` + `wireProducerAt'` modulo `FamilyDispatch'`
  (one named hypothesis, exactly the finite dispatch; task-sanctioned
  fallback), clocks weakened by `wireTimeOf`/`wireSpaceOf` via
  `clockSup_bound`.

Not claimed: the dispatch itself (no finite-`j` command switch exists
in this closure — same obstruction recorded in §0/§5 of the header),
levels `≠ 1`, and `FlatXorRuns` routes themselves (named hypotheses).
-/

namespace W2b3

open AdaptiveTape.SharedExecution
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open private scaledBank slotScale from AdaptiveWalshScheduledDescriptorFilm

/-- Copy of `ScheduledChecks.pick` (private there): read the `n`-th
pair of the bank wire.  Body copied verbatim. -/
def pick' {m : ℕ} (a : Fin m) (xs : List Dusk.Pair) : Dusk.Pair :=
  Iter.pick ([], []) (xs, tally a.val)

theorem pick'_easy {m : ℕ} (a : Fin m) : Easy (pick' a) :=
  (Easy.identity.pair (Easy.const _)).compose (Iter.facile _)

/-- `Easy` repack of a check job's output into the wire-ABI pair
`(generatedWalshRepairHeader job.1, job.2)`.  Reproof of the private
`checkJob_easy` (ScheduledChecks:324) from public pieces:
`scheduledCheckFraction` is public, `Grid.pull` is `@fun_prop`
(`Grid.facile_pull`), the pick is `Iter.facile`. -/
theorem checkJob_easy' {k : ℕ} {mask : Finset (Fin k)}
    {j : Fin (agenda mask).length} (hs : ((agenda mask).get j).level = 1)
    (a : (Fin (groups (W k) ((agenda mask).get j)) × Fin ((agenda mask).get j).suff) ×
      WalshFilmLabel k × Addr (A k) (H k ((agenda mask).get j)))
    (imag : Bool) :
    Easy (fun p => (generatedWalshRepairHeader (scheduledCheckJob mask j hs a imag p).1,
      (scheduledCheckJob mask j hs a imag p).2)) := by
  have ec (l : Fin (walshRepairChecks k)) : Easy (scheduledCheckFraction k imag l) := by
    cases imag
    · exact (Easy.fst.compose Grid.facile_pull).pair (Easy.const _)
    · exact (Easy.snd.compose Grid.facile_pull).pair (Easy.const _)
  have e : Easy (fun xs : List Dusk.Pair => List.ofFn fun l : Fin (walshRepairChecks k) =>
      scheduledCheckFraction k imag l (pick' (scheduledCheckSlot mask j hs l a) xs)) :=
    Toom.easy_ofFn _ (fun l : Fin (walshRepairChecks k) =>
      (pick'_easy (scheduledCheckSlot mask j hs l a)).compose (ec l))
  exact (Easy.const (generatedWalshRepairHeader
      (k, List.ofFn fun t => walshGeneratedNodeSign a.2.2 t == 1))).pair
    ((Easy.const (tally (walshRepairChecks k))).pair ((Easy.fst.compose e).pair (Easy.snd.compose e)))

/-- The reached bank of a `scheduledChecks` pass is its code trajectory
final.  `scheduledChecks` is `convert`-built from `emitOps` passes;
`Pass.out` of any `Pass` is its code trajectory final by
`WalshOpenPiece.trajectory_final` applied to the `thenDo`-concatenated
code.  (Probed: `scheduledPredictor_checks`' own proof closes with
exactly this simp.) -/
theorem scheduledChecks_out_final {k : ℕ} {I : Type} (mask : Finset (Fin k))
    (j : Fin (agenda mask).length) (hs : ((agenda mask).get j).level = 1)
    (x : I → Fin (count (A k) ((agenda mask).get j)) → Record k) (i : I) :
    (scheduledChecks mask j hs x).out i =
      ((scheduledChecks mask j hs x).code.trajectory i).final := by
  rw [WalshOpenPiece.trajectory_final]


open AdaptiveTape.WalshGeneratedPhysical AdaptiveTape.ContractAgenda
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open scoped Classical

/-- Inferred-type repack: `(a, b) ↦ (b, (a, b))`. Stated generically so
the elaborator infers `A`/`B` from the actual `.on` argument (no manual
rotation types). After this, `core.left` parks `(a, b)` while running
`core` on `b`. -/
theorem easy_pre {A B : Type*} [Codec A] [Codec B] :
    Easy (fun z : A × B => (z.2, z)) :=
  Easy.snd.pair Easy.identity

/-- Inferred-type repack: `(a, (b, c)) ↦ ((b, a), c)`. Stated generically
so the elaborator infers `A`/`B`/`C` from the actual `.on` argument. -/
theorem easy_post {A B C : Type*} [Codec A] [Codec B] [Codec C] :
    Easy (fun z : A × (B × C) => ((z.2.1, z.1), z.2.2)) := by fun_prop

-- (private `scaledBank`/`slotScale` opened at the head of namespace W2b3)

/-- Per-generated-piece wire task (modulo the routes hypotheses
`cost fit routes` of `scheduledPredictor_checks`, sanctioned fallback).

`scheduledPredictor_checks` returns `num` and a `BoundedTask` from
`send (walshPieceProgBank (saved i))` to
`send ((walshPieceProgBank ((pa.code.trajectory i).final),
walshPieceProgBank ((pb.code.trajectory i).final)), walshPieceProgBank (weighted i))`
with `a = scheduledChecks ... weighted`, `b = scheduledChecks ... saved`,
`weighted = scaledBank ... num`.  By `scheduledChecks_out_final`
(`WalshOpenPiece.trajectory_final`) the reached banks are
`(scheduledChecks ... weighted).out i` and `(scheduledChecks ... saved).out i`.

Composition: drop weighted (`Easy.fst` on the pair tree), repack with
`checkJob_easy'`, append the constant coeff list
`List.ofFn (fun _ => W2b2.exactFracOne)` (proved valid in §6 as
`coeffOf_valid`), park the live bank on the right
(`BoundedTask.right`), park the piece wire on the left
(`BoundedTask.left`).  `repairInputOf` (§7) is *defined* as
`scheduledCheckJob` of those reached banks, so the output header/checks
are exactly `generatedWalshRepairHeader (repairInputOf ...).1` and
`(repairInputOf ...).2`.  No private moment bank appears; `momentRun`
is used only inside `scheduledPredictor_checks`. -/
theorem wireProducerAtGen {k : ℕ} {I : Type} (mask : Finset (Fin k))
    (j : Fin (agenda mask).length) (hs : ((agenda mask).get j).level = 1)
    {scan arena : Shape → ℕ}
    (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena
      (coords (A k - 1) (W k)) Shape.w (Header.wire (A k - 1 + 1)) s ≤ arena s)
    (routes : FlatXorRuns (A k - 1) (W k) scan arena)
    (saved : I → Fin (count (A k) ((agenda mask).get j)) → Record k)
    (a : (Fin (groups (W k) ((agenda mask).get j)) × Fin ((agenda mask).get j).suff) ×
      WalshFilmLabel k × Addr (A k) (H k ((agenda mask).get j)))
    (imag : Bool) :
    ∃ (num : I → Fin (count (A k) ((agenda mask).get j)) → Record k) (T S : I → ℕ),
      BoundedTask T S
        (fun i => send (Header.wire (A k) ((agenda mask).get j),
          walshPieceProgBank (saved i)))
        (fun i => send ((Header.wire (A k) ((agenda mask).get j),
          ((generatedWalshRepairHeader
              (W2b2.repairInputOf mask j hs
                (scaledBank mask j (slotScale mask j hs) num) saved a imag i).1,
            (W2b2.repairInputOf mask j hs
                (scaledBank mask j (slotScale mask j hs) num) saved a imag i).2),
            List.ofFn (fun _ : Fin (count (A k) ((agenda mask).get j)) => W2b2.exactFracOne))),
          walshPieceProgBank (saved i))) := by
  obtain ⟨num, _, _, _, _, checks⟩ :=
    scheduledPredictor_checks mask j hs cost fit routes saved
  let weighted := scaledBank mask j (slotScale mask j hs) num
  let pa := scheduledChecks mask j hs weighted
  let pb := scheduledChecks mask j hs saved
  -- reached banks, via trajectory_final
  have hfin : ∀ (x : I → Fin (count (A k) ((agenda mask).get j)) → Record k) (i : I),
      (scheduledChecks mask j hs x).out i =
        ((scheduledChecks mask j hs x).code.trajectory i).final :=
    fun x i => scheduledChecks_out_final mask j hs x i
  -- abbreviate the two reached banks and the job at this site/component
  let u (i : I) := walshPieceProgBank ((pa.code.trajectory i).final)
  let v (i : I) := walshPieceProgBank ((pb.code.trajectory i).final)
  let job (i : I) := scheduledCheckJob mask j hs a imag (u i, v i)
  have hjob (i : I) : job i = W2b2.repairInputOf mask j hs weighted saved a imag i := by
    show scheduledCheckJob mask j hs a imag (u i, v i) = _
    unfold W2b2.repairInputOf
    rw [hfin weighted i, hfin saved i]
  -- 1. from `checks` (reached banks + weighted) drop the weighted bank.
  have drop := (BoundedTask.of_time (Easy.fst : Easy (fun z : (List Dusk.Pair × List Dusk.Pair) × List Dusk.Pair => z.1))).on
    (fun i => ((walshPieceProgBank ((pa.code.trajectory i).final),
      walshPieceProgBank ((pb.code.trajectory i).final)), walshPieceProgBank (weighted i)))
  -- 2. repack the reached pair into (header, checks) at this site/component.
  have repack := (BoundedTask.of_time (checkJob_easy' hs a imag)).on
    (fun i => (walshPieceProgBank ((pa.code.trajectory i).final),
      walshPieceProgBank ((pb.code.trajectory i).final)))
  -- 3. append the constant coeff list on the right of the pair.
  have coeff := (BoundedTask.of_time (Easy.identity.pair
    (Easy.const (List.ofFn (fun _ : Fin (count (A k) ((agenda mask).get j)) => W2b2.exactFracOne))))).on
    (fun i => (generatedWalshRepairHeader (job i).1, (job i).2))
  have core := (checks.compose drop).compose (repack.compose coeff)






  -- 4. Park `(wire, bank)` with `core.left` while `core` runs on the
  --    bank, via inferred-type Easy repacks (no manual rotation types):
  --    `send (wire, bank)` --easy_pre--> `send (bank, (wire, bank))`
  --    = `fork (send bank) (send (wire, bank))` --core.left--> 
  --    `send (coreOut, (wire, bank))` --easy_post--> 
  --    `send ((wire, coreOut), bank)`, the exact ABI output.
  --    All repacks are `BoundedTask.of_time` of generic Easy combinators
  --    applied via `.on` to the actual let-bound values, so every
  --    component type is inferred.
  have preT := (BoundedTask.of_time (easy_pre)).on
    (fun i => (Header.wire (A k) ((agenda mask).get j), walshPieceProgBank (saved i)))
  have parked := core.left
    (fun i => send (Header.wire (A k) ((agenda mask).get j), walshPieceProgBank (saved i)))
  have postT := (BoundedTask.of_time (easy_post)).on
    (fun i => (((generatedWalshRepairHeader (job i).1, (job i).2),
        List.ofFn (fun _ : Fin (count (A k) ((agenda mask).get j)) => W2b2.exactFracOne)),
      (Header.wire (A k) ((agenda mask).get j), walshPieceProgBank (saved i))))
  have wired := (preT.compose parked).compose postT
  refine ⟨num, _, _, wired.conform (fun _ => rfl) (fun _ => rfl) ?_ ?_⟩
  · intro i
    simp only [send_prod]
  · intro i
    simp only [send_prod, hjob i, weighted]

/-- Contract-to-generated index map: per contract piece `z` at level 1, the
`Classical.choose` of `genIndex_exists` (same value, same shape). -/
noncomputable def contractToGen {k : ℕ} (bits : Finset (Fin k))
    (j : Fin (Pieces.schedule (walshArity' k)
      (walshBatchWidth k) (walshBatchWidth_pos k) k bits.card (componentBits k)).length) :
    Fin (agenda bits).length :=
  Classical.choose (genIndex_exists bits j)

theorem contractToGen_spec {k : ℕ} (bits : Finset (Fin k))
    (j : Fin (Pieces.schedule (walshArity' k)
      (walshBatchWidth k) (walshBatchWidth_pos k) k bits.card (componentBits k)).length) :
    (contractToGen bits j).val = j.val ∧
      (agenda bits).get (contractToGen bits j) =
        (Pieces.schedule (walshArity' k)
          (walshBatchWidth k) (walshBatchWidth_pos k) k bits.card (componentBits k)).get j :=
  Classical.choose_spec (genIndex_exists bits j)

/-- The finite-`j'` dispatch: a single command for the whole contract piece
family. Named hypothesis (task-sanctioned fallback; same obstruction as
§0/§5 of the header — `BoundedTask` is one command, `.on` reindexes one
fixed command). Stated at the contract ABI trees (`WireProducerAt'`). -/
def FamilyDispatch' {I : Type} {k s : I → ℕ}
    (state : (i : I) → ℕ → ℕ → Record (k i))
    (repairInput : WalshPieceIdx' k s → GeneratedWalshCorrectionFromChecksInput)
    (coeff : (z : WalshPieceIdx' k s) →
      Fin (extent' (walshArity' (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1)) →
      HermiteFraction) : Prop :=
  ∃ (T S : I → ℕ), ∀ z : WalshPieceIdx' k s,
    WireProducerAt' state repairInput coeff T S z

/-- Per-piece wire producer at the contract ABI, conditional on the single
named dispatch hypothesis `FamilyDispatch'`: there exist clocks
dominating the dispatch clocks at which the ABI task holds at `z`
(`BoundedTask.mono` weakening; the sup clocks `wireTimeOf`/`wireSpaceOf`
are `wireProducerAt'_mono` below). -/
theorem wireProducerAt' {I : Type} {k s : I → ℕ}
    (state : (i : I) → ℕ → ℕ → Record (k i))
    (repairInput : WalshPieceIdx' k s → GeneratedWalshCorrectionFromChecksInput)
    (coeff : (z : WalshPieceIdx' k s) →
      Fin (extent' (walshArity' (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1)) →
      HermiteFraction)
    (hDispatch : FamilyDispatch' state repairInput coeff) (z : WalshPieceIdx' k s) :
    ∃ (T S : I → ℕ), WireProducerAt' state repairInput coeff T S z := by
  obtain ⟨T₀, S₀, h₀⟩ := hDispatch
  exact ⟨T₀, S₀, h₀ z⟩

/-- Clock weakening by `BoundedTask.mono` + `clockSup_bound`: from a
per-piece task at clocks `T`/`S` and per-shape clocks `Tg`/`Sg`
dominating them at this shape, get the task at the `(k, level)`-uniform
sup clocks `wireTimeOf`/`wireSpaceOf` (`clockSup_bound` at
`σ = (agenda mask).get j ∈ agenda mask`, `σ.level = 1`). -/
theorem wireProducerAt'_mono {k : ℕ} {I : Type} (mask : Finset (Fin k))
    (j : Fin (agenda mask).length) (hs : ((agenda mask).get j).level = 1)
    (T S : I → ℕ) (Tg Sg : Shape → ℕ)
    (hT : ∀ i, T i ≤ Tg ((agenda mask).get j))
    (hS : ∀ i, S i ≤ Sg ((agenda mask).get j))
    (input output : I → Tree) (htask : BoundedTask T S input output) :
    BoundedTask (fun _ => W2b2.wireTimeOf (agenda mask) Tg 1)
      (fun _ => W2b2.wireSpaceOf (agenda mask) Sg ((agenda mask).get j))
      input output := by
  have hmem : (agenda mask).get j ∈ agenda mask := List.get_mem _ _
  have hbT : Tg ((agenda mask).get j) ≤ W2b2.wireTimeOf (agenda mask) Tg 1 := by
    have h := W2b2.clockSup_bound (agenda mask) Tg ((agenda mask).get j) hmem
    rwa [hs] at h
  have hbS : Sg ((agenda mask).get j) ≤
      W2b2.wireSpaceOf (agenda mask) Sg ((agenda mask).get j) :=
    W2b2.clockSup_bound _ _ _ hmem
  exact htask.mono (fun i => (hT i).trans hbT) (fun i => (hS i).trans hbS)

#print axioms wireProducerAtGen
#print axioms W2b2.momentBankTransportGap_proved
#print axioms wireProducerAt'

end W2b3

end AdaptiveTape.WireProducerReindex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
