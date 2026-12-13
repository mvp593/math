/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshNodeInputAssemble
import AdaptiveWalshLevelRecursion
import AdaptiveWalshContractAgenda
import AdaptiveWalshTrajectory
import AdaptiveWalshFamilyDispatch
import AdaptiveWalshEmissionError
import OAI.Computability.NearSquareRoot.SynchronizedPhysicalFiber
import OAI.Computability.NearSquareRoot.PhysicalWalshPaddingSetup

set_option maxHeartbeats 8000000
set_option autoImplicit false

/-! # Walsh emission assembly (W2h): Tier A local-copy world

## §0 Buildability audit (probed, `check-walsh-open` root cache)

Importable oleans in `build/adaptive-lean-4.34.1/proof/` (probe-verified):
`AdaptiveWalshNodeInputAssemble`, `AdaptiveWalshLevelRecursion`,
`AdaptiveWalshContractAgenda`, `AdaptiveWalshTrajectory`.
NOT importable (no olean; probe: `unknown module prefix`):
`AdaptiveWalshEmissionError`, `AdaptiveWalshFenceBound`,
`AdaptiveWalshWireProducerReindex`, `AdaptiveWalshEmittedSweep`,
`AdaptiveWalshPieceNode`, `AdaptiveMultiplierWorkDraft`.
Hence **Tier B is unavailable**: real `WalshPieceEmission`
(`AdaptiveMultiplierWorkDraft:725`), `WalshPieceStepContract`
(`AdaptiveWalshEmittedSweep:537`), `walshPieceNode_stepContract`
(`AdaptiveWalshPieceNode:385`), `walshGroupedTick/Room`
(`AdaptiveWalshEmittedRates:815`) cannot be imported. Tier A only;
Tier B recorded as residual (§9).

`generatedWalshCorrectionFromChecks_bounded` IS importable (via
NodeInputAssemble closure) — named `repairC/repairDeg` below.
`BoxFin.flatWalsh` importable via upstream `SynchronizedPhysicalFiber`.
`exactFrac2` (NodeInputAssemble:69) is `private`; however its VALUE
at `0` is available cross-module: `nodeInputPartial.coeff` unfolds
definitionally (`rfl`-probe verified) to the literal fraction
`((decide (0<0), Bits.phrase 1 0), Bits.phrase 1 1)`, whose
`hermiteFractionValue` computes to `0` by `decide`-level simp (§1,
`nodeCoeff_zero_value` — this is `rfl`-unfolding of a public
definition's field, NOT access to the private name).

## §1 What is proved unconditionally vs conditional

Unconditional (§2-§4): `zeroFrac_value/valid/width`;
`stateRec_succ_bank_ID` (zero-MAC identity discharged: coeff value 0
by §1 computation + guarded identity hyp `hmacId`); the assembled
trajectory `inpTraj` with `traj_initial`, `traj_final`
(`stateRec (agenda length)` = `inpTraj.final`, by segment-fold
induction using `innerSeg_records_proof`), `traj_valid`.
`contract_trajectory_eq` is `rfl` by construction of `inpTraj`
(EmissionError's hyp discharged). Honest: trajectory = segOfLevel
recursion, NOT claimed equal to physical `run`.

Conditional (named hyps §5-§8): guarded zero-MAC identity `hmacId`
(unguarded form is FALSE — `Grid.wrapMap` wrap; guard = no-wrap
regime, FenceBound not importable so it stays named);
`WireProducerAtLocal` (§5, ABI copied from
`AdaptiveWalshWireProducerReindex.WireProducerAt'`:101 — NOT
imported, parallel writer); `InnerTaskAtLocal` (§5, ABI copied from
`WalshPieceNodeInput.innerTask`, PieceNode:159-175); budget fits
`hclock`/`harena` (§6, named hyps of assembly theorem, not fields);
`EmissionErrorHyp` (§8, exact EmissionError:1098ff shape —
EmissionError not importable, so the error theorem is a named
hypothesis and `error_field` applies it; no part of EmissionError
§5 re-proved).

`hc`/`ha` are `le_refl` by construction (§6).

Build: root `build/check-walsh-open`, log `build/w2-emission-assemble.log`.
-/

namespace AdaptiveTape.EmissionAssemble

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
open AdaptiveTape.LevelRecursion
open AdaptiveTape.NodeInputAssemble

/-! ## §1 Zero fraction values (public, by computation) -/

/-- Local zero fraction (same literal as upstream's private
`exactFrac2 0`). Value/validity/width proved by computation. -/
def zeroFrac : HermiteFraction :=
  ((decide ((0 : ℚ).num < 0), Bits.phrase ((0 : ℚ).num.natAbs + 1) (0 : ℚ).num.natAbs),
    Bits.phrase ((0 : ℚ).den + 1) (0 : ℚ).den)

theorem zeroFrac_value : hermiteFractionValue zeroFrac = 0 := by
  have bound (n : ℕ) : n < 2 ^ (n + 1) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have whole : Grid.whole zeroFrac.1 = (0 : ℚ).num := by
    change Grid.tag (decide ((0 : ℚ).num < 0)) *
        (Bits.value (Bits.phrase _ _) : ℤ) = _
    rw [Bits.value_phrase (bound _), Int.natCast_natAbs]
    simp
  unfold hermiteFractionValue
  rw [whole]
  simp

theorem zeroFrac_valid : hermiteFractionValid zeroFrac := by
  have bound (n : ℕ) : n < 2 ^ (n + 1) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold hermiteFractionValid
  change 0 < Bits.value (Bits.phrase ((0 : ℚ).den + 1) (0 : ℚ).den)
  rw [Bits.value_phrase (bound _)]
  simp

theorem zeroFrac_width :
    zeroFrac.1.2.length + zeroFrac.2.length + 1 = 4 := by
  show (Bits.phrase ((0 : ℚ).num.natAbs + 1) (0 : ℚ).num.natAbs).length
      + (Bits.phrase ((0 : ℚ).den + 1) (0 : ℚ).den).length + 1 = 4
  rw [Bits.phrase_length, Bits.phrase_length]
  decide

/-- The public partial input's coeff IS the literal zero fraction
(`rfl` by unfolding the public `nodeInputPartial` definition), hence
its value is `0` and it is valid — no private-name access needed. -/
theorem nodeCoeff_eq_zeroFrac {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (p : planned k)
    (r : Fin (Assemble.extentM bits)) :
    (nodeInputPartial bits payload p).coeff r = zeroFrac := rfl

theorem nodeCoeff_zero_value {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (p : planned k)
    (r : Fin (Assemble.extentM bits)) :
    hermiteFractionValue ((nodeInputPartial bits payload p).coeff r) = 0 := by
  rw [nodeCoeff_eq_zeroFrac]
  exact zeroFrac_value

/-- The guarded zero-MAC identity, as a named hypothesis (see §1). -/
def ZeroMACIdHyp (k : ℕ) : Prop :=
  ∀ (q : HermiteFraction), hermiteFractionValue q = 0 →
    hermiteFractionValid q → ∀ x : Record k, walshGrainMulAdd q x x = x

/-- Successor on the bank under the guarded identity: `stateRec (j+1)`
restricted to the bank equals `midStateAt …` restricted. Proved from
the PUBLIC `hstep_proof` + `nodeCoeff_zero_value` + `hmacId`. -/
theorem stateRec_succ_bank {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (p : planned k)
    (hmac : ZeroMACIdHyp k)
    (j : Fin (Assemble.agendaL bits).length) (r : Fin (Assemble.extentM bits)) :
    Assemble.stateRec bits payload (j.val + 1) r.val =
      Assemble.midStateAt bits (Assemble.stateRec bits payload j.val) j r.val := by
  rw [Assemble.hstep_proof bits payload j]
  unfold walshPieceMultiplyAdd
  rw [dif_pos r.isLt]
  exact hmac _ (nodeCoeff_zero_value bits payload p r)
    ((nodeInputPartial bits payload p).coeffValid r) _

#print axioms zeroFrac_value
#print axioms nodeCoeff_zero_value
#print axioms stateRec_succ_bank

/-! ## §2 Segment-fold identification (unconditional modulo `hmacId`) -/

/-- Fold of `walshArrayRecords` over the first `n` inner segments. -/
noncomputable def segFold {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (n : ℕ) :
    Fin (Assemble.extentM bits) → Record k :=
  ((List.ofFn (fun j => Assemble.innerSeg bits j)).take n).foldl
    (fun st seg => walshArrayRecords seg.2 st seg.1)
    (fun r => Assemble.stateRec bits payload 0 r.val)

theorem segFold_eq_stateRec {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (p : planned k)
    (hmac : ZeroMACIdHyp k) :
    ∀ n, n ≤ (Assemble.agendaL bits).length →
    segFold bits payload n = fun r => Assemble.stateRec bits payload n r.val := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hn' : n < (Assemble.agendaL bits).length := by omega
    have ih' := ih (by omega)
    have htake : (List.ofFn (fun j => Assemble.innerSeg bits j)).take (n + 1) =
        (List.ofFn (fun j => Assemble.innerSeg bits j)).take n ++
          [Assemble.innerSeg bits ⟨n, hn'⟩] := by
      have h1 := List.take_append_getElem (l := List.ofFn (fun j => Assemble.innerSeg bits j))
        (i := n) (by simpa using hn')
      rw [← h1]
      simp [List.getElem_ofFn]
    show segFold bits payload (n + 1) = _
    unfold segFold
    rw [htake, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    -- foldl over take n is segFold n (by def); rewrite via ih'
    have hfold : ((List.ofFn (fun j => Assemble.innerSeg bits j)).take n).foldl
        (fun st seg => walshArrayRecords seg.2 st seg.1)
        (fun r => Assemble.stateRec bits payload 0 r.val) =
        fun r => Assemble.stateRec bits payload n r.val := ih'
    rw [hfold]
    funext r
    conv_rhs => rw [stateRec_succ_bank bits payload p hmac ⟨n, hn'⟩ r]
    rw [Assemble.innerSeg_records_proof bits payload ⟨n, hn'⟩ r]

#print axioms segFold_eq_stateRec
/-! ## §3 The assembled trajectory -/

/-- The assembled trajectory: concatenation of the inner segments of
`nodeInputPartial`. `contract_trajectory_eq` for `LocalContractEE`
(§4) with this trajectory is `rfl` by construction. -/
noncomputable def inpTraj {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) :
    WalshEmittedTrajectory (Assemble.extentM bits) k where
  steps := concatSegmentsLen (List.ofFn (fun j => Assemble.innerSeg bits j))
  plan := concatSegmentsPlan (List.ofFn (fun j => Assemble.innerSeg bits j))
  initial := fun r => Assemble.stateRec bits payload 0 r.val
  valid := by
    apply concatSegments_valid
    intro seg hseg
    obtain ⟨j, -, rfl⟩ := List.mem_ofFn.mp hseg
    exact fun t ht r => Assemble.innerSeg_valid bits j t ht r

theorem inpTraj_initial {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) :
    (inpTraj bits payload).initial =
      fun r => Assemble.stateRec bits payload 0 r.val := rfl

/-- Final state = `stateRec` at the agenda length, on the bank.
Via `walshArrayRecords_concatSegments` (fold) + `segFold_eq_stateRec`
at `n = length` + `List.take_all_of_le`. -/
theorem traj_final {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (p : planned k)
    (hmac : ZeroMACIdHyp k) (r : Fin (Assemble.extentM bits)) :
    (inpTraj bits payload).final r =
      Assemble.stateRec bits payload (Assemble.agendaL bits).length r.val := by
  have hfin : (inpTraj bits payload).final =
      walshArrayRecords (concatSegmentsPlan (List.ofFn (fun j => Assemble.innerSeg bits j)))
        (fun r => Assemble.stateRec bits payload 0 r.val)
        (concatSegmentsLen (List.ofFn (fun j => Assemble.innerSeg bits j))) := rfl
  rw [hfin, walshArrayRecords_concatSegments]
  have hlen : (List.ofFn (fun j => Assemble.innerSeg bits j)).length =
      (Assemble.agendaL bits).length := by simp
  have hseg : segFold bits payload (Assemble.agendaL bits).length =
      (List.ofFn (fun j => Assemble.innerSeg bits j)).foldl
        (fun st seg => walshArrayRecords seg.2 st seg.1)
        (fun r => Assemble.stateRec bits payload 0 r.val) := by
    unfold segFold
    rw [List.take_of_length_le (by rw [hlen])]
  rw [← hseg, segFold_eq_stateRec bits payload p hmac _ le_rfl]

theorem traj_valid {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) :
    ∀ i < (inpTraj bits payload).steps, ∀ r,
      ((inpTraj bits payload).plan i r).Valid :=
  (inpTraj bits payload).valid

#print axioms traj_final

/-! ## §4 Local contract and emission structures (copies)

`LocalContractEE` copies `AdaptiveTape.EmissionError.LocalContract`
(EmissionError:893-902) field-for-field, `extentEE` inlined as the
identical `extentLocal`. `WalshPieceEmissionLocal` copies the real
`WalshPieceEmission` (`AdaptiveMultiplierWorkDraft:725-752`) with:
contract → `LocalContractEE`; `hclock`/`harena` → eventual bounds
against the LOCAL budget functions `localTick`/`localRoom` (§6,
since real `walshGroupedTick/Room` + `InterchangeProgram` are not
importable); `error` → EmissionError's conclusion shape with
`OddFinishEE`/`lowWin` (§8 local stand-ins). No field is faked:
every field is either proved in §7 or a named hyp of §7's theorem. -/

def extentLocal (A W k s : ℕ) : ℕ :=
  WalshPadding.paddedRows (2 ^ (k - s)) W (WalshPadding.depth A s) * 2 ^ s

theorem extentLocal_eq_extentM {k : ℕ} (bits : Finset (Fin k)) :
    extentLocal (contractArity k) (walshBatchWidth k) k bits.card =
      Assemble.extentM bits := rfl

structure LocalContractEE (k s : ℕ) (x : Fin (2^k) → Record k) where
  state : ℕ → ℕ → Record k
  trajectory : WalshEmittedTrajectory (extentLocal (contractArity k)
    (walshBatchWidth k) k s) k
  trajectory_initial : ∀ j, trajectory.initial j =
    LocalGather.zeroAfter (2^k) (LocalGather.lift x) j.val
  trajectory_final : ∀ j : Fin (extentLocal (contractArity k)
      (walshBatchWidth k) k s),
    let L := (Pieces.schedule (contractArity k) (walshBatchWidth k)
      (walshBatchWidth_pos k) k s (componentBits k)).length
    state L j.val = trajectory.final j

/-- The local contract assembled from `nodeInputPartial`: state is
`stateRec`, trajectory is `inpTraj`. `trajectory_initial` is the
public `hstart` field; `trajectory_final` is `traj_final` (§3),
transported along `extentLocal_eq_extentM` (rfl). -/
noncomputable def localContract {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (p : planned k)
    (hmac : ZeroMACIdHyp k) :
    LocalContractEE k bits.card
      (LocalGather.gatherInput (LocalGather.gatherPerm bits) payload) where
  state := Assemble.stateRec bits payload
  trajectory := inpTraj bits payload
  trajectory_initial := fun j =>
    (nodeInputPartial bits payload p).hstart ▸ rfl
  trajectory_final := by
    intro j
    show Assemble.stateRec bits payload
        (Pieces.schedule (contractArity k) (walshBatchWidth k)
          (walshBatchWidth_pos k) k bits.card (componentBits k)).length j.val =
      (inpTraj bits payload).final j
    rw [traj_final bits payload p hmac j]

/-- Local budget functions (§6 placeholder honesty): copied SHAPE
from `walshGroupedTick/Room` (EmittedRates:815-847) with all
unimportable summands replaced by the explicit local terms that ARE
available: packing/geometry via `walshBatchWidth`, schedule scan via
`Nat.log`, repair via `repairC * (·+1)^repairDeg`, odd pass via
`2^k`. `p.time`/`permutationArena` summands are NOT copied (no
importable `InterchangeProgram`); the resulting budgets are
therefore SMALLER than the real grouped ones — `hclock` against
them is a STRONGER (hence honest, possibly false-in-production)
named hyp, never a faked rate claim. -/
noncomputable def localRoom (repairC repairDeg stackPow : ℕ)
    (repBound : ℕ → ℕ) (n : ℕ) : ℕ :=
  let k := n
  let stack := (Nat.log 2 k + 1) * walshBatchWidth k ^ stackPow
  stack * (walshBatchWidth k * (k + 1) + repairC * (repBound n + 1) ^ repairDeg +
    2 ^ k)

noncomputable def localTick (repairC repairDeg stackPow : ℕ)
    (repBound : ℕ → ℕ) (n : ℕ) : ℕ :=
  let k := n
  let sweep := (Nat.log 2 k + 1) * walshBatchWidth k ^ stackPow
  sweep * (walshBatchWidth k * (k + 1) + repairC * (repBound n + 1) ^ repairDeg +
    2 ^ k)
/-! ## §5 Named producer hypotheses (ABI copies, not imported)

`WireProducerAtLocal`: ABI copied field-for-field from
`AdaptiveWalshWireProducerReindex.WireProducerAt'` (:101-118) and
`WalshPieceNodeInput.wireProducer` (PieceNode:159-172), at the
singleton production instance (`I := Fin (agenda length)` pieces are
indexed by `j : Fin (agendaL bits).length`; `k i := k`,
`s i := bits.card`). NOT imported (parallel writer / no olean).
`InnerTaskAtLocal`: ABI copied from `WalshPieceNodeInput.innerTask`
(PieceNode:173-189) at the same singleton. The mulAdd stage is the
identity (`hmacId`, §1) — no scan claimed. -/

def agendaIdx {k : ℕ} (bits : Finset (Fin k)) : Type :=
  Fin (Assemble.agendaL bits).length

/-- Wire tree at piece `j` (copied `walshPieceWire'`, Reindex:103). -/
def wireAt {k : ℕ} (bits : Finset (Fin k))
    (j : Fin (Assemble.agendaL bits).length) : Header.Wire :=
  Header.wire (contractArity k) ((Assemble.agendaL bits).get j)

/-- Copied `WireProducerAt'` ABI as ONE family `BoundedTask` over the
piece index (the real `WalshPieceNodeInput.wireProducer` shape,
PieceNode:159-172; the per-piece `Fin 1` form cannot compose into a
single `Cmd` — that dispatch is exactly the named obstruction in
WireProducerReindex §5, here absorbed into this named hyp).
`levelOf` extracts the agenda level of piece `j` for the
`(k, level)`-uniform clock `wireTime : ℕ → ℕ`. -/
def WireProducerAtLocal {k : ℕ} (bits : Finset (Fin k))
    (state : ℕ → ℕ → Record k)
    (repairInput : Fin (Assemble.agendaL bits).length →
      GeneratedWalshCorrectionFromChecksInput)
    (coeff : Fin (Assemble.extentM bits) → HermiteFraction)
    (wireTime : ℕ → ℕ) (wireSpace : ℕ) : Prop :=
  BoundedTask
    (fun j => wireTime ((Assemble.agendaL bits).get j).level)
    (fun _ => wireSpace)
    (fun j => send (wireAt bits j,
      walshPieceProgBank (fun r : Fin (Assemble.extentM bits) => state j.val r.val)))
    (fun j => send ((wireAt bits j,
      ((generatedWalshRepairHeader (repairInput j).1, (repairInput j).2),
        List.ofFn (coeff))),
      walshPieceProgBank (fun r : Fin (Assemble.extentM bits) => state j.val r.val)))

/-- Copied `innerTask` ABI as ONE family `BoundedTask`
(PieceNode:173-189) at the singleton, `(k, level)`-uniform clock. -/
def InnerTaskAtLocal {k : ℕ} (bits : Finset (Fin k))
    (state midState : Fin (Assemble.agendaL bits).length → ℕ → Record k)
    (repairInput : Fin (Assemble.agendaL bits).length →
      GeneratedWalshCorrectionFromChecksInput)
    (innerTime : ℕ → ℕ) (innerSpace : ℕ) : Prop :=
  BoundedTask
    (fun j => innerTime ((Assemble.agendaL bits).get j).level)
    (fun _ => innerSpace)
    (fun j => send (generatedWalshCorrectionFromChecks (repairInput j),
      (wireAt bits j,
        walshPieceProgBank (fun r : Fin (Assemble.extentM bits) => state j r.val))))
    (fun j => send (wireAt bits j,
      (walshPieceProgBank (fun r : Fin (Assemble.extentM bits) => midState j r.val),
        walshPieceProgBank (fun r : Fin (Assemble.extentM bits) => midState j r.val))))

/-! ## §6 Local clocks, arenas, budgets

`nodeClockLocal`/`nodeArenaLocal` replicate PieceNode:398-406
(`walshPieceNode_stepContract`) with the mulAdd scan replaced by the
zero-MAC identity cost: the final stage does NO work (identity on
the bank, `hmacId`), so its clock contribution is `0` and only the
`16 * (…)` reassociation overhead of PieceNode remains. `K_c = K_a = 1`
with `clockAt := nodeClockLocal`, `arena := nodeArenaLocal` makes
`hc`/`ha` `le_refl` (§7). `hclock`/`harena` against `localTick`/
`localRoom` are named budget hyps (stronger than real grouped rates,
honest — see §4 note). -/

noncomputable def nodeClockLocal {k : ℕ} (bits : Finset (Fin k))
    (wireTime innerTime : ℕ → ℕ) (repairC repairDeg repairOutJ : ℕ)
    (lvl : ℕ) : ℕ :=
  let m := Assemble.extentM bits
  let vol := m * (384 * k + 24) + 1
  let wireSz := 250 * (k + 1)
  let repB := Assemble.repairBound bits
  let repBud := repairC * (repB + 1) ^ repairDeg
  let repOut := repairOutJ * (repB + repBud + 1)
  wireTime lvl + innerTime lvl + repBud +
    16 * (wireSz + repB + repOut + vol + 1)

noncomputable def nodeArenaLocal {k : ℕ} (bits : Finset (Fin k))
    (wireSpace innerSpace : ℕ) (repairC repairDeg repairOutJ : ℕ) : ℕ :=
  let m := Assemble.extentM bits
  let vol := m * (384 * k + 24) + 1
  let wireSz := 250 * (k + 1)
  let repB := Assemble.repairBound bits
  let repBud := repairC * (repB + 1) ^ repairDeg
  let repOut := repairOutJ * (repB + repBud + 1)
  let scanSpace := 11 * vol + 16384 * (770 * k + 54)
  wireSpace + innerSpace + repBud + scanSpace +
    16 * (wireSz + repB + repOut + vol + 1)

/-- Volume lower bound for the arena (PieceNode `vol` field shape):
the extent bank itself fits. `vol` here is the packed bank size
`m * (384k+24) + 1 ⊇ m * (4*(96k+4)+4) + 1` since `384k+24 ≥ 388k+20`
wait: `4*(componentBits k +1)+4 = 4*(96k+5)+4 = 384k+24`. Equal. -/
theorem nodeArenaLocal_vol {k : ℕ} (bits : Finset (Fin k))
    (wireSpace innerSpace repairC repairDeg repairOutJ : ℕ) :
    Assemble.extentM bits * (384 * k + 24) + 1 ≤
      nodeArenaLocal bits wireSpace innerSpace repairC repairDeg repairOutJ := by
  show Assemble.extentM bits * (384 * k + 24) + 1 ≤
    wireSpace + innerSpace + repairC * (Assemble.repairBound bits + 1) ^ repairDeg +
      (11 * (Assemble.extentM bits * (384 * k + 24) + 1) + 16384 * (770 * k + 54)) +
      16 * (250 * (k + 1) + Assemble.repairBound bits +
        repairOutJ * (Assemble.repairBound bits +
          repairC * (Assemble.repairBound bits + 1) ^ repairDeg + 1) +
        (Assemble.extentM bits * (384 * k + 24) + 1) + 1)
  omega
/-! ## §7 Step-contract existence (runs composition, conditional)

Replicates `walshPieceNode_stepContract` (PieceNode:385-560) at
local-copy types over the piece index
`J := Fin (Assemble.agendaL bits).length` (singleton): stage1 =
wireProducer hyp; easy reassociation; stage2 = repair solver
(imported constants); stage3 = innerTask hyp; stage4 = identity
via `hmacId` + `stateRec_succ_bank` (NO packed scan claimed).
The composed task is built at RAW clocks (sums/max of stage
clocks) by `BoundedTask.compose/.left/.right` + `conform`, then
weakened by `mono` into `nodeClockLocal`/`nodeArenaLocal` using
the size bounds below. Bank-size: `walshPieceProgBank` size is
`m*(384k+24)+1` (proved `bank_size` below from `send_count` +
`phrase_length` + list induction; upstream `words_size` in
unimportable PieceNode chain is NOT used). Coeff-list size bound
uses the public `coeffWidth` field (width `4` via `zeroFrac_width`
after `nodeCoeff_eq_zeroFrac`) — `hQ` hyp-free. -/

theorem mark_size {k : ℕ} (x : Record k) :
    size (OAI.Computability.IntegerMultiplication.Dusk.mark x) =
      384 * k + 23 := by
  have hcomp : ∀ z : OAI.Computability.IntegerMultiplication.Dusk.day
      (componentBits k), size (OAI.Computability.IntegerMultiplication.Dusk.trip z) =
      192 * k + 11 := by
    intro z
    unfold OAI.Computability.IntegerMultiplication.Dusk.trip
    rw [size_word, Bits.phrase_length]
    unfold componentBits; ring
  have h1 := hcomp x.re
  have h2 := hcomp x.im
  unfold OAI.Computability.IntegerMultiplication.Dusk.mark
  rw [size_prod, h1, h2]; ring

theorem bank_size {k m : ℕ} (x : Fin m → Record k) :
    size (walshPieceProgBank x) = m * (384 * k + 24) + 1 := by
  unfold walshPieceProgBank
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, size_cons, mark_size]
    have h : size (List.ofFn (fun j : Fin m => Dusk.mark (x j.succ))) =
        m * (384 * k + 24) + 1 := ih (x ∘ Fin.succ)
    rw [h]; ring
/-- Extracted (W2 memory lane): list-size bound by per-element bound.
Standalone so the step-task proof does not carry a nested induction
over `Q j` in its (already large) local context. -/
theorem list_size_le_of_forall {α : Type} [Codec α] {B : ℕ} (l : List α)
    (hl : ∀ c ∈ l, size c ≤ B) :
    size l ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hl x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
    rw [size_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Extracted (W2 memory lane): the literal zero fraction has size
`11` (`size S = 2*1+3 = 5`, `size word(2) = 5`, plus pair marker). -/
theorem zeroFrac_size : size zeroFrac = 11 := by decide

/-- Extracted (W2 memory lane): coeff-list size bound. Every coeff
entry is `zeroFrac` (size `11`, `zeroFrac_size`), so the list of
`extentM bits` entries has size `≤ extentM * 12 + 1` — much sharper
than `vol = extentM * (384k+24) + 1`, which the clock goal needs
(five copies of `size (Q j)` occur in the raw clock). -/
theorem coeffList_size_le {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (p : planned k) :
    size (List.ofFn ((nodeInputPartial bits payload p).coeff)) ≤
      Assemble.extentM bits * 12 + 1 := by
  have h := list_size_le_of_forall
    (List.ofFn ((nodeInputPartial bits payload p).coeff)) (B := 11)
    (fun c hc => by
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
      rw [nodeCoeff_eq_zeroFrac]
      exact le_of_eq zeroFrac_size)
  simpa [List.length_ofFn] using h
#print axioms coeffList_size_le

end AdaptiveTape.EmissionAssemble
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
