/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshEmissionStepPrefix
import AdaptiveWalshErrorDischarge
import AdaptiveWalshLvlBridge
import OAI.Computability.NearSquareRoot.PrecisionFlatWalshKernel
import OAI.Computability.NearSquareRoot.PrecisionFlatWalshNodeChild
import OAI.Computability.NearSquareRoot.KernelPassFrequency
import OAI.Computability.NearSquareRoot.KernelPassAxes

set_option maxHeartbeats 8000000
set_option autoImplicit false

/-! # Walsh production `PlanRealizesFoldProd` skeleton (W2 design §2.2/§3/§4/§5.2)

This file implements the skeleton prescribed by
`lanes/walsh/build/w2-planrealizes-design.md`.  It does **not** prove the
false universal `AdaptiveTape.ExactFold.PlanRealizesFold`
(`AdaptiveWalshExactFold.lean:240`, refuted by `exactFoldIdentification_false`
at `:130` via `AdaptiveTape.EmissionErrorDischarge.ExactFoldIdentification`),
nor does it use EA:578's `emission_error_assembled` packaging (the same false
∀-hypothesis, Trap 2 of the design).  Instead it proves the per-instance
production statement `PlanRealizesFoldProd` (design §2.2).

## Migration to `lvlRowEE` vocabulary (this revision)

The original `PlanRealizesHyp.mBase` (level-0 exact action =
`idealRowEE`) is **false** (`AdaptiveWalshMBaseRepair.not_mBase`, stride
obstruction: `terminalRowEE` reads consecutive blocks `4g + j`, `idealRowEE`
reads strided blocks; cf. `AdaptiveWalshChildExact.not_lvlRowEE_eq_idealRowEE_zero`).
`AdaptiveWalshChildExact.childExactAll_terminal` proves the corrected
child-exactness at every level unconditionally, but it *imports* this file
(transitively, via `AdaptiveWalshMStepWire`/`AdaptiveWalshMStepAttack`), so
its `lvlRowEE`/`terminalRowEE` vocabulary cannot be imported back here
(import cycle).  The vocabulary is therefore **reproved inline** in §5b,
following the `AdaptiveWalshMStepWire` §4 pattern (which itself reproves
`AdaptiveWalshMBaseRepair`'s §4 verbatim), and the unconditional induction
of `AdaptiveWalshChildExact` (`childExactT_zero`/`childExactT_succ_of_childExactT`/
`segOfLevel_exact_succ_fold`) is carried out here directly.  Migration
diff (old field/theorem -> new field/theorem):

| old | new |
|---|---|
| `PlanRealizesHyp.mBase : … = idealRowEE (contractArity k) σ x n` | `PlanRealizesHyp.mBase : … = terminalRowEE σ x n` (level 0; `= lvlRowEE … 0 …` by `lvlRowEE_zero`, `rfl`) |
| `PlanRealizesHyp.mStep : idealRowEE (l+1) … = childLift exact fold` | `PlanRealizesHyp.mStep : lvlRowEE (l+1) … = childLift exact fold` (successor equation of `lvlRowEE`, by `rfl`) |
| `segOfLevel_exact_eq_idealRowEE (H : PlanRealizesHyp)` | `segOfLevel_exact_eq_lvlRowEE` (**unconditional**, no `H`; breaking rename) |
| `innerSeg_exact_apply (H) … = idealRowEE …` | `innerSeg_exact_apply … = lvlRowEE …` (unconditional) |
| `prodTraj_exact_eq_idealFold (H)` | `prodTraj_exact_eq_lvlFold` (unconditional; agenda fold of the total row `lvlRowEETot`, §5b) |
| `foldl_idealRowEE_congr_below` + `idealRowEE_reads_lt_count` (M0) | `foldl_lvlRowEETot_congr_below` + `lvlRowEE_reads_lt_count` (derived from `segOfLevel_exact_eq_lvlRowEE`) |
| `PlanRealizesFoldProd_of_hyp (H)`, `hexactFold_prod (H)` (ideal fold) | `PlanRealizesFoldProd_proved` (unconditional), `PlanRealizesFoldProd_of_hyp (H)` kept as wrapper, `hexactFold_prod` (unconditional; `lvlRowEETot` agenda fold) |
| `emission_error_assembled_prod (hprod : ideal-fold exactness)` | `emission_error_assembled_prod (hbridge : LvlFoldEqIdealFold) (hprod : lvl-fold exactness)` (§10) |

`PlanRealizesHyp` is retained (same name, migrated fields) and is now
**inhabited unconditionally**: `hyp_proved` (fields `mBase_terminal`,
`mStep_lvl_proved`).  The one genuinely missing identification is isolated
as the named residual structure `LvlFoldEqIdealFold` (§10): agenda fold of
`lvlRowEETot` = agenda fold of `idealRowEE`.  This is *not* claimed true
(it fails at level 0 on `suff ≠ 1` shapes by the same counterexample); it
replaces the old false `mBase`/`mStep` bundle as the single named
obstruction on the §5.2 error route.  M0–M5 (§§1–5: readout locality for
`idealRowEE` — kept, used only inside the §10 bridge target — lane-plan
action, transport action, concatenation fold, zero-MAC identity) are
unchanged and proved unconditionally, as before.

Imports are restricted to modules with existing oleans in
`build/adaptive-lean-4.34.1/proof/` (verified by `ls`):
`AdaptiveWalshEmissionStepPrefix`, `AdaptiveWalshErrorDischarge`, and
upstream `PrecisionFlatWalshKernel`.  No `sorry`/`admit`/`native_decide`/
custom axioms. -/

namespace AdaptiveTape.PlanRealizesProd

open Filter Matrix
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.Space

open AdaptiveTape.LevelRecursion
open AdaptiveTape.ContractAgenda
open AdaptiveTape.NodeInputConstruction
open AdaptiveTape.NodeInputAssemble
open AdaptiveTape.EmissionError
open AdaptiveTape.EmissionErrorDischarge
open AdaptiveTape.EmissionAssemble

/-! ## §1 M0: readout locality of `idealRowEE` (design §4, proved) -/

/-- M0 (design §4): `idealRowEE A σ x n` depends only on the values of `x`
below `count A σ`.  Every summand index
`(((n / σ.suff / m) * m + j) * σ.suff + n % σ.suff)`, `m = 2 ^ grow A σ.level`,
`j < m`, `n < count A σ = σ.pref * (m * σ.suff)`, is `< count A σ`. -/
theorem idealRowEE_reads_lt_count {A : ℕ} (σ : Shape) (x y : ℕ → ℂ)
    (hxy : ∀ i < count A σ, x i = y i) {n : ℕ} (hn : n < count A σ) :
    idealRowEE A σ x n = idealRowEE A σ y n := by
  have hmpos : 0 < 2 ^ grow A σ.level := by positivity
  have hq : n / σ.suff / (2 ^ grow A σ.level) < σ.pref := by
    by_contra hgt
    push_neg at hgt
    have h1 : σ.pref * (2 ^ grow A σ.level * σ.suff) ≤
        (n / σ.suff / (2 ^ grow A σ.level)) * (2 ^ grow A σ.level * σ.suff) :=
      Nat.mul_le_mul_right _ hgt
    have h2 : (n / σ.suff / (2 ^ grow A σ.level)) * (2 ^ grow A σ.level * σ.suff) ≤ n := by
      calc (n / σ.suff / (2 ^ grow A σ.level)) * (2 ^ grow A σ.level * σ.suff)
          = ((n / σ.suff / (2 ^ grow A σ.level)) * (2 ^ grow A σ.level)) * σ.suff := by ring
        _ ≤ (n / σ.suff) * σ.suff :=
          Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ ≤ n := Nat.div_mul_le_self _ _
    have hcnt : count A σ = σ.pref * (2 ^ grow A σ.level * σ.suff) := rfl
    rw [hcnt] at hn
    omega
  have hidx : ∀ j : Fin (2 ^ grow A σ.level),
      (((n / σ.suff / (2 ^ grow A σ.level)) * (2 ^ grow A σ.level) + j.val) * σ.suff +
        n % σ.suff) < count A σ := by
    intro j
    have hlt1 : (n / σ.suff / (2 ^ grow A σ.level)) * (2 ^ grow A σ.level) + j.val <
        σ.pref * (2 ^ grow A σ.level) := by
      calc (n / σ.suff / (2 ^ grow A σ.level)) * (2 ^ grow A σ.level) + j.val
          < (n / σ.suff / (2 ^ grow A σ.level)) * (2 ^ grow A σ.level) +
            (2 ^ grow A σ.level) := Nat.add_lt_add_left j.isLt _
        _ = (n / σ.suff / (2 ^ grow A σ.level) + 1) * (2 ^ grow A σ.level) := by ring
        _ ≤ σ.pref * (2 ^ grow A σ.level) := Nat.mul_le_mul_right _ hq
    have hrem : n % σ.suff < σ.suff := Nat.mod_lt _ σ.suff_pos
    have hpos : 0 < σ.pref * (2 ^ grow A σ.level) := Nat.mul_pos σ.pref_pos hmpos
    have h8 : (σ.pref * (2 ^ grow A σ.level) - 1) * σ.suff + σ.suff =
        σ.pref * (2 ^ grow A σ.level * σ.suff) := by
      have hrw : σ.pref * (2 ^ grow A σ.level * σ.suff) =
          (σ.pref * (2 ^ grow A σ.level)) * σ.suff := by ring
      rw [hrw]
      conv_rhs => rw [show σ.pref * (2 ^ grow A σ.level) =
        (σ.pref * (2 ^ grow A σ.level) - 1) + 1 from by omega]
      rw [Nat.add_mul, one_mul]
    have hcnt : count A σ = σ.pref * (2 ^ grow A σ.level * σ.suff) := rfl
    rw [hcnt]
    have hle : ((n / σ.suff / (2 ^ grow A σ.level)) * (2 ^ grow A σ.level) + j.val) *
        σ.suff ≤ (σ.pref * (2 ^ grow A σ.level) - 1) * σ.suff :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  show (∑ j : Fin (2 ^ grow A σ.level), BoxFin.flatWalsh Finset.univ
        ⟨(n / σ.suff) % (2 ^ grow A σ.level), Nat.mod_lt _ (by positivity)⟩ j *
        x (((n / σ.suff / (2 ^ grow A σ.level)) * (2 ^ grow A σ.level) + j.val) *
          σ.suff + n % σ.suff)) =
    (∑ j : Fin (2 ^ grow A σ.level), BoxFin.flatWalsh Finset.univ
        ⟨(n / σ.suff) % (2 ^ grow A σ.level), Nat.mod_lt _ (by positivity)⟩ j *
        y (((n / σ.suff / (2 ^ grow A σ.level)) * (2 ^ grow A σ.level) + j.val) *
          σ.suff + n % σ.suff))
  apply Finset.sum_congr rfl
  intro j _
  rw [hxy _ (hidx j)]

/-! ## §2 M2: lane-plan exact action (design §4, from LR:508/LR:533) -/

/-- M2 (design §4): exact action of a lane-lifted plan.  On-lane coordinates
follow the lane operator on the restricted vector; parked coordinates are
unchanged.  Extracted from `hact_all`/`hpark_all` inside
`LevelRecursion.exactInterval_lanePlan_le_one` (LR:504). -/
theorem exactInterval_walshLanePlan_apply {m r : ℕ} (e : Fin r ↪ Fin m)
    (p : ℕ → Fin r → WalshArrayEntry (Fin r)) (t : ℕ)
    (v : EuclideanSpace ℂ (Fin m)) :
    (∀ a : Fin r, exactInterval (fun s => walshArrayOperator (walshLanePlan e p s)) 0 t v (e a)
      = exactInterval (fun s => walshArrayOperator (p s)) 0 t
          (WithLp.toLp 2 (fun b => v (e b))) a) ∧
    (∀ j : Fin m, (¬ ∃ a, e a = j) →
      exactInterval (fun s => walshArrayOperator (walshLanePlan e p s)) 0 t v j = v j) := by
  have hact_all : ∀ (tt : ℕ) (v : EuclideanSpace ℂ (Fin m)) (a : Fin r),
      exactInterval (fun s => walshArrayOperator (walshLanePlan e p s)) 0 tt v (e a) =
        exactInterval (fun s => walshArrayOperator (p s)) 0 tt
          (WithLp.toLp 2 fun b => v (e b)) a := by
    intro tt
    induction tt with
    | zero => intro v a; rfl
    | succ tt ih =>
      intro v a
      simp only [exactInterval, ContinuousLinearMap.comp_apply, walshArrayOperator_apply,
        Nat.zero_add]
      have hhit : ∃ b, e b = e a := ⟨a, rfl⟩
      have heq : Classical.choose hhit = a := e.injective (Classical.choose_spec hhit)
      simp only [walshLanePlan, dite_eq_left hhit, heq]
      cases hp : p tt a with
      | copy src =>
        simp only [hp, WalshArrayEntry.eval]
        exact ih v src
      | mulAdd q src acc =>
        simp only [hp, WalshArrayEntry.eval]
        rw [ih v src, ih v acc]
  have hpark_all : ∀ (tt : ℕ) (v : EuclideanSpace ℂ (Fin m)) (j : Fin m),
      (¬ ∃ a, e a = j) →
        exactInterval (fun s => walshArrayOperator (walshLanePlan e p s)) 0 tt v j = v j := by
    intro tt
    induction tt with
    | zero => intro v j _; rfl
    | succ tt ih =>
      intro v j hj
      simp only [exactInterval, ContinuousLinearMap.comp_apply, walshArrayOperator_apply,
        Nat.zero_add]
      have hcopy : walshLanePlan e p tt j = .copy j := by simp [walshLanePlan, hj]
      rw [hcopy]
      simp [WalshArrayEntry.eval, ih v j hj]
  exact ⟨hact_all t v, hpark_all t v⟩

/-! ## §3 M3: transport-segment exact action (design §4, proved) -/

/-- The transported plan underlying `Assemble.transportSeg` (NA:281). -/
noncomputable def transportPlan {m n : ℕ} (e : Fin m ≃ Fin n)
    (pl : ℕ → Fin m → WalshArrayEntry (Fin m)) : ℕ → Fin n → WalshArrayEntry (Fin n) :=
  fun t j => match pl t (e.symm j) with
    | WalshArrayEntry.copy src => WalshArrayEntry.copy (e src)
    | WalshArrayEntry.mulAdd q src acc => WalshArrayEntry.mulAdd q (e src) (e acc)

/-- M3 (design §4): exact action of a transported segment is the segment's
exact action on the pulled-back vector.  Induction on the length. -/
theorem exactInterval_transportPlan_apply {m n : ℕ} (e : Fin m ≃ Fin n) :
    ∀ (len : ℕ) (pl : ℕ → Fin m → WalshArrayEntry (Fin m))
      (v : EuclideanSpace ℂ (Fin n)) (a : Fin m),
      exactInterval (fun t => walshArrayOperator (transportPlan e pl t)) 0 len v (e a)
        = exactInterval (fun t => walshArrayOperator (pl t)) 0 len
            (WithLp.toLp 2 (fun j => v (e j))) a := by
  intro len
  induction len with
  | zero => intro pl v a; rfl
  | succ len ih =>
    intro pl v a
    simp only [exactInterval, ContinuousLinearMap.comp_apply, walshArrayOperator_apply,
      Nat.zero_add]
    have hstep : transportPlan e pl len (e a) =
        (match pl len a with
          | WalshArrayEntry.copy src => WalshArrayEntry.copy (e src)
          | WalshArrayEntry.mulAdd q src acc =>
              WalshArrayEntry.mulAdd q (e src) (e acc)) := by
      simp [transportPlan]
    rw [hstep]
    cases hp : pl len a with
    | copy src =>
      simp only [hp, WalshArrayEntry.eval]
      rw [ih pl v src]
    | mulAdd q src acc =>
      simp only [hp, WalshArrayEntry.eval]
      rw [ih pl v src, ih pl v acc]

/-- M3 in segment form (design §4 statement). -/
theorem exactInterval_transportSeg_apply {m n : ℕ} (e : Fin m ≃ Fin n)
    (seg : WalshTrajectorySegment m) (v : EuclideanSpace ℂ (Fin n)) (a : Fin m) :
    exactInterval (fun t => walshArrayOperator ((Assemble.transportSeg e seg).2 t)) 0 seg.1 v (e a)
      = exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1
          (WithLp.toLp 2 (fun j => v (e j))) a :=
  exactInterval_transportPlan_apply e seg.1 seg.2 v a

/-! ## §4 M4: concatenation exact fold (design §4, proved) -/

/-- M4 (design §4): the exact operator of a concatenated segment plan is
the fold of the segment exact operators.  Induction on the segment list
using `LevelRecursion.exactInterval_concatPlan` (LR:451); mirror of
`walshArrayRecords_concatSegments` (TR:176). -/
theorem exactInterval_concatSegments_apply {m : ℕ}
    (segs : List (WalshTrajectorySegment m)) (v : EuclideanSpace ℂ (Fin m)) :
    exactInterval (fun t => walshArrayOperator (concatSegmentsPlan segs t)) 0
        (concatSegmentsLen segs) v =
      segs.foldl (fun w seg => exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1 w) v := by
  induction segs generalizing v with
  | nil => rfl
  | cons seg rest ih =>
    have hlen : concatSegmentsLen (seg :: rest) = seg.1 + concatSegmentsLen rest := rfl
    have hdef : concatSegmentsPlan (seg :: rest) =
        concatPlan seg.2 seg.1 (concatSegmentsPlan rest) := rfl
    show exactInterval (fun t => walshArrayOperator (concatSegmentsPlan (seg :: rest) t)) 0
        (concatSegmentsLen (seg :: rest)) v = _
    rw [hlen, hdef, exactInterval_concatPlan]
    simp only [ContinuousLinearMap.comp_apply, List.foldl_cons]
    exact ih _

/-! ## §5 M5: zero-MAC exact identity (design §4/§3 Step 3, proved) -/

/-- M5 (design §4): the exact operator of a zero-coefficient multiply-add
plan (coefficient = literal zero fraction `EmissionAssemble.zeroFrac`, the
public form of `exactFrac2 0` at NA:442) is the identity.  Unconditional at
the exact level. -/
theorem walshArrayOperator_mulAddPlan_zeroFrac_id {m : ℕ} :
    walshArrayOperator (walshArrayMulAddPlan (fun _ : Fin m => zeroFrac) id id) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin m)) := by
  ext v r
  rw [walshArrayOperator_apply]
  simp [walshArrayMulAddPlan, WalshArrayEntry.eval, zeroFrac_value]

/-- Variant-(B) reduction (design §3 Step 3): appending a zero-coefficient
MAC plan does not change the exact action. -/
theorem exactInterval_concatPlan_zeroMulAdd {m : ℕ}
    (p : ℕ → Fin m → WalshArrayEntry (Fin m)) (n₁ : ℕ)
    (v : EuclideanSpace ℂ (Fin m)) (r : Fin m) :
    exactInterval (fun t => walshArrayOperator
        (concatPlan p n₁ (fun _ => walshArrayMulAddPlan
          (fun _ : Fin m => zeroFrac) id id) t)) 0 (n₁ + 1) v r =
      exactInterval (fun t => walshArrayOperator (p t)) 0 n₁ v r := by
  rw [exactInterval_concatPlan]
  simp only [ContinuousLinearMap.comp_apply]
  have h1 : exactInterval (fun t => walshArrayOperator
      ((fun _ => walshArrayMulAddPlan (fun _ : Fin m => zeroFrac) id id) t)) 0 1 =
      walshArrayOperator (walshArrayMulAddPlan (fun _ : Fin m => zeroFrac) id id) := by
    ext w s
    simp [exactInterval]
  rw [h1, walshArrayOperator_mulAddPlan_zeroFrac_id]
  simp

/-! ## §5b Inline `terminalRowEE`/`lvlRowEE` vocabulary (reproved; see header)

`AdaptiveWalshChildExact`/`AdaptiveWalshMStepWire` import this file
(transitively), so their `lvlRowEE`/`terminalRowEE` cannot be imported
back.  **Strided-base revision (e976e1b/550d00b):** `Assemble.baseSeg`
is now the strided transport
`transportSeg (laneEquivOf.symm.trans stridedChartEquiv)
(contractTerminalSegGeneral …)`, so the level-0 row below is the
strided `correctedBaseRowEE` (= `idealRowEE` at level 0, proved
inline in §5b via M3 transport, the same argument as
`AdaptiveWalshSegDefect.correctedBaseSeg_exact_apply` — SegDefect
itself imports this file, so it cannot be imported back either;
`AdaptiveWalshBaseRowDiag` is likewise downstream via
IdealDecomp→MStepAttack).  `LvlBridge` (acyclic) supplies the
`laneLvlStep`/`laneRestrict` copies.  Names are retained
(`lvlRowEE`, `lvlRowEETot`, …) so downstream consumers keep
elaborating, now with true statements; the bridge
`LvlFoldEqIdealFold` is discharged in §10 (`lvlFoldEqIdealFold_proved`).  The definitions and level-0 proofs below are reproved inline
following `AdaptiveWalshMStepWire` §4 (itself verbatim
`AdaptiveWalshMBaseRepair`); the induction is `AdaptiveWalshChildExact`'s,
carried out here.  Names are under `AdaptiveTape.PlanRealizesProd`. -/

/-- `pairEntry` of two 2-bit letters in `Fin 4` val coordinates
(`AdaptiveWalshMBaseRepair.pairEntry_bits`, reproved inline per §4 pattern). -/
theorem pairEntry_bits (b j : Fin 4) :
    KernelPass.pairEntry (PhysicalWalshBase.bits b) (PhysicalWalshBase.bits j) =
      if (b.val % 2 * (j.val % 2) + b.val / 2 * (j.val / 2)) % 2 = 0
        then (1 / 2 : ℚ) else -1 / 2 := by
  fin_cases b <;> fin_cases j <;>
    norm_num [KernelPass.pairEntry, show -(1 / 2 : ℚ) = -1 / 2 by ring] <;> decide

/-- `(SynchronizedPair.w : ℂ)^2 = 1/2`
(`AdaptiveWalshMBaseRepair.w_sq`, reproved inline). -/
theorem w_sq : ((SynchronizedPair.w : ℂ)) * (SynchronizedPair.w : ℂ) = 1 / 2 := by
  unfold SynchronizedPair.w
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- `flatWalsh` on `Fin (2^2)` is `pairEntry` entrywise
(`AdaptiveWalshMBaseRepair.flatWalsh4`, reproved inline). -/
theorem flatWalsh4 (b j : Fin (2 ^ 2)) :
    BoxFin.flatWalsh Finset.univ b j =
      (KernelPass.pairEntry (PhysicalWalshBase.bits ⟨b.val, by omega⟩)
        (PhysicalWalshBase.bits ⟨j.val, by omega⟩) : ℂ) := by
  fin_cases b <;> fin_cases j <;>
    rw [FlatWalshKernel.fullFlat, Fin.prod_univ_two, pairEntry_bits] <;>
    norm_num [FlatWalshKernel.bitFactor, w_sq] <;> decide

/-- `flatWalsh4` transported to `Fin (2^k)`, `k = 2`
(reproved inline). -/
theorem flatWalsh4' {k : ℕ} (hk : k = 2) (b j : Fin (2 ^ k)) :
    BoxFin.flatWalsh Finset.univ b j =
      (KernelPass.pairEntry (PhysicalWalshBase.bits ⟨b.val, by
          have e : (2:ℕ) ^ k = 2 ^ 2 := by rw [hk]
          have hb := b.isLt
          omega⟩)
        (PhysicalWalshBase.bits ⟨j.val, by
          have e : (2:ℕ) ^ k = 2 ^ 2 := by rw [hk]
          have hj := j.isLt
          omega⟩) : ℂ) := by
  subst hk
  exact flatWalsh4 b j

/-- The level-0 terminal row in consecutive-block addressing: output
`(g, b)` reads inputs `4g + j`, `j < 4`, with `pairEntry` coefficients —
what `baseSeg` computes.  (Identical to
`AdaptiveTape.MStepWire.terminalRowEE`/`AdaptiveTape.MBaseRepair.terminalRowEE`,
reproved inline; see header.) -/
noncomputable def terminalRowEE (σ : Shape) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  let g := n / 4
  let b : Fin 4 := ⟨n % 4, Nat.mod_lt _ (by norm_num)⟩
  ∑ j : Fin 4, (KernelPass.pairEntry (PhysicalWalshBase.bits b)
    (PhysicalWalshBase.bits j) : ℂ) * x (4 * g + j.val)

/-- The base segment's exact action at a lane cell, in sum form
(`AdaptiveWalshMBaseRepair.baseSeg_exact_apply_terminalRow`, reproved inline). -/
theorem baseSeg_exact_apply_terminalRow {k a : ℕ} (σ : Shape) (h : σ.level = 0)
    (x0 : Fin (count a σ) → FixedPoint.Record k)
    (v : EuclideanSpace ℂ (Fin (count a σ)))
    (g : Fin (σ.pref * σ.suff)) (b : Fin 4) :
    exactInterval
        (fun t => walshArrayOperator
          ((contractTerminalSegGeneral (a := a) (k := k) σ h x0).2 t))
        0 (contractTerminalSegGeneral (a := a) (k := k) σ h x0).1
        v ((finCongr (count_level_zero σ h).symm).toEmbedding
          (SharedExecution.terminalCells (σ.pref * σ.suff) (g, b))) =
      ∑ j : Fin 4, (KernelPass.pairEntry (PhysicalWalshBase.bits b)
        (PhysicalWalshBase.bits j) : ℂ) *
        v ((finCongr (count_level_zero σ h).symm).toEmbedding
          (SharedExecution.terminalCells (σ.pref * σ.suff) (g, j))) := by
  have hdef : contractTerminalSegGeneral (a := a) (k := k) σ h x0 =
      (SharedExecution.terminalLane (I := Unit) (precision := k)
        (finCongr (count_level_zero σ h).symm).toEmbedding
        (fun _ => x0)).code.segment () := rfl
  rw [hdef]
  have hact := terminalSegGeneral_action
    (finCongr (count_level_zero σ h).symm).toEmbedding x0 v g b
  rw [SharedExecution.Pass.action] at hact
  exact hact

/-- The same identity read back to `ℕ → ℂ` functions along
`WithLp.toLp 2` (`AdaptiveWalshMBaseRepair.baseSeg_exact_apply_terminalRow_apply`,
reproved inline). -/
theorem baseSeg_exact_apply_terminalRow_apply {k : ℕ} (σ : Shape) (h : σ.level = 0)
    (x : ℕ → ℂ) (g : Fin (σ.pref * σ.suff)) (b : Fin 4)
    (hn : 4 * g.val + b.val < count (contractArity k) σ) :
    exactInterval
        (fun t => walshArrayOperator
          ((contractTerminalSegGeneral (a := contractArity k) (k := k) σ h (fun _ => 0)).2 t))
        0 (contractTerminalSegGeneral (a := contractArity k) (k := k) σ h (fun _ => 0)).1
        (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => x j.val))
        ⟨4 * g.val + b.val, hn⟩ =
      ∑ j : Fin 4, (KernelPass.pairEntry (PhysicalWalshBase.bits b)
        (PhysicalWalshBase.bits j) : ℂ) * x (4 * g.val + j.val) := by
  have hidx : ((finCongr (count_level_zero σ h).symm).toEmbedding
      (SharedExecution.terminalCells (σ.pref * σ.suff) (g, b))) =
      ⟨4 * g.val + b.val, hn⟩ := by
    apply Fin.ext
    show (finProdFinEquiv (g, b)).val = 4 * g.val + b.val
    simp [finProdFinEquiv]
    omega
  have hsum : ∀ j : Fin 4,
      ((finCongr (count_level_zero (a := contractArity k) σ h).symm).toEmbedding
        (SharedExecution.terminalCells (σ.pref * σ.suff) (g, j))).val =
      4 * g.val + j.val := by
    intro j
    show (finProdFinEquiv (g, j)).val = 4 * g.val + j.val
    simp [finProdFinEquiv]
    omega
  rw [← hidx]
  rw [baseSeg_exact_apply_terminalRow σ h (fun _ => 0)
    (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => x j.val)) g b]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact congrArg x (hsum j)

/-- At level 0 with `σ.suff = 1`, `terminalRowEE` agrees with
`idealRowEE` (reproved inline). -/
theorem terminalRowEE_eq_idealRowEE_of_suff_one {A : ℕ} (σ : Shape) (h : σ.level = 0)
    (hsuff : σ.suff = 1) (x : ℕ → ℂ) (n : ℕ) :
    terminalRowEE σ x n = idealRowEE A σ x n := by
  have hgrow : grow A σ.level = 2 := by simp [grow, h]
  show (∑ j : Fin 4, (KernelPass.pairEntry (PhysicalWalshBase.bits ⟨n % 4, Nat.mod_lt _ (by norm_num)⟩)
      (PhysicalWalshBase.bits j) : ℂ) * x (4 * (n / 4) + j.val)) =
    idealRowEE A σ x n
  have hgrow2 : (2:ℕ) ^ grow A σ.level = 4 := by rw [hgrow]; norm_num
  simp only [idealRowEE, hsuff]
  refine Fintype.sum_equiv (finCongr hgrow2.symm) _ _ ?_
  intro j
  rw [flatWalsh4' hgrow]
  have hval : n / 1 % 2 ^ grow A σ.level = n % 4 := by
    rw [Nat.div_one, hgrow2]
  congr 1
  · congr 1
    congr 1
    · congr 1
      apply Fin.ext
      exact hval.symm
  · congr 1
    show 4 * (n / 4) + j.val =
      (n / 1 / 2 ^ grow A σ.level * 2 ^ grow A σ.level + j.val) * 1 + n % 1
    rw [hgrow2]
    simp only [Nat.div_one, Nat.mod_one, mul_one, add_zero]
    omega

/-- **The base segment's exact action is `terminalRowEE`.**
At level 0, `Assemble.baseSeg`'s exact action at the cell
`4 * g.val + b.val` is the consecutive-block row
`terminalRowEE σ x (4 * g.val + b.val)` (fold of
`baseSeg_exact_apply_terminalRow_apply` into the definition). -/
theorem baseSeg_exact_apply_eq_terminalRowEE {k : ℕ} (σ : Shape)
    (h : σ.level = 0) (x : ℕ → ℂ) (g : Fin (σ.pref * σ.suff)) (b : Fin 4)
    (hn : 4 * g.val + b.val < count (contractArity k) σ) :
    exactInterval
        (fun t => walshArrayOperator
          ((contractTerminalSegGeneral (a := contractArity k) (k := k) σ h (fun _ => 0)).2 t))
        0 (contractTerminalSegGeneral (a := contractArity k) (k := k) σ h (fun _ => 0)).1
        (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => x j.val))
        ⟨4 * g.val + b.val, hn⟩ =
      terminalRowEE σ x (4 * g.val + b.val) := by
  rw [baseSeg_exact_apply_terminalRow_apply σ h x g b hn]
  show (∑ j : Fin 4, (KernelPass.pairEntry (PhysicalWalshBase.bits b)
      (PhysicalWalshBase.bits j) : ℂ) * x (4 * g.val + j.val)) =
    terminalRowEE σ x (4 * g.val + b.val)
  unfold terminalRowEE
  have hb : (⟨(4 * g.val + b.val) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = b := by
    apply Fin.ext
    simp [Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  rw [hb]
  have hdiv : (4 * g.val + b.val) / 4 = g.val := by omega
  rw [hdiv]

/-! ## §5b' The strided base (`Assemble.baseSeg`, post-e976e1b)

`Assemble.baseSeg` is now
`transportSeg (laneEquivOf.symm.trans stridedChartEquiv)
(contractTerminalSegGeneral … (fun _ => 0))` — SegDefect's
`correctedBaseSeg` with the old consecutive base inlined (defeq by
`rfl`).  We reprove `SegDefect.correctedBaseSeg_exact_apply` here
(SegDefect imports this file, so it cannot be imported back):
M3 transport (`exactInterval_transportSeg_apply`, §3) + the
consecutive action above + `idealRowEE`'s level-0 chart form
(`flatWalsh4'`).  The strided row is `idealRowEE` at level 0;
`BaseRowDiag.correctedBaseRowEE` is definitionally `idealRowEE`. -/

/-- **Chart form of `idealRowEE` at level 0**: at ordinal
`(4 * G + B) * σ.suff + C` with `B < 4`, `C < σ.suff`, the row reads
inputs `(4 * G + j) * σ.suff + C` with `pairEntry (bits B) (bits j)`
coefficients.  (`BaseRowDiag.correctedBaseRowEE_chart`, reproved
inline via `flatWalsh4'`; BaseRowDiag is downstream of this file
via IdealDecomp→MStepAttack.) -/
theorem idealRowEE_zero_chart {A : ℕ} (σ : Shape) (h : σ.level = 0)
    (x : ℕ → ℂ) (G C : ℕ) (B : Fin 4) (hC : C < σ.suff) :
    idealRowEE A σ x ((4 * G + B.val) * σ.suff + C) =
      ∑ j : Fin 4, (KernelPass.pairEntry (PhysicalWalshBase.bits B)
          (PhysicalWalshBase.bits j) : ℂ) *
        x ((4 * G + j.val) * σ.suff + C) := by
  have hgrow : grow A σ.level = 2 := by simp [grow, h]
  have hsuff : 0 < σ.suff := σ.suff_pos
  have hb4 : B.val < 4 := B.isLt
  have h2b : B.val < 2 ^ 2 := by omega
  -- idealRowEE = upstream activeRow (grow) suff; at level 0 grow = 2
  have e1 : idealRowEE A σ x ((4 * G + B.val) * σ.suff + C) =
      OAI.Computability.NearSquareRoot.FlatWalshNode.activeRow 2 σ.suff x
        (((G * 2 ^ 2 + (⟨B.val, h2b⟩ : Fin (2 ^ 2)).val)) * σ.suff + C) := by
    show OAI.Computability.NearSquareRoot.FlatWalshNode.activeRow (grow A σ.level) σ.suff x _ = _
    rw [hgrow]
    congr 1
    show (4 * G + B.val) * σ.suff + C = (G * 2 ^ 2 + B.val) * σ.suff + C
    have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h22]; ring
  rw [e1]
  have e2 := OAI.Computability.NearSquareRoot.FlatWalshNode.activeRow_at
    (k := 2) (suffix := σ.suff) σ.suff_pos x G ⟨C, hC⟩ ⟨B.val, h2b⟩
  rw [e2]
  refine Fintype.sum_equiv (finCongr (show (2 : ℕ) ^ 2 = 4 from by norm_num)) _ _ ?_
  intro j
  rw [flatWalsh4]
  congr 1
  have hidx : (G * 2 ^ 2 + j.val) * σ.suff + (⟨C, hC⟩ : Fin σ.suff).val =
      (4 * G + ((finCongr (show (2 : ℕ) ^ 2 = 4 from by norm_num)) j).val) * σ.suff + C := by
    show (G * 2 ^ 2 + j.val) * σ.suff + C = (4 * G + j.val) * σ.suff + C
    ring
  exact congrArg x hidx

/-- **Cell form of the strided base**: at the strided-chart ordinal
of `(g, b)`, the new `Assemble.baseSeg` exact action is the
consecutive sum at `(g, b)` transported along the strided chart
(M3 transport of the consecutive action).  Reproof of
`SegDefect.correctedBaseSeg_exact_apply_cell` inline. -/
theorem baseSeg_exact_apply_strided_cell {k : ℕ} (σ : Shape) (h : σ.level = 0)
    (x : ℕ → ℂ) (g : Fin (σ.pref * σ.suff)) (b : Fin 4)
    (hnc : 4 * g.val + b.val < count (contractArity k) σ) :
    exactInterval
        (fun t => walshArrayOperator ((Assemble.baseSeg (k := k) σ h).2 t))
        0 (Assemble.baseSeg (k := k) σ h).1
        (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => x j.val))
        (Assemble.stridedChartEquiv (a := contractArity k) σ h (g, b)) =
      ∑ j : Fin 4, (KernelPass.pairEntry (PhysicalWalshBase.bits b)
          (PhysicalWalshBase.bits j) : ℂ) *
        x ((Assemble.stridedChartEquiv (a := contractArity k) σ h (g, j)).val) := by
  classical
  set e : Fin (count (contractArity k) σ) ≃ Fin (count (contractArity k) σ) :=
    (Assemble.laneEquivOf (a := contractArity k) σ h).symm.trans
      (Assemble.stridedChartEquiv (a := contractArity k) σ h) with he
  have htr := exactInterval_transportSeg_apply e
    (contractTerminalSegGeneral (a := contractArity k) (k := k) σ h (fun _ => 0))
    (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => x j.val))
    (Assemble.laneEquivOf (a := contractArity k) σ h (g, b))
  have hcell : e (Assemble.laneEquivOf (a := contractArity k) σ h (g, b)) =
      Assemble.stridedChartEquiv (a := contractArity k) σ h (g, b) := by
    simp [he]
  rw [hcell] at htr
  set y : ℕ → ℂ := fun m => if hm : m < count (contractArity k) σ
    then x (e ⟨m, hm⟩).val else 0 with hy
  have hy_onbank : ∀ m (hm : m < count (contractArity k) σ),
      y m = x (e ⟨m, hm⟩).val := by
    intro m hm; simp [hy, hm]
  have hvec : (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => y j.val) :
        EuclideanSpace ℂ (Fin (count (contractArity k) σ))) =
      WithLp.toLp 2 (fun b' => (WithLp.toLp 2
        (fun j : Fin (count (contractArity k) σ) => x j.val)) (e b')) := by
    ext ⟨t, ht⟩
    show y t = x (e ⟨t, ht⟩).val
    exact hy_onbank t ht
  have hbase := baseSeg_exact_apply_eq_terminalRowEE (k := k) σ h y g b hnc
  have hidx : (⟨4 * g.val + b.val, hnc⟩ : Fin (count (contractArity k) σ)) =
      Assemble.laneEquivOf (a := contractArity k) σ h (g, b) := by
    apply Fin.ext
    rw [Assemble.laneEquivOf_val]
  rw [hidx] at hbase
  rw [hvec] at hbase
  have hsum : terminalRowEE σ y (4 * g.val + b.val) =
      ∑ j : Fin 4, (KernelPass.pairEntry (PhysicalWalshBase.bits b)
          (PhysicalWalshBase.bits j) : ℂ) *
        x ((Assemble.stridedChartEquiv (a := contractArity k) σ h (g, j)).val) := by
    unfold terminalRowEE
    apply Finset.sum_congr rfl
    intro j _
    have hb : (⟨(4 * g.val + b.val) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = b := by
      apply Fin.ext
      simp [Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    rw [hb]
    have hdiv : (4 * g.val + b.val) / 4 = g.val := by omega
    rw [hdiv]
    congr 1
    have hjlt : 4 * g.val + j.val < count (contractArity k) σ := by
      have hcnt : count (contractArity k) σ = (σ.pref * σ.suff) * 4 :=
        count_level_zero σ h
      rw [hcnt]
      have hg := g.isLt; have hj := j.isLt; omega
    rw [hy_onbank _ hjlt]
    congr 1
    have hmem : (⟨4 * g.val + j.val, hjlt⟩ : Fin (count (contractArity k) σ)) =
        Assemble.laneEquivOf (a := contractArity k) σ h (g, j) := by
      apply Fin.ext
      rw [Assemble.laneEquivOf_val]
    have hpre : e (Assemble.laneEquivOf (a := contractArity k) σ h (g, j)) =
        Assemble.stridedChartEquiv (a := contractArity k) σ h (g, j) := by simp [he]
    have heq : e ⟨4 * g.val + j.val, hjlt⟩ =
        Assemble.stridedChartEquiv (a := contractArity k) σ h (g, j) := by
      rw [hmem]; exact hpre
    exact congrArg Fin.val heq
  calc exactInterval
        (fun t => walshArrayOperator ((Assemble.baseSeg (k := k) σ h).2 t))
        0 (Assemble.baseSeg (k := k) σ h).1
        (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => x j.val))
        (Assemble.stridedChartEquiv (a := contractArity k) σ h (g, b))
      = exactInterval (fun t => walshArrayOperator
          ((contractTerminalSegGeneral (a := contractArity k) (k := k) σ h (fun _ => 0)).2 t))
        0 (contractTerminalSegGeneral (a := contractArity k) (k := k) σ h (fun _ => 0)).1
        (WithLp.toLp 2 (fun b' => (WithLp.toLp 2
          (fun j : Fin (count (contractArity k) σ) => x j.val)) (e b')))
        (Assemble.laneEquivOf (a := contractArity k) σ h (g, b)) := htr
    _ = ∑ j : Fin 4, (KernelPass.pairEntry (PhysicalWalshBase.bits b)
          (PhysicalWalshBase.bits j) : ℂ) *
        x ((Assemble.stridedChartEquiv (a := contractArity k) σ h (g, j)).val) :=
      hbase.trans hsum

/-- **The strided base exact action is `idealRowEE` (all ordinals
on-bank).**  Reproof of `SegDefect.correctedBaseSeg_exact_apply`
inline (new `Assemble.baseSeg` is defeq to SegDefect's
`correctedBaseSeg`). -/
theorem baseSeg_exact_apply_strided {k : ℕ} (σ : Shape) (h : σ.level = 0)
    (x : ℕ → ℂ) (n : ℕ) (hn : n < count (contractArity k) σ) :
    exactInterval
        (fun t => walshArrayOperator ((Assemble.baseSeg (k := k) σ h).2 t))
        0 (Assemble.baseSeg (k := k) σ h).1
        (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => x j.val)) ⟨n, hn⟩ =
      idealRowEE (contractArity k) σ x n := by
  have hsuff : 0 < σ.suff := σ.suff_pos
  have hcnt : count (contractArity k) σ =
      (σ.pref * σ.suff) * 4 := count_level_zero σ h
  set G : ℕ := n / σ.suff / 4 with hG
  set B : ℕ := n / σ.suff % 4 with hB
  set C : ℕ := n % σ.suff with hC
  have hB4 : B < 4 := Nat.mod_lt _ (by norm_num)
  have hC4 : C < σ.suff := Nat.mod_lt _ hsuff
  have hn_decomp : (4 * G + B) * σ.suff + C = n := by
    have h1 : (n / σ.suff / 4) * 4 + n / σ.suff % 4 = n / σ.suff := by
      have hh := Nat.div_add_mod (n / σ.suff) 4
      calc (n / σ.suff / 4) * 4 + n / σ.suff % 4
          = 4 * (n / σ.suff / 4) + n / σ.suff % 4 := by ring
        _ = n / σ.suff := hh
    have h2 : (n / σ.suff) * σ.suff + n % σ.suff = n := by
      have hh := Nat.div_add_mod n σ.suff
      calc (n / σ.suff) * σ.suff + n % σ.suff
          = σ.suff * (n / σ.suff) + n % σ.suff := by ring
        _ = n := hh
    calc (4 * G + B) * σ.suff + C
        = (n / σ.suff) * σ.suff + n % σ.suff := by
          have hr : (4 * G + B) * σ.suff + C =
              ((n / σ.suff / 4) * 4 + n / σ.suff % 4) * σ.suff + n % σ.suff := by
            rw [hG, hB, hC]; ring
          rw [hr, h1]
      _ = n := h2
  have hGlt : G * σ.suff + C < σ.pref * σ.suff := by
    have hlt : n < (σ.pref * σ.suff) * 4 := hcnt ▸ hn
    rw [← hn_decomp] at hlt
    have hdiv : 4 * G + B < σ.pref * 4 := by
      by_contra hcon
      push_neg at hcon
      have hle : (σ.pref * 4) * σ.suff ≤ (4 * G + B) * σ.suff :=
        Nat.mul_le_mul_right _ hcon
      have heq : (σ.pref * σ.suff) * 4 = (σ.pref * 4) * σ.suff := by ring
      omega
    have hG4 : G < σ.pref := by omega
    calc G * σ.suff + C < G * σ.suff + σ.suff := by omega
      _ = (G + 1) * σ.suff := by ring
      _ ≤ σ.pref * σ.suff := Nat.mul_le_mul_right _ hG4
  set gfin : Fin (σ.pref * σ.suff) := ⟨G * σ.suff + C, hGlt⟩ with hgfin
  set bfin : Fin 4 := ⟨B, hB4⟩ with hbfin
  have hchart : (Assemble.stridedChartEquiv (a := contractArity k) σ h (gfin, bfin)) =
      ⟨n, hn⟩ := by
    apply Fin.ext
    rw [Assemble.stridedChartEquiv_val]
    have hg1 : gfin.val / σ.suff = G := by
      show (G * σ.suff + C) / σ.suff = G
      have e1 : (G * σ.suff + C) / σ.suff = G + C / σ.suff := by
        rw [Nat.mul_comm G σ.suff, Nat.mul_add_div hsuff]
      rw [e1, Nat.div_eq_of_lt hC4, add_zero]
    have hg2 : gfin.val % σ.suff = C := by
      show (G * σ.suff + C) % σ.suff = C
      have e2 : (G * σ.suff + C) % σ.suff = C % σ.suff := by
        rw [Nat.mul_comm G σ.suff, Nat.mul_add_mod _ _]
      rw [e2, Nat.mod_eq_of_lt hC4]
    rw [hg1, hg2]
    exact hn_decomp
  have hnc : 4 * gfin.val + bfin.val < count (contractArity k) σ := by
    rw [hcnt]
    have hg := gfin.isLt; have hb := bfin.isLt; omega
  have hcell := baseSeg_exact_apply_strided_cell (k := k) σ h x gfin bfin hnc
  rw [hchart] at hcell
  rw [hcell]
  have hchart2 := idealRowEE_zero_chart (A := contractArity k) σ h x G C bfin hC4
  have hbfinval : (bfin : ℕ) = B := rfl
  have hn_decomp' : (4 * G + B) * σ.suff + C = n := hn_decomp
  rw [hbfinval] at hchart2
  rw [hn_decomp'] at hchart2
  rw [hchart2]
  apply Finset.sum_congr rfl
  intro j _
  have hjval : (Assemble.stridedChartEquiv (a := contractArity k) σ h (gfin, j)).val =
      (G * 4 + j.val) * σ.suff + C := by
    rw [Assemble.stridedChartEquiv_val]
    have hg1 : gfin.val / σ.suff = G := by
      show (G * σ.suff + C) / σ.suff = G
      have e1 : (G * σ.suff + C) / σ.suff = G + C / σ.suff := by
        rw [Nat.mul_comm G σ.suff, Nat.mul_add_div hsuff]
      rw [e1, Nat.div_eq_of_lt hC4, add_zero]
    have hg2 : gfin.val % σ.suff = C := by
      show (G * σ.suff + C) % σ.suff = C
      have e2 : (G * σ.suff + C) % σ.suff = C % σ.suff := by
        rw [Nat.mul_comm G σ.suff, Nat.mul_add_mod _ _]
      rw [e2, Nat.mod_eq_of_lt hC4]
    rw [hg1, hg2]; ring
  have hring : (G * 4 + j.val) * σ.suff + C = (4 * G + j.val) * σ.suff + C := by ring
  rw [hjval, hring]


/-- The lane-restricted input as an `ℕ → ℂ` function
(`AdaptiveWalshMStepAttack.laneRestrict`, reproved inline; zero outside
the child bank). -/
noncomputable def laneRestrict {A : ℕ} {σ τ : Shape}
    (e : Fin (count A τ) ↪ Fin (count A σ)) (y : ℕ → ℂ) : ℕ → ℂ :=
  fun t => if ht : t < count A τ then y (e ⟨t, ht⟩).val else 0

/-- The lane-lifted child step for an arbitrary child row `row`
(`AdaptiveWalshChildExact.laneLvlStep`, reproved inline): on the range
of `e` it applies `row` to the lane-restricted input; parked
coordinates (and indices outside the parent bank) are the identity. -/
noncomputable def laneLvlStep {A : ℕ} {σ τ : Shape}
    (e : Fin (count A τ) ↪ Fin (count A σ))
    (row : (ℕ → ℂ) → ℕ → ℂ) (y : ℕ → ℂ) (i : ℕ) : ℂ :=
  if hi : i < count A σ then
    if h : ∃ a, e a = ⟨i, hi⟩ then
      row (laneRestrict e y) (Classical.choose h).val
    else y i
  else y i

/-- **The corrected level-indexed row**
(`AdaptiveWalshChildExact.lvlRowEE`, reproved inline).  Level 0 is
`terminalRowEE`; level `l + 1` is the axis-major fold of lane-lifted
level-`l` child rows — the successor equation is definitional (`rfl`). -/
noncomputable def lvlRowEE (A W : ℕ) :
    ∀ (l : ℕ) (σ : Shape), σ.level = l → W ^ l ∣ σ.pref → (ℕ → ℂ) → ℕ → ℂ
  | 0, σ, _, _, x, n => idealRowEE A σ x n
  | l + 1, σ, h, hd, x, n =>
    (((List.finRange A).flatMap fun axis =>
        (List.finRange W).map fun role =>
          laneLvlStep (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)
            (lvlRowEE A W l (descend A W axis σ) (by simp [descend, h])
              (by
                have hcd := child_divisible (W := W) σ axis (by omega)
                  (by simpa [h] using hd)
                simpa [descend, h] using hcd))).foldl
      (fun y s => s y) x) n

/-- Level 0 of the corrected row is the strided `idealRowEE`. -/
theorem lvlRowEE_zero (A W : ℕ) (σ : Shape) (h : σ.level = 0) (hd : W ^ 0 ∣ σ.pref)
    (x : ℕ → ℂ) (n : ℕ) :
    lvlRowEE A W 0 σ h hd x n = idealRowEE A σ x n := rfl

/-- Level-0 collapse on the `suff = 1` locus. -/
theorem lvlRowEE_zero_eq_idealRowEE_of_suff_one (A W : ℕ) (σ : Shape)
    (h : σ.level = 0) (hd : W ^ 0 ∣ σ.pref) (_hsuff : σ.suff = 1)
    (x : ℕ → ℂ) (n : ℕ) :
    lvlRowEE A W 0 σ h hd x n = idealRowEE A σ x n :=
  lvlRowEE_zero A W σ h hd x n

/-- The one-segment exact readback step on `ℕ → ℂ` functions
(`AdaptiveWalshMStepAttack.exactFn`, reproved inline). -/
noncomputable def exactFn {m : ℕ} (seg : WalshTrajectorySegment m) (y : ℕ → ℂ) :
    ℕ → ℂ :=
  fun i => if hi : i < m then
    (exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1
      (WithLp.toLp 2 (fun j : Fin m => y j.val)) ⟨i, hi⟩)
    else y i

/-- **One successor child, generalized.**
(`AdaptiveWalshChildExact.exactFn_child_eq_laneLvl`, reproved inline;
proof is M2 alone.) -/
theorem exactFn_child_eq_laneLvl {A : ℕ} {σ τ : Shape}
    (e : Fin (count A τ) ↪ Fin (count A σ))
    (cs : WalshTrajectorySegment (count A τ))
    (row : (ℕ → ℂ) → ℕ → ℂ)
    (Hchild : ∀ (y : ℕ → ℂ) (a : Fin (count A τ)),
      exactInterval (fun t => walshArrayOperator (cs.2 t)) 0 cs.1
          (WithLp.toLp 2 (fun j : Fin (count A τ) => y j.val)) a =
        row y a.val)
    (y : ℕ → ℂ) (i : ℕ) :
    exactFn ⟨cs.1, walshLanePlan e cs.2⟩ y i = laneLvlStep e row y i := by
  have hm2 := exactInterval_walshLanePlan_apply e cs.2 cs.1
    (WithLp.toLp 2 (fun j : Fin (count A σ) => y j.val))
  by_cases hi : i < count A σ
  · simp only [exactFn, laneLvlStep, dif_pos hi]
    by_cases h : ∃ a, e a = ⟨i, hi⟩
    · rw [dif_pos h]
      set c := Classical.choose h with hc
      have hc_spec : e c = ⟨i, hi⟩ := Classical.choose_spec h
      have hmain := hm2.1 c
      rw [hc_spec] at hmain
      have hchild := Hchild (laneRestrict e y) c
      have hvec : (WithLp.toLp 2 (fun j : Fin (count A τ) => (laneRestrict e y) j.val) :
            EuclideanSpace ℂ (Fin (count A τ))) =
          WithLp.toLp 2 (fun b => (WithLp.toLp 2 (fun j : Fin (count A σ) => y j.val)) (e b)) := by
        ext ⟨t, ht⟩
        show (laneRestrict e y) t = y (e ⟨t, ht⟩).val
        simp [laneRestrict, ht]
      rw [hvec] at hchild
      exact hmain.trans hchild
    · rw [dif_neg h]
      exact hm2.2 ⟨i, hi⟩ h
  · simp only [exactFn, laneLvlStep, dif_neg hi]

/-- Fold congruence over an axis-major product list
(`AdaptiveWalshMStepAttack.foldl_flatMap_congr`, reproved inline). -/
theorem foldl_flatMap_congr {α β m : ℕ} (la : List (Fin α)) (lw : List (Fin β))
    (f : Fin α → Fin β → WalshTrajectorySegment m)
    (g : Fin α → Fin β → (ℕ → ℂ) → ℕ → ℂ)
    (hstep : ∀ (a : Fin α) (b : Fin β) (y : ℕ → ℂ) (i : ℕ),
      exactFn (f a b) y i = g a b y i)
    (x : ℕ → ℂ) :
    (la.flatMap (fun a => lw.map (f a))).foldl (fun y seg => exactFn seg y) x =
      (la.flatMap (fun a => lw.map (g a))).foldl (fun y s => s y) x := by
  have hinner : ∀ (a : Fin α) (y : ℕ → ℂ),
      (lw.map (f a)).foldl (fun y seg => exactFn seg y) y =
        (lw.map (g a)).foldl (fun y s => s y) y := by
    intro a y
    induction lw generalizing y with
    | nil => rfl
    | cons b lw ih2 =>
      simp only [List.map_cons, List.foldl_cons]
      have hfun : exactFn (f a b) y = g a b y := funext fun i => hstep a b y i
      rw [hfun]
      exact ih2 _
  induction la generalizing x with
  | nil => rfl
  | cons a la ih =>
    simp only [List.flatMap_cons, List.foldl_append]
    rw [hinner]
    exact ih _

/-- **Level-`l` child-exactness in corrected (strided) vocabulary.**
(`AdaptiveWalshChildExact.ChildExactT`, reproved inline; level-0 row
is now `idealRowEE` since `baseSeg` is strided.) -/
def ChildExactT (k l : ℕ) : Prop :=
  ∀ (τ : Shape) (hτ : τ.level = l) (hdτ : (walshBatchWidth k) ^ l ∣ τ.pref)
    (y : ℕ → ℂ) (a : Fin (count (contractArity k) τ)),
    exactInterval
      (fun t => walshArrayOperator
        ((segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l τ hτ hdτ).2 t))
      0 (segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l τ hτ hdτ).1
      (WithLp.toLp 2 (fun j : Fin (count (contractArity k) τ) => y j.val)) a =
    lvlRowEE (contractArity k) (walshBatchWidth k) l τ hτ hdτ y a.val

/-- **Child-exactness at every level in corrected vocabulary,
packaged** (`AdaptiveWalshChildExact.ChildExactAllT`, reproved inline). -/
structure ChildExactAllT where
  childExactT : ∀ {k : ℕ} (l : ℕ), ChildExactT k l

/-- Base case: level-0 child-exactness in terminal vocabulary
(`AdaptiveWalshChildExact.childExactT_zero`, reproved inline;
via `baseSeg_exact_apply_strided` along `segOfLevel_zero`). -/
theorem childExactT_zero {k : ℕ} : ChildExactT k 0 := by
  intro τ hτ hdτ y a
  rw [segOfLevel_zero (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg τ hτ hdτ,
    lvlRowEE_zero]
  exact baseSeg_exact_apply_strided (k := k) τ hτ y a.val a.isLt

/-- The successor segment's exact action is the `childLift` fold of
the lane-lifted child exact actions
(`AdaptiveWalshChildExact.segOfLevel_exact_succ_fold`, reproved inline;
M4 + vector/function readback). -/
theorem segOfLevel_exact_succ_fold {k : ℕ} (l : ℕ) (σ : Shape)
    (h : σ.level = l + 1) (hd : (walshBatchWidth k) ^ (l + 1) ∣ σ.pref)
    (x : ℕ → ℂ) (n : ℕ) (hn : n < count (contractArity k) σ) :
    exactInterval
        (fun t => walshArrayOperator
          ((segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg (l + 1) σ h hd).2 t))
        0 (segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg (l + 1) σ h hd).1
        (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => x j.val)) ⟨n, hn⟩ =
      ((childLift (fun axis role =>
          ⟨(segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
              (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
              (by
                have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                  (by simpa [h] using hd)
                simpa [descend, h] using hcd)).1,
           walshLanePlan (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)
             (segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
               (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
               (by
                 have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                   (by simpa [h] using hd)
                 simpa [descend, h] using hcd)).2⟩)).foldl
        (fun y seg => fun i => if hi : i < count (contractArity k) σ then
          (exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1
            (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => y j.val)) ⟨i, hi⟩)
          else y i)
        x) n := by
  have hseg : segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg (l + 1) σ h hd =
      Assemble.stepSeg l σ h hd (fun axis role =>
        let cs := segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
          (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
          (by have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                (by simpa [h] using hd)
              simpa [descend, h] using hcd)
        ⟨cs.1, walshLanePlan (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role) cs.2⟩) := by
    simp [segOfLevel, h]
  rw [hseg]
  set childSegs := childLift (fun axis role =>
        let cs := segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
          (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
          (by have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                (by simpa [h] using hd)
              simpa [descend, h] using hcd)
        ⟨cs.1, walshLanePlan (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role) cs.2⟩) with hchildSegs
  have hstepseg : (Assemble.stepSeg l σ h hd (fun axis role =>
        let cs := segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
          (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
          (by have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                (by simpa [h] using hd)
              simpa [descend, h] using hcd)
        ⟨cs.1, walshLanePlan (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role) cs.2⟩)) =
      ⟨concatSegmentsLen childSegs, concatSegmentsPlan childSegs⟩ := rfl
  rw [hstepseg]
  show exactInterval (fun t => walshArrayOperator (concatSegmentsPlan childSegs t)) 0
      (concatSegmentsLen childSegs)
      (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => x j.val)) ⟨n, hn⟩ = _
  rw [exactInterval_concatSegments_apply]
  have hread : ∀ (segs : List (WalshTrajectorySegment (count (contractArity k) σ)))
      (y : ℕ → ℂ) (i : ℕ) (hi : i < count (contractArity k) σ),
      (segs.foldl (fun w seg => exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1 w)
        (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => y j.val))) ⟨i, hi⟩ =
      (segs.foldl (fun z seg => fun j => if hj : j < count (contractArity k) σ then
          (exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1
            (WithLp.toLp 2 (fun q : Fin (count (contractArity k) σ) => z q.val)) ⟨j, hj⟩)
          else z j) y) i := by
    intro segs
    induction segs with
    | nil => intro y i hi; rfl
    | cons seg rest ih2 =>
      intro y i hi
      simp only [List.foldl_cons]
      have hvec : exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1
          (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => y j.val)) =
          WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) =>
            (fun q => if hj : q < count (contractArity k) σ then
              (exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1
                (WithLp.toLp 2 (fun r : Fin (count (contractArity k) σ) => y r.val)) ⟨q, hj⟩)
              else y q) j.val) := by
        ext ⟨j, hj⟩
        show (exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1
            (WithLp.toLp 2 (fun r : Fin (count (contractArity k) σ) => y r.val))) ⟨j, hj⟩ =
          (if hj' : j < count (contractArity k) σ then
            (exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1
              (WithLp.toLp 2 (fun r : Fin (count (contractArity k) σ) => y r.val)) ⟨j, hj'⟩)
            else y j)
        rw [dif_pos hj]
      conv_lhs => rw [hvec]
      exact ih2 (fun q => if hj : q < count (contractArity k) σ then
          (exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1
            (WithLp.toLp 2 (fun r : Fin (count (contractArity k) σ) => y r.val)) ⟨q, hj⟩)
          else y q) i hi
  rw [hread]

/-- **The induction step.**
(`AdaptiveWalshChildExact.childExactT_succ_of_childExactT`, reproved inline:
`segOfLevel_exact_succ_fold` + fold congruence + the definitional
successor equation of `lvlRowEE`; cf. the `AdaptiveWalshMStepWire.mStep_of_childDesc`
pattern, with `laneLvlStep`/`lvlRowEE` children in place of
`laneIdealStep`/`idealRowEE` children.) -/
theorem childExactT_succ_of_childExactT {k : ℕ} (l : ℕ)
    (IH : ChildExactT k l) : ChildExactT k (l + 1) := by
  intro σ h hd y a
  have hfold := foldl_flatMap_congr (List.finRange (contractArity k))
    (List.finRange (walshBatchWidth k))
    (fun axis role =>
      (⟨(segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
            (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
            (by
              have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                (by simpa [h] using hd)
              simpa [descend, h] using hcd)).1,
         walshLanePlan (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)
           (segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
             (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
             (by
               have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                 (by simpa [h] using hd)
               simpa [descend, h] using hcd)).2⟩ :
        WalshTrajectorySegment (count (contractArity k) σ)))
    (fun axis role =>
      laneLvlStep (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)
        (lvlRowEE (contractArity k) (walshBatchWidth k) l
          (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
          (by
            have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
              (by simpa [h] using hd)
            simpa [descend, h] using hcd)))
    (fun axis role y' i =>
      exactFn_child_eq_laneLvl
        (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)
        (segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
          (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
          (by
            have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
              (by simpa [h] using hd)
            simpa [descend, h] using hcd))
        (lvlRowEE (contractArity k) (walshBatchWidth k) l
          (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
          (by
            have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
              (by simpa [h] using hd)
            simpa [descend, h] using hcd))
        (fun y'' a' => IH _ _ _ y'' a') y' i)
    y
  rw [segOfLevel_exact_succ_fold l σ h hd y a.val a.isLt]
  exact congrFun hfold a.val

/-- **Child-exactness in terminal vocabulary at every level
(unconditional).**  Induction on `l`. -/
theorem childExactT_all {k : ℕ} : ∀ (l : ℕ), ChildExactT k l := by
  intro l
  induction l with
  | zero => exact childExactT_zero
  | succ l ih => exact childExactT_succ_of_childExactT l ih

/-- **`ChildExactAllT`, unconditionally.** -/
theorem childExactAll_terminal : ChildExactAllT where
  childExactT := fun {k} l => childExactT_all (k := k) l

/-- **M-SEG, corrected (unconditional).**  The `segOfLevel` segment
exact action at every level `l` is `lvlRowEE` — the strided-base fold
through the lane embeddings.  (Was `segOfLevel_exact_eq_idealRowEE (H)`;
breaking rename, see header diff table.  Identical statement to
`AdaptiveWalshChildExact.segOfLevel_exact_eq_lvlRowEE`, reproved inline.) -/
theorem segOfLevel_exact_eq_lvlRowEE {k : ℕ} (l : ℕ) (σ : Shape)
    (h : σ.level = l) (hd : (walshBatchWidth k) ^ l ∣ σ.pref)
    (x : ℕ → ℂ) (n : ℕ) (hn : n < count (contractArity k) σ) :
    exactInterval
        (fun t => walshArrayOperator
          ((segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l σ h hd).2 t))
        0 (segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l σ h hd).1
        (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => x j.val)) ⟨n, hn⟩ =
      lvlRowEE (contractArity k) (walshBatchWidth k) l σ h hd x n :=
  childExactAll_terminal.childExactT l σ h hd x ⟨n, hn⟩

/-! ## §5b'' Inline successor decomposition (cycle-free)

`IdealDecomp.decomp_succ` (downstream: IdealDecomp→MStepAttack→this
file) cannot be imported back here.  Its proof body is inlined
below verbatim (names prefixed `id_`), with a local copy
`laneIdealStep` of `MStepAttack.laneIdealStep` (identical body;
agreement with `laneLvlStep … (idealRowEE …)` is `rfl`).  All other
ingredients are upstream (`FlatWalshNode.chart`/`idealRow_descend`,
`PrecisionFlatWalshNodeChild`) or in modules this file already
imports (`EmissionErrorDischarge.idealRowEE_eq_idealRow`,
`LevelRecursion` chart-volume lemmas). -/
noncomputable def laneIdealStep {A : ℕ} {σ τ : Shape}
    (e : Fin (count A τ) ↪ Fin (count A σ)) (y : ℕ → ℂ) (i : ℕ) : ℂ :=
  if hi : i < count A σ then
    if h : ∃ a, e a = ⟨i, hi⟩ then
      idealRowEE A τ (laneRestrict e y) (Classical.choose h).val
    else y i
  else y i

variable {A W : ℕ} {σ : Shape}

/-! ## §1 The `childLaneEmb` ordinal formula -/

/-- **The explicit `childLaneEmb` formula.**  Unfolding the `finCongr` /
`laneEquiv` construction, the `(axis, role)` lane embedding sends the
child ordinal `j` to parent ordinal `((j / inner) * W + role) * inner +
j % inner` — note: independent of `axis` (the axis enters only through
the child's shape, i.e. the domain type). -/
theorem id_childLaneEmb_val (hσ : 0 < σ.level) (hd : W ^ σ.level ∣ σ.pref)
    (axis : Fin A) (role : Fin W) (j : Fin (count A (descend A W axis σ))) :
    (childLaneEmb σ hσ hd axis role j).val =
      ((j.val / inner A σ) * W + role.val) * inner A σ + j.val % inner A σ := by
  classical
  have hcnt : count A (descend A W axis σ) = groups W σ * inner A σ :=
    child_count σ axis hσ
  have hvol : groups W σ * W * inner A σ = count A σ := by
    rw [show groups W σ * W * inner A σ = W * (groups W σ * inner A σ) by ring,
      ← hcnt]
    exact volume_split σ axis hσ hd
  have hinner : 0 < inner A σ :=
    Nat.mul_pos (by positivity) σ.suff_pos
  unfold childLaneEmb
  simp only [Function.Embedding.coeFn_mk]
  -- `finCongr` is the identity on values; the value is that of
  -- `laneEquiv.symm (role, e1 j)`.
  show ((finCongr hvol)
      ((PhysicalWalsh.ChildLanes.laneEquiv (groups W σ) W (inner A σ)).symm
        (role, (finCongr hcnt) j))).val =
    ((j.val / inner A σ) * W + role.val) * inner A σ + j.val % inner A σ
  have hle : ((PhysicalWalsh.ChildLanes.laneEquiv (groups W σ) W (inner A σ)).symm
        (role, (finCongr hcnt) j)).val =
      (((finCongr hcnt) j).val / inner A σ * W + role.val) * inner A σ +
        ((finCongr hcnt) j).val % inner A σ := by
    have hval : ∀ {m k : ℕ} (u : Fin m) (v : Fin k),
        (finProdFinEquiv (u, v)).val = u.val * k + v.val := by
      intro m k u v
      change v.val + k * u.val = u.val * k + v.val
      ac_rfl
    show (finProdFinEquiv (finProdFinEquiv (((finCongr hcnt) j).divNat, role),
      ((finCongr hcnt) j).modNat)).val = _
    rw [hval, hval]
    -- now: (divNat * W + role) * inner + modNat, and divNat/modNat are / and % by inner
    rfl
  have hfc : ∀ {m n : ℕ} (h : m = n) (x : Fin m), ((finCongr h) x).val = x.val := fun h x => rfl
  rw [hfc hvol, hle, hfc hcnt]

/-! ## §2 The partition: role ranges at fixed axis -/

/-- **Role ranges partition the parent bank (fixed axis).**
For fixed `axis`, the ranges of `childLaneEmb σ … axis role` over
`role : Fin W` are pairwise disjoint and cover `Fin (count A σ)`.
This is ingredient (i) in its correct form: the joint `(axis, role)`
partition is false (axes share ranges); the partition is over `role`
alone, and the axes compose sequentially on the same coordinates. -/
theorem id_lane_ranges_partition (hσ : 0 < σ.level) (hd : W ^ σ.level ∣ σ.pref)
    (axis : Fin A) :
    (∀ (r₁ r₂ : Fin W) (a₁ : Fin (count A (descend A W axis σ)))
        (a₂ : Fin (count A (descend A W axis σ))),
      childLaneEmb σ hσ hd axis r₁ a₁ = childLaneEmb σ hσ hd axis r₂ a₂ → r₁ = r₂) ∧
    (∀ n : Fin (count A σ), ∃ (r : Fin W)
        (a : Fin (count A (descend A W axis σ))),
      childLaneEmb σ hσ hd axis r a = n) := by
  have hinner : 0 < inner A σ := Nat.mul_pos (by positivity) σ.suff_pos
  have hW : 0 < W := by
    by_contra hW0
    push Not at hW0
    interval_cases W
    · -- `W = 0`: `hd : 0 ^ level ∣ pref` with `level > 0` forces `pref = 0`,
      -- contradicting `pref_pos`.
      rw [Nat.zero_pow hσ] at hd
      simp only [Nat.zero_dvd] at hd
      exact absurd hd σ.pref_pos.ne'
  constructor
  · intro r₁ r₂ a₁ a₂ h
    have hv := congrArg Fin.val h
    rw [id_childLaneEmb_val hσ hd axis r₁ a₁, id_childLaneEmb_val hσ hd axis r₂ a₂] at hv
    apply Fin.ext
    -- Both sides are `((q * W + r) * inner + s)`; equal values force `r₁ = r₂`
    -- since `r.val < W` and the remainder mod `inner` agrees.
    have hmod : ((a₁.val / inner A σ) * W + r₁.val) * inner A σ + a₁.val % inner A σ =
        ((a₂.val / inner A σ) * W + r₂.val) * inner A σ + a₂.val % inner A σ := hv
    have hrem : a₁.val % inner A σ = a₂.val % inner A σ := by
      have h1 : (((a₁.val / inner A σ) * W + r₁.val) * inner A σ + a₁.val % inner A σ) %
          inner A σ = a₁.val % inner A σ := by
        rw [Nat.mul_comm ((a₁.val / inner A σ) * W + r₁.val) (inner A σ),
          Nat.mul_add_mod, Nat.mod_mod]
      have h2 : (((a₂.val / inner A σ) * W + r₂.val) * inner A σ + a₂.val % inner A σ) %
          inner A σ = a₂.val % inner A σ := by
        rw [Nat.mul_comm ((a₂.val / inner A σ) * W + r₂.val) (inner A σ),
          Nat.mul_add_mod, Nat.mod_mod]
      rw [hmod] at h1
      exact h1.symm.trans h2
    have hquo : (a₁.val / inner A σ) * W + r₁.val =
        (a₂.val / inner A σ) * W + r₂.val := by
      have h1 : (((a₁.val / inner A σ) * W + r₁.val) * inner A σ + a₁.val % inner A σ) /
          inner A σ = (a₁.val / inner A σ) * W + r₁.val := by
        rw [Nat.mul_comm ((a₁.val / inner A σ) * W + r₁.val) (inner A σ),
          Nat.mul_add_div hinner, Nat.div_eq_of_lt (Nat.mod_lt _ hinner), Nat.add_zero]
      have h2 : (((a₂.val / inner A σ) * W + r₂.val) * inner A σ + a₂.val % inner A σ) /
          inner A σ = (a₂.val / inner A σ) * W + r₂.val := by
        rw [Nat.mul_comm ((a₂.val / inner A σ) * W + r₂.val) (inner A σ),
          Nat.mul_add_div hinner, Nat.div_eq_of_lt (Nat.mod_lt _ hinner), Nat.add_zero]
      rw [hmod] at h1
      exact h1.symm.trans h2
    have hmodW : ((a₁.val / inner A σ) * W + r₁.val) % W = r₁.val := by
      rw [Nat.mul_comm (a₁.val / inner A σ) W, Nat.mul_add_mod,
        Nat.mod_eq_of_lt r₁.isLt]
    have hmodW2 : ((a₂.val / inner A σ) * W + r₂.val) % W = r₂.val := by
      rw [Nat.mul_comm (a₂.val / inner A σ) W, Nat.mul_add_mod,
        Nat.mod_eq_of_lt r₂.isLt]
    rw [← hmodW, ← hmodW2, hquo]
  · intro n
    -- Decompose `n.val = ((n / inner / W) * W + n / inner % W) * inner + n % inner`
    -- and take the child ordinal `a` with `(a / inner, a % inner) =
    -- (n / inner / W, n % inner)`, which lies in the child bank by volume.
    have hinner' : 0 < inner A σ := hinner
    refine ⟨⟨(n.val / inner A σ) % W, Nat.mod_lt _ hW⟩,
      ⟨(n.val / inner A σ / W) * inner A σ + n.val % inner A σ, ?_⟩, ?_⟩
    · -- child bank bound: `count A (descend …) = groups * inner` and
      -- `n.val < count A σ = pref * inner` with `groups * W = pref`.
      have hge : groups W σ * W = σ.pref := groups_mul hσ hd
      have hc : count A (descend A W axis σ) = groups W σ * inner A σ :=
        child_count σ axis hσ
      rw [hc]
      have hn : n.val < σ.pref * inner A σ := n.isLt
      have hdiv : n.val / inner A σ < σ.pref := by
        rw [Nat.div_lt_iff_lt_mul hinner']
        calc n.val < σ.pref * inner A σ := hn
          _ = σ.pref * inner A σ := rfl
      have hdivW : n.val / inner A σ / W < groups W σ := by
        have h1 : n.val / inner A σ / W * W ≤ n.val / inner A σ :=
          Nat.div_mul_le_self _ _
        have h2 : n.val / inner A σ < σ.pref := hdiv
        by_contra hlt
        push Not at hlt
        have h3 : groups W σ * W ≤ n.val / inner A σ / W * W :=
          Nat.mul_le_mul_right W hlt
        rw [hge] at h3
        omega
      have hloc : n.val % inner A σ < inner A σ := Nat.mod_lt _ hinner'
      calc (n.val / inner A σ / W) * inner A σ + n.val % inner A σ
          < (n.val / inner A σ / W) * inner A σ + inner A σ := by omega
        _ = (n.val / inner A σ / W + 1) * inner A σ := by ring
        _ ≤ groups W σ * inner A σ :=
            Nat.mul_le_mul_right _ hdivW
    · apply Fin.ext
      rw [id_childLaneEmb_val hσ hd axis _ _]
      have hloc : n.val % inner A σ < inner A σ := Nat.mod_lt _ hinner'
      have hdecomp : n.val =
          ((n.val / inner A σ / W) * W + (n.val / inner A σ) % W) * inner A σ +
            n.val % inner A σ := by
        have e1 : (inner A σ) * (n.val / inner A σ) + n.val % inner A σ = n.val :=
          Nat.div_add_mod n.val (inner A σ)
        have e2 : W * (n.val / inner A σ / W) + (n.val / inner A σ) % W =
            n.val / inner A σ := Nat.div_add_mod (n.val / inner A σ) W
        have e3 : ((n.val / inner A σ / W) * W + (n.val / inner A σ) % W) * inner A σ +
            n.val % inner A σ =
            (inner A σ) * (W * (n.val / inner A σ / W) + (n.val / inner A σ) % W) +
              n.val % inner A σ := by ring
        rw [e3, e2, e1]
      have h1 : ((n.val / inner A σ / W) * inner A σ + n.val % inner A σ) /
          inner A σ = n.val / inner A σ / W := by
        rw [Nat.mul_comm (n.val / inner A σ / W) (inner A σ),
          Nat.mul_add_div hinner', Nat.div_eq_of_lt hloc, Nat.add_zero]
      have h2 : ((n.val / inner A σ / W) * inner A σ + n.val % inner A σ) %
          inner A σ = n.val % inner A σ := by
        rw [Nat.mul_comm (n.val / inner A σ / W) (inner A σ),
          Nat.mul_add_mod, Nat.mod_mod]
      show (((n.val / inner A σ / W) * inner A σ + n.val % inner A σ) /
            inner A σ * W + (n.val / inner A σ) % W) * inner A σ +
          ((n.val / inner A σ / W) * inner A σ + n.val % inner A σ) % inner A σ =
        n.val
      rw [h1, h2]
      exact hdecomp.symm
/-! ## §3 Chart round-trip (ingredient (iii), the proved half) -/

/-- **Chart coordinates of a stored ordinal.**  Under `0 < σ.level` and
`W ^ σ.level ∣ σ.pref`, the pinned `chart` decomposition of a parent
ordinal `n` has lane `(n / inner) % W`, group `(n / inner) / W`, spectator
`n % σ.suff`, and address `address … ((n / σ.suff) % axisSize)`.  Proved
from `chart_symm_val` + `rowPos_suffix` by injectivity of `chart.symm`:
both sides are ordinals with the same chart preimage description. -/
theorem id_chart_val {a : ℕ} (hσ : 0 < σ.level) (hd : W ^ σ.level ∣ σ.pref)
    (n : Fin (count (a + 1) σ)) :
    (chart a W σ hσ hd n).1.1.val = (n.val / PhysicalWalshNode.inner (a + 1) σ) / W ∧
    (chart a W σ hσ hd n).1.2.1.val = (n.val / PhysicalWalshNode.inner (a + 1) σ) % W ∧
    (chart a W σ hσ hd n).1.2.2.val = n.val % σ.suff ∧
    KernelScaleLayout.rank (chart a W σ hσ hd n).2 =
      ⟨(n.val / σ.suff) % axisSize a σ, Nat.mod_lt _ (by unfold axisSize; positivity)⟩ := by
  classical
  have hW : 0 < W := by
    by_contra h0
    push Not at h0
    interval_cases W
    · rw [Nat.zero_pow hσ] at hd
      simp only [Nat.zero_dvd] at hd
      exact absurd hd σ.pref_pos.ne'
  -- Destructure `chart n` with its definitional equation retained.
  set c := chart a W σ hσ hd n with hc
  obtain ⟨⟨g, r, t⟩, z⟩ := c
  have hchartn : chart a W σ hσ hd n = ((g, r, t), z) := hc.symm
  have hn : n = (chart a W σ hσ hd).symm ((g, r, t), z) := by
    rw [← hchartn]
    exact (Equiv.symm_apply_apply (chart a W σ hσ hd) n).symm
  subst hn
  have hval := chart_symm_val a W σ hσ hd g r t z
  have hsuf := rowPos_suffix a σ (g.val * W + r.val) z t
  have hinner : PhysicalWalshNode.inner (a + 1) σ = axisSize a σ * σ.suff :=
    inner_eq a σ hσ
  have hpos : 0 < axisSize a σ := by unfold axisSize; positivity
  have hrank : (KernelScaleLayout.rank z).val < axisSize a σ :=
    (KernelScaleLayout.rank z).isLt
  -- The four coordinates, by rewriting `n.val` via `chart_symm_val`.
  -- `n.val / σ.suff = g.val * W * axisSize + r.val * axisSize + rank z`
  -- (from `rowPos_suffix.2` and `chart_symm_val`).
  have hns : ((chart a W σ hσ hd).symm ((g, r, t), z)).val / σ.suff =
      (g.val * W + r.val) * axisSize a σ + (KernelScaleLayout.rank z).val := by
    rw [hval]; exact hsuf.2
  have hninner : ((chart a W σ hσ hd).symm ((g, r, t), z)).val /
      PhysicalWalshNode.inner (a + 1) σ = g.val * W + r.val := by
    rw [hval, hinner]
    have e : rowPos a σ (g.val * W + r.val) z t =
        ((g.val * W + r.val) * axisSize a σ + (KernelScaleLayout.rank z).val) * σ.suff +
          t.val := rfl
    rw [e, Nat.mul_comm ((g.val * W + r.val) * axisSize a σ +
        (KernelScaleLayout.rank z).val) σ.suff,
      show (σ.suff * ((g.val * W + r.val) * axisSize a σ +
          (KernelScaleLayout.rank z).val) + t.val) / (axisSize a σ * σ.suff) =
        ((g.val * W + r.val) * axisSize a σ + (KernelScaleLayout.rank z).val) /
          axisSize a σ by
        rw [Nat.mul_comm (axisSize a σ) σ.suff, ← Nat.div_div_eq_div_mul,
          Nat.mul_add_div σ.suff_pos, Nat.div_eq_of_lt t.isLt, Nat.add_zero],
      Nat.mul_comm (g.val * W + r.val) (axisSize a σ), Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hrank, Nat.add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show g.val = _
    rw [hninner, Nat.mul_comm g.val W, Nat.mul_add_div hW, Nat.div_eq_of_lt r.isLt,
      Nat.add_zero]
  · show r.val = _
    rw [hninner, Nat.mul_comm g.val W, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  · show t.val = _
    rw [hval, hsuf.1]
  · apply Fin.ext
    show (KernelScaleLayout.rank z).val =
      (((chart a W σ hσ hd).symm ((g, r, t), z)).val / σ.suff) % axisSize a σ
    rw [hns]
    show (KernelScaleLayout.rank z).val =
      ((g.val * W + r.val) * axisSize a σ + (KernelScaleLayout.rank z).val) %
        axisSize a σ
    rw [Nat.add_comm ((g.val * W + r.val) * axisSize a σ) (KernelScaleLayout.rank z).val,
      Nat.mul_comm ((g.val * W + r.val)) (axisSize a σ), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hrank]

/-! ## §4 One lane step at a chart ordinal (the per-axis identity)

This is `idealRow_descend` transported along `id_childLaneEmb_val` and
`chart_symm_val`: at the parent ordinal `chart⁻¹ (g, role, t, z)`, the
lane-lifted child step applies the pinned axis coefficient sum, with the
input read at the same `(g, role, t)` chart lane.  This is ingredient
(iii) in its proved form: the `rowPos`/`chart` round-trip under `hd` is
`id_chart_val` (§3) together with `rowPos_div`/`rowPos_mod`. -/

/-- Generic on-range evaluation of `laneIdealStep`: at a coordinate in the
range of `e`, the step is the child's `idealRowEE` on the restricted input. -/
theorem id_laneIdealStep_apply_of_mem {A : ℕ} {σ τ : Shape}
    (e : Fin (count A τ) ↪ Fin (count A σ)) (y : ℕ → ℂ)
    (c : Fin (count A τ)) :
    laneIdealStep e y (e c).val = idealRowEE A τ (laneRestrict e y) c.val := by
  have hi : (e c).val < count A σ := (e c).isLt
  have hex : ∃ a, e a = ⟨(e c).val, hi⟩ := ⟨c, Fin.eta _ _⟩
  have hchoose : Classical.choose hex = c :=
    e.injective (Classical.choose_spec hex)
  simp only [laneIdealStep, dite_eq_left hi, dite_eq_left hex, hchoose]

/-- `laneRestrict` at a child ordinal is the parent read along `e`. -/
theorem id_laneRestrict_apply {A : ℕ} {σ τ : Shape}
    (e : Fin (count A τ) ↪ Fin (count A σ)) (y : ℕ → ℂ) (m : ℕ)
    (hm : m < count A τ) :
    laneRestrict e y m = y (e ⟨m, hm⟩).val := by
  simp [laneRestrict, hm]

/-- The child ordinal of a chart lane point, and its bound in the child
bank: `rowPos a σ g u t < count (a+1) (descend …)` since
`count (descend …) = groups * inner` and `g < groups`. -/
theorem id_rowPos_lt_childCount {a W : ℕ} {σ : Shape} (hσ : 0 < σ.level)
    (axis : Fin (a + 1)) (g : Fin (groups W σ)) (u : NodeAddress a σ)
    (t : Fin σ.suff) :
    rowPos a σ g.val u t < count (a + 1) (descend (a + 1) W axis σ) := by
  have hcnt : count (a + 1) (descend (a + 1) W axis σ) =
      groups W σ * PhysicalWalshNode.inner (a + 1) σ := child_count σ axis hσ
  rw [hcnt, rowPos_block a σ hσ g.val u t]
  have hloc := rowPos_local_lt a σ hσ u t
  have hg : g.val + 1 ≤ groups W σ := g.isLt
  calc g.val * PhysicalWalshNode.inner (a + 1) σ + rowPos a σ 0 u t
      < g.val * PhysicalWalshNode.inner (a + 1) σ +
          PhysicalWalshNode.inner (a + 1) σ := by omega
    _ = (g.val + 1) * PhysicalWalshNode.inner (a + 1) σ := by ring
    _ ≤ groups W σ * PhysicalWalshNode.inner (a + 1) σ :=
        Nat.mul_le_mul_right _ hg

/-- `childLaneEmb` sends the child ordinal of `(g, u, t)` to the parent
chart ordinal of `(g, role, t, u)`. -/
theorem id_childLaneEmb_rowPos {a W : ℕ} {σ : Shape} (hσ : 0 < σ.level)
    (hd : W ^ σ.level ∣ σ.pref) (axis : Fin (a + 1)) (role : Fin W)
    (g : Fin (groups W σ)) (u : NodeAddress a σ) (t : Fin σ.suff) :
    (childLaneEmb σ hσ hd axis role
      ⟨rowPos a σ g.val u t, id_rowPos_lt_childCount hσ axis g u t⟩).val =
    ((chart a W σ hσ hd).symm ((g, role, t), u)).val := by
  rw [id_childLaneEmb_val hσ hd axis role, rowPos_div a σ hσ g.val u t,
    rowPos_mod a σ hσ g.val u t, chart_symm_val a W σ hσ hd g role t u,
    rowPos_block a σ hσ (g.val * W + role.val) u t]

/-- **One axis step at a chart ordinal.**  The lane-lifted child ideal step
for `(axis, role)`, read at `chart⁻¹ (g, role, t, z)`, is the pinned axis
sum over the parent address space at the same lane.  Spectators `g, t` and
the lane `role` are parked.  This reproves the needed specialisation of
`AdaptiveTape.idealRow_axis` (AxisOrdinal) directly from the pinned
upstream `idealRow_descend`; the two cannot be co-imported (see header). -/
theorem id_laneIdealStep_chart {a W : ℕ} {σ : Shape} (hσ : 0 < σ.level)
    (hd : W ^ σ.level ∣ σ.pref) (axis : Fin (a + 1)) (role : Fin W)
    (y : ℕ → ℂ) (g : Fin (groups W σ)) (t : Fin σ.suff)
    (z : NodeAddress a σ) :
    laneIdealStep (childLaneEmb σ hσ hd axis role) y
        ((chart a W σ hσ hd).symm ((g, role, t), z)).val =
      ∑ u : NodeAddress a σ,
        BoxFin.flatWalsh (FlatWalshKernel.laneBits a ((a + 1) ^ (σ.level - 1)) axis)
          (KernelScaleLayout.rank z) (KernelScaleLayout.rank u) *
          y ((chart a W σ hσ hd).symm ((g, role, t), u)).val := by
  classical
  set e := childLaneEmb σ hσ hd axis role with he
  set c : Fin (count (a + 1) (descend (a + 1) W axis σ)) :=
    ⟨rowPos a σ g.val z t, id_rowPos_lt_childCount hσ axis g z t⟩ with hc
  have hcoord : (e c).val = ((chart a W σ hσ hd).symm ((g, role, t), z)).val :=
    id_childLaneEmb_rowPos hσ hd axis role g z t
  rw [← hcoord, id_laneIdealStep_apply_of_mem]
  -- Now the child ideal row at `rowPos a σ g.val z t`.
  have hEE : idealRowEE (a + 1) (descend (a + 1) W axis σ) (laneRestrict e y) c.val =
      idealRow (a + 1) (descend (a + 1) W axis σ) (laneRestrict e y)
        (rowPos a σ g.val z t) := by
    rw [show c.val = rowPos a σ g.val z t from rfl,
      AdaptiveTape.EmissionErrorDischarge.idealRowEE_eq_idealRow]
  rw [hEE, idealRow_descend a W σ axis g.val t z (laneRestrict e y)]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  rw [id_laneRestrict_apply e y (rowPos a σ g.val u t) (id_rowPos_lt_childCount hσ axis g u t),
    id_childLaneEmb_rowPos hσ hd axis role g u t]


/-! ## §5 Coefficient composition: foldr axis product = full Walsh product

`Plan.eval` of `.child a` is `∏ c, childEntry a (y c) (x c)` and of
`.seq p q` is the matrix product; `fullConversion axes` folds `.child`
over `axes` from the right with `identity = .mix (fun _ _ => (1, 0))`.
We prove: (a) the foldr chain applied to any row `acc` is the evaluation
matrix of `fullConversion` applied to `acc` (induction on the axis
list, unfolding `.seq`/`.child`/`.mix` entries); (b) for the full axis
list `List.finRange A`, upstream `KernelPass.fullConversion_correct`
identifies that matrix with `target A 1 h`. -/


/-- Evaluation of `(.child a).seq (fullConversion rest)` at row `(0, w)`,
column `(0, k)`, as a sum over addresses. -/
theorem id_eval_child_seq_apply {A h : ℕ} (a : Fin A) (rest : List (Fin A))
    (w k : KernelPass.Addr A h) :
    ((KernelPass.Plan.eval (A := A) h (.child a) *
      (KernelPass.fullConversion rest).eval h)
        (⟨0, w⟩ : Fin 1 × KernelPass.Addr A h) (⟨0, k⟩ : Fin 1 × KernelPass.Addr A h)) =
      ∑ m : KernelPass.Addr A h, (∏ t, KernelPass.childEntry a (w t) (m t)) *
        (KernelPass.fullConversion rest).eval h
          (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h) (⟨0, k⟩ : Fin 1 × KernelPass.Addr A h) := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Fin.isValue, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun m _ => ?_
  rfl

/-- The foldr axis chain is the `fullConversion` evaluation matrix. -/
theorem id_foldr_chain_eq_eval {A h : ℕ} (axes : List (Fin A))
    (acc : KernelPass.Addr A h → ℚ) (w : KernelPass.Addr A h) :
    (axes.foldr (fun axis acc => fun x => ∑ m : KernelPass.Addr A h,
        (∏ t, KernelPass.childEntry axis (x t) (m t)) * acc m) acc) w =
      ∑ m : KernelPass.Addr A h,
        (KernelPass.fullConversion axes).eval h (⟨0, w⟩ : Fin 1 × KernelPass.Addr A h)
          (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h) * acc m := by
  classical
  induction axes generalizing acc w with
  | nil =>
    simp only [List.foldr_nil]
    show acc w = ∑ m : KernelPass.Addr A h,
      KernelPass.Plan.eval (A := A) h KernelPass.identity
        (⟨0, w⟩ : Fin 1 × KernelPass.Addr A h) (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h) * acc m
    have hid : ∀ x y : KernelPass.Addr A h,
        KernelPass.Plan.eval (A := A) h KernelPass.identity
            (⟨0, x⟩ : Fin 1 × KernelPass.Addr A h) (⟨0, y⟩ : Fin 1 × KernelPass.Addr A h) =
          if y = x then 1 else 0 := by
      intro x y
      show (if y = x then KernelPass.value (1, 0) else 0) = _
      by_cases hxy : y = x <;> simp [hxy, KernelPass.value]
    rw [Finset.sum_congr rfl (g := fun m => (if m = w then (1 : ℚ) else 0) * acc m)
      (fun m _ => by rw [hid w m])]
    simp
  | cons a rest ih =>
    show (∑ m : KernelPass.Addr A h,
        (∏ t, KernelPass.childEntry a (w t) (m t)) *
          (rest.foldr (fun axis acc => fun x => ∑ m : KernelPass.Addr A h,
              (∏ t, KernelPass.childEntry axis (x t) (m t)) * acc m) acc) m) =
      ∑ m : KernelPass.Addr A h,
        ((KernelPass.Plan.eval (A := A) h (.child a) *
          (KernelPass.fullConversion rest).eval h)
            (⟨0, w⟩ : Fin 1 × KernelPass.Addr A h)
            (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h)) * acc m
    have hih : ∀ m : KernelPass.Addr A h,
        (rest.foldr (fun axis acc => fun x => ∑ m' : KernelPass.Addr A h,
            (∏ t, KernelPass.childEntry axis (x t) (m' t)) * acc m') acc) m =
          ∑ k : KernelPass.Addr A h,
            (KernelPass.fullConversion rest).eval h
              (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h)
              (⟨0, k⟩ : Fin 1 × KernelPass.Addr A h) * acc k := fun m => ih acc m
    -- Rewrite each foldr term by the induction hypothesis, expand, swap sums.
    have hexp : ∀ m : KernelPass.Addr A h,
        (∏ t, KernelPass.childEntry a (w t) (m t)) *
            ∑ k : KernelPass.Addr A h,
              (KernelPass.fullConversion rest).eval h
                (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h)
                (⟨0, k⟩ : Fin 1 × KernelPass.Addr A h) * acc k =
          ∑ k : KernelPass.Addr A h,
            ((∏ t, KernelPass.childEntry a (w t) (m t)) *
              (KernelPass.fullConversion rest).eval h
                (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h)
                (⟨0, k⟩ : Fin 1 × KernelPass.Addr A h)) * acc k := by
      intro m
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    calc (∑ m : KernelPass.Addr A h,
          (∏ t, KernelPass.childEntry a (w t) (m t)) *
            (rest.foldr (fun axis acc => fun x => ∑ m' : KernelPass.Addr A h,
                (∏ t, KernelPass.childEntry axis (x t) (m' t)) * acc m') acc) m)
        = ∑ m : KernelPass.Addr A h, ∑ k : KernelPass.Addr A h,
            ((∏ t, KernelPass.childEntry a (w t) (m t)) *
              (KernelPass.fullConversion rest).eval h
                (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h)
                (⟨0, k⟩ : Fin 1 × KernelPass.Addr A h)) * acc k := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hih m, hexp m]
      _ = ∑ k : KernelPass.Addr A h, ∑ m : KernelPass.Addr A h,
            ((∏ t, KernelPass.childEntry a (w t) (m t)) *
              (KernelPass.fullConversion rest).eval h
                (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h)
                (⟨0, k⟩ : Fin 1 × KernelPass.Addr A h)) * acc k :=
          Finset.sum_comm
      _ = ∑ m : KernelPass.Addr A h,
            ((KernelPass.Plan.eval (A := A) h (.child a) *
              (KernelPass.fullConversion rest).eval h)
                (⟨0, w⟩ : Fin 1 × KernelPass.Addr A h)
                (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h)) * acc m := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [id_eval_child_seq_apply a rest w k, Finset.sum_mul]

/-- **The ℚ foldr axis-chain applied to a row is the full Walsh sum.** -/
theorem id_axisChainCoeff_eq_full {A h : ℕ}
    (v : KernelPass.Addr A h → ℚ) (z : KernelPass.Addr A h) :
    ((List.finRange A).foldr
      (fun axis acc => fun w => ∑ m : KernelPass.Addr A h,
        (∏ t, KernelPass.childEntry axis (w t) (m t)) * acc m) v) z =
      ∑ w : KernelPass.Addr A h, (∏ t, ∏ j, KernelPass.pairEntry (z t j) (w t j)) *
        v w := by
  classical
  rw [id_foldr_chain_eq_eval]
  have hcorr := KernelPass.fullConversion_correct A h
  rw [hcorr]
  refine Finset.sum_congr rfl fun m _ => ?_
  show KernelPass.target A 1 h (⟨0, z⟩ : Fin 1 × KernelPass.Addr A h)
      (⟨0, m⟩ : Fin 1 × KernelPass.Addr A h) * v m =
    (∏ t, ∏ j, KernelPass.pairEntry (z t j) (m t j)) * v m
  simp [KernelPass.target]

/-! ## §6 The fold at a chart ordinal, and the decomposition

Fix the lane `(g, role, t)`.  A step `laneIdealStep (childLaneEmb … axis
role')` with `role' ≠ role` is the identity at the chart ordinal
`chart⁻¹ (g, role, t, z)`: its range is the `role'`-lane, disjoint from
the `role`-lane (role ranges partition, §2, via `id_childLaneEmb_val` +
`id_chart_val`).  A step with `role' = role` is, by `id_laneIdealStep_chart`
(§4), the pinned axis sum.  Hence the `(axis, role)` fold at that
ordinal is the `axis`-fold of the axis sums; collapsing the nested sums
(`Finset.sum_comm` repeatedly, as in §5) gives the chain sum with the
foldr coefficient, which §5 identifies with the full Walsh sum.  The
parent row at the same ordinal is that sum by
`idealRowEE_eq_idealRow` + `ordinalIdeal` (`activeRow_at`). -/

/-- A lane step at a different role is the identity at a chart ordinal
of this role. -/
theorem id_laneIdealStep_ne_role {a W : ℕ} {σ : Shape} (hσ : 0 < σ.level)
    (hd : W ^ σ.level ∣ σ.pref) (axis : Fin (a + 1)) {role role' : Fin W}
    (hrr : role' ≠ role) (y : ℕ → ℂ) (g : Fin (groups W σ)) (t : Fin σ.suff)
    (z : NodeAddress a σ) :
    laneIdealStep (childLaneEmb σ hσ hd axis role') y
        ((chart a W σ hσ hd).symm ((g, role, t), z)).val =
      y ((chart a W σ hσ hd).symm ((g, role, t), z)).val := by
  classical
  have hi : ((chart a W σ hσ hd).symm ((g, role, t), z)).val < count (a + 1) σ :=
    ((chart a W σ hσ hd).symm ((g, role, t), z)).isLt
  have hnex : ¬ ∃ c, childLaneEmb σ hσ hd axis role' c =
      ⟨((chart a W σ hσ hd).symm ((g, role, t), z)).val, hi⟩ := by
    rintro ⟨c, hc⟩
    have hval := congrArg Fin.val hc
    rw [id_childLaneEmb_val hσ hd axis role' c] at hval
    have hchart := (id_chart_val hσ hd ((chart a W σ hσ hd).symm ((g, role, t), z))).2.1
    have hsymm : chart a W σ hσ hd ((chart a W σ hσ hd).symm ((g, role, t), z)) =
        ((g, role, t), z) := Equiv.apply_symm_apply _ _
    rw [hsymm] at hchart
    have hinner : 0 < PhysicalWalshNode.inner (a + 1) σ :=
      Nat.mul_pos (by positivity) σ.suff_pos
    have hmod : ((c.val / PhysicalWalshNode.inner (a + 1) σ) * W + role'.val) *
        PhysicalWalshNode.inner (a + 1) σ + c.val % PhysicalWalshNode.inner (a + 1) σ =
        ((chart a W σ hσ hd).symm ((g, role, t), z)).val := hval
    have hdiv : (((c.val / PhysicalWalshNode.inner (a + 1) σ) * W + role'.val) *
        PhysicalWalshNode.inner (a + 1) σ + c.val % PhysicalWalshNode.inner (a + 1) σ) /
        PhysicalWalshNode.inner (a + 1) σ =
        (c.val / PhysicalWalshNode.inner (a + 1) σ) * W + role'.val := by
      rw [Nat.mul_comm ((c.val / PhysicalWalshNode.inner (a + 1) σ) * W + role'.val)
          (PhysicalWalshNode.inner (a + 1) σ), Nat.mul_add_div hinner,
        Nat.div_eq_of_lt (Nat.mod_lt _ hinner), Nat.add_zero]
    have hchart' : ((chart a W σ hσ hd).symm ((g, role, t), z)).val /
        PhysicalWalshNode.inner (a + 1) σ % W = role.val := hchart.symm
    rw [hmod] at hdiv
    have hmodW : ((c.val / PhysicalWalshNode.inner (a + 1) σ) * W + role'.val) % W =
        role'.val := by
      rw [Nat.mul_comm (c.val / PhysicalWalshNode.inner (a + 1) σ) W, Nat.mul_add_mod,
        Nat.mod_eq_of_lt role'.isLt]
    have hfin : role' = role := by
      apply Fin.ext
      show role'.val = role.val
      rw [← hmodW, ← hdiv]
      exact hchart'
    exact hrr hfin
  simp only [laneIdealStep, dite_eq_left hi, dite_eq_right hnex]

/-- The parent ideal row at a chart ordinal, in `flatWalsh univ` form. -/
theorem id_idealRowEE_chart {a W : ℕ} {σ : Shape} (hσ : 0 < σ.level)
    (hd : W ^ σ.level ∣ σ.pref) (x : ℕ → ℂ) (g : Fin (groups W σ))
    (role : Fin W) (t : Fin σ.suff) (z : NodeAddress a σ) :
    idealRowEE (a + 1) σ x ((chart a W σ hσ hd).symm ((g, role, t), z)).val =
      ∑ u : NodeAddress a σ,
        BoxFin.flatWalsh Finset.univ (KernelScaleLayout.rank z)
          (KernelScaleLayout.rank u) *
          x ((chart a W σ hσ hd).symm ((g, role, t), u)).val := by
  classical
  have hval := chart_symm_val a W σ hσ hd g role t z
  have hEE : idealRowEE (a + 1) σ x ((chart a W σ hσ hd).symm ((g, role, t), z)).val =
      FlatWalshNode.idealRow (a + 1) σ x (rowPos a σ (g.val * W + role.val) z t) := by
    rw [AdaptiveTape.EmissionErrorDischarge.idealRowEE_eq_idealRow, hval]
  rw [hEE]
  have hgrow : grow (a + 1) σ.level = (a + 1) * (2 * (a + 1) ^ (σ.level - 1)) := by
    unfold grow
    conv_lhs => rw [← Nat.sub_add_cancel hσ]
    rw [pow_succ]
    ring
  have haxis : axisSize a σ = 2 ^ grow (a + 1) σ.level := by
    unfold axisSize
    rw [hgrow]
  -- Transport everything to the `grow` width by casting along `hgrow` at
  -- the level of the *statement*: define the cast `Fin` points.
  set rz : Fin (2 ^ grow (a + 1) σ.level) :=
    ⟨(KernelScaleLayout.rank z).val, hgrow.symm ▸ (KernelScaleLayout.rank z).isLt⟩ with hrz
  have hrzval : rz.val = (KernelScaleLayout.rank z).val := rfl
  have hmain : FlatWalshNode.idealRow (a + 1) σ x (rowPos a σ (g.val * W + role.val) z t) =
      ∑ i : Fin (2 ^ grow (a + 1) σ.level),
        BoxFin.flatWalsh Finset.univ rz i *
          x (((g.val * W + role.val) * 2 ^ grow (a + 1) σ.level + i.val) * σ.suff + t.val) := by
    have h1 : rowPos a σ (g.val * W + role.val) z t =
        ((g.val * W + role.val) * 2 ^ grow (a + 1) σ.level + rz.val) * σ.suff + t.val := by
      show ((g.val * W + role.val) * axisSize a σ +
        (KernelScaleLayout.rank z).val) * σ.suff + t.val = _
      rw [haxis, hrzval]
    rw [h1]
    exact activeRow_at _ _ σ.suff_pos x (g.val * W + role.val) t rz
  rw [hmain]
  -- Reindex by the equiv `Fin (2^grow) ≃ Addr`.
  set hequiv : Fin (2 ^ grow (a + 1) σ.level) ≃ NodeAddress a σ :=
    (finCongr (by rw [hgrow])).trans (KernelScaleLayout.addressEquiv a _) with hhequiv
  have hsymmval : ∀ u : NodeAddress a σ, (hequiv.symm u).val =
      (KernelScaleLayout.rank u).val := fun u => rfl
  rw [← hequiv.symm.sum_comp (fun i : Fin (2 ^ grow (a + 1) σ.level) =>
    BoxFin.flatWalsh Finset.univ rz i *
      x (((g.val * W + role.val) * 2 ^ grow (a + 1) σ.level + i.val) * σ.suff + t.val))]
  refine Finset.sum_congr rfl fun u _ => ?_
  -- The two `flatWalsh univ` entries agree: both unfold to the same
  -- `if offBits … then w^card * (-1)^overlap else 0` computed from the
  -- same `.val`s; `offBits`/`physicalOverlap`/`card` only see `.val`s
  -- and the width, and the widths are equal by `hgrow`.
  have hflat : BoxFin.flatWalsh Finset.univ rz (hequiv.symm u) =
      BoxFin.flatWalsh Finset.univ (KernelScaleLayout.rank z)
        (KernelScaleLayout.rank u) := by
    have e1 : rz = ⟨(KernelScaleLayout.rank z).val,
        hgrow.symm ▸ (KernelScaleLayout.rank z).isLt⟩ := rfl
    have e2 : hequiv.symm u = ⟨(KernelScaleLayout.rank u).val,
        hgrow.symm ▸ (KernelScaleLayout.rank u).isLt⟩ := Fin.ext (hsymmval u)
    rw [e1, e2]
    unfold BoxFin.flatWalsh
    simp only [Matrix.of_apply]
    by_cases hoff : BoxFin.offBits (Finset.univ : Finset (Fin (grow (a + 1) σ.level)))
        (⟨(KernelScaleLayout.rank z).val, hgrow.symm ▸ (KernelScaleLayout.rank z).isLt⟩ :
          Fin (2 ^ grow (a + 1) σ.level))
        (⟨(KernelScaleLayout.rank u).val, hgrow.symm ▸ (KernelScaleLayout.rank u).isLt⟩ :
          Fin (2 ^ grow (a + 1) σ.level))
    · have hoff' : BoxFin.offBits
          (Finset.univ : Finset (Fin ((a + 1) * (2 * (a + 1) ^ (σ.level - 1)))))
          (KernelScaleLayout.rank z) (KernelScaleLayout.rank u) := by
        intro p hp
        exact (hp (Finset.mem_univ p)).elim
      simp only [hoff, hoff', if_true]
      have hcardpow : (Finset.univ : Finset (Fin (grow (a + 1) σ.level))).card =
          (Finset.univ : Finset (Fin ((a + 1) * (2 * (a + 1) ^ (σ.level - 1))))).card := by
        rw [hgrow]
      rw [hcardpow]
      congr 1
      have hcard : (Finset.univ.filter (fun p : Fin (grow (a + 1) σ.level) =>
            (⟨(KernelScaleLayout.rank z).val,
              hgrow.symm ▸ (KernelScaleLayout.rank z).isLt⟩ :
              Fin (2 ^ grow (a + 1) σ.level)).val.testBit p.val ∧
            (⟨(KernelScaleLayout.rank u).val,
              hgrow.symm ▸ (KernelScaleLayout.rank u).isLt⟩ :
              Fin (2 ^ grow (a + 1) σ.level)).val.testBit p.val)).card =
          (Finset.univ.filter (fun p : Fin ((a + 1) * (2 * (a + 1) ^ (σ.level - 1))) =>
            (KernelScaleLayout.rank z).val.testBit p.val ∧
            (KernelScaleLayout.rank u).val.testBit p.val)).card := by
        apply Finset.card_bij (fun p _ => ⟨p.val, by rw [← hgrow]; exact p.isLt⟩)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
        · intro p _ q _ h
          simp only [Fin.mk.injEq] at h
          exact Fin.ext h
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          refine ⟨⟨p.val, by rw [hgrow]; exact p.isLt⟩, ?_, rfl⟩
          exact hp
      unfold BoxFin.physicalOverlap
      exact congrArg (fun n => (-1 : ℂ) ^ n) hcard
    · have hoff' : ¬ BoxFin.offBits
          (Finset.univ : Finset (Fin ((a + 1) * (2 * (a + 1) ^ (σ.level - 1)))))
          (KernelScaleLayout.rank z) (KernelScaleLayout.rank u) := by
        intro hcontra
        apply hoff
        intro p hp
        exact (hp (Finset.mem_univ p)).elim
      simp only [hoff, hoff', if_false]
  rw [hflat]
  congr 1
  have hv := chart_symm_val a W σ hσ hd g role t u
  rw [hv]
  show x (((g.val * W + role.val) * 2 ^ grow (a + 1) σ.level +
      (hequiv.symm u).val) * σ.suff + t.val) =
    x (((g.val * W + role.val) * axisSize a σ +
      (KernelScaleLayout.rank u).val) * σ.suff + t.val)
  rw [hsymmval u, haxis]

/-! ## §7 The fold at a chart ordinal is the axis chain -/

/-- **One role's steps at a chart ordinal of that role are the axis steps.**
Within the inner `role` list, only the `role' = role` step acts at the
chart ordinal of this lane; all other roles are the identity there
(`id_laneIdealStep_ne_role`).  Hence the inner fold equals the single
`id_laneIdealStep_chart` step applied to the accumulator. -/
theorem id_foldl_role_chart {a W : ℕ} {σ : Shape} (hσ : 0 < σ.level)
    (hd : W ^ σ.level ∣ σ.pref) (axis : Fin (a + 1)) (role : Fin W)
    (y : ℕ → ℂ) (g : Fin (groups W σ)) (t : Fin σ.suff)
    (z : NodeAddress a σ) :
    ((List.finRange W).map fun role' =>
        laneIdealStep (childLaneEmb σ hσ hd axis role')).foldl
        (fun y s => s y) y ((chart a W σ hσ hd).symm ((g, role, t), z)).val =
      laneIdealStep (childLaneEmb σ hσ hd axis role) y
        ((chart a W σ hσ hd).symm ((g, role, t), z)).val := by
  classical
  -- General list induction: at this ordinal, a step with `role' ≠ role`
  -- is the identity, the `role` step applies once (`List.finRange` is
  -- nodup, so it occurs exactly once if present).
  have hgen : ∀ (L : List (Fin W)) (y : ℕ → ℂ),
      L.Nodup →
      (L.map fun role' => laneIdealStep (childLaneEmb σ hσ hd axis role')).foldl
          (fun y s => s y) y ((chart a W σ hσ hd).symm ((g, role, t), z)).val =
        if role ∈ L then
          laneIdealStep (childLaneEmb σ hσ hd axis role) y
            ((chart a W σ hσ hd).symm ((g, role, t), z)).val
        else y ((chart a W σ hσ hd).symm ((g, role, t), z)).val := by
    intro L
    induction L with
    | nil =>
      intro y _
      simp
    | cons r' L ih =>
      intro y hnd
      have hndL : L.Nodup := List.Nodup.of_cons hnd
      have hr' : r' ∉ L := (List.nodup_cons.mp hnd).1
      by_cases hrw : r' = role
      · -- Do not `subst`: `role` is a fixed outer variable; rewrite the
        -- head step with `hrw` instead (after `subst` it is gone).
        have hmem : role ∉ L := by
          rw [← hrw]; exact hr'
        simp only [List.map_cons, List.foldl_cons]
        rw [ih _ hndL]
        simp only [hrw, if_neg hmem, List.mem_cons, if_true, true_or]
      · have hne : role ≠ r' := fun h => hrw h.symm
        simp only [List.map_cons, List.foldl_cons, List.mem_cons]
        rw [ih _ hndL]
        by_cases hm : role ∈ L
        · have hid : laneIdealStep (childLaneEmb σ hσ hd axis r') y
              ((chart a W σ hσ hd).symm ((g, role, t), z)).val =
              y ((chart a W σ hσ hd).symm ((g, role, t), z)).val :=
            id_laneIdealStep_ne_role hσ hd axis hrw y g t z
          simp only [hm, if_true, or_true]
          -- At this ordinal the `r'`-step is pointwise identity, so the
          -- `role`-step on the stepped accumulator agrees with that on `y`
          -- at this ordinal: both expand by `id_laneIdealStep_chart`.
          rw [id_laneIdealStep_chart hσ hd axis role _ g t z,
            id_laneIdealStep_chart hσ hd axis role y g t z]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [id_laneIdealStep_ne_role hσ hd axis hrw y g t u]
        · rw [id_laneIdealStep_ne_role hσ hd axis hrw, if_neg hm]
          simp [hne, hm]
  have hmem : role ∈ List.finRange W := List.mem_finRange role
  rw [hgen _ _ (List.nodup_finRange W)]
  simp [hmem]

/-- **The `(axis, role)` fold at a chart ordinal is the axis chain sum.**
By `id_foldl_role_chart` the outer fold is, at this ordinal, the fold over
`axis ∈ finRange (a+1)` of `id_laneIdealStep_chart`; unfolding gives nested
sums whose collapse is `id_axisChainCoeff_eq_full` (§5) transported along
`packed_child_entry`/`packed_entry`. -/
theorem id_fold_chart_eq_full {a W : ℕ} {σ : Shape} (hσ : 0 < σ.level)
    (hd : W ^ σ.level ∣ σ.pref) (x : ℕ → ℂ) (g : Fin (groups W σ))
    (role : Fin W) (t : Fin σ.suff) (z : NodeAddress a σ) :
    (((List.finRange (a + 1)).flatMap fun axis =>
        (List.finRange W).map fun role' =>
          laneIdealStep (childLaneEmb σ hσ hd axis role')).foldl
      (fun y s => s y) x) ((chart a W σ hσ hd).symm ((g, role, t), z)).val =
    ∑ u : NodeAddress a σ,
      BoxFin.flatWalsh Finset.univ (KernelScaleLayout.rank z)
        (KernelScaleLayout.rank u) *
        x ((chart a W σ hσ hd).symm ((g, role, t), u)).val := by
  classical
  set N : ℕ := (a + 1) ^ (σ.level - 1) with hN
  -- Stage matrices: at axis `a` the `a`-th block is `pairEntry`, all other
  -- blocks are the identity.  The per-axis ℚ coefficient `∏ t, childEntry`
  -- is the tensor product of the stages (`tensor_stage` in KernelPassAxes,
  -- reproved here).
  set stg : (axis b : Fin (a + 1)) → Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℚ :=
    fun axis b => if b = axis then KernelPass.pairEntry else 1 with hstg
  have hstg_self : ∀ b : Fin (a + 1), stg b b = KernelPass.pairEntry := by
    intro b
    rw [hstg]
    exact if_pos rfl
  have hstg_ne : ∀ (axis b : Fin (a + 1)), b ≠ axis → stg axis b = 1 := by
    intro axis b hb
    rw [hstg]
    simp only [hb, ↓reduceIte]
  have hstg_entry : ∀ (axis : Fin (a + 1)) (y x : KernelPass.Addr (a + 1) N),
      (∏ t, KernelPass.childEntry axis (y t) (x t)) =
        SynchronizedPadding.tensorMatrix
          (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b)) y x := by
    intro axis y x
    simp only [SynchronizedPadding.tensorMatrix, Matrix.of_apply]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases hs : ∀ b ≠ axis, x t b = y t b
    · rw [KernelPass.childEntry, if_pos hs, Finset.prod_eq_single axis]
      · rw [hstg_self axis]
      · intro b _ hb
        show stg axis b (y t b) (x t b) = 1
        rw [hstg_ne axis b hb]
        have hxy : y t b = x t b := by
          have := hs b hb
          exact this.symm
        rw [hxy]
        exact Matrix.one_apply_eq _
      · simp
    · rw [KernelPass.childEntry, if_neg hs]
      push Not at hs
      obtain ⟨b, hb, hne⟩ := hs
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
      show stg axis b (y t b) (x t b) = 0
      rw [hstg_ne axis b hb]
      exact Matrix.one_apply_ne (fun h => hne h.symm)
  -- The tail-fold coefficient over an axis list `L` is the product (in
  -- matrix order of application) of the per-axis tensor stages; the fold
  -- here applies the head first, so matrix multiplication puts the head
  -- on the right.
  have hfoldcoeff : ∀ (L : List (Fin (a + 1))) (v : KernelPass.Addr (a + 1) N → ℚ)
      (w : KernelPass.Addr (a + 1) N),
      (L.foldr (fun axis acc => fun w' => ∑ m : KernelPass.Addr (a + 1) N,
          (∏ t, KernelPass.childEntry axis (w' t) (m t)) * acc m) v) w =
        ∑ m : KernelPass.Addr (a + 1) N,
          (((L.map fun axis => SynchronizedPadding.tensorMatrix
              (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))).prod) w m) * v m := by
    intro L
    induction L with
    | nil =>
      intro v w
      simp only [List.foldr_nil, List.map_nil, List.prod_nil]
      rw [Finset.sum_eq_single w]
      · simp
      · intro m _ hmw
        have : (1 : Matrix (KernelPass.Addr (a + 1) N) (KernelPass.Addr (a + 1) N) ℚ) w m = 0 :=
          Matrix.one_apply_ne (Ne.symm hmw)
        simp [this]
      · simp
    | cons axis L ih =>
      intro v w
      have hexp : ∀ m : KernelPass.Addr (a + 1) N,
          (∏ t, KernelPass.childEntry axis (w t) (m t)) *
            (∑ k : KernelPass.Addr (a + 1) N,
              (((L.map fun ax => SynchronizedPadding.tensorMatrix
                  (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) m k) * v k) =
            ∑ k : KernelPass.Addr (a + 1) N,
              ((∏ t, KernelPass.childEntry axis (w t) (m t)) *
                (((L.map fun ax => SynchronizedPadding.tensorMatrix
                    (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) m k)) * v k := by
        intro m
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      show (∑ m : KernelPass.Addr (a + 1) N,
          (∏ t, KernelPass.childEntry axis (w t) (m t)) *
            (L.foldr (fun ax acc => fun w' => ∑ m' : KernelPass.Addr (a + 1) N,
                (∏ t, KernelPass.childEntry ax (w' t) (m' t)) * acc m') v) m) =
        ∑ m : KernelPass.Addr (a + 1) N,
          (((axis :: L).map fun ax => SynchronizedPadding.tensorMatrix
              (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) w m * v m
      simp only [List.map_cons, List.prod_cons]
      calc (∑ m : KernelPass.Addr (a + 1) N,
            (∏ t, KernelPass.childEntry axis (w t) (m t)) *
              (L.foldr (fun ax acc => fun w' => ∑ m' : KernelPass.Addr (a + 1) N,
                  (∏ t, KernelPass.childEntry ax (w' t) (m' t)) * acc m') v) m)
          = ∑ m : KernelPass.Addr (a + 1) N, ∑ k : KernelPass.Addr (a + 1) N,
              ((∏ t, KernelPass.childEntry axis (w t) (m t)) *
                (((L.map fun ax => SynchronizedPadding.tensorMatrix
                    (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) m k)) * v k := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [ih v m, hexp m]
        _ = ∑ k : KernelPass.Addr (a + 1) N, ∑ m : KernelPass.Addr (a + 1) N,
              ((∏ t, KernelPass.childEntry axis (w t) (m t)) *
                (((L.map fun ax => SynchronizedPadding.tensorMatrix
                    (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) m k)) * v k :=
            Finset.sum_comm
        _ = ∑ m : KernelPass.Addr (a + 1) N,
              (((SynchronizedPadding.tensorMatrix
                  (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))) *
                ((L.map fun ax => SynchronizedPadding.tensorMatrix
                    (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod)) w m) * v m := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Matrix.mul_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [hstg_entry axis w m]
  have hcomm : ∀ (p q : Fin (a + 1)),
      (SynchronizedPadding.tensorMatrix
          (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg p b))) *
        (SynchronizedPadding.tensorMatrix
          (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg q b))) =
        (SynchronizedPadding.tensorMatrix
          (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg q b))) *
        (SynchronizedPadding.tensorMatrix
          (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg p b))) := by
    intro p q
    have hmul2 : ∀ (f g : Fin N → Matrix (KernelPass.Column (a + 1)) (KernelPass.Column (a + 1)) ℚ),
        (∀ t : Fin N, f t * g t = g t * f t) →
        SynchronizedPadding.tensorMatrix f * SynchronizedPadding.tensorMatrix g =
          SynchronizedPadding.tensorMatrix g * SynchronizedPadding.tensorMatrix f := by
      intro f g hfg
      rw [← SynchronizedPadding.tensorMatrix_mul (fun t => f t) (fun t => g t),
        ← SynchronizedPadding.tensorMatrix_mul (fun t => g t) (fun t => f t)]
      exact congrArg SynchronizedPadding.tensorMatrix (funext hfg)
    refine hmul2 _ _ fun i => ?_
    rw [← SynchronizedPadding.tensorMatrix_mul (fun b => stg p b) (fun b => stg q b),
      ← SynchronizedPadding.tensorMatrix_mul (fun b => stg q b) (fun b => stg p b)]
    refine congrArg SynchronizedPadding.tensorMatrix (funext fun b => ?_)
    by_cases hp : b = p <;> by_cases hq : b = q
    · have hstgp : stg p b = KernelPass.pairEntry := by rw [← hp]; exact hstg_self b
      have hstgq : stg q b = KernelPass.pairEntry := by rw [← hq]; exact hstg_self b
      rw [hstgp, hstgq]
    · have hstgp : stg p b = KernelPass.pairEntry := by rw [← hp]; exact hstg_self b
      have hstgq : stg q b = 1 := hstg_ne q b hq
      rw [hstgp, hstgq]; exact (mul_one _).trans (one_mul _).symm
    · have hstgp : stg p b = 1 := hstg_ne p b hp
      have hstgq : stg q b = KernelPass.pairEntry := by rw [← hq]; exact hstg_self b
      rw [hstgp, hstgq]; exact (one_mul _).trans (mul_one _).symm
    · have hstgp : stg p b = 1 := hstg_ne p b hp
      have hstgq : stg q b = 1 := hstg_ne q b hq
      rw [hstgp, hstgq]
  -- The ℂ fold over the axis list at the fixed lane is the chain sum with
  -- the ℚ tensor-stage product coefficient, cast to ℂ.
  have hgen : ∀ (L : List (Fin (a + 1))) (y : ℕ → ℂ),
      ((L.flatMap fun axis => (List.finRange W).map fun role' =>
          laneIdealStep (childLaneEmb σ hσ hd axis role')).foldl
        (fun y s => s y) y) ((chart a W σ hσ hd).symm ((g, role, t), z)).val =
      ∑ u : NodeAddress a σ,
        (((L.map fun axis => SynchronizedPadding.tensorMatrix
            (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))).prod) z u : ℂ) *
          y ((chart a W σ hσ hd).symm ((g, role, t), u)).val := by
    intro L
    induction L with
    | nil =>
      intro y
      simp only [List.flatMap_nil, List.foldl_nil, List.map_nil, List.prod_nil]
      rw [Finset.sum_eq_single z]
      · simp
      · intro m _ hmz
        have : (1 : Matrix (KernelPass.Addr (a + 1) N) (KernelPass.Addr (a + 1) N) ℚ) z m = 0 :=
          Matrix.one_apply_ne (fun h => hmz h.symm)
        simp [this]
      · simp
    | cons axis L ih =>
      intro y
      have hsplit : ((axis :: L).flatMap fun ax =>
            (List.finRange W).map fun role' =>
              laneIdealStep (childLaneEmb σ hσ hd ax role')).foldl
            (fun y s => s y) y =
          (L.flatMap fun ax => (List.finRange W).map fun role' =>
            laneIdealStep (childLaneEmb σ hσ hd ax role')).foldl
            (fun y s => s y)
            (((List.finRange W).map fun role' =>
              laneIdealStep (childLaneEmb σ hσ hd axis role')).foldl
              (fun y s => s y) y) := by
        simp only [List.flatMap_cons, List.foldl_append]
      rw [hsplit, ih]
      have hhead : ∀ u : NodeAddress a σ,
          (((List.finRange W).map fun role' =>
              laneIdealStep (childLaneEmb σ hσ hd axis role')).foldl
            (fun y s => s y) y) ((chart a W σ hσ hd).symm ((g, role, t), u)).val =
          ∑ v : NodeAddress a σ,
            ((∏ c : Fin N, KernelPass.childEntry axis (u c) (v c) : ℚ) : ℂ) *
              y ((chart a W σ hσ hd).symm ((g, role, t), v)).val := by
        intro u
        rw [id_foldl_role_chart hσ hd axis role y g t u,
          id_laneIdealStep_chart hσ hd axis role y g t u]
        refine Finset.sum_congr rfl fun v _ => ?_
        have h := FlatWalshKernel.packed_child_entry (a := a) (h := N) axis u v
        rw [← Rat.cast_prod] at h
        rw [← h]
      have hexp : ∀ u : NodeAddress a σ,
          ((((L.map fun ax => SynchronizedPadding.tensorMatrix
              (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) z u : ℚ) : ℂ) *
            (∑ v : NodeAddress a σ,
              ((∏ c : Fin N, KernelPass.childEntry axis (u c) (v c) : ℚ) : ℂ) *
                y ((chart a W σ hσ hd).symm ((g, role, t), v)).val) =
            ∑ v : NodeAddress a σ,
              (((((L.map fun ax => SynchronizedPadding.tensorMatrix
                  (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) z u) *
                (∏ c : Fin N, KernelPass.childEntry axis (u c) (v c)) : ℚ) : ℂ) *
                y ((chart a W σ hσ hd).symm ((g, role, t), v)).val := by
        intro u
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        push_cast
        ring
      rw [Finset.sum_congr rfl (fun u _ => by rw [hhead u])]
      rw [Finset.sum_congr rfl (fun u _ => hexp u), Finset.sum_comm]
      simp only [← Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      -- Inner collapse: `∑ u, (M_L z u) * (child_ℚ u v) = (childTensor_axis * M_L) z v`
      -- and `childTensor_axis = tensor of stages`, so the product over
      -- `axis :: L` is the head stage times the tail product.
      have hinner : (∑ u : NodeAddress a σ,
            ((((L.map fun ax => SynchronizedPadding.tensorMatrix
                (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) z u) *
              (∏ c : Fin N, KernelPass.childEntry axis (u c) (v c)) : ℚ)) =
          (((axis :: L).map fun ax => SynchronizedPadding.tensorMatrix
              (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) z v := by
        have hcommprod : ∀ (M : List (Matrix (KernelPass.Addr (a + 1) N)
              (KernelPass.Addr (a + 1) N) ℚ)),
            (∀ X ∈ M, X * (SynchronizedPadding.tensorMatrix
                (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))) =
              (SynchronizedPadding.tensorMatrix
                (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))) * X) →
            (M.prod) * (SynchronizedPadding.tensorMatrix
                (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))) =
              (SynchronizedPadding.tensorMatrix
                (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))) * (M.prod) := by
          intro M
          induction M with
          | nil => intro _; simp
          | cons X M ih =>
            intro hX
            have hX0 := hX X (List.mem_cons_self)
            have hXM := ih (fun Y hY => hX Y (List.mem_cons_of_mem _ hY))
            simp only [List.prod_cons]
            calc (X * M.prod) * (SynchronizedPadding.tensorMatrix
                  (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b)))
                = X * ((SynchronizedPadding.tensorMatrix
                  (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))) * M.prod) := by
                  rw [Matrix.mul_assoc, hXM]
              _ = (SynchronizedPadding.tensorMatrix
                  (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))) * (X * M.prod) := by
                  rw [← Matrix.mul_assoc, hX0, Matrix.mul_assoc]
        have hMcomm : ((L.map fun ax => SynchronizedPadding.tensorMatrix
              (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) *
            (SynchronizedPadding.tensorMatrix
              (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))) =
            (SynchronizedPadding.tensorMatrix
              (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))) *
              ((L.map fun ax => SynchronizedPadding.tensorMatrix
                (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) := by
          refine hcommprod _ ?_
          intro X hX
          simp only [List.mem_map] at hX
          obtain ⟨ax, _, rfl⟩ := hX
          exact hcomm ax axis
        simp only [List.map_cons, List.prod_cons]
        rw [← hMcomm]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hstg_entry axis u v]
      have hcast : ((∑ u : NodeAddress a σ,
            ((((L.map fun ax => SynchronizedPadding.tensorMatrix
                (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) z u) *
              (∏ c : Fin N, KernelPass.childEntry axis (u c) (v c)) : ℚ) : ℂ)) =
          ((∑ u : NodeAddress a σ,
            ((((L.map fun ax => SynchronizedPadding.tensorMatrix
                (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b))).prod) z u) *
              (∏ c : Fin N, KernelPass.childEntry axis (u c) (v c)) : ℚ)) : ℂ) := rfl
      simp only [← Rat.cast_mul, ← Rat.cast_sum]
      rw [hinner]
  rw [hgen (List.finRange (a + 1)) x]
  -- Final collapse: the list product of stages over `finRange (a+1)` is,
  -- blockwise, `pairEntry` (each axis occurs once), i.e. the tensor of
  -- pairEntry blocks; this is `∏ t, ∏ j, pairEntry` (the ℚ quantity in
  -- `packed_entry`), hence `flatWalsh univ` in ℂ.
  have hstageprod : ∀ b : Fin (a + 1),
      (((List.finRange (a + 1)).map fun ax => stg ax b).prod) =
        KernelPass.pairEntry := by
    -- Each block product: the entry at `b` appears once (`pairEntry`),
    -- all others are `1`.  Proved by the nodup-list product collapse:
    -- write the list product as the Finset product and use
    -- `Finset.prod_eq_single`.
    intro b
    -- List induction collapse: all factors except the `b`-th are `1`.
    have hgen : ∀ (L : List (Fin (a + 1))), L.Nodup → b ∈ L →
        ((L.map fun ax => stg ax b).prod) = KernelPass.pairEntry := by
      intro L
      induction L with
      | nil =>
        intro _ hbL
        simp at hbL
      | cons ax L ih =>
        intro hnd hbL
        have hndL : L.Nodup := List.Nodup.of_cons hnd
        have haxL : ax ∉ L := (List.nodup_cons.mp hnd).1
        by_cases hax : ax = b
        · simp only [List.map_cons, List.prod_cons]
          have hones : ∀ c ∈ L, stg c b = 1 := by
            intro c hc
            have hcb : c ≠ b := fun h => haxL ((h.trans hax.symm) ▸ hc)
            exact hstg_ne c b (Ne.symm hcb)
          have hprod1 : ((List.map fun c => stg c b) L).prod = 1 := by
            have hgen1 : ∀ (L' : List (Fin (a + 1))), (∀ c ∈ L', stg c b = 1) →
                ((List.map fun c => stg c b) L').prod = 1 := by
              intro L'
              induction L' with
              | nil => intro _; rfl
              | cons c L' ihL =>
                intro hon
                simp only [List.map_cons, List.prod_cons]
                rw [hon c (List.mem_cons_self),
                  ihL (fun d hd => hon d (List.mem_cons_of_mem _ hd)), one_mul]
            exact hgen1 L hones
          rw [hprod1, mul_one]
          rw [← hax]
          exact hstg_self ax
        · simp only [List.map_cons, List.prod_cons]
          have hbL' : b ∈ L := by
            rw [List.mem_cons] at hbL
            exact hbL.resolve_left (fun h => hax h.symm)
          have h1 : stg ax b = 1 := hstg_ne ax b (fun h => hax h.symm)
          rw [h1, one_mul]
          exact ih hndL hbL'
    exact hgen _ (List.nodup_finRange _) (List.mem_finRange b)
  have htensor : ∀ u v : NodeAddress a σ,
      (((List.finRange (a + 1)).map fun axis => SynchronizedPadding.tensorMatrix
          (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))).prod) u v =
        ∏ t : Fin N, ∏ j : Fin (a + 1),
          KernelPass.pairEntry (u t j) (v t j) := by
    intro u v
    have houter : (((List.finRange (a + 1)).map fun axis => SynchronizedPadding.tensorMatrix
          (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg axis b))).prod) =
        SynchronizedPadding.tensorMatrix (fun _ : Fin N =>
          (((List.finRange (a + 1)).map fun ax => SynchronizedPadding.tensorMatrix
            (fun b => stg ax b)).prod)) := by
      have h := SynchronizedPadding.tensorMatrix_list_prod (R := ℚ) (ι := Fin N)
        (A := fun _ => KernelPass.Column (a + 1))
        (((List.finRange (a + 1)).map fun ax => fun _ : Fin N =>
          SynchronizedPadding.tensorMatrix (fun b => stg ax b)))
      have hmap1 : (List.map (fun ax => SynchronizedPadding.tensorMatrix
            (fun _ : Fin N => SynchronizedPadding.tensorMatrix (fun b => stg ax b)))
            (List.finRange (a + 1))) =
          List.map SynchronizedPadding.tensorMatrix
            (List.map (fun ax => fun _ : Fin N =>
              SynchronizedPadding.tensorMatrix (fun b => stg ax b)) (List.finRange (a + 1))) := by
        rw [List.map_map]; rfl
      have hmap2 : ∀ t, (List.map (fun ax => SynchronizedPadding.tensorMatrix
              (fun b => stg ax b)) (List.finRange (a + 1))) =
          List.map (fun layer => layer t)
            (List.map (fun ax => fun _ : Fin N =>
              SynchronizedPadding.tensorMatrix (fun b => stg ax b)) (List.finRange (a + 1))) := by
        intro t; rw [List.map_map]; rfl
      rw [hmap1, ← h]
      congr 1
      funext t
      rw [hmap2 t]
    rw [houter]
    have hinnerEq : ((List.finRange (a + 1)).map fun ax => SynchronizedPadding.tensorMatrix
          (fun b => stg ax b)).prod =
        SynchronizedPadding.tensorMatrix (fun _ : Fin (a + 1) => KernelPass.pairEntry) := by
        have h := SynchronizedPadding.tensorMatrix_list_prod (R := ℚ) (ι := Fin (a + 1))
          (A := fun _ => (Fin 2 → ZMod 2))
          (((List.finRange (a + 1)).map fun ax => fun b => stg ax b))
        have hmap1 : (List.map (fun ax => SynchronizedPadding.tensorMatrix (fun b => stg ax b))
              (List.finRange (a + 1))) =
            List.map SynchronizedPadding.tensorMatrix
              (List.map (fun ax => fun b => stg ax b) (List.finRange (a + 1))) := by
          rw [List.map_map]; rfl
        have hmap2 : ∀ b, (List.map (fun ax => stg ax b) (List.finRange (a + 1))) =
            List.map (fun layer => layer b)
              (List.map (fun ax => fun b => stg ax b) (List.finRange (a + 1))) := by
          intro b; rw [List.map_map]; rfl
        rw [hmap1, ← h]
        congr 1
        funext b
        rw [← hmap2 b, hstageprod b]
    simp only [SynchronizedPadding.tensorMatrix, Matrix.of_apply]
    refine Finset.prod_congr rfl fun t _ => ?_
    have hentry := congrFun (congrFun hinnerEq (u t)) (v t)
    exact hentry
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [htensor z u]
  have hpacked := FlatWalshKernel.packed_entry (a := a) (h := N) z u
  rw [← hpacked]

/-- **Successor decomposition (inline copy of
`IdealDecomp.decomp_succ`).** -/
theorem id_decomp_succ {k : ℕ} (l : ℕ) (σ : Shape)
    (h : σ.level = l + 1) (hd : (walshBatchWidth k) ^ (l + 1) ∣ σ.pref)
    (x : ℕ → ℂ) (n : ℕ) (hn : n < count (contractArity k) σ) :
    idealRowEE (contractArity k) σ x n =
      (((List.finRange (contractArity k)).flatMap fun axis =>
          (List.finRange (walshBatchWidth k)).map fun role =>
            laneIdealStep (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)).foldl
        (fun y s => s y) x) n := by
  classical
  have hσ : 0 < σ.level := by omega
  have hd' : (walshBatchWidth k) ^ σ.level ∣ σ.pref := by simpa [h] using hd
  have h2 : 2 ≤ contractArity k := AdaptiveTape.UnifiedEmission.walshArity_ge_two k
  obtain ⟨a, ha⟩ : ∃ a, contractArity k = a + 1 := ⟨contractArity k - 1, by omega⟩
  have hfold : (((List.finRange (contractArity k)).flatMap fun axis =>
        (List.finRange (walshBatchWidth k)).map fun role =>
          laneIdealStep (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)).foldl
      (fun y s => s y) x) n =
      (((List.finRange (a + 1)).flatMap fun axis =>
        (List.finRange (walshBatchWidth k)).map fun role' =>
          laneIdealStep (childLaneEmb σ hσ hd' axis role')).foldl (fun y s => s y) x) n := by
    rw [ha]
  set n' : Fin (count (a + 1) σ) := ⟨n, ha ▸ hn⟩ with hn'
  set c := chart a (walshBatchWidth k) σ hσ hd' n' with hc
  obtain ⟨⟨g, role, t⟩, z⟩ := c
  have hchartn : chart a (walshBatchWidth k) σ hσ hd' n' = ((g, role, t), z) := hc.symm
  have hn_eq : n = ((chart a (walshBatchWidth k) σ hσ hd').symm ((g, role, t), z)).val := by
    have h1 : (chart a (walshBatchWidth k) σ hσ hd').symm ((g, role, t), z) = n' := by
      rw [← hchartn, Equiv.symm_apply_apply]
    rw [h1]
  have hgoal_eq1 : idealRowEE (contractArity k) σ x n =
      idealRowEE (a + 1) σ x n := by rw [ha]
  have hgoal_eq2 : (((List.finRange (contractArity k)).flatMap fun axis =>
        (List.finRange (walshBatchWidth k)).map fun role =>
          laneIdealStep (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)).foldl
      (fun y s => s y) x) n =
      (((List.finRange (a + 1)).flatMap fun axis =>
        (List.finRange (walshBatchWidth k)).map fun role' =>
          laneIdealStep (childLaneEmb σ hσ hd' axis role')).foldl (fun y s => s y) x) n := hfold
  rw [hn_eq] at hgoal_eq1 hgoal_eq2 ⊢
  rw [hgoal_eq1, hgoal_eq2, id_idealRowEE_chart hσ hd' x g role t z,
    id_fold_chart_eq_full hσ hd' x g role t z]


/-- **Lane-step agreement (inline):** the local `laneLvlStep` at the
ideal child row is the local `laneIdealStep` above (inline copy of
`MStepAttack.laneIdealStep`).  Identical bodies; `rfl`. -/
theorem laneLvlStep_idealRowEE_eq_laneIdealStep {A : ℕ} {σ τ : Shape}
    (e : Fin (count A τ) ↪ Fin (count A σ)) (y : ℕ → ℂ) (i : ℕ) :
    laneLvlStep e (idealRowEE A τ) y i =
      laneIdealStep e y i := rfl

/-- **Successor agreement of the corrected recursion (inline):**
`lvlRowEE` (strided base, level 0 = `idealRowEE`) at a successor is
the fold in `decomp_succ`, proved by induction on `l` using
`decomp_succ` at each step and the level-0 identity `lvlRowEE_zero`.
Stated on-bank (`n < count`), exactly the locus `decomp_succ`
provides.  Inline adaptation of
`BaseRowDiag.correctedRowEE_eq_idealRowEE` (BaseRowDiag is
downstream of this file via IdealDecomp→MStepAttack, so it cannot
be imported back; the chart proof of `decomp_succ` is inlined
above as `id_decomp_succ`). -/
theorem lvlRowEE_eq_idealRowEE {k : ℕ} :
    ∀ (l : ℕ) (σ : Shape) (h : σ.level = l)
      (hd : (walshBatchWidth k) ^ l ∣ σ.pref) (x : ℕ → ℂ) (n : ℕ)
      (hn : n < count (contractArity k) σ),
      lvlRowEE (contractArity k) (walshBatchWidth k) l σ h hd x n =
        idealRowEE (contractArity k) σ x n := by
  intro l
  induction l with
  | zero =>
    intro σ h hd x n _hn
    exact lvlRowEE_zero _ _ _ _ _ _ _
  | succ l ih =>
    intro σ h hd x n hn
    have hchilddiv : ∀ axis : Fin (contractArity k),
        (walshBatchWidth k) ^ l ∣
          (descend (contractArity k) (walshBatchWidth k) axis σ).pref := by
      intro axis
      have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
        (by simpa [h] using hd)
      simpa [descend, h] using hcd
    show (((List.finRange (contractArity k)).flatMap fun axis =>
        (List.finRange (walshBatchWidth k)).map fun role =>
          laneLvlStep
            (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)
            (lvlRowEE (contractArity k) (walshBatchWidth k) l
              (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
              (hchilddiv axis))).foldl
      (fun y s => s y) x) n = idealRowEE (contractArity k) σ x n
    rw [id_decomp_succ l σ h hd x n hn]
    have hstep : ∀ (axis : Fin (contractArity k)) (role : Fin (walshBatchWidth k))
        (y : ℕ → ℂ) (i : ℕ),
        laneLvlStep
          (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)
          (lvlRowEE (contractArity k) (walshBatchWidth k) l
            (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
            (hchilddiv axis)) y i =
          laneIdealStep
            (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role) y i := by
      intro axis role y i
      have hagree : ∀ (z : ℕ → ℂ) (m : ℕ),
          m < count (contractArity k) (descend (contractArity k) (walshBatchWidth k) axis σ) →
          lvlRowEE (contractArity k) (walshBatchWidth k) l
              (descend (contractArity k) (walshBatchWidth k) axis σ)
              (by simp [descend, h])
              (hchilddiv axis) z m =
            idealRowEE (contractArity k)
              (descend (contractArity k) (walshBatchWidth k) axis σ) z m :=
        fun z m hm => ih _ _ _ z m hm
      unfold laneLvlStep laneIdealStep
        laneRestrict
      by_cases hi : i < count (contractArity k) σ
      · rw [dif_pos hi, dif_pos hi]
        by_cases hex : ∃ a, (childLaneEmb σ (by omega)
            (by simpa [h] using hd) axis role) a = ⟨i, hi⟩
        · rw [dif_pos hex, dif_pos hex]
          exact hagree _ _ (Classical.choose hex).isLt
        · rw [dif_neg hex, dif_neg hex]
      · rw [dif_neg hi, dif_neg hi]
    have hfold : ∀ (la : List (Fin (contractArity k))) (y : ℕ → ℂ),
        (la.flatMap fun axis => (List.finRange (walshBatchWidth k)).map fun role =>
          laneLvlStep
            (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)
            (lvlRowEE (contractArity k) (walshBatchWidth k) l
              (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
              (hchilddiv axis))).foldl (fun y s => s y) y =
        (la.flatMap fun axis => (List.finRange (walshBatchWidth k)).map fun role =>
          laneIdealStep
            (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)).foldl (fun y s => s y) y := by
      intro la
      induction la with
      | nil => intro y; rfl
      | cons axis la' ihla =>
        intro y
        simp only [List.flatMap_cons, List.foldl_append]
        have hinner : ∀ (lw : List (Fin (walshBatchWidth k))) (z : ℕ → ℂ),
            (lw.map fun role =>
              laneLvlStep
                (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)
                (lvlRowEE (contractArity k) (walshBatchWidth k) l
                  (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
                  (hchilddiv axis))).foldl (fun y s => s y) z =
            (lw.map fun role =>
              laneIdealStep
                (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)).foldl (fun y s => s y) z := by
          intro lw
          induction lw with
          | nil => intro z; rfl
          | cons role lw' ihlw =>
            intro z
            simp only [List.map_cons, List.foldl_cons]
            have hfun : laneLvlStep
                (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)
                (lvlRowEE (contractArity k) (walshBatchWidth k) l
                  (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
                  (hchilddiv axis)) z =
              laneIdealStep
                (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role) z :=
              funext fun i => hstep axis role z i
            rw [hfun]
            exact ihlw _
        rw [hinner]
        exact ihla _
    exact congrFun (hfold (List.finRange (contractArity k)) x) n

/-- **M-SEG in ideal vocabulary (unconditional).**  The `segOfLevel`
segment exact action at every level `l` is `idealRowEE` on-bank:
`segOfLevel_exact_eq_lvlRowEE` composed with `lvlRowEE_eq_idealRowEE`
(the inline adaptation of
`SegDefect.correctedSegOfLevel_exact_eq_idealRowEE`, SegDefect being
downstream of this file). -/
theorem segOfLevel_exact_eq_idealRowEE {k : ℕ} (l : ℕ) (σ : Shape)
    (h : σ.level = l) (hd : (walshBatchWidth k) ^ l ∣ σ.pref)
    (x : ℕ → ℂ) (n : ℕ) (hn : n < count (contractArity k) σ) :
    exactInterval
        (fun t => walshArrayOperator
          ((segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l σ h hd).2 t))
        0 (segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l σ h hd).1
        (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => x j.val)) ⟨n, hn⟩ =
      idealRowEE (contractArity k) σ x n := by
  rw [segOfLevel_exact_eq_lvlRowEE l σ h hd x n hn,
    lvlRowEE_eq_idealRowEE l σ h hd x n hn]

/-! ## §5c Total row wrapper (agenda folds)

`lvlRowEE` is dependent on `σ.level = l`, `W ^ l ∣ σ.pref` proofs, so it
cannot appear under a bare `List.foldl` over agenda shapes.  The total
wrapper `lvlRowEETot A W σ x n` uses `σ.level` itself and is `0` when
divisibility fails; on agenda shapes (`pref_dvd_agenda`,
`count_eq_extent`) it agrees with `lvlRowEE` (proved below).
Round-2 fix: the first version supplied the failure branch by
`(by simp)` (`W ^ σ.level ∣ σ.pref` is *not* provable in general),
which elaborated only via `sorry`; the correct total form is the
junk value `0` off the divisibility locus, and `lvlRowEETot_eq` is
stated (and true) only on that locus.  No agenda-fold consumer
evaluates the junk branch (all agenda shapes satisfy the
divisibility, via `pref_dvd_agenda`). -/

/-- Total (proof-free) form of the corrected row: `lvlRowEE` at
`l := σ.level` when `W ^ σ.level ∣ σ.pref`, and the junk value `0`
when divisibility fails (round-2 fix; see §5c note). -/
noncomputable def lvlRowEETot (A W : ℕ) (σ : Shape) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  if hd : W ^ σ.level ∣ σ.pref then
    lvlRowEE A W σ.level σ rfl hd x n
  else 0

/-- On shapes with `W^level ∣ pref`, the total row is `lvlRowEE`
(proof-irrelevance in the divisibility argument).  Off that locus
`lvlRowEETot` is `0` by definition, so no such identity holds there. -/
theorem lvlRowEETot_eq {A W : ℕ} (σ : Shape) (l : ℕ) (h : σ.level = l)
    (hd : W ^ l ∣ σ.pref) (x : ℕ → ℂ) (n : ℕ) :
    lvlRowEETot A W σ x n = lvlRowEE A W l σ h hd x n := by
  subst h
  show (if hd' : W ^ σ.level ∣ σ.pref then lvlRowEE A W σ.level σ rfl hd' x n
      else 0) = lvlRowEE A W σ.level σ rfl hd x n
  rw [dif_pos hd]

/-- Readout locality of the total corrected row, on agenda shapes:
two inputs agreeing below `count A σ` give the same value at
`n < count A σ`.  Via `lvlRowEE_reads_lt_count` (segment exact
action reads only the bank) — the dependent row's divisibility proof
is irrelevance-eliminated by `lvlRowEE` congruence below. -/
theorem lvlRowEETot_reads_lt_count {A W : ℕ} {k : ℕ}
    (hA : A = contractArity k) (hW : W = walshBatchWidth k)
    (σ : Shape) (hd : W ^ σ.level ∣ σ.pref) (x y : ℕ → ℂ)
    (hxy : ∀ i < count A σ, x i = y i) {n : ℕ} (hn : n < count A σ) :
    lvlRowEETot A W σ x n = lvlRowEETot A W σ y n := by
  subst hA; subst hW
  rw [lvlRowEETot_eq σ σ.level rfl hd, lvlRowEETot_eq σ σ.level rfl hd]
  have e := segOfLevel_exact_eq_lvlRowEE (k := k) σ.level σ rfl hd x n hn
  have e' := segOfLevel_exact_eq_lvlRowEE (k := k) σ.level σ rfl hd y n hn
  have hv : (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => x j.val)) =
      WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => y j.val) := by
    ext ⟨i, hi⟩
    show x i = y i
    exact hxy i hi
  rw [← e, ← e', hv]

/-! ## §6 The named bundle, migrated (now inhabited unconditionally) -/

/-- The genuinely missing lemmas of design §4, as named hypothesis fields,
**migrated to `lvlRowEE` vocabulary** (see header diff table).  The old
`mBase` (`= idealRowEE`) is now true (strided base, e976e1b); the
`mBase` field is the level-0 `idealRowEE` form (proved:
`mBase_terminal`, name retained), and the new `mStep` is
the successor equation for `lvlRowEE` (proved: `mStep_lvl_proved`).
`mStep` is specialised to the contract agenda parameters
`A := contractArity k`, `W := walshBatchWidth k`, as forced by
`Assemble.baseSeg`/`stepSeg`. -/
structure PlanRealizesHyp where
  /-- **M-BASE (strided)**: level-0 segment exact action equals
  `idealRowEE (contractArity k) σ x n` when `σ.level = 0` (the strided
  base of e976e1b; proved: `mBase_terminal`, name retained). -/
  mBase : ∀ {k : ℕ} (σ : Shape) (h : σ.level = 0) (x : ℕ → ℂ) (n : ℕ)
      (hn : n < count (contractArity k) σ),
      exactInterval
        (fun t => walshArrayOperator ((Assemble.baseSeg (k := k) σ h).2 t))
        0 (Assemble.baseSeg (k := k) σ h).1
        (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => x j.val)) ⟨n, hn⟩ =
      idealRowEE (contractArity k) σ x n
  /-- **M-STEP (migrated)**: parent `lvlRowEE` at level `l + 1` equals the
  `childLift` fold of the lane-lifted child segments' exact actions,
  read back to `ℕ → ℂ` functions (was `idealRowEE`; the successor equation
  is definitional for `lvlRowEE`). -/
  mStep : ∀ {k : ℕ} (l : ℕ) (σ : Shape)
      (h : σ.level = l + 1) (hd : (walshBatchWidth k) ^ (l + 1) ∣ σ.pref)
      (x : ℕ → ℂ) (n : ℕ) (hn : n < count (contractArity k) σ),
      lvlRowEE (contractArity k) (walshBatchWidth k) (l + 1) σ h hd x n =
        ((childLift (fun axis role =>
            ⟨(segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
                (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
                (by
                  have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                    (by simpa [h] using hd)
                  simpa [descend, h] using hcd)).1,
             walshLanePlan (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)
               (segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
                 (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
                 (by
                   have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                     (by simpa [h] using hd)
                   simpa [descend, h] using hcd)).2⟩)).foldl
          (fun y seg => fun i => if hi : i < count (contractArity k) σ then
            (exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1
              (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => y j.val)) ⟨i, hi⟩)
            else y i)
          x) n

/-- **M-BASE, proved** (migrated form): the level-0 terminal segment
exact action is `idealRowEE` (strided base).  Via
`segOfLevel_exact_eq_lvlRowEE` at `l = 0` + `lvlRowEE_zero` +
`segOfLevel_zero` (equivalently `baseSeg_exact_apply_strided`). -/
theorem mBase_terminal {k : ℕ} (σ : Shape) (h : σ.level = 0) (x : ℕ → ℂ) (n : ℕ)
    (hn : n < count (contractArity k) σ) :
    exactInterval
      (fun t => walshArrayOperator ((Assemble.baseSeg (k := k) σ h).2 t))
      0 (Assemble.baseSeg (k := k) σ h).1
      (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => x j.val)) ⟨n, hn⟩ =
    idealRowEE (contractArity k) σ x n := by
  have hd : (walshBatchWidth k) ^ 0 ∣ σ.pref := by simp
  have e := segOfLevel_exact_eq_lvlRowEE (k := k) 0 σ h hd x n hn
  rw [segOfLevel_zero (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg σ h hd,
    lvlRowEE_zero] at e
  exact e

/-- **M-STEP, proved** (migrated form): the parent `lvlRowEE` at level
`l + 1` is the `childLift` fold of lane-lifted child exact actions.
`(segOfLevel_exact_eq_lvlRowEE (l+1)).symm` after
`segOfLevel_exact_succ_fold` — i.e. the `mStep_of_childDesc` pattern
with `lvlRowEE` children, the decomposition being definitional. -/
theorem mStep_lvl_proved {k : ℕ} (l : ℕ) (σ : Shape)
    (h : σ.level = l + 1) (hd : (walshBatchWidth k) ^ (l + 1) ∣ σ.pref)
    (x : ℕ → ℂ) (n : ℕ) (hn : n < count (contractArity k) σ) :
    lvlRowEE (contractArity k) (walshBatchWidth k) (l + 1) σ h hd x n =
      ((childLift (fun axis role =>
          ⟨(segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
              (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
              (by
                have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                  (by simpa [h] using hd)
                simpa [descend, h] using hcd)).1,
           walshLanePlan (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)
             (segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
               (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
               (by
                 have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                   (by simpa [h] using hd)
                 simpa [descend, h] using hcd)).2⟩)).foldl
        (fun y seg => fun i => if hi : i < count (contractArity k) σ then
          (exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1
            (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => y j.val)) ⟨i, hi⟩)
          else y i)
        x) n := by
  rw [← segOfLevel_exact_eq_lvlRowEE (l + 1) σ h hd x n hn]
  exact segOfLevel_exact_succ_fold l σ h hd x n hn

/-- **The migrated bundle is inhabited unconditionally.** -/
theorem hyp_proved : PlanRealizesHyp where
  mBase := fun σ h x n hn => mBase_terminal σ h x n hn
  mStep := fun l σ h hd x n hn => mStep_lvl_proved l σ h hd x n hn

/-! ## §7 M-SEG: per-shape core, unconditional (migrated)

`segOfLevel_exact_eq_lvlRowEE` is in §5b (it is the induction's
conclusion).  This section keeps the old §7 successor-fold helper
`segOfLevel_exact_succ_fold` (§5b) and derives the agenda-facing
consequences: `innerSeg_exact_apply` and the agenda fold skeleton
§8. -/

/-! ## §8 Agenda skeleton (design §3 Step 0), unconditional (migrated to `lvlRowEETot`) -/

/-- Generic per-shape transport core for `innerSeg_exact_apply`: the exact
action of the transported agenda segment at a shape `σ` whose bank size
is `M` (`hM : count A σ = M`) is `lvlRowEE` at `σ.level`.  Stated over
abstract `σ`/`M` so the concrete agenda instantiation is a single
term-mode `exact` with no `rw`/`set` over `agendaL`/`innerSeg` terms
(the inline `set σ := (agendaL bits).get j` form timed out at `whnf`). -/
private theorem segAt_exact_apply_generic {k M : ℕ} (bits : Finset (Fin k))
    (σ : Shape) (hσ : σ ∈ Assemble.agendaL bits)
    (hM : count (contractArity k) σ = M)
    (w : EuclideanSpace ℂ (Fin M)) (i : Fin M) :
    exactInterval (fun t => walshArrayOperator
          ((Assemble.transportSeg (finCongr hM) (Assemble.segAt bits σ hσ)).2 t)) 0
        (Assemble.transportSeg (finCongr hM) (Assemble.segAt bits σ hσ)).1 w i =
      lvlRowEE (contractArity k) (walshBatchWidth k) σ.level σ rfl
        (Assemble.pref_dvd_agenda bits σ hσ)
        (fun q => if hq : q < M then w ⟨q, hq⟩ else 0) i.val := by
  have hi_count : i.val < count (contractArity k) σ := by rw [hM]; exact i.isLt
  have he : finCongr hM (⟨i.val, hi_count⟩ : Fin (count (contractArity k) σ)) = i :=
    Fin.ext rfl
  have hm3 := exactInterval_transportSeg_apply (finCongr hM)
    (Assemble.segAt bits σ hσ) w ⟨i.val, hi_count⟩
  rw [he] at hm3
  have hsegAt : Assemble.segAt bits σ hσ =
      segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg
        σ.level σ rfl (Assemble.pref_dvd_agenda bits σ hσ) := rfl
  rw [hsegAt] at hm3
  have hpull : (fun jj : Fin (count (contractArity k) σ) => w (finCongr hM jj)) =
      (fun jj => (fun q => if hq : q < M then w ⟨q, hq⟩ else 0) jj.val) := by
    funext jj
    have hjj : jj.val < M := by rw [← hM]; exact jj.isLt
    have hje : finCongr hM jj = ⟨jj.val, hjj⟩ := Fin.ext rfl
    simp [hje, hjj]
  rw [hpull] at hm3
  have hmseg := segOfLevel_exact_eq_lvlRowEE σ.level σ rfl
    (Assemble.pref_dvd_agenda bits σ hσ)
    (fun q => if hq : q < M then w ⟨q, hq⟩ else 0) i.val hi_count
  exact hm3.trans hmseg

/-- Per-piece transport (design §3 Step 0(d)): the exact action of
`Assemble.innerSeg bits j` at `i` is `lvlRowEE` of the agenda shape,
applied to the readback of the input vector.  Via M3 (transport along
`finCongr (count_eq_extent …)`, NA:205/303) + M-SEG on `segAt` (NA:269).
Unconditional (migrated; was `idealRowEE` modulo `PlanRealizesHyp`). -/
theorem innerSeg_exact_apply {k : ℕ} (bits : Finset (Fin k))
    (j : Fin (Assemble.agendaL bits).length)
    (w : EuclideanSpace ℂ (Fin (Assemble.extentM bits))) (i : Fin (Assemble.extentM bits)) :
    exactInterval (fun t => walshArrayOperator ((Assemble.innerSeg bits j).2 t)) 0
        (Assemble.innerSeg bits j).1 w i =
      lvlRowEE (contractArity k) (walshBatchWidth k) ((Assemble.agendaL bits).get j).level
        ((Assemble.agendaL bits).get j) rfl (Assemble.pref_dvd_agenda bits _ (List.get_mem _ _))
        (fun q => if hq : q < Assemble.extentM bits then w ⟨q, hq⟩ else 0) i.val :=
  segAt_exact_apply_generic bits ((Assemble.agendaL bits).get j) (List.get_mem _ _)
    (Assemble.count_eq_extent bits _ (List.get_mem _ _)) w i

/-- One agenda step, abstracted over the fold value `y` (EmissionStep
pattern): the exact action of `Assemble.innerSeg bits ⟨t, htlen⟩` on the
vector read back from `y` is `lvlRowEE` of the agenda shape at `t`
applied to `y`.  Via `innerSeg_exact_apply` + `lvlRowEETot_reads_lt_count`
(matches migrated `idealRowEE_reads_lt_count` usage; M0 for `idealRowEE`
is kept for the §10 bridge target). -/
private theorem step_exact {k : ℕ} (bits : Finset (Fin k))
    {t : ℕ} (htlen : t < (Assemble.agendaL bits).length) (y : ℕ → ℂ)
    (i : Fin (Assemble.extentM bits)) :
    exactInterval (fun s => walshArrayOperator
          ((Assemble.innerSeg bits ⟨t, htlen⟩).2 s)) 0
        (Assemble.innerSeg bits ⟨t, htlen⟩).1
        (WithLp.toLp 2 (fun j : Fin (Assemble.extentM bits) => y j.val)) i =
      lvlRowEE (contractArity k) (walshBatchWidth k)
        ((Assemble.agendaL bits).get ⟨t, htlen⟩).level
        ((Assemble.agendaL bits).get ⟨t, htlen⟩) rfl
        (Assemble.pref_dvd_agenda bits _ (List.get_mem _ _)) y i.val := by
  rw [innerSeg_exact_apply bits ⟨t, htlen⟩ _ i]
  have hσmem : (Assemble.agendaL bits).get ⟨t, htlen⟩ ∈ Assemble.agendaL bits :=
    List.get_mem _ _
  have hcnt : count (contractArity k) ((Assemble.agendaL bits).get ⟨t, htlen⟩) =
      Assemble.extentM bits :=
    Assemble.count_eq_extent bits _ hσmem
  have hn : i.val < count (contractArity k) ((Assemble.agendaL bits).get ⟨t, htlen⟩) := by
    rw [hcnt]; exact i.isLt
  have hdvd : (walshBatchWidth k) ^
      ((Assemble.agendaL bits).get ⟨t, htlen⟩).level ∣
      ((Assemble.agendaL bits).get ⟨t, htlen⟩).pref :=
    Assemble.pref_dvd_agenda bits _ hσmem
  rw [← lvlRowEETot_eq _ _ rfl hdvd, ← lvlRowEETot_eq _ _ rfl hdvd]
  apply lvlRowEETot_reads_lt_count rfl rfl _ hdvd _ _ _ hn
  intro q hq
  have hqM : q < Assemble.extentM bits := by rw [← hcnt]; exact hq
  show (fun q => if hq : q < Assemble.extentM bits then
      (WithLp.toLp 2 (fun j : Fin (Assemble.extentM bits) => y j.val)) ⟨q, hq⟩ else (0 : ℂ)) q = y q
  simp only [dif_pos hqM]

/-- Generic successor-step fold identity over abstract atoms: `segAt` is an
opaque segment-at-index function with `hstep` matching `step_exact`'s shape
syntactically, so concrete instantiation is a single term-mode `exact` with
no `rw`/`simp` over `agendaL`/`innerSeg` terms. -/
private theorem fold_take_succ_generic {M A W : ℕ}
    (segs : List (WalshTrajectorySegment M)) (ages : List Shape)
    (hlen : segs.length = ages.length)
    (v0 : EuclideanSpace ℂ (Fin M)) (y0 : ℕ → ℂ)
    (segAt : ∀ t : ℕ, t < ages.length → WalshTrajectorySegment M)
    (hseg : ∀ (t : ℕ) (ht : t < ages.length),
      segAt t ht = segs.get ⟨t, by rw [hlen]; exact ht⟩)
    (hstep : ∀ (t : ℕ) (htlen : t < ages.length) (y : ℕ → ℂ) (i : Fin M),
      exactInterval (fun s => walshArrayOperator ((segAt t htlen).2 s)) 0
          (segAt t htlen).1
          (WithLp.toLp 2 (fun j : Fin M => y j.val)) i =
        lvlRowEETot A W (ages.get ⟨t, htlen⟩) y i.val)
    (t : ℕ) (ht : t + 1 ≤ ages.length)
    (ih : (segs.take t).foldl (fun w seg =>
        exactInterval (fun s => walshArrayOperator (seg.2 s)) 0 seg.1 w) v0 =
      WithLp.toLp 2 (fun i : Fin M => ((ages.take t).foldl
        (fun y σ => lvlRowEETot A W σ y) y0) i.val)) :
    ((segs.take (t + 1)).foldl (fun w seg =>
        exactInterval (fun s => walshArrayOperator (seg.2 s)) 0 seg.1 w) v0 =
      WithLp.toLp 2 (fun i : Fin M => ((ages.take (t + 1)).foldl
        (fun y σ => lvlRowEETot A W σ y) y0) i.val)) := by
  have htlen : t < ages.length := by omega
  have htseg : t < segs.length := by rw [hlen]; exact htlen
  have htakeSeg : segs.take (t + 1) = segs.take t ++ [segs.get ⟨t, htseg⟩] := by
    rw [List.take_succ_eq_append_getElem htseg, List.get_eq_getElem]
  have htakeAge : ages.take (t + 1) = ages.take t ++ [ages.get ⟨t, htlen⟩] := by
    rw [List.take_succ_eq_append_getElem htlen, List.get_eq_getElem]
  rw [htakeSeg, htakeAge, ← hseg t htlen]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [ih]
  ext ⟨i, hi⟩
  exact hstep t htlen _ ⟨i, hi⟩

/-- Generic tail: from the full-prefix fold identity (`hfullTake`) and the
concatenation identity (`hconcat`, over opaque `plan`/`steps`), conclude the
readback identity. All `rw` is over abstract atoms; concrete side closes by
term-mode `exact`. -/
private theorem prodTraj_tail_generic {M A W : ℕ}
    (segs : List (WalshTrajectorySegment M)) (ages : List Shape)
    (hlen : segs.length = ages.length)
    (v0 : EuclideanSpace ℂ (Fin M)) (y0 : ℕ → ℂ)
    (plan : ℕ → Fin M → WalshArrayEntry (Fin M)) (steps : ℕ)
    (n : ℕ) (hn : n < M)
    (hfullTake : (segs.take ages.length).foldl (fun w seg =>
        exactInterval (fun s => walshArrayOperator (seg.2 s)) 0 seg.1 w) v0 =
      WithLp.toLp 2 (fun i : Fin M => ((ages.take ages.length).foldl
        (fun y σ => lvlRowEETot A W σ y) y0) i.val))
    (hconcat : exactInterval (fun t => walshArrayOperator (plan t)) 0 steps v0 =
      segs.foldl (fun w seg =>
        exactInterval (fun s => walshArrayOperator (seg.2 s)) 0 seg.1 w) v0) :
    exactInterval (fun t => walshArrayOperator (plan t)) 0 steps v0 ⟨n, hn⟩ =
      (ages.foldl (fun y σ => lvlRowEETot A W σ y) y0) n := by
  have htakeSeg : segs.take ages.length = segs :=
    List.take_of_length_le (le_of_eq hlen)
  have htakeAge : ages.take ages.length = ages :=
    List.take_of_length_le le_rfl
  rw [htakeSeg, htakeAge] at hfullTake
  calc exactInterval (fun t => walshArrayOperator (plan t)) 0 steps v0 ⟨n, hn⟩
      = (segs.foldl (fun w seg =>
          exactInterval (fun s => walshArrayOperator (seg.2 s)) 0 seg.1 w) v0) ⟨n, hn⟩ :=
        congrArg (fun w : EuclideanSpace ℂ (Fin M) => w ⟨n, hn⟩) hconcat
    _ = (WithLp.toLp 2 (fun i : Fin M =>
          ((ages.foldl (fun y σ => lvlRowEETot A W σ y) y0)) i.val)) ⟨n, hn⟩ :=
        congrArg (fun w : EuclideanSpace ℂ (Fin M) => w ⟨n, hn⟩) hfullTake
    _ = (ages.foldl (fun y σ => lvlRowEETot A W σ y) y0) n := rfl

/-- Agenda fold skeleton (design §3 Step 0): the production trajectory's
exact action, read back at `n < extentM`, is the `agendaL` fold of
`lvlRowEETot`.  (Migrated from `prodTraj_exact_eq_idealFold (H)`;
unconditional now.) -/
theorem prodTraj_exact_eq_lvlFold {k : ℕ}
    (bits : Finset (Fin k)) (payload : Fin (2 ^ k) → Record k)
    (v : EuclideanSpace ℂ (Fin (Assemble.extentM bits))) (n : ℕ)
    (hn : n < Assemble.extentM bits) :
    exactInterval (fun t => walshArrayOperator ((EmissionAssemble.inpTraj bits payload).plan t))
        0 (EmissionAssemble.inpTraj bits payload).steps v ⟨n, hn⟩ =
      ((Assemble.agendaL bits).foldl
        (fun y σ => lvlRowEETot (contractArity k) (walshBatchWidth k) σ y)
        (fun i => if hi : i < Assemble.extentM bits then v ⟨i, hi⟩ else 0)) n := by
  have hlen : (List.ofFn (fun j => Assemble.innerSeg bits j)).length =
      (Assemble.agendaL bits).length := by simp
  have hP : ∀ t : ℕ, t ≤ (Assemble.agendaL bits).length →
      ((List.ofFn (fun j => Assemble.innerSeg bits j)).take t).foldl
          (fun w seg => exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1 w) v =
        WithLp.toLp 2 (fun i : Fin (Assemble.extentM bits) =>
          (((Assemble.agendaL bits).take t).foldl
            (fun y σ => lvlRowEETot (contractArity k) (walshBatchWidth k) σ y)
            (fun i => if hi : i < Assemble.extentM bits then v ⟨i, hi⟩ else 0)) i.val) := by
    intro t
    induction t with
    | zero =>
      intro _
      ext ⟨i, hi⟩
      show v ⟨i, hi⟩ =
        (fun q => if hq : q < Assemble.extentM bits then v ⟨q, hq⟩ else 0) i
      simp only [dif_pos hi]
    | succ t ih =>
      intro ht
      have ht' : t ≤ (Assemble.agendaL bits).length := by omega
      refine fold_take_succ_generic (List.ofFn (fun j => Assemble.innerSeg bits j))
        (Assemble.agendaL bits) hlen v
        (fun i => if hi : i < Assemble.extentM bits then v ⟨i, hi⟩ else 0)
        (fun t ht => Assemble.innerSeg bits ⟨t, ht⟩)
        (fun t ht => by
          show Assemble.innerSeg bits ⟨t, ht⟩ =
            (List.ofFn (fun j => Assemble.innerSeg bits j)).get ⟨t, by rw [hlen]; exact ht⟩
          rw [List.get_eq_getElem]
          simp only [List.getElem_ofFn])
        (fun t htlen y i => ?_) t ht (ih ht')
      have hdvd : (walshBatchWidth k) ^
          ((Assemble.agendaL bits).get ⟨t, htlen⟩).level ∣
          ((Assemble.agendaL bits).get ⟨t, htlen⟩).pref :=
        Assemble.pref_dvd_agenda bits _ (List.get_mem _ _)
      rw [lvlRowEETot_eq _ _ rfl hdvd]
      exact step_exact bits htlen y i
  have hconcat : exactInterval
        (fun t => walshArrayOperator ((EmissionAssemble.inpTraj bits payload).plan t))
        0 (EmissionAssemble.inpTraj bits payload).steps v =
      (List.ofFn (fun j => Assemble.innerSeg bits j)).foldl
        (fun w seg => exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1 w) v := by
    show exactInterval (fun t => walshArrayOperator
        (concatSegmentsPlan (List.ofFn (fun j => Assemble.innerSeg bits j)) t)) 0
        (concatSegmentsLen (List.ofFn (fun j => Assemble.innerSeg bits j))) v = _
    exact exactInterval_concatSegments_apply _ _
  exact prodTraj_tail_generic (List.ofFn (fun j => Assemble.innerSeg bits j))
    (Assemble.agendaL bits) hlen v
    (fun i => if hi : i < Assemble.extentM bits then v ⟨i, hi⟩ else 0)
    (fun t => (EmissionAssemble.inpTraj bits payload).plan t)
    (EmissionAssemble.inpTraj bits payload).steps n hn
    (hP (Assemble.agendaL bits).length le_rfl) hconcat

/-! ## §9 `PlanRealizesFoldProd` (design §2.2) and §5.1 (migrated) -/

/-- The provable instantiated statement (design §2.2), **migrated**:
`EF:240`'s `PlanRealizesFold` with `inpTraj` replaced by the closed
production trajectory `EmissionAssemble.inpTraj bits payload` (ESP:213)
and the agenda fold of `lvlRowEETot` in place of `idealRowEE`. -/
def PlanRealizesFoldProd : Prop :=
  ∀ {k : ℕ} (bits : Finset (Fin k)) (payload : Fin (2 ^ k) → Record k)
    (p : Equiv.Perm (Fin k)),
    (∀ j, (EmissionAssemble.inpTraj bits payload).initial j =
      LocalGather.zeroAfter (2 ^ k)
        (LocalGather.lift (LocalGather.gatherInput p payload)) j.val) →
    ∀ j : Fin (2 ^ k),
      exactInterval
        (fun t => walshArrayOperator ((EmissionAssemble.inpTraj bits payload).plan t))
        0 (EmissionAssemble.inpTraj bits payload).steps
        (recordArray (EmissionAssemble.inpTraj bits payload).initial)
        ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k)
          (by simpa using bits.card_le_univ))⟩ =
        ((Pieces.schedule (contractArity k) (walshBatchWidth k) (walshBatchWidth_pos k)
            k bits.card (componentBits k)).foldl
          (fun y p => lvlRowEETot (contractArity k) (walshBatchWidth k) p y)
          (fun n => value k (LocalGather.zeroAfter (2 ^ k)
            (LocalGather.lift (LocalGather.gatherInput p payload)) n))) j.val

/-- Fold congruence below the bank (design §3 Step 2), migrated:
two inputs agreeing below `m` give `lvlRowEETot`-folds agreeing below
`m`, when every shape has `count = m` and satisfies the divisibility
locus (`W ^ level ∣ pref`, true on agenda shapes via `pref_dvd_agenda`;
required here since off-locus `lvlRowEETot` is the junk value `0`, for
which readout locality is false in general). -/
theorem foldl_lvlRowEETot_congr_below {k m : ℕ} :
    ∀ (l : List Shape)
      (hl : ∀ σ ∈ l, count (contractArity k) σ = m ∧
        (walshBatchWidth k) ^ σ.level ∣ σ.pref) (x y : ℕ → ℂ),
      (∀ i < m, x i = y i) → ∀ i < m,
        (l.foldl (fun y σ => lvlRowEETot (contractArity k) (walshBatchWidth k) σ y) x) i =
          (l.foldl (fun y σ => lvlRowEETot (contractArity k) (walshBatchWidth k) σ y) y) i := by
  intro l
  induction l with
  | nil => intro _ x y hxy i hi; exact hxy i hi
  | cons σ rest ih =>
    intro hl x y hxy i hi
    simp only [List.foldl_cons]
    have hσpair := hl σ (List.mem_cons_self ..)
    have hσ : count (contractArity k) σ = m := hσpair.1
    have hσdvd : (walshBatchWidth k) ^ σ.level ∣ σ.pref := hσpair.2
    have hiσ : i < count (contractArity k) σ := by rw [hσ]; exact hi
    refine ih (fun τ hτ => hl τ (List.mem_cons_of_mem _ hτ)) _ _ ?_ i hi
    intro j hj
    have hjσ : j < count (contractArity k) σ := by rw [hσ]; exact hj
    exact lvlRowEETot_reads_lt_count rfl rfl σ hσdvd x y
      (fun q hq => hxy q (by rw [← hσ]; exact hq)) hjσ

/-- **`PlanRealizesFoldProd`, proved unconditionally** (migrated;
was `PlanRealizesFoldProd_of_hyp (H)`): agenda skeleton at
`v := recordArray (inpTraj …).initial`, initial vector identified by
`hinit` + §9 fold congruence. -/
theorem PlanRealizesFoldProd_proved : PlanRealizesFoldProd := by
  intro k bits payload p hinit j
  have hnM : j.val < Assemble.extentM bits :=
    j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k)
      (by simpa using bits.card_le_univ))
  have hskel := prodTraj_exact_eq_lvlFold bits payload
    (recordArray (EmissionAssemble.inpTraj bits payload).initial) j.val hnM
  rw [hskel]
  apply foldl_lvlRowEETot_congr_below
  · intro σ hσ
    exact ⟨Assemble.count_eq_extent bits σ hσ, Assemble.pref_dvd_agenda bits σ hσ⟩
  · intro i hi
    rw [dif_pos hi]
    exact congrArg (value k) (hinit ⟨i, hi⟩)
  · exact hnM

/-- Name kept for downstream compatibility (`H` unused now that the
bundle is inhabited: `hyp_proved`). -/
theorem PlanRealizesFoldProd_of_hyp (_H : PlanRealizesHyp) : PlanRealizesFoldProd :=
  PlanRealizesFoldProd_proved

/-- §5.1 application form (migrated): per-root `hexactFold` instance
of EE:1128 at `inpTraj := EmissionAssemble.inpTraj bits payload`
(design §5.1), unconditional, conclusion in `lvlRowEETot` agenda fold. -/
theorem hexactFold_prod {k : ℕ} (bits : Finset (Fin k))
    (payload : Fin (2 ^ k) → Record k) (p : Equiv.Perm (Fin k))
    (hinit : ∀ j, (EmissionAssemble.inpTraj bits payload).initial j =
      LocalGather.zeroAfter (2 ^ k)
        (LocalGather.lift (LocalGather.gatherInput p payload)) j.val) :
    ∀ j : Fin (2 ^ k),
      exactInterval
        (fun t => walshArrayOperator ((EmissionAssemble.inpTraj bits payload).plan t))
        0 (EmissionAssemble.inpTraj bits payload).steps
        (recordArray (EmissionAssemble.inpTraj bits payload).initial)
        ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k)
          (by simpa using bits.card_le_univ))⟩ =
        ((Pieces.schedule (contractArity k) (walshBatchWidth k) (walshBatchWidth_pos k)
            k bits.card (componentBits k)).foldl
          (fun y p => lvlRowEETot (contractArity k) (walshBatchWidth k) p y)
          (fun n => value k (LocalGather.zeroAfter (2 ^ k)
            (LocalGather.lift (LocalGather.gatherInput p payload)) n))) j.val :=
  PlanRealizesFoldProd_proved bits payload p hinit

/-! ## §10 §5.2 wiring: restated `emission_error_assembled_prod` (migrated) -/

/-- **The bridge on the §5.2 error route (now discharged).**
Agenda fold of `lvlRowEETot` = agenda fold of `idealRowEE`, on inputs
arising as `value k ∘ zeroAfter…lift…`.  With the strided base the
level-0 rows agree definitionally (`lvlRowEE_zero`), and agreement
propagates through the schedule fold by on-bank readout locality
(`lvlRowEETot_reads_lt_count` + `idealRowEE_reads_lt_count`, both
below `extentM`); the instance is `lvlFoldEqIdealFold_proved` below.
(SegDefect's `corrected_fold_eq_flatWalsh_apply` is the same identity
via `BaseRowDiag.corrected_fold_eq_flatWalsh`; SegDefect/BaseRowDiag
are downstream of this file, so the discharge is inline.) -/
structure LvlFoldEqIdealFold where
  bridge : ∀ {k : ℕ} (bits : Finset (Fin k)) (payload : Fin (2 ^ k) → Record k)
    (p : Equiv.Perm (Fin k)) (n : ℕ) (hn : n < 2 ^ k),
    ((Pieces.schedule (contractArity k) (walshBatchWidth k) (walshBatchWidth_pos k)
        k bits.card (componentBits k)).foldl
      (fun y σ => lvlRowEETot (contractArity k) (walshBatchWidth k) σ y)
      (fun m => value k (LocalGather.zeroAfter (2 ^ k)
        (LocalGather.lift (LocalGather.gatherInput p payload)) m))) n =
    ((Pieces.schedule (contractArity k) (walshBatchWidth k) (walshBatchWidth_pos k)
        k bits.card (componentBits k)).foldl
      (fun y σ => idealRowEE (contractArity k) σ y)
      (fun m => value k (LocalGather.zeroAfter (2 ^ k)
        (LocalGather.lift (LocalGather.gatherInput p payload)) m))) n

/-- **The bridge discharged (inline): agenda fold of `lvlRowEETot`
= agenda fold of `idealRowEE`.**  Same identity as
`SegDefect.corrected_fold_eq_flatWalsh_apply` via
`BaseRowDiag.corrected_fold_eq_flatWalsh` (both downstream of this
file, hence inline): it suffices that on every schedule shape
`lvlRowEETot σ y m = idealRowEE σ y m` for `m < count σ` —
`lvlRowEETot_eq` (agenda shapes satisfy `W^level ∣ pref` via
`Assemble.pref_dvd_agenda`, and `count = extentM` via
`Assemble.count_eq_extent`) followed by the inline
`lvlRowEE_eq_idealRowEE` — and that agreement propagates through
the fold by readout locality
(`lvlRowEETot_reads_lt_count` + `idealRowEE_reads_lt_count`, both
below the common bank `extentM`).  The fold is over
`Pieces.schedule … bits.card …`, which is definitionally
`Assemble.agendaL bits`. -/
theorem lvlFoldEqIdealFold_proved : LvlFoldEqIdealFold where
  bridge := by
    intro k bits payload p n hn
    -- Common bank: every schedule (= agendaL) shape has count = extentM.
    set sched := Pieces.schedule (contractArity k) (walshBatchWidth k)
      (walshBatchWidth_pos k) k bits.card (componentBits k) with hscheddef
    have hmem : ∀ σ ∈ sched, σ ∈ Assemble.agendaL bits := fun σ hσ => hσ
    have hcountM : ∀ σ ∈ sched, count (contractArity k) σ = Assemble.extentM bits :=
      fun σ hσ => Assemble.count_eq_extent bits σ (hmem σ hσ)
    have hdiv : ∀ σ ∈ sched, (walshBatchWidth k) ^ σ.level ∣ σ.pref :=
      fun σ hσ => Assemble.pref_dvd_agenda bits σ (hmem σ hσ)
    have hnM : n < Assemble.extentM bits := by
      have h2k : 2 ^ k ≤ Assemble.extentM bits :=
        extentEE_ge (walshBatchWidth_pos k) (by simpa using bits.card_le_univ)
      exact hn.trans_le h2k
    -- Generalized tail congruence with agreeing starting states below extentM.
    have htail : ∀ (l' : List Shape) (hl' : ∀ σ ∈ l', σ ∈ sched)
        (x₁ x₂ : ℕ → ℂ) (hx : ∀ i < Assemble.extentM bits, x₁ i = x₂ i)
        (m : ℕ) (hm : m < Assemble.extentM bits),
        (l'.foldl (fun y σ => lvlRowEETot (contractArity k) (walshBatchWidth k) σ y) x₁) m =
          (l'.foldl (fun y σ => idealRowEE (contractArity k) σ y) x₂) m := by
      intro l'
      induction l' with
      | nil => intro _ x₁ x₂ hx m hm; exact hx m hm
      | cons τ l'' ihl' =>
        intro hl' x₁ x₂ hx m hm
        have hτmem : τ ∈ sched := hl' τ (by simp)
        have hτcnt : count (contractArity k) τ = Assemble.extentM bits :=
          hcountM τ hτmem
        have hτdiv : (walshBatchWidth k) ^ τ.level ∣ τ.pref := hdiv τ hτmem
        simp only [List.foldl_cons]
        apply ihl' (fun τ' hτ' => hl' τ' (List.mem_cons_of_mem _ hτ')) _ _ _ m hm
        intro i hi
        have hiτ : i < count (contractArity k) τ := by rwa [hτcnt]
        have e1 : lvlRowEETot (contractArity k) (walshBatchWidth k) τ x₁ i =
            idealRowEE (contractArity k) τ x₁ i := by
          rw [lvlRowEETot_eq τ τ.level rfl hτdiv]
          exact lvlRowEE_eq_idealRowEE τ.level τ rfl hτdiv x₁ i hiτ
        rw [e1]
        exact idealRowEE_reads_lt_count τ x₁ x₂
          (fun j hj => hx j (hτcnt ▸ hj)) hiτ
    exact htail sched (fun σ hσ => hσ) _ _ (fun i _ => rfl) n hnM

/-- Restated assembled theorem (design §5.2): conclusion of
`EmissionErrorDischarge.emission_error_discharged` (ED:304), with the
exact identification now supplied by `hprod` (the migrated
`hexactFold_prod`, `lvlRowEETot` fold) composed with the named
bridge `hbridge : LvlFoldEqIdealFold`.  Proof body is ED:304's /
the previous version's, with `hexactFold` obtained from
`hprod`+`hbridge` after rewriting `inpTraj` along
`contract_trajectory_eq`/`hcl`.  Width: `hWidth_le_batch_discharge`
(ED:154); Odd: `hodd_complete_oddButterfly` (ED:211). -/
theorem emission_error_assembled_prod (mPow : ℕ)
    (hbridge : LvlFoldEqIdealFold)
    (hprod : ∀ {k : ℕ} (bits : Finset (Fin k)) (payload : Fin (2 ^ k) → Record k)
      (p : Equiv.Perm (Fin k)),
      (∀ j, (EmissionAssemble.inpTraj bits payload).initial j =
        LocalGather.zeroAfter (2 ^ k)
          (LocalGather.lift (LocalGather.gatherInput p payload)) j.val) →
      ∀ j : Fin (2 ^ k),
        exactInterval
          (fun t => walshArrayOperator ((EmissionAssemble.inpTraj bits payload).plan t))
          0 (EmissionAssemble.inpTraj bits payload).steps
          (recordArray (EmissionAssemble.inpTraj bits payload).initial)
          ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k)
            (by simpa using bits.card_le_univ))⟩ =
          ((Pieces.schedule (contractArity k) (walshBatchWidth k) (walshBatchWidth_pos k)
              k bits.card (componentBits k)).foldl
            (fun y p => lvlRowEETot (contractArity k) (walshBatchWidth k) p y)
            (fun n => value k (LocalGather.zeroAfter (2 ^ k)
              (LocalGather.lift (LocalGather.gatherInput p payload)) n))) j.val) :
    ∀ᶠ k : ℕ in atTop, ∀ (bits : Finset (Fin k)) (payload : Fin (2 ^ k) → Record k)
      (p : Equiv.Perm (Fin k))
      (occ : PhysicalWalsh.PaddingHeader.extra (contractArity k) (walshBatchWidth k)
        k bits.card ≤ 2 ^ k)
      (c : LocalContract k bits.card (LocalGather.gatherInput p payload))
      (inpTraj : WalshEmittedTrajectory
        (extentEE (contractArity k) (walshBatchWidth k) k bits.card) k),
      (contract_trajectory_eq : c.trajectory = inpTraj) →
      (hcl : c.trajectory = EmissionAssemble.inpTraj bits payload) →
      (∀ j, inpTraj.initial j =
        LocalGather.zeroAfter (2 ^ k)
          (LocalGather.lift (LocalGather.gatherInput p payload)) j.val) →
      ∀ B d : ℕ, 1 ≤ B → B ≤ walshBatchWidth k ^ mPow → d ≤ Nat.log 2 k →
      WalshArraySchedule inpTraj.plan
        ((2 : ℝ) ^ (2 * walshRectangleWordWidth (walshHalfLabels k) + 2)) B d 0 inpTraj.steps →
      ‖exactInterval (fun t => walshArrayOperator (inpTraj.plan t)) 0 inpTraj.steps‖ ≤ 1 →
      ‖recordArray (ι := Fin (2 ^ k)) payload‖ ≤ (2 : ℝ) ^ (13 * k) →
      let L := (Pieces.schedule (contractArity k) (walshBatchWidth k)
        (walshBatchWidth_pos k) k bits.card (componentBits k)).length
      ‖recordArray (ι := Fin (2 ^ k))
          (OddFinishEE bits.card (oddButterflyEE (k := k) bits.card) (fun j => c.state L j.val)) -
        WithLp.toLp 2 (BoxFin.flatWalsh (lowWin k bits.card (by simpa using bits.card_le_univ)) *ᵥ
          (fun j => value k (LocalGather.gatherInput p payload j)))‖ ≤
        1 / (2 : ℝ) ^ (50 * k) := by
  filter_upwards [eventually_ge_atTop 1,
    guarded_prior_local mPow hWidth_le_batch_discharge] with k hk1 hpriorEv
    bits payload p occ c inpTraj contract_trajectory_eq hcl hinit B d hB1 hB hd hsched hcontr hnorm
  intro L
  have hsel : bits.card ≤ k := by simpa using bits.card_le_univ
  have htraj : inpTraj = EmissionAssemble.inpTraj bits payload := by
    rw [← contract_trajectory_eq, hcl]
  have hinitProd : ∀ j, (EmissionAssemble.inpTraj bits payload).initial j =
      LocalGather.zeroAfter (2 ^ k)
        (LocalGather.lift (LocalGather.gatherInput p payload)) j.val := by
    intro j
    rw [← htraj]
    exact hinit j
  have hexactFold : ∀ j : Fin (2 ^ k),
      exactInterval (fun t => walshArrayOperator (inpTraj.plan t)) 0 inpTraj.steps
        (recordArray inpTraj.initial)
        ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩ =
        ((Pieces.schedule (contractArity k) (walshBatchWidth k) (walshBatchWidth_pos k)
            k bits.card (componentBits k)).foldl
          (fun y p => idealRowEE (contractArity k) p y)
          (fun n => value k (LocalGather.zeroAfter (2 ^ k)
            (LocalGather.lift (LocalGather.gatherInput p payload)) n))) j.val := by
    intro j
    rw [htraj]
    exact (hprod bits payload p hinitProd j).trans
      (hbridge.bridge bits payload p j.val j.isLt)
  have hz : ∀ j : Fin (2^k), c.state L j.val =
      inpTraj.final ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩ := by
    intro j
    have hfin := c.trajectory_final ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩
    rw [contract_trajectory_eq] at hfin
    exact hfin
  obtain ⟨hguard16, hprior67⟩ := hpriorEv bits payload p occ inpTraj B d hB1 hB hd hsched hinit hnorm
  have hinitNorm : ‖recordArray inpTraj.initial‖ ≤ (2 : ℝ) ^ (13 * k) := by
    have heq : inpTraj.initial =
        fun j => LocalGather.zeroAfter (2^k)
          (LocalGather.lift (LocalGather.gatherInput p payload)) j.val :=
      funext hinit
    rw [heq]
    exact (norm_recordArray_initial_le (extentEE_ge (walshBatchWidth_pos k) hsel) p payload).trans hnorm
  have hex13 : ‖exactInterval (fun t => walshArrayOperator (inpTraj.plan t)) 0 inpTraj.steps
      (recordArray inpTraj.initial)‖ ≤ (2 : ℝ) ^ (13 * k) := by
    calc
      _ ≤ ‖exactInterval (fun t => walshArrayOperator (inpTraj.plan t)) 0 inpTraj.steps‖ *
          ‖recordArray inpTraj.initial‖ :=
        (exactInterval _ _ _).le_opNorm _
      _ ≤ 1 * (2 : ℝ) ^ (13 * k) := mul_le_mul hcontr hinitNorm (norm_nonneg _) zero_le_one
      _ = (2 : ℝ) ^ (13 * k) := one_mul _
  set z : Fin (2^k) → Record k := fun j => c.state L j.val with hzdef
  have hzarr : z = (fun j : Fin (2^k) => inpTraj.final ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩) := funext hz
  have hguard14 : ‖recordArray z‖ ≤ (2 : ℝ) ^ (14 * k) := by
    have hemb_eq : recordArray z =
        WithLp.toLp 2 (fun j : Fin (2^k) =>
          recordArray inpTraj.final
            ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩) := by
      ext j
      change value k (c.state L j.val) = _
      rw [hz j]
      rfl
    have hex_restr : ‖WithLp.toLp 2 (fun j : Fin (2^k) =>
        exactInterval (fun t => walshArrayOperator (inpTraj.plan t)) 0 inpTraj.steps
          (recordArray inpTraj.initial)
          ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩)‖ ≤
        (2 : ℝ) ^ (13 * k) := by
      have hle := norm_comp_embedding_le_local
        (⟨fun j : Fin (2^k) => (⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩ :
          Fin (extentEE (contractArity k) (walshBatchWidth k) k bits.card)), by
          intro a b hab; ext; have h2 := congrArg Fin.val hab; simpa using h2⟩ :
          Fin (2^k) ↪ Fin (extentEE (contractArity k) (walshBatchWidth k) k bits.card))
        (exactInterval (fun t => walshArrayOperator (inpTraj.plan t)) 0 inpTraj.steps
          (recordArray inpTraj.initial))
      exact hle.trans hex13
    calc
      ‖recordArray z‖ = ‖WithLp.toLp 2 (fun j : Fin (2^k) =>
          recordArray inpTraj.final
            ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩)‖ := by
            rw [hemb_eq]
      _ ≤ ‖WithLp.toLp 2 (fun j : Fin (2^k) =>
            exactInterval (fun t => walshArrayOperator (inpTraj.plan t)) 0 inpTraj.steps
              (recordArray inpTraj.initial)
              ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩)‖ +
          ‖recordArray (fun j : Fin (2^k) =>
              inpTraj.final ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩) -
            WithLp.toLp 2 (fun j : Fin (2^k) =>
              exactInterval (fun t => walshArrayOperator (inpTraj.plan t)) 0 inpTraj.steps
                (recordArray inpTraj.initial)
                ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩)‖ := by
            have htri := norm_le_norm_sub_add
              (WithLp.toLp 2 (fun j : Fin (2^k) =>
                recordArray inpTraj.final
                  ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩))
              (WithLp.toLp 2 (fun j : Fin (2^k) =>
                exactInterval (fun t => walshArrayOperator (inpTraj.plan t)) 0 inpTraj.steps
                  (recordArray inpTraj.initial)
                  ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩))
            have hcomm : ‖WithLp.toLp 2 (fun j : Fin (2^k) =>
                exactInterval (fun t => walshArrayOperator (inpTraj.plan t)) 0 inpTraj.steps
                  (recordArray inpTraj.initial)
                  ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩)‖ +
              ‖WithLp.toLp 2 (fun j : Fin (2^k) =>
                recordArray inpTraj.final
                  ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩) -
                WithLp.toLp 2 (fun j : Fin (2^k) =>
                  exactInterval (fun t => walshArrayOperator (inpTraj.plan t)) 0 inpTraj.steps
                    (recordArray inpTraj.initial)
                    ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩)‖ =
              ‖WithLp.toLp 2 (fun j : Fin (2^k) =>
                recordArray inpTraj.final
                  ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩) -
                WithLp.toLp 2 (fun j : Fin (2^k) =>
                  exactInterval (fun t => walshArrayOperator (inpTraj.plan t)) 0 inpTraj.steps
                    (recordArray inpTraj.initial)
                    ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩)‖ +
              ‖WithLp.toLp 2 (fun j : Fin (2^k) =>
                exactInterval (fun t => walshArrayOperator (inpTraj.plan t)) 0 inpTraj.steps
                  (recordArray inpTraj.initial)
                  ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩)‖ := add_comm _ _
            have e1 : recordArray (fun j : Fin (2^k) =>
                inpTraj.final ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩) =
                WithLp.toLp 2 (fun j : Fin (2^k) =>
                  recordArray inpTraj.final
                    ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩) := by
              ext j; rfl
            rw [e1]
            linarith [htri]
      _ ≤ (2 : ℝ) ^ (13 * k) + 1 / (2 : ℝ) ^ (67 * k) := add_le_add hex_restr hprior67
      _ ≤ (2 : ℝ) ^ (14 * k) := by
          calc (2 : ℝ) ^ (13 * k) + 1 / (2 : ℝ) ^ (67 * k)
              ≤ (2 : ℝ) ^ (13 * k) + 1 := by
                have h1 : (1:ℝ) / (2 : ℝ) ^ (67 * k) ≤ 1 :=
                  (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
                linarith
            _ ≤ (2 : ℝ) ^ (13 * k + 1) := by
                rw [pow_succ]
                have h2 : (1:ℝ) ≤ (2 : ℝ) ^ (13 * k) := one_le_pow₀ (by norm_num)
                linarith
            _ ≤ (2 : ℝ) ^ (14 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpriorFold : ‖recordArray z - WithLp.toLp 2 (fun j : Fin (2^k) =>
      ((Pieces.schedule (contractArity k) (walshBatchWidth k) (walshBatchWidth_pos k)
          k bits.card (componentBits k)).foldl
        (fun y p => idealRowEE (contractArity k) p y)
        (fun n => value k (LocalGather.zeroAfter (2^k)
          (LocalGather.lift (LocalGather.gatherInput p payload)) n))) j.val)‖ ≤
      1 / (2 : ℝ) ^ (67 * k) := by
    have heqvec : (fun j : Fin (2^k) =>
        ((Pieces.schedule (contractArity k) (walshBatchWidth k) (walshBatchWidth_pos k)
            k bits.card (componentBits k)).foldl
          (fun y p => idealRowEE (contractArity k) p y)
          (fun n => value k (LocalGather.zeroAfter (2^k)
            (LocalGather.lift (LocalGather.gatherInput p payload)) n))) j.val) =
        (fun j : Fin (2^k) =>
          exactInterval (fun t => walshArrayOperator (inpTraj.plan t)) 0 inpTraj.steps
            (recordArray inpTraj.initial)
            ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k) hsel)⟩) := by
      funext j
      exact (hexactFold j).symm
    rw [heqvec]
    rw [hzarr]
    exact hprior67
  have huPrefix : (fun j : Fin (2^k) =>
      (fun n => value k (LocalGather.zeroAfter (2^k)
        (LocalGather.lift (LocalGather.gatherInput p payload)) n)) j.val) =
      (fun j => value k (LocalGather.gatherInput p payload j)) := by
    funext j
    simp [LocalGather.zeroAfter, LocalGather.lift, j.isLt]
  have hodd := odd_finish_error_local hsel hk1 (oddButterflyEE (k := k) bits.card)
    (fun n => value k (LocalGather.zeroAfter (2^k)
      (LocalGather.lift (LocalGather.gatherInput p payload)) n)) z hguard14 hpriorFold
    (hodd_complete_oddButterfly hsel hk1)
  rw [huPrefix] at hodd
  exact hodd

#print axioms idealRowEE_reads_lt_count
#print axioms exactInterval_walshLanePlan_apply
#print axioms exactInterval_transportSeg_apply
#print axioms exactInterval_concatSegments_apply
#print axioms walshArrayOperator_mulAddPlan_zeroFrac_id
#print axioms exactInterval_concatPlan_zeroMulAdd
#print axioms baseSeg_exact_apply_terminalRow_apply
#print axioms segOfLevel_exact_eq_lvlRowEE
#print axioms mBase_terminal
#print axioms mStep_lvl_proved
#print axioms hyp_proved
#print axioms innerSeg_exact_apply
#print axioms prodTraj_exact_eq_lvlFold
#print axioms PlanRealizesFoldProd_proved
#print axioms PlanRealizesFoldProd_of_hyp
#print axioms hexactFold_prod
#print axioms lvlRowEE_eq_idealRowEE
#print axioms segOfLevel_exact_eq_idealRowEE
#print axioms lvlFoldEqIdealFold_proved
#print axioms emission_error_assembled_prod

end AdaptiveTape.PlanRealizesProd
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
