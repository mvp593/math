/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshEmissionError
import OAI.Computability.NearSquareRoot.PhysicalWalshOdd
import OAI.Computability.NearSquareRoot.PrecisionFlatWalshWindowMatrix
import OAI.Computability.NearSquareRoot.PrecisionFlatWalshNodeIdeal
import OAI.Computability.NearSquareRoot.PhysicalWalshSelectedMeaning

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-! # Discharge of the `emission_error` error hypotheses

`AdaptiveWalshEmissionError.emission_error` is conditional on three named
hypotheses.  Their status, settled here:

* (a) `hWidth_le_batch`: **DISCHARGED unconditionally** (indeed for every
  `k`, not merely eventually).  The chain is the one of
  `AdaptiveWalshEmittedPrecision.walshRectangleWordWidth_succ_le_batch`
  (`2 * walshRectangleWordWidth (walshHalfLabels k) + 1 ≤ walshBatchWidth k`),
  whose source is present in this lane but whose olean is NOT in the
  buildable closure, so it is reproved here verbatim-structure.  The
  EmissionError form needs `+2` instead of `+1`; the extra `+1` is paid
  by strictness in the middle step: with `m = walshHalfLabels k` and
  `q = walshQueryCount k ≥ 3`, `16 * (m+1)^2 ≤ 16 * q^2 < 81 * q^2 ≤ q^4 * q^2 = q^6`,
  so `2 * wordWidth + 1 < q^6 ≤ walshBatchWidth k` and hence
  `2 * wordWidth + 2 ≤ walshBatchWidth k` for ALL `k`.

* (b) `hodd_complete`: **DISCHARGED for the true Odd butterfly**, and the
  hypothesis as universally quantified in EmissionError (over an arbitrary
  supplied `butterfly`) is *false as stated* for arbitrary butterfly — it
  is only true when `butterfly` is the physical `Odd.output` pass.  The
  upstream statement `PhysicalWalsh.Odd.complete_error`
  (`PhysicalWalshOdd.lean:165`) IS locatable in this workspace's upstream
  sources and its olean IS present in the pinned cache
  (`build/adaptive-lean-4.34.1/upstream/OAI/Computability/NearSquareRoot/PhysicalWalshOdd.olean`),
  contrary to the closure audit in EmissionError (which predates that
  olean).  We therefore import it and prove
  `hodd_complete_oddButterfly`: EmissionError's exact `hodd_complete`
  shape with `butterfly := oddButterflyEE s` (the conditional
  `Odd.output` pass), via two bridges:
  `OddFinishEE s (oddButterflyEE s) = Odd.finish s` (both sides are the
  same `dite` on `1 ≤ k ∧ s % 2 = 1`) and
  `idealRowEE = FlatWalshNode.idealRow` (the local copy is *definitionally*
  upstream `activeRow`), plus `lowWin = FlatWalshWindow.bits k s 0 _`.

* (c) `hexactFold`: **NOT derivable from the hypotheses available**; the
  exact-operator-equals-foldl-idealRow identification for an arbitrary
  emitted trajectory is genuinely missing (in EmissionError it is
  PieceNode's `hexact` hypothesis; the EmissionError hypotheses on a
  trajectory — schedule certificate, validity, initial shape — constrain
  only norm bounds, not the operator itself, so no such identification
  can be extracted from them).  We isolate it as the single named
  hypothesis `ExactFoldIdentification`, prove the fully reduced theorem
  `emission_error_discharged` modulo exactly that hypothesis (and the
  contract-shape hypotheses `contract_trajectory_eq`, `hinit`, schedule,
  contraction, occurrence, initial-norm, which are part of the local
  contract, not error hypotheses), and prove the provable half of the
  identification chain: the upstream foldl target composed with the
  terminal `activeRow (s % 2) 1` is definitionally the
  `flatWalsh (lowWin …) *ᵥ u` target (`foldl_terminal_flatWalsh`, via
  upstream `PhysicalWalsh.Pieces.ideal_selected`).  So the single missing
  link is precisely: trajectory exact operator `= foldl idealRowEE`.
  No claim is made that `emission_error` is unconditional: with
  `ExactFoldIdentification` removed, the statement is exactly as strong
  as that identification.

No `sorry`/`admit`/custom axioms.  Axioms are printed below.
-/

namespace AdaptiveTape.EmissionErrorDischarge

open Filter Matrix
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalshNode

open AdaptiveTape.LevelRecursion
open AdaptiveTape.NodeInputConstruction
open AdaptiveTape.EmissionError

/-! ## (a) Width: `2 * walshRectangleWordWidth (walshHalfLabels k) + 2 ≤ walshBatchWidth k` for all `k` -/

/-- Reproof (strict form) of `walshRectangleWordWidth_succ_le_batch`
(`AdaptiveWalshEmittedPrecision:211`, source present, olean absent from
the pinned proof cache): the `+1` bound upgraded to a strict `< q^6`
bound, which pays for EmissionError's `+2`. -/
theorem walshRectangleWordWidth_succ_succ_le_batch (k : ℕ) :
    2 * walshRectangleWordWidth (walshHalfLabels k) + 2 ≤ walshBatchWidth k := by
  let m := walshHalfLabels k
  let q := walshQueryCount k
  have hclog : Nat.clog 2 (4 * m + 1) ≤ 4 * m + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := 4 * m + 1)).le
  have hWidth : 2 * walshRectangleWordWidth m + 1 ≤ 16 * (m + 1) ^ 2 := by
    have h := Nat.mul_le_mul_right m hclog
    unfold walshRectangleWordWidth
    nlinarith only [h]
  have hd_le : walshHalfLabels k ≤ walshQueryExponent k :=
    (walshHalfLabels_bounds k).1
  have hm : m + 1 ≤ q := by
    have hpow : walshQueryExponent k + 1 ≤ 2 ^ walshQueryExponent k :=
      Nat.succ_le_of_lt Nat.lt_two_pow_self
    have hq3 : 3 ≤ q := by
      have he : 1 ≤ walshQueryExponent k := Nat.two_pow_pos _
      have h2e : 2 ≤ 2 ^ walshQueryExponent k := by
        have h := Nat.pow_le_pow_right (show 0 < 2 by decide) he
        simpa using h
      dsimp only [q, walshQueryCount]
      omega
    dsimp only [m, q, walshQueryCount]
    omega
  have hq3 : 3 ≤ q := by
    have he : 1 ≤ walshQueryExponent k := Nat.two_pow_pos _
    have h2e : 2 ≤ 2 ^ walshQueryExponent k := by
      have h := Nat.pow_le_pow_right (show 0 < 2 by decide) he
      simpa using h
    dsimp only [q, walshQueryCount]
    omega
  have hCoeff : 16 * (m + 1) ^ 2 < q ^ 6 := by
    have hq4 : 81 ≤ q ^ 4 := by
      have h := Nat.pow_le_pow_left hq3 4
      norm_num at h ⊢
      exact h
    calc
      16 * (m + 1) ^ 2 ≤ 16 * q ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hm 2)
      _ < 81 * q ^ 2 := by
        have hpos : 0 < q ^ 2 := by positivity
        exact (Nat.mul_lt_mul_right hpos).mpr (by norm_num)
      _ ≤ q ^ 4 * q ^ 2 := Nat.mul_le_mul_right _ hq4
      _ = q ^ 6 := by rw [← pow_add]
  have hshift : (2 : ℕ) ^ walshShiftMoment k ≤ walshShiftCount k := by
    have hdegree : 1 ≤ walshShiftDegree k :=
      Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < q)
    unfold walshShiftCount
    apply Nat.pow_le_pow_left
    change 2 ^ 1 ≤ 2 ^ walshShiftDegree k
    exact Nat.pow_le_pow_right (by decide) hdegree
  have hbatch : walshShiftCount k ≤ walshBatchWidth k := by
    unfold walshBatchWidth
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hlt : 2 * walshRectangleWordWidth (walshHalfLabels k) + 1 < q ^ 6 :=
    hWidth.trans_lt hCoeff
  exact (by omega : 2 * walshRectangleWordWidth (walshHalfLabels k) + 2 ≤ q ^ 6).trans
    ((walshQueryCount_pow_six_le k).trans (hshift.trans hbatch))

#print axioms walshRectangleWordWidth_succ_succ_le_batch

/-- (a) in the eventual form consumed by `emission_error`: discharged,
indeed pointwise. -/
theorem hWidth_le_batch_discharge :
    ∀ᶠ k : ℕ in atTop,
      2 * walshRectangleWordWidth (walshHalfLabels k) + 2 ≤ walshBatchWidth k :=
  Filter.Eventually.of_forall walshRectangleWordWidth_succ_succ_le_batch

#print axioms hWidth_le_batch_discharge

/-! ## Bridges for (b) -/

/-- EmissionError's local `idealRowEE` is definitionally upstream
`FlatWalshNode.idealRow` (`activeRow (grow A σ.level) σ.suff`): the local
copy at EmissionError:838 is textually upstream `activeRow`
(`PrecisionFlatWalshNodeIdeal:62`). -/
theorem idealRowEE_eq_idealRow (A : ℕ) (σ : Shape) :
    idealRowEE A σ =
      OAI.Computability.NearSquareRoot.FlatWalshNode.idealRow A σ :=
  rfl

/-- EmissionError's `lowWin k s hs` is upstream
`FlatWalshWindow.bits k s 0 _` (`PrecisionFlatWalshWindowMatrix:26`:
`bits n L d h = univ.image (embed n L d h)`, `embed j = ⟨j.val + d, _⟩`;
at `d = 0` this is `{i | i.val < s}`). -/
theorem lowWin_eq_bits {k s : ℕ} (hs : s ≤ k) :
    lowWin k s hs =
      OAI.Computability.NearSquareRoot.FlatWalshWindow.bits k s 0 (by omega) := by
  ext i
  simp [lowWin, OAI.Computability.NearSquareRoot.FlatWalshWindow.mem_bits]

/-- The true physical Odd butterfly, as a supplied `butterfly` for
EmissionError's local `OddFinishEE`: the conditional `Odd.output` pass,
exactly upstream `Odd.finish`'s branch (`PhysicalWalshOdd:95`:
`finish s x = if h : 1 ≤ k ∧ s % 2 = 1 then output h.1 x else x`). -/
def oddButterflyEE {k : ℕ} (s : ℕ) :
    (Fin (2 ^ k) → Record k) → Fin (2 ^ k) → Record k :=
  fun z => if h : 1 ≤ k ∧ s % 2 = 1 then
    OAI.Computability.NearSquareRoot.PhysicalWalsh.Odd.output h.1 z else z

theorem oddFinishEE_oddButterfly_eq_finish {k s : ℕ}
    (z : Fin (2 ^ k) → Record k) :
    OddFinishEE s (oddButterflyEE (k := k) s) z =
      OAI.Computability.NearSquareRoot.PhysicalWalsh.Odd.finish s z := by
  by_cases h : 1 ≤ k ∧ s % 2 = 1 <;>
    simp [OddFinishEE, oddButterflyEE,
      OAI.Computability.NearSquareRoot.PhysicalWalsh.Odd.finish, h]

#print axioms idealRowEE_eq_idealRow
#print axioms lowWin_eq_bits
#print axioms oddFinishEE_oddButterfly_eq_finish

/-! ## (b) `hodd_complete` discharged for the true butterfly -/

/-- EmissionError's `hodd_complete` statement shape, with the butterfly
specialized to the true physical pass `oddButterflyEE s`, discharged via
upstream `PhysicalWalsh.Odd.complete_error`
(`PhysicalWalshOdd:165`, olean present in the pinned upstream cache).
For an arbitrary supplied butterfly the EmissionError-universal statement
is false; this is the honest discharged form. -/
theorem hodd_complete_oddButterfly {k s : ℕ} (hs : s ≤ k) (hk : 1 ≤ k)
    (u : ℕ → ℂ) (z : Fin (2 ^ k) → Record k)
    (hguard : ‖recordArray z‖ ≤ (2 : ℝ) ^ (14 * k))
    (hprior : ‖recordArray z - WithLp.toLp 2 (fun j : Fin (2 ^ k) =>
      ((Pieces.schedule (contractArity k) (walshBatchWidth k) (walshBatchWidth_pos k)
          k s (componentBits k)).foldl
        (fun y p => idealRowEE (contractArity k) p y) u) j.val)‖ ≤
        1 / (2 : ℝ) ^ (67 * k)) :
    ‖recordArray (OddFinishEE s (oddButterflyEE (k := k) s) z) - WithLp.toLp 2
      (BoxFin.flatWalsh (lowWin k s hs) *ᵥ (fun i => u i.val))‖ ≤
        1 / (2 : ℝ) ^ (55 * k) + 1 / (2 : ℝ) ^ (67 * k) := by
  have hA : 1 < contractArity k := by
    have h := contractArity_ge_two k
    omega
  have hpriorUp : ‖recordArray z - WithLp.toLp 2 (fun j : Fin (2 ^ k) =>
      ((Pieces.schedule (contractArity k) (walshBatchWidth k) (walshBatchWidth_pos k)
          k s (componentBits k)).foldl
        (fun y p => OAI.Computability.NearSquareRoot.FlatWalshNode.idealRow
          (contractArity k) p y) u) j.val)‖ ≤
        1 / (2 : ℝ) ^ (67 * k) := by
    simpa only [idealRowEE_eq_idealRow] using hprior
  have hcomp := OAI.Computability.NearSquareRoot.PhysicalWalsh.Odd.complete_error
    (contractArity k) (walshBatchWidth k) hA (walshBatchWidth_pos k)
    hs (componentBits k) u z hguard hpriorUp
  rw [oddFinishEE_oddButterfly_eq_finish z, lowWin_eq_bits hs]
  exact hcomp

#print axioms hodd_complete_oddButterfly

/-! ## (c) The foldl target is provably the flatWalsh target; the trajectory identification is the single missing link -/

/-- Provable half of (c): upstream `PhysicalWalsh.Pieces.ideal_selected`
(`PhysicalWalshSelectedMeaning:70`), transported along the definitional
bridges, says the foldl-idealRow state followed by the terminal
`activeRow (s % 2) 1` pass is exactly `flatWalsh (lowWin …) *ᵥ u`.  Hence
once a trajectory's exact operator is identified with the foldl (the
named hypothesis below), `complete_error` closes the target with no
further gap. -/
theorem foldl_terminal_flatWalsh {k s : ℕ} (hs : s ≤ k) (u : ℕ → ℂ) :
    (fun z : Fin (2 ^ k) =>
      OAI.Computability.NearSquareRoot.FlatWalshNode.activeRow (s % 2) 1
        ((Pieces.schedule (contractArity k) (walshBatchWidth k) (walshBatchWidth_pos k)
            k s (componentBits k)).foldl
          (fun y p => idealRowEE (contractArity k) p y) u) z.val) =
      BoxFin.flatWalsh (lowWin k s hs) *ᵥ (fun i => u i.val) := by
  have hA : 1 < contractArity k := by
    have h := contractArity_ge_two k
    omega
  have h := OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.ideal_selected
    (contractArity k) (walshBatchWidth k) hA (walshBatchWidth_pos k)
    k s (componentBits k) hs u
  simpa only [idealRowEE_eq_idealRow, lowWin_eq_bits hs] using h

#print axioms foldl_terminal_flatWalsh

/-- The single missing identification (c), isolated and named: an emitted
trajectory's exact interval operator, applied to its (gathered, zero-extended)
initial array and restricted to the output embedding, equals the
foldl-`idealRowEE` state.  This is EmissionError's per-root `hexactFold`
hypothesis, PieceNode's `hexact` hypothesis in EmissionError's foldl form.
EmissionError's hypotheses on a trajectory (schedule certificate with norm
bounds, validity, initial shape) do not determine its plan operators, so
this identification is NOT derivable from them; it is exactly the missing
plan↔schedule realization link. -/
def ExactFoldIdentification : Prop :=
  ∀ {k : ℕ} (bits : Finset (Fin k)) (payload : Fin (2 ^ k) → Record k)
    (p : Equiv.Perm (Fin k))
    (inpTraj : WalshEmittedTrajectory
      (extentEE (contractArity k) (walshBatchWidth k) k bits.card) k),
    (∀ j, inpTraj.initial j =
      LocalGather.zeroAfter (2 ^ k)
        (LocalGather.lift (LocalGather.gatherInput p payload)) j.val) →
    ∀ j : Fin (2 ^ k),
      exactInterval (fun t => walshArrayOperator (inpTraj.plan t)) 0 inpTraj.steps
        (recordArray inpTraj.initial)
        ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k)
          (by simpa using bits.card_le_univ))⟩ =
        ((Pieces.schedule (contractArity k) (walshBatchWidth k) (walshBatchWidth_pos k)
            k bits.card (componentBits k)).foldl
          (fun y p => idealRowEE (contractArity k) p y)
          (fun n => value k (LocalGather.zeroAfter (2 ^ k)
            (LocalGather.lift (LocalGather.gatherInput p payload)) n))) j.val

/-! ## Reduced `emission_error`: width and Odd hypotheses discharged; conditional only on `ExactFoldIdentification` -/

/-- `emission_error` with (a) and (b) DISCHARGED: conditional only on the
single named identification `ExactFoldIdentification` (c) and the local
contract hypotheses.  The conclusion is at the true butterfly
`oddButterflyEE bits.card` (EmissionError's conclusion quantifies over an
arbitrary butterfly, which is only valid for the true pass).  Proof:
EmissionError's `emission_error` proof structure, with
`guarded_prior_local` fed `hWidth_le_batch_discharge` and the final Odd
transport fed `hodd_complete_oddButterfly` via `odd_finish_error_local`. -/
theorem emission_error_discharged (mPow : ℕ)
    (hExact : ExactFoldIdentification) :
    ∀ᶠ k : ℕ in atTop, ∀ (bits : Finset (Fin k)) (payload : Fin (2^k) → Record k)
      (p : Equiv.Perm (Fin k))
      (occ : PhysicalWalsh.PaddingHeader.extra (contractArity k) (walshBatchWidth k)
        k bits.card ≤ 2^k)
      (c : LocalContract k bits.card (LocalGather.gatherInput p payload))
      (inpTraj : WalshEmittedTrajectory
        (extentEE (contractArity k) (walshBatchWidth k) k bits.card) k),
      (contract_trajectory_eq : c.trajectory = inpTraj) →
      (∀ j, inpTraj.initial j =
        LocalGather.zeroAfter (2^k)
          (LocalGather.lift (LocalGather.gatherInput p payload)) j.val) →
      ∀ B d : ℕ, 1 ≤ B → B ≤ walshBatchWidth k ^ mPow → d ≤ Nat.log 2 k →
      WalshArraySchedule inpTraj.plan
        ((2 : ℝ) ^ (2 * walshRectangleWordWidth (walshHalfLabels k) + 2)) B d 0 inpTraj.steps →
      ‖exactInterval (fun t => walshArrayOperator (inpTraj.plan t)) 0 inpTraj.steps‖ ≤ 1 →
      ‖recordArray (ι := Fin (2^k)) payload‖ ≤ (2 : ℝ) ^ (13 * k) →
      let L := (Pieces.schedule (contractArity k) (walshBatchWidth k)
        (walshBatchWidth_pos k) k bits.card (componentBits k)).length
      ‖recordArray (ι := Fin (2^k))
          (OddFinishEE bits.card (oddButterflyEE (k := k) bits.card) (fun j => c.state L j.val)) -
        WithLp.toLp 2 (BoxFin.flatWalsh (lowWin k bits.card (by simpa using bits.card_le_univ)) *ᵥ
          (fun j => value k (LocalGather.gatherInput p payload j)))‖ ≤
        1 / (2 : ℝ) ^ (50 * k) := by
  filter_upwards [eventually_ge_atTop 1,
    guarded_prior_local mPow hWidth_le_batch_discharge] with k hk1 hpriorEv
    bits payload p occ c inpTraj contract_trajectory_eq hinit B d hB1 hB hd hsched hcontr hnorm
  intro L
  have hsel : bits.card ≤ k := by simpa using bits.card_le_univ
  have hexactFold := hExact bits payload p inpTraj hinit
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
  have hzarr : z = (fun j : Fin (2^k) => inpTraj.final ⟨j.val, j.isLt.trans_le
      (extentEE_ge (walshBatchWidth_pos k) hsel)⟩) := funext hz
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

#print axioms emission_error_discharged

end AdaptiveTape.EmissionErrorDischarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
