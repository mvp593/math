/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVariableGrouped
import AdaptiveWalshWidthBudget
import AdaptiveWalshChargedRouteAdapter
import AdaptiveWalshTapeRepairPredictors
import AdaptiveWalshTrajectory
import AdaptiveWalshPackedRow
import AdaptiveWalshBinaryLabelCharts
import OAI.Computability.NearSquareRoot.PhysicalWalshParamHeader

/-! # Emitted grouped Walsh sweep execution

This file wires the generalized grouped Walsh controller (`uniformGroupedCmd`),
the uniform agenda driver (`uniformAgendaSweep`), the runtime geometry setup
`(walshArity k, walshBatchWidth k)`, the charged-route deliveries, the spectral
repair correction stage (`generatedWalshCorrectionFromChecks_bounded`), and
multi-stage packed fixed-point multiply-add scans (`walshArrayRecords`) into
one concrete `BoundedTask` matching the exact input/output ABI of
`WalshGroupedRun.task`:

- Input:  `send ((tally k, tally s), Pieces.words (2^k) x)`
- Output: `send (Odd.words (result i))`

along with an explicit `WalshArrayEntry` trajectory representation for Part B2
(fixed-point accuracy) and explicit `tick`/`room` expressions for Part B3
(asymptotic time and workspace bounds).
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalsh.GroupedCommand
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier

open private core from OAI.Computability.NearSquareRoot.PhysicalWalshPaddingCommand
open private joinRun parkRun conformRun from OAI.Computability.NearSquareRoot.PhysicalWalshGroupedCommand
open private easyCmd easyRuns from OAI.Computability.NearSquareRoot.PhysicalWalshGroupedFixed
open private easyPaddingInput easySweepInput from AdaptiveWalshVariableGrouped
open private walshDictionarySize from AdaptiveWalshBinaryLabelCharts

/-! ## Section 1: Generalized grouped Walsh controller and agenda sweep -/

set_option maxHeartbeats 1200000 in
/-- `uniformGroupedCmd` works for any rounded even-sweep output `y`, without
requiring `y` to come from a precompiled `KernelPass.Plan`. -/
theorem uniformGroupedCmd_general :
    ∃ d C : ℕ, ∀ {I : Type} (A W k s : I → ℕ) (_hA : ∀ i, 1 < A i) (_hw : ∀ i, 0 < W i)
      (sweep : Cmd) (x y : (i : I) → ℕ → Record (k i))
      (_sel : ∀ i, s i ≤ k i)
      (_occ : ∀ i, PaddingHeader.extra (A i) (W i) (k i) (s i) ≤ 2 ^ k i)
      (T S : I → ℕ),
      let m i := extent (A i) (W i) (k i) (s i)
      let geometry i := (tally (A i), tally (W i))
      let price i := C * (A i + W i + k i + s i + 1) ^ d + 2 * (A i + W i) + 8
      EffectiveBoundedTask.Runs sweep T S
        (fun i => send ((geometry i, ((tally (k i), tally (s i)), tally (componentBits (k i) + 1))),
          words (m i) (zeroAfter (2 ^ k i) (x i))))
        (fun i => send (words (m i) (y i))) →
      EffectiveBoundedTask.Runs (uniformGroupedCmd sweep)
        (fun i => price i + T i + Odd.time (k i))
        (fun i => price i + S i + Odd.volume (k i))
        (fun i => send (geometry i, ((tally (k i), tally (s i)), words (2 ^ k i) (x i))))
        (fun i => send (Odd.words (Odd.finish (s i) (fun j => y i j.val)))) := by
  obtain ⟨d, C, padding⟩ := uniformPaddingCore
  refine ⟨d, C, ?_⟩
  intro I A W k s hA hw sweep x y sel occ T S m geometry price sweepRun
  let w i := componentBits (k i)
  let h i := ((tally (k i), tally (s i)), tally (w i + 1))
  let n i := 2 ^ k i
  let V i := n i * (w i + 1)
  let e i := PaddingHeader.extra (A i) (W i) (k i) (s i)
  let f i := (List.range (n i)).map (x i)
  have extentEq (i : I) : n i + e i = m i := Padding.total (A i) (hw i) (sel i)
  have nativePad := padding A W k s w hA f (by intro i; simp [f, n]) sel occ
  have padRun : EffectiveBoundedTask.Runs core (fun i => price i + 16 * V i) (fun i => price i + 16 * V i)
      (fun i => send (geometry i, ((h i).1, words (n i) (x i))))
      (fun i => send (tally (n i), words (m i) (zeroAfter (n i) (x i)))) := by
    apply conformRun nativePad _ _ _ _
    · intro i; dsimp only [price, V, n]; omega
    · intro i; dsimp only [price, V, n]; omega
    · intro i; simp only [f, words, List.map_map, ParamLiterals.literal, geometry, h, Code.send_prod]
    · intro i; rw [← extentEq i, padded_words]
  have trimBound (i : I) : n i ≤ ((List.range (m i)).map (y i)).length := by
    rw [List.length_map, List.length_range, ← extentEq i]
    exact Nat.le_add_right ..
  have nativeTrim := trimRuns w n (fun i => (List.range (m i)).map (y i)) trimBound
  have trimRun : EffectiveBoundedTask.Runs trimCmd
      (fun i => (m i + 1) * (w i + 1)) (fun i => (m i + 1) * (w i + 1))
      (fun i => send (tally (n i), words (m i) (y i))) (fun i => send (words (n i) (y i))) := by
    have trimClock (i : I) : (((List.range (m i)).map (y i)).length + 1) * (w i + 1) =
        (m i + 1) * (w i + 1) := by rw [List.length_map, List.length_range]
    apply conformRun nativeTrim trimClock trimClock _ _
    · intro i; simp only [words]; rw [List.map_map]
    · intro i; exact congrArg send (take_words (by simpa only [List.length_map, List.length_range] using trimBound i) (y i))
  let init i := (geometry i, (h i, words (n i) (x i)))
  let full i := ((geometry i, h i), (tally (n i), words (m i) (zeroAfter (n i) (x i))))
  let tail i := (((h i).1, tally (n i)), words (m i) (y i))
  have withWidth := parkRun (makeWidthRuns k s sel x) (fun i => send (geometry i))
  have toPad := easyRuns easyPaddingInput init
  have pad := parkRun padRun (fun i => send (geometry i, h i))
  have toSweep := easyRuns easySweepInput full
  have even := parkRun sweepRun (fun i => send ((h i).1, tally (n i)))
  have leave := leaveRuns tail
  have trim := parkRun trimRun (fun i => send (h i).1)
  have odd := oddRuns k s sel y
  have whole := joinRun (joinRun (joinRun (joinRun (joinRun (joinRun (joinRun withWidth toPad) pad)
    toSweep) even) leave) trim) odd
  have bounds (i : I) :
      size (geometry i) ≤ price i ∧ size (h i) ≤ 10 * V i + 8 ∧
      size (h i).1 ≤ 5 * V i + 3 ∧ size (tally (n i)) ≤ 2 * V i + 1 ∧
      size (words (n i) (x i)) ≤ 16 * V i + 1 ∧
      size (words (m i) (zeroAfter (n i) (x i))) ≤ 16 * V i + 1 ∧
      size (words (m i) (y i)) ≤ 16 * V i + 1 ∧ (m i + 1) * (w i + 1) ≤ 3 * V i := by
    have kn : k i < n i := Nat.lt_two_pow_self
    have np : 0 < n i := Nat.two_pow_pos _
    have nv : n i ≤ V i := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have wv : w i + 1 ≤ V i := Nat.le_mul_of_pos_left _ np
    have mn : m i ≤ 2 * n i := by
      have he : e i ≤ n i := occ i
      have hm := extentEq i
      omega
    have wordsBound (q : ℕ) (hq : q ≤ 2 * n i) (z : ℕ → Dusk.Grain (w i)) :
        size (words q z) ≤ 16 * V i + 1 := by
      rw [words_size]
      calc
        _ ≤ 2 * n i * (4 * (w i + 1) + 4) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hq) _
        _ ≤ _ := by dsimp only [V]; ring_nf; omega
    refine ⟨?_, ?_, ?_, ?_, wordsBound _ (by omega) _, wordsBound _ mn _, wordsBound _ mn _, ?_⟩
    · simp only [geometry, price, size_prod, size_tally, tally_length]; omega
    · have hs := sel i; simp only [h, size_prod, size_tally, tally_length]; omega
    · have hs := sel i; simp only [h, size_prod, size_tally, tally_length]; omega
    · rw [size_tally, tally_length]; omega
    · exact (Nat.mul_le_mul_right (w i + 1) (show m i + 1 ≤ 3 * n i by omega)).trans_eq (Nat.mul_assoc ..)
  have sendCount {X : Type} [Codec X] (value : X) : (send value).count = size value := rfl
  apply whole.bound 25000 25000 <;> intro i
  all_goals
    obtain ⟨geometrySize, headerSize, keySize, rulerSize, inputSize, paddedSize, resultSize, trimSize⟩ := bounds i
    have volRatio : V i ≤ 96 * Odd.volume (k i) := by
      unfold V n w Odd.volume componentBits; ring_nf; omega
    have volTime : Odd.volume (k i) ≤ Odd.time (k i) := Nat.mul_le_mul_left _ (GridTask.width_le_recordCost _)
    simp only [Function.comp_apply, init, full, tail, sendCount, size_prod] at *
  · omega
  · simp only [← Nat.add_max_add_right, max_le_iff]
    repeat' apply And.intro
    all_goals omega

/-- Wire `uniformAgendaSweep` directly into `uniformGroupedCmd_general` for an
arbitrary piece-level command `step` advancing a record trajectory `state`. -/
theorem uniformGroupedAgenda_general :
    ∃ (header : Cmd) (d C J padDegree padConstant : ℕ),
      ∀ {I : Type} (A W k s : I → ℕ) (_hA : ∀ i, 1 < A i) (hw : ∀ i, 0 < W i)
        (step : Cmd) (x : (i : I) → ℕ → Record (k i))
        (state : (i : I) → ℕ → ℕ → Record (k i))
        (_hstart : ∀ i, state i 0 = zeroAfter (2 ^ k i) (x i))
        (_sel : ∀ i, s i ≤ k i)
        (_occ : ∀ i, PaddingHeader.extra (A i) (W i) (k i) (s i) ≤ 2 ^ k i)
        (clockAt : I → ℕ → ℕ) (arena : I → ℕ),
        let w i := componentBits (k i)
        let m i := extent (A i) (W i) (k i) (s i)
        let L i := schedule (A i) (W i) (hw i) (k i) (s i) (w i)
        (∀ i, m i * (4 * (w i + 1) + 4) + 1 ≤ arena i) →
        EffectiveBoundedTask.Runs step
          (fun z : (i : I) × Fin (L i).length => clockAt z.1 ((L z.1).get z.2).level)
          (fun z => arena z.1)
          (fun z => send (Header.wire (A z.1) ((L z.1).get z.2), words (m z.1) (state z.1 z.2)))
          (fun z => send (Header.wire (A z.1) ((L z.1).get z.2), words (m z.1) (state z.1 (z.2.val + 1)))) →
        let agendaPrice i := C * (A i + W i + k i + s i + w i + 1) ^ d
        let G i := max (agendaPrice i) (J * (agendaPrice i + 1)) + arena i
        let evenTime i := 2 * (G i + 1) + ∑ j : Fin (walshPieceDigits (A i) (s i)).length,
          (walshPieceDigits (A i) (s i)).get j * (clockAt i j + G i + 1)
        let padPrice i := padConstant * (A i + W i + k i + s i + 1) ^ padDegree +
          2 * (A i + W i) + 8
        EffectiveBoundedTask.Runs (uniformGroupedCmd (agendaCmd (List Dusk.Pair) header step))
          (fun i => padPrice i + evenTime i + Odd.time (k i))
          (fun i => padPrice i + G i + Odd.volume (k i))
          (fun i => send ((tally (A i), tally (W i)), ((tally (k i), tally (s i)), words (2 ^ k i) (x i))))
          (fun i => send (Odd.words (Odd.finish (s i) (fun j => state i (L i).length j.val)))) := by
  obtain ⟨header, d, C, J, sweep⟩ := uniformAgendaSweep
  obtain ⟨padDegree, padConstant, grouped⟩ := uniformGroupedCmd_general
  refine ⟨header, d, C, J, padDegree, padConstant, ?_⟩
  intro I A W k s hA hw step x state hstart sel occ clockAt arena w m L vol stepRun
  have streamFit (i : I) (j : ℕ) (_ : j ≤ (L i).length) :
      size (words (m i) (state i j)) ≤ arena i := by
    rw [words_size]
    exact vol i
  have agendaRun := sweep (D := List Dusk.Pair) (step := step)
    A W k s w hA hw
    (fun i j => words (m i) (state i j)) clockAt arena streamFit stepRun
  have agendaConformed :
      EffectiveBoundedTask.Runs (agendaCmd (List Dusk.Pair) header step)
        (fun i => 2 * (max (C * (A i + W i + k i + s i + w i + 1) ^ d)
            (J * (C * (A i + W i + k i + s i + w i + 1) ^ d + 1)) + arena i + 1) +
          ∑ j : Fin (walshPieceDigits (A i) (s i)).length,
            (walshPieceDigits (A i) (s i)).get j *
              (clockAt i j + (max (C * (A i + W i + k i + s i + w i + 1) ^ d)
                (J * (C * (A i + W i + k i + s i + w i + 1) ^ d + 1)) + arena i) + 1))
        (fun i => max (C * (A i + W i + k i + s i + w i + 1) ^ d)
            (J * (C * (A i + W i + k i + s i + w i + 1) ^ d + 1)) + arena i)
        (fun i => send (((tally (A i), tally (W i)),
            ((tally (k i), tally (s i)), tally (componentBits (k i) + 1))),
          words (m i) (zeroAfter (2 ^ k i) (x i))))
        (fun i => send (words (m i) (state i (L i).length))) := by
    apply conformRun agendaRun (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl)
    intro i
    simp only [ParamLiterals.literal, Code.send_prod, hstart i, w]
  exact grouped A W k s hA hw _ x (fun i => state i (L i).length) sel occ _ _ agendaConformed

/-! ## Section 2: Width-dependent Walsh arity and runtime geometry setup -/

/-- The axis arity of the generated Walsh rectangle template at address width `k`. -/
def walshArity (k : ℕ) : ℕ :=
  2 * (walshQueryCount k + 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k)

theorem walshArity_eq_binaryQueryArity (k : ℕ) :
    walshArity k = BinaryQuery.Arity (walshQueryCount k)
      (walshDictionarySize (walshHalfLabels k) (walshAlphabetExponent k) - 1) := by
  unfold walshArity BinaryQuery.Arity walshDictionarySize
  omega

theorem walshArity_ge_two (k : ℕ) : 2 ≤ walshArity k := by
  unfold walshArity walshQueryCount
  have : 1 ≤ 2 ^ walshQueryExponent k := Nat.one_le_two_pow
  omega

theorem walshArity_le_four_mul_batch (k : ℕ) :
    walshArity k ≤ 4 * walshBatchWidth k := by
  let m := walshHalfLabels k
  let b := walshAlphabetExponent k
  have hm : 1 ≤ m := le_max_left ..
  have hb : 2 ≤ b := Nat.le_add_right ..
  have hshift : walshQueryCount k ≤ walshShiftCount k := by
    have hq : walshQueryCount k ≤ 2 ^ walshShiftDegree k :=
      Nat.le_pow_clog (by decide) _
    have hmom : 1 ≤ walshShiftMoment k := by
      have : 0 < walshShiftMoment k := walshShiftMoment_pos k
      omega
    calc
      walshQueryCount k ≤ 2 ^ walshShiftDegree k := hq
      _ = (2 ^ walshShiftDegree k) ^ 1 := (pow_one _).symm
      _ ≤ (2 ^ walshShiftDegree k) ^ walshShiftMoment k :=
        Nat.pow_le_pow_right (Nat.two_pow_pos _) hmom
  have hqBatch : walshQueryCount k ≤ walshBatchWidth k := by
    unfold walshBatchWidth
    exact hshift.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h2m : ∀ n, 1 ≤ n → 2 * n ≤ 4 ^ (2 * n - 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => decide
      | succ n =>
        have hprev := ih (by omega)
        have hstep : 2 * (n + 1 + 1) - 1 = (2 * (n + 1) - 1) + 2 := by omega
        rw [hstep, pow_add]
        omega
  have hpow4 : 4 ≤ 2 ^ b := by
    change 2 ^ 2 ≤ 2 ^ b
    exact Nat.pow_le_pow_right (by decide) hb
  have hdict : 2 * m * 2 ^ b ≤ (2 ^ b) ^ (2 * m) := by
    have h1 : 2 * m ≤ (2 ^ b) ^ (2 * m - 1) :=
      (h2m m hm).trans (Nat.pow_le_pow_left hpow4 _)
    calc
      2 * m * 2 ^ b ≤ (2 ^ b) ^ (2 * m - 1) * 2 ^ b := Nat.mul_le_mul_right _ h1
      _ = (2 ^ b) ^ (2 * m - 1 + 1) := (pow_succ _ _).symm
      _ = (2 ^ b) ^ (2 * m) := by congr 1; omega
  have hdictBatch : 2 * m * 2 ^ b ≤ walshBatchWidth k := by
    unfold walshBatchWidth
    have hpos : 0 < walshShiftCount k := by
      unfold walshShiftCount; positivity
    exact hdict.trans (Nat.le_mul_of_pos_left _ hpos)
  unfold walshArity
  dsimp only [m, b] at hdictBatch
  omega

private theorem clog2_realizes {I : Type} {r : Regime I} {n : I → ℕ} (hn : Realizes r n) :
    Realizes r (fun i => Nat.clog 2 (n i)) := by
  have hlog := ParamHeader.log_realizes (Realizes.fix 2) (fun _ => by decide) (hn.minused (Realizes.fix 1))
  have hres := (Realizes.fix 0).select (hlog.plus (Realizes.fix 1)) (hn.below (Realizes.fix 2))
  convert hres using 1
  funext i
  by_cases h : n i < 2
  · have h01 : n i = 0 ∨ n i = 1 := by omega
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  · simp only [h, ↓reduceIte]
    have h2 : 2 ≤ n i := by omega
    have hlo : 2 ^ Nat.log 2 (n i - 1) < n i := by
      have := Nat.pow_log_le_self 2 (show n i - 1 ≠ 0 by omega)
      omega
    have hhi : n i ≤ 2 ^ (Nat.log 2 (n i - 1) + 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n i - 1)
      omega
    have hc1 := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 hlo
    have hc2 := Nat.clog_le_of_le_pow hhi
    omega

private theorem sqrt_realizes {I : Type} {r : Regime I} {n : I → ℕ} (hn : Realizes r n) :
    Realizes r (fun i => Nat.sqrt (n i)) := by
  let bound := hn.plus (Realizes.fix 1)
  let addOne := (floor_ (fun i => n i + 1) bound).plus (Realizes.fix 1)
  have sq := addOne.times addOne
  have pred := (landing (fun i => n i + 1) bound n hn).below sq
  have record := (Realizes.fix 0).select (Realizes.fix 1) pred
  have test (i : I) (j : Fin (n i + 1)) :
      (if n i < (j.val + 1) * (j.val + 1) then 0 else 1) =
        (if j.val < Nat.sqrt (n i) then 1 else 0) := by
    by_cases h : n i < (j.val + 1) * (j.val + 1)
    · have hlt : Nat.sqrt (n i) < j.val + 1 := Nat.sqrt_lt'.mpr (by rw [pow_two]; exact h)
      simp [h, show ¬j.val < Nat.sqrt (n i) by omega]
    · have hle : j.val + 1 ≤ Nat.sqrt (n i) := Nat.le_sqrt'.mpr (by rw [pow_two]; exact le_of_not_gt h)
      simp [h, show j.val < Nat.sqrt (n i) by omega]
  have rows : r.Has (fun i => List.ofFn
      (fun j : Fin (n i + 1) => tally (if n i < (j.val + 1) * (j.val + 1) then 0 else 1))) :=
    harvest (fun i => n i + 1) bound _ record
  have hle (i : I) : Nat.sqrt (n i) ≤ n i + 1 := (Nat.sqrt_le_self (n i)).trans (Nat.le_succ _)
  simpa only [Function.comp_def, test, PaddingHeader.markedPrefix _ _ (hle _), Realizes, box]
    using rows.ez Easy.flatten

private theorem max_realizes {I : Type} {r : Regime I} {u v : I → ℕ}
    (hu : Realizes r u) (hv : Realizes r v) : Realizes r (fun i => max (u i) (v i)) := by
  have h := hv.select hu (hu.below hv)
  convert h using 1
  funext i
  by_cases hlt : u i < v i
  · simp [hlt, max_eq_right hlt.le]
  · simp [hlt, max_eq_left (le_of_not_gt hlt)]

private def walshGeometryRegime : Regime (ℕ × ℕ) where
  scale p := p.1 + p.2 + walshBatchWidth p.1
  header p := send (tally p.1, tally p.2)
  gauge := by
    refine ⟨1, 4, fun p => ?_⟩
    change size (tally p.1, tally p.2) ≤ 4 * (p.1 + p.2 + walshBatchWidth p.1 + 1) ^ 1
    simp only [size_prod, size_tally, tally_length, pow_one]
    omega

/-- Compute the width-dependent Walsh template geometry `(walshArity k, walshBatchWidth k)`
from `(tally k, tally s)` in polynomial time and space in `k + s + walshBatchWidth k`. -/
theorem walshGeometrySetup_bounded :
    ∃ d C : ℕ,
      let budget (p : ℕ × ℕ) := C * (p.1 + p.2 + walshBatchWidth p.1 + 1) ^ d
      BoundedTask budget budget
        (fun p : ℕ × ℕ => send (tally p.1, tally p.2))
        (fun p => send ((tally (walshArity p.1), tally (walshBatchWidth p.1)),
          (tally p.1, tally p.2))) := by
  let r := walshGeometryRegime
  have given : r.Has (fun p : ℕ × ℕ => (tally p.1, tally p.2)) := Regime.self
  have hk : Realizes r (fun p => p.1) := given.ez Easy.fst
  have hs : Realizes r (fun p => p.2) := given.ez Easy.snd
  have hbatchDom : Dom r.scale (fun p => walshBatchWidth p.1) :=
    (Dom.base _).mono (fun p => by dsimp [r, walshGeometryRegime]; omega)
  have hqDom : Dom r.scale (fun p => walshQueryCount p.1) := by
    refine hbatchDom.mono (fun p => ?_)
    have h1 : walshQueryCount p.1 ≤ walshShiftCount p.1 := by
      have hq : walshQueryCount p.1 ≤ 2 ^ walshShiftDegree p.1 := Nat.le_pow_clog (by decide) _
      have hmom : 1 ≤ walshShiftMoment p.1 := by have := walshShiftMoment_pos p.1; omega
      calc
        walshQueryCount p.1 ≤ (2 ^ walshShiftDegree p.1) ^ 1 := by simpa using hq
        _ ≤ (2 ^ walshShiftDegree p.1) ^ walshShiftMoment p.1 :=
          Nat.pow_le_pow_right (Nat.two_pow_pos _) hmom
    unfold walshBatchWidth
    exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have he : Realizes r (fun p => walshQueryExponent p.1) := by
    have c1 := clog2_realizes ((Realizes.fix 2).plus hk)
    have c2 := clog2_realizes c1
    have exp := ((Realizes.fix 2).times c2).dividing (Realizes.fix 5)
    have fig := (Figure.natural 2).repeated exp
    exact fig.pay (hqDom.mono (fun p => by
      change walshQueryExponent p.1 ≤ walshQueryCount p.1
      unfold walshQueryCount
      exact (Nat.lt_two_pow_self (n := walshQueryExponent p.1)).le.trans (Nat.le_add_left ..)))
  have hq : Realizes r (fun p => walshQueryCount p.1) := by
    have p2 := ((Figure.natural 2).repeated he).pay (hqDom.mono (fun p => by
      unfold walshQueryCount; omega))
    exact (Realizes.fix 1).plus p2
  have hm : Realizes r (fun p => walshHalfLabels p.1) := by
    have denom := clog2_realizes ((Realizes.fix 2).plus he)
    exact max_realizes (Realizes.fix 1) (sqrt_realizes (he.dividing denom))
  have hb : Realizes r (fun p => walshAlphabetExponent p.1) := by
    have num := (clog2_realizes hq).plus (hm.minused (Realizes.fix 1))
    exact (Realizes.fix 2).plus (num.dividing hm)
  have hsd : Realizes r (fun p => walshShiftDegree p.1) := clog2_realizes hq
  have hsm : Realizes r (fun p => walshShiftMoment p.1) := (Realizes.fix 6).times hsd
  have hsc : Realizes r (fun p => walshShiftCount p.1) := by
    have base := ((Figure.natural 2).repeated hsd).pay (hbatchDom.mono (fun p => by
      have hmom : 1 ≤ walshShiftMoment p.1 := by have := walshShiftMoment_pos p.1; omega
      have h1 : 2 ^ walshShiftDegree p.1 ≤ walshShiftCount p.1 := by
        unfold walshShiftCount
        calc
          2 ^ walshShiftDegree p.1 = (2 ^ walshShiftDegree p.1) ^ 1 := (pow_one _).symm
          _ ≤ (2 ^ walshShiftDegree p.1) ^ walshShiftMoment p.1 :=
            Nat.pow_le_pow_right (Nat.two_pow_pos _) hmom
      unfold walshBatchWidth
      exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))))
    exact ((Figure.of_spoken base).repeated hsm).pay (hbatchDom.mono (fun p => by
      unfold walshBatchWidth
      exact Nat.le_mul_of_pos_right _ (by positivity)))
  have h2b : Realizes r (fun p => 2 ^ walshAlphabetExponent p.1) := by
    refine ((Figure.natural 2).repeated hb).pay (hbatchDom.mono (fun p => ?_))
    have hm1 : 1 ≤ walshHalfLabels p.1 := le_max_left ..
    have hpow : 2 ^ walshAlphabetExponent p.1 ≤ (2 ^ walshAlphabetExponent p.1) ^ (2 * walshHalfLabels p.1) := by
      calc
        2 ^ walshAlphabetExponent p.1 = (2 ^ walshAlphabetExponent p.1) ^ 1 := (pow_one _).symm
        _ ≤ (2 ^ walshAlphabetExponent p.1) ^ (2 * walshHalfLabels p.1) :=
          Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)
    unfold walshBatchWidth
    have hpos : 0 < walshShiftCount p.1 := by unfold walshShiftCount; positivity
    exact hpow.trans (Nat.le_mul_of_pos_left _ hpos)
  have hlabelPow : Realizes r (fun p => (2 ^ walshAlphabetExponent p.1) ^ (2 * walshHalfLabels p.1)) := by
    refine ((Figure.of_spoken h2b).repeated ((Realizes.fix 2).times hm)).pay (hbatchDom.mono (fun p => ?_))
    unfold walshBatchWidth
    have hpos : 0 < walshShiftCount p.1 := by unfold walshShiftCount; positivity
    exact Nat.le_mul_of_pos_left _ hpos
  have hW : Realizes r (fun p => walshBatchWidth p.1) := hsc.times hlabelPow
  have hA : Realizes r (fun p => walshArity p.1) :=
    (Realizes.fix 2).times (hq.plus (((Realizes.fix 2).times hm).times h2b))
  have out : r.Has (fun p => ((tally (walshArity p.1), tally (walshBatchWidth p.1)),
      (tally p.1, tally p.2))) :=
    (hA.pair hW).pair given
  obtain ⟨b', hb', task⟩ := out
  obtain ⟨d, C, bound⟩ := r.gauge.add hb'
  refine ⟨d, C, (BoundedTask.of_time task).mono (fun p => ?_) (fun p => bound p)⟩
  exact (Nat.le_add_left (b' p) (r.header p).count).trans (bound p)

/-! ## Section 3: Explicit emitted instruction trajectory and sub-stage wiring -/

/-- Execute `N` sequential packed multiply-add stages in `words m` format,
emitting the exact `walshArrayRecords` trajectory state at step `N`. -/
theorem walshEmittedMulAddStages_bounded {I : Type} (k m b : I → ℕ)
    (N : ℕ)
    (q : ℕ → (i : I) → Fin (m i) → HermiteFraction)
    (initial : (i : I) → ℕ → Record (k i))
    (coeffWidth : ∀ t < N, ∀ i j, (q t i j).1.2.length + (q t i j).2.length + 1 ≤ b i)
    (short : ∀ i, b i ≤ k i + 1) :
    let plan (i : I) (t : ℕ) : Fin (m i) → WalshArrayEntry (Fin (m i)) :=
      walshArrayMulAddPlan (q t i) id id
    let state (i : I) : ℕ → ℕ → Record (k i) :=
      Nat.rec (initial i) (fun t prev => walshPieceMultiplyAdd (q t i) prev prev)
    let width i := 770 * k i + 54
    let volume i := m i * (384 * k i + 24) + 1
    let stageTime i := 16 * volume i + m i * (16384 * (width i * b i))
    let stageSpace i := 11 * volume i + 16384 * width i
    (∀ t i (j : Fin (m i)),
      state i t j = walshArrayRecords (plan i) (fun r => initial i r) t j) ∧
    (∀ t < N,
      BoundedTask stageTime stageSpace
        (fun i => send (List.ofFn (q t i), (words (m i) (state i t), words (m i) (state i t))))
        (fun i => send (words (m i) (state i (t + 1))))) := by
  intro plan state width volume stageTime stageSpace
  constructor
  · intro t
    induction t with
    | zero => intro i j; rfl
    | succ t ih =>
      intro i j
      change walshPieceMultiplyAdd (q t i) (state i t) (state i t) j =
        walshGrainMulAdd (q t i j)
          (walshArrayRecords (plan i) (fun r => initial i r) t j)
          (walshArrayRecords (plan i) (fun r => initial i r) t j)
      simp only [walshPieceMultiplyAdd, j.isLt, ↓reduceDIte, ih i j]
  · intro t ht
    exact walshPieceMultiplyAdd_bounded k m b (q t) (state · t) (state · t)
      (coeffWidth t ht) short

/-- Every charged route delivery in `walshChargedRoutePieceDeliveries_bounded`
matches one `WalshArrayEntry.mulAdd` step of `walshArrayRecords`. -/
theorem walshChargedRouteDeliveries_records {k n : ℕ}
    (v w : BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k))
    (x a : ℕ → Record k) (i : Fin (walshChargedRoutes v w).length) (j : Fin n) :
    let coeff := walshRectangleAtCoefficientWord k (Sum.inl ((walshChargedRoutes v w).get i))
    walshPieceMultiplyAdd (fun _ : Fin n => coeff) x a j =
      (WalshArrayEntry.mulAdd coeff (0, j) (1, j)).rounded
        (fun p : Fin 2 × Fin n => if p.1 = 0 then x p.2 else a p.2) := by
  simp [walshPieceMultiplyAdd, WalshArrayEntry.rounded, j.isLt]

/-- Wire the spectral check/correction solver (`generatedWalshCorrectionFromChecks_bounded`)
into a subsequent packed fixed-point multiply-add update on a record slice. -/
theorem walshCorrectionThenMulAdd_bounded {I : Type}
    (p : I → GeneratedWalshCorrectionFromChecksInput)
    (k n b : I → ℕ)
    (q : (i : I) → Fin (n i) → HermiteFraction)
    (x a : (i : I) → ℕ → Record (k i))
    (coeffWidth : ∀ i j, (q i j).1.2.length + (q i j).2.length + 1 ≤ b i)
    (short : ∀ i, b i ≤ k i + 1) :
    ∃ C e : ℕ,
      let repairBudget i := C * (walshRepairRowsScale (p i).1 + size (p i).2 + 1) ^ e
      let repairSpace i := size (generatedWalshRepairHeader (p i).1, (p i).2) + repairBudget i
      let width i := 770 * k i + 54
      let volume i := n i * (384 * k i + 24) + 1
      let scanTime i := 16 * volume i + n i * (16384 * (width i * b i))
      let scanSpace i := 11 * volume i + 16384 * width i
      let sliceIn i := (List.ofFn (q i), (words (n i) (x i), words (n i) (a i)))
      BoundedTask
        (fun i => repairBudget i + (size (generatedWalshCorrectionFromChecks (p i)) + scanTime i))
        (fun i => max (repairSpace i + size (sliceIn i))
          (scanSpace i + size (generatedWalshCorrectionFromChecks (p i))))
        (fun i => send ((generatedWalshRepairHeader (p i).1, (p i).2), sliceIn i))
        (fun i => send (generatedWalshCorrectionFromChecks (p i),
          words (n i) (walshPieceMultiplyAdd (q i) (x i) (a i)))) := by
  obtain ⟨C, e, repair⟩ := generatedWalshCorrectionFromChecks_bounded
  refine ⟨C, e, ?_⟩
  intro repairBudget repairSpace width volume scanTime scanSpace sliceIn
  have stage1 := (repair.on p).left (fun i => send (sliceIn i))
  have stage2 := (walshPieceMultiplyAdd_bounded k n b q x a coeffWidth short).right
    (fun i => send (generatedWalshCorrectionFromChecks (p i)))
  exact (stage1.compose stage2).conform (fun _ => rfl) (fun _ => rfl)
    (fun i => by simp [send_prod]) (fun i => by simp [send_prod])

/-! ## Section 4: Concrete grouped Walsh sweep matching `WalshGroupedRun.task` -/

private def attachWalshGeometry (v : ((Tally × Tally) × (Tally × Tally)) × List Dusk.Pair) :=
  (v.1.1, (v.1.2, v.2))

private theorem attachWalshGeometry_easy : Easy attachWalshGeometry := by
  unfold attachWalshGeometry
  fun_prop

/-- Piece-level execution contract for the adaptive grouped Walsh sweep.
A single shared command `step` advances the padded record stream across every
piece in `schedule (walshArity k) (walshBatchWidth k) ...`, with explicit
per-level clock `clockAt`, common workspace `arena`, and an explicit
`WalshEmittedTrajectory` witness for the full sweep. -/
structure WalshPieceStepContract {I : Type} (k s : I → ℕ)
    (x : (i : I) → ℕ → Record (k i)) where
  step : Cmd
  state : (i : I) → ℕ → ℕ → Record (k i)
  hstart : ∀ i, state i 0 = zeroAfter (2 ^ k i) (x i)
  clockAt : I → ℕ → ℕ
  arena : I → ℕ
  vol : ∀ i,
    extent (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i) *
      (4 * (componentBits (k i) + 1) + 4) + 1 ≤ arena i
  runs :
    let w i := componentBits (k i)
    let m i := extent (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i)
    let L i := schedule (walshArity (k i)) (walshBatchWidth (k i))
      (walshBatchWidth_pos (k i)) (k i) (s i) (w i)
    EffectiveBoundedTask.Runs step
      (fun z : (i : I) × Fin (L i).length => clockAt z.1 ((L z.1).get z.2).level)
      (fun z => arena z.1)
      (fun z => send (Header.wire (walshArity (k z.1)) ((L z.1).get z.2),
        words (m z.1) (state z.1 z.2)))
      (fun z => send (Header.wire (walshArity (k z.1)) ((L z.1).get z.2),
        words (m z.1) (state z.1 (z.2.val + 1))))
  trajectory : ∀ i,
    WalshEmittedTrajectory (extent (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i)) (k i)
  trajectory_initial : ∀ i (j : Fin _),
    (trajectory i).initial j = zeroAfter (2 ^ k i) (x i) j.val
  trajectory_final : ∀ i (j : Fin _),
    let L i := schedule (walshArity (k i)) (walshBatchWidth (k i))
      (walshBatchWidth_pos (k i)) (k i) (s i) (componentBits (k i))
    state i (L i).length j.val = (trajectory i).final j

/-- The concrete grouped Walsh output array produced by `uniformGroupedCmd`
around a piece-level step contract. -/
def WalshPieceStepContract.result {I : Type} {k s : I → ℕ}
    {x : (i : I) → ℕ → Record (k i)} (c : WalshPieceStepContract k s x) (i : I) :
    Fin (2 ^ k i) → Record (k i) :=
  let L := schedule (walshArity (k i)) (walshBatchWidth (k i))
    (walshBatchWidth_pos (k i)) (k i) (s i) (componentBits (k i))
  Odd.finish (s i) (fun j => c.state i L.length j.val)

/-- Wire the runtime geometry setup, `uniformGroupedCmd`, and the agenda-driven
piece step into one concrete `BoundedTask` matching the exact input/output ABI
of `WalshGroupedRun.task`, with explicit `tick` and `room` expressions. -/
theorem emittedWalshGroupedTask_of_pieceStep :
    ∃ (geomDeg geomConst d C J padDeg padConst : ℕ),
      ∀ {I : Type} (k s : I → ℕ) (x : (i : I) → ℕ → Record (k i))
        (_sel : ∀ i, s i ≤ k i)
        (_occ : ∀ i, PaddingHeader.extra (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i) ≤ 2 ^ k i)
        (c : WalshPieceStepContract k s x),
        let A i := walshArity (k i)
        let W i := walshBatchWidth (k i)
        let w i := componentBits (k i)
        let key i := (tally (k i), tally (s i))
        let geom i := (tally (A i), tally (W i))
        let film i := words (2 ^ k i) (x i)
        let geomBudget i := geomConst * (k i + s i + W i + 1) ^ geomDeg
        let packetSize i := size ((geom i, key i), film i)
        let agendaPrice i := C * (A i + W i + k i + s i + w i + 1) ^ d
        let G i := max (agendaPrice i) (J * (agendaPrice i + 1)) + c.arena i
        let evenTime i := 2 * (G i + 1) + ∑ j : Fin (walshPieceDigits (A i) (s i)).length,
          (walshPieceDigits (A i) (s i)).get j * (c.clockAt i j + G i + 1)
        let padPrice i := padConst * (A i + W i + k i + s i + 1) ^ padDeg + 2 * (A i + W i) + 8
        let tick i := geomBudget i + packetSize i + (padPrice i + evenTime i + Odd.time (k i))
        let room i := max (max (geomBudget i + size (film i)) (packetSize i + packetSize i))
          (padPrice i + G i + Odd.volume (k i))
        BoundedTask tick room
          (fun i => send (key i, film i))
          (fun i => send (Odd.words (c.result i))) := by
  obtain ⟨geomDeg, geomConst, geomSetup⟩ := walshGeometrySetup_bounded
  obtain ⟨header, d, C, J, padDeg, padConst, groupedAgenda⟩ := uniformGroupedAgenda_general
  refine ⟨geomDeg, geomConst, d, C, J, padDeg, padConst, ?_⟩
  intro I k s x sel occ c A W w key geom film geomBudget packetSize agendaPrice G evenTime padPrice tick room
  have hA (i : I) : 1 < A i := by
    have h2 := walshArity_ge_two (k i)
    dsimp only [A]
    omega
  have grouped := groupedAgenda A W k s hA (fun i => walshBatchWidth_pos (k i))
    c.step x c.state c.hstart sel occ c.clockAt c.arena c.vol c.runs
  let args i := ((geom i, key i), film i)
  have prepare := (geomSetup.on (fun i => (k i, s i))).left (fun i => send (film i))
  have attach := BoundedTask.of_time (attachWalshGeometry_easy.on args)
  exact ((prepare.compose attach).compose grouped.task).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Exact gathered-packet specialization matching `WalshGroupedRun.task` in
`AdaptiveMultiplierWorkDraft.lean`. -/
theorem emittedWalshGroupedRunTask :
    ∃ (geomDeg geomConst d C J padDeg padConst : ℕ),
      ∀ {I : Type} (k : I → ℕ) (bits : (i : I) → Finset (Fin (k i)))
        (payload : (i : I) → Fin (2 ^ k i) → Record (k i))
        (_occ : ∀ i, PaddingHeader.extra (walshArity (k i)) (walshBatchWidth (k i))
          (k i) (bits i).card ≤ 2 ^ k i)
        (c : WalshPieceStepContract k (fun i => (bits i).card)
          (fun i => PhysicalWalsh.GatherProgram.lift (PhysicalWalsh.GatherProgram.gatherInput
            (PhysicalWalsh.GatherProgram.gatherPerm (bits i)) (payload i)))),
        let s i := (bits i).card
        let A i := walshArity (k i)
        let W i := walshBatchWidth (k i)
        let w i := componentBits (k i)
        let key i := (tally (k i), tally (s i))
        let geom i := (tally (A i), tally (W i))
        let film i := words (2 ^ k i) (PhysicalWalsh.GatherProgram.lift
          (PhysicalWalsh.GatherProgram.gatherInput
            (PhysicalWalsh.GatherProgram.gatherPerm (bits i)) (payload i)))
        let geomBudget i := geomConst * (k i + s i + W i + 1) ^ geomDeg
        let packetSize i := size ((geom i, key i), film i)
        let agendaPrice i := C * (A i + W i + k i + s i + w i + 1) ^ d
        let G i := max (agendaPrice i) (J * (agendaPrice i + 1)) + c.arena i
        let evenTime i := 2 * (G i + 1) + ∑ j : Fin (walshPieceDigits (A i) (s i)).length,
          (walshPieceDigits (A i) (s i)).get j * (c.clockAt i j + G i + 1)
        let padPrice i := padConst * (A i + W i + k i + s i + 1) ^ padDeg + 2 * (A i + W i) + 8
        let tick i := geomBudget i + packetSize i + (padPrice i + evenTime i + Odd.time (k i))
        let room i := max (max (geomBudget i + size (film i)) (packetSize i + packetSize i))
          (padPrice i + G i + Odd.volume (k i))
        BoundedTask tick room
          (fun i => send ((tally (k i), tally (bits i).card),
            Pieces.words (2 ^ k i) (PhysicalWalsh.GatherProgram.lift
              (PhysicalWalsh.GatherProgram.gatherInput
                (PhysicalWalsh.GatherProgram.gatherPerm (bits i)) (payload i)))))
          (fun i => send (Odd.words (c.result i))) := by
  obtain ⟨geomDeg, geomConst, d, C, J, padDeg, padConst, h⟩ := emittedWalshGroupedTask_of_pieceStep
  refine ⟨geomDeg, geomConst, d, C, J, padDeg, padConst, ?_⟩
  intro I k bits payload occ c
  exact h k (fun i => (bits i).card)
    (fun i => PhysicalWalsh.GatherProgram.lift (PhysicalWalsh.GatherProgram.gatherInput
      (PhysicalWalsh.GatherProgram.gatherPerm (bits i)) (payload i)))
    (fun i => by simpa using (bits i).card_le_univ) occ c

#print axioms uniformGroupedCmd_general
#print axioms uniformGroupedAgenda_general
#print axioms walshArity_eq_binaryQueryArity
#print axioms walshArity_ge_two
#print axioms walshArity_le_four_mul_batch
#print axioms walshGeometrySetup_bounded
#print axioms walshEmittedMulAddStages_bounded
#print axioms walshChargedRouteDeliveries_records
#print axioms walshCorrectionThenMulAdd_bounded
#print axioms emittedWalshGroupedTask_of_pieceStep
#print axioms emittedWalshGroupedRunTask

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
