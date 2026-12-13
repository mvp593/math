/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVariableSweep
import OAI.Computability.NearSquareRoot.PhysicalWalshGroupedCommand

namespace OAI.Computability.NearSquareRoot.PhysicalWalsh.GroupedCommand

open IntegerMultiplication Code Space FixedPoint KernelPass Pieces
open KernelEffectiveFamily

open private core from OAI.Computability.NearSquareRoot.PhysicalWalshPaddingCommand
open private joinRun parkRun conformRun from OAI.Computability.NearSquareRoot.PhysicalWalshGroupedCommand
open private easyCmd easyRuns from OAI.Computability.NearSquareRoot.PhysicalWalshGroupedFixed

private abbrev Geometry := Tally × Tally
private abbrev Header := (Tally × Tally) × Tally
private abbrev Film := List Dusk.Pair

private def paddingInput (p : Geometry × (Header × Film)) :
    (Geometry × Header) × (Geometry × ((Tally × Tally) × Film)) :=
  ((p.1, p.2.1), (p.1, (p.2.1.1, p.2.2)))

private def sweepInput (p : (Geometry × Header) × (Tally × Film)) :
    ((Tally × Tally) × Tally) × ((Geometry × Header) × Film) :=
  ((p.1.2.1, p.2.1), (p.1, p.2.2))

private theorem easyPaddingInput : Easy paddingInput := by unfold paddingInput; fun_prop
private theorem easySweepInput : Easy sweepInput := by unfold sweepInput; fun_prop

/-- Attach the grid width, use the literal geometry for padding and the
rounded sweep, trim the padded rows, and run the terminal parity pass. -/
noncomputable def uniformGroupedCmd (sweep : Cmd) : Cmd :=
  ((((((rightCmd makeWidthCmd).join (easyCmd easyPaddingInput)).join (rightCmd core)).join
    (easyCmd easySweepInput)).join (rightCmd sweep)).join leaveCmd).join (rightCmd trimCmd) |>.join oddCmd

set_option maxHeartbeats 1000000 in
/-- One grouped controller consumes the template geometry as data. The
padding polynomial is charged once, in addition to the sweep and full scans. -/
theorem uniformGroupedPass :
    ∃ d C : ℕ, ∀ {I : Type} (a W k s : I → ℕ) (_ha : ∀ i, 1 < a i + 1) (hw : ∀ i, 0 < W i)
      (p : (i : I) → Plan (a i + 1) (W i) (W i)) (sweep : Cmd)
      (x : (i : I) → ℕ → Record (k i)) (_sel : ∀ i, s i ≤ k i)
      (_occ : ∀ i, PaddingHeader.extra (a i + 1) (W i) (k i) (s i) ≤ 2 ^ k i)
      (T S : I → ℕ),
      let b i := root (k i) (s i) (x i)
      let geometry i := (tally (a i + 1), tally (W i))
      let price i := C * (a i + 1 + W i + k i + s i + 1) ^ d + 2 * (a i + 1 + W i) + 8
      EffectiveBoundedTask.Runs sweep T S
        (fun i => send ((geometry i, ((tally (k i), tally (s i)), tally (componentBits (k i) + 1))),
          words ((b i).size (a := a i) (W := W i)) (b i).row))
        (fun i => send ((b i).stream (hw i) (p i) ((b i).pieces (a := a i) (hw i)).length)) →
      EffectiveBoundedTask.Runs (uniformGroupedCmd sweep) (fun i => price i + T i + Odd.time (k i))
        (fun i => price i + S i + Odd.volume (k i))
        (fun i => send (geometry i, ((tally (k i), tally (s i)), words (2 ^ k i) (x i))))
        (fun i => send (Odd.words (result (hw i) (p i) (k i) (s i) (x i)))) := by
  obtain ⟨d, C, padding⟩ := uniformPaddingCore
  refine ⟨d, C, ?_⟩
  intro I a W k s ha hw p sweep x sel occ T S b geometry price sweepRun
  let w i := componentBits (k i)
  let h i := ((tally (k i), tally (s i)), tally (w i + 1))
  let n i := 2 ^ k i
  let m i := (b i).size (a := a i) (W := W i)
  let V i := n i * (w i + 1)
  let e i := PaddingHeader.extra (a i + 1) (W i) (k i) (s i)
  let f i := (List.range (n i)).map (x i)
  let y (i : I) : ℕ → Dusk.Grain (w i) :=
    (b i).stage (hw i) (p i) ((b i).pieces (a := a i) (hw i)).length
  have extentEq (i : I) : n i + e i = m i := Padding.total (a i + 1) (hw i) (sel i)
  have nativePad := padding (fun i => a i + 1) W k s w ha f (by intro i; simp [f, n]) sel occ
  have padRun : EffectiveBoundedTask.Runs core (fun i => price i + 16 * V i) (fun i => price i + 16 * V i)
      (fun i => send (geometry i, ((h i).1, words (n i) (x i))))
      (fun i => send (tally (n i), words (m i) (zeroAfter (n i) (x i)))) := by
    apply conformRun nativePad _ _ _ _
    · intro i
      dsimp only [price, V, n]
      omega
    · intro i
      dsimp only [price, V, n]
      omega
    · intro i
      simp only [f, words, List.map_map, ParamLiterals.literal, geometry, h, Code.send_prod]
    · intro i
      rw [← extentEq i, padded_words]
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
    · intro i
      simp only [words]
      rw [List.map_map]
    · intro i
      exact congrArg send (take_words (by simpa only [List.length_map, List.length_range] using trimBound i) (y i))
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
    · simp only [geometry, price, size_prod, size_tally, tally_length]
      omega
    · have hs := sel i
      simp only [h, size_prod, size_tally, tally_length]
      omega
    · have hs := sel i
      simp only [h, size_prod, size_tally, tally_length]
      omega
    · rw [size_tally, tally_length]
      omega
    · exact (Nat.mul_le_mul_right (w i + 1) (show m i + 1 ≤ 3 * n i by omega)).trans_eq (Nat.mul_assoc ..)
  have sendCount {X : Type} [Codec X] (value : X) : (send value).count = size value := rfl
  apply whole.bound 25000 25000 <;> intro i
  all_goals
    obtain ⟨geometrySize, headerSize, keySize, rulerSize, inputSize, paddedSize, resultSize, trimSize⟩ := bounds i
    have volRatio : V i ≤ 96 * Odd.volume (k i) := by
      unfold V n w Odd.volume componentBits
      ring_nf
      omega
    have volTime : Odd.volume (k i) ≤ Odd.time (k i) := Nat.mul_le_mul_left _ (GridTask.width_le_recordCost _)
    simp only [Function.comp_apply, init, full, tail, sendCount, size_prod] at *
  · omega
  · simp only [← Nat.add_max_add_right, max_le_iff]
    repeat' apply And.intro
    all_goals omega

open PhysicalWalshNode

/-- Execute the full grouped pass on a family of actual roots, reusing one
agenda generator and one node command across all template dimensions. -/
theorem uniformGroupedRoot :
    ∃ (header : Cmd) (d C J padDegree padConstant : ℕ),
      ∀ {I : Type} (a W k s : I → ℕ) (ha : ∀ i, 1 < a i + 1) (hw : ∀ i, 0 < W i)
        (p : (i : I) → Plan (a i + 1) (W i) (W i)) (step : Cmd)
        (x : (i : I) → ℕ → Record (k i)) (_sel : ∀ i, s i ≤ k i)
        (_occ : ∀ i, PaddingHeader.extra (a i + 1) (W i) (k i) (s i) ≤ 2 ^ k i)
        (clockAt : I → ℕ → ℕ) (arena : I → ℕ),
        let b i := root (k i) (s i) (x i)
        let L i := (b i).pieces (a := a i) (hw i)
        let X := (i : I) × Admissible (hw i) (p i)
        (∀ i, (b i).size (a := a i) (W := W i) ≤ 2 ^ ((b i).w + 1)) →
        (∀ i, (b i).Feasible (hw i) (p i) (ha i)) →
        ∀ (T S : I → Shape → ℕ),
          EffectiveBoundedTask.Runs step (fun z : X => T z.1 z.2.val.shape)
            (fun z => S z.1 z.2.val.shape)
            (fun z => buffer (a z.1 + 1) z.2.val.shape z.2.val.row)
            (fun z => buffer (a z.1 + 1) z.2.val.shape (run (hw z.1) (p z.1) z.2.val.shape z.2.val.row)) →
          (∀ i (j : Fin (L i).length), T i ((L i).get j) ≤ clockAt i ((L i).get j).level) →
          (∀ i (j : Fin (L i).length), S i ((L i).get j) ≤ arena i) →
          (∀ i, (b i).size (a := a i) (W := W i) * (4 * ((b i).w + 1) + 4) + 1 ≤ arena i) →
          let agendaPrice i := C * (a i + 1 + W i + k i + s i + (b i).w + 1) ^ d
          let G i := max (agendaPrice i) (J * (agendaPrice i + 1)) + arena i
          let evenTime i := 2 * (G i + 1) + ∑ j : Fin (walshPieceDigits (a i + 1) (s i)).length,
            (walshPieceDigits (a i + 1) (s i)).get j * (clockAt i j + G i + 1)
          let padPrice i := padConstant * (a i + 1 + W i + k i + s i + 1) ^ padDegree +
            2 * (a i + 1 + W i) + 8
          EffectiveBoundedTask.Runs (uniformGroupedCmd (agendaCmd (List Dusk.Pair) header step))
            (fun i => padPrice i + evenTime i + Odd.time (k i))
            (fun i => padPrice i + G i + Odd.volume (k i))
            (fun i => send ((tally (a i + 1), tally (W i)), ((tally (k i), tally (s i)), words (2 ^ k i) (x i))))
            (fun i => send (Odd.words (result (hw i) (p i) (k i) (s i) (x i)))) := by
  obtain ⟨header, d, C, J, rounded⟩ := uniformRoundedSweep
  obtain ⟨padDegree, padConstant, grouped⟩ := uniformGroupedPass
  refine ⟨header, d, C, J, padDegree, padConstant, ?_⟩
  intro I a W k s ha hw p step x sel occ clockAt arena b L X capacity fits T S raw times spaces vol
  exact grouped a W k s ha hw p _ x sel occ _ _
    (rounded a W ha hw p step b capacity fits clockAt arena T S raw times spaces vol)

end OAI.Computability.NearSquareRoot.PhysicalWalsh.GroupedCommand

#print axioms OAI.Computability.NearSquareRoot.PhysicalWalsh.GroupedCommand.uniformGroupedPass
#print axioms OAI.Computability.NearSquareRoot.PhysicalWalsh.GroupedCommand.uniformGroupedRoot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
