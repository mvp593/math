/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.PhysicalWalshAgendaCommand
import OAI.Computability.NearSquareRoot.PhysicalWalshPaddingCommand

/-! Joint setup commands whose bounds charge the template dimensions and
the runtime descriptors explicitly. The template dimensions arrive as data. -/

namespace OAI.Computability.NearSquareRoot.PhysicalWalsh

open IntegerMultiplication Code Space PhysicalWalshNode
open Pieces

open private Instance jointInput jointTask native
  from OAI.Computability.NearSquareRoot.PhysicalWalshEffectiveHeaders

open private Descriptor Input Descriptor.mk Input.mk Input.toDescriptor
  params widths marks start stop volume budget scale core_exists core
  from OAI.Computability.NearSquareRoot.PhysicalWalshPaddingCommand

/-- The actual agenda generator reads the base and fanout as data. The
polynomial degree and bound are uniform over both template dimensions. -/
theorem uniformAgendaHeader :
    ∃ (cmd : Cmd) (d C J : ℕ),
      ∀ {I : Type} (A W k s w : I → ℕ) (_radix : ∀ i, 1 < A i) (nonempty : ∀ i, 0 < W i),
        let price i := C * (A i + W i + k i + s i + w i + 1) ^ d
        let wires i := (schedule (A i) (W i) (nonempty i) (k i) (s i) (w i)).map (Header.wire (A i))
        EffectiveBoundedTask.Runs cmd price price
          (fun i => .fork (ParamLiterals.literal (A i) (W i))
            (send ((tally (k i), tally (s i)), tally (w i + 1))))
          (fun i => send (wires i)) ∧
        ∀ i, size (wires i) ≤ J * (price i + 1) := by
  obtain ⟨d, C, cmd, run⟩ := jointTask
  obtain ⟨J, endpoints⟩ := (show BoundedTask _ _ _ _ from ⟨cmd, run⟩).endpointSize
  refine ⟨cmd, d, C, J, ?_⟩
  intro I A W k s w radix nonempty price wires
  let arg (i : I) : Instance := (⟨(A i, W i), radix i, nonempty i⟩, k i, s i, w i)
  have raw : EffectiveBoundedTask.Runs cmd
      (fun x : Instance => C * (jointInput.scale x + 1) ^ d)
      (fun x : Instance => C * (jointInput.scale x + 1) ^ d)
      jointInput.header (fun x => send (native x.1.val.1 x.1.val.2 x.1.property.2 x.2)) := run
  refine ⟨raw.on arg, fun i => ?_⟩
  exact (le_max_right ..).trans (endpoints (arg i))

/-- The same native padding command accepts arbitrary bases and fanouts.
Their setup polynomial and the full marked-film scan enter additively. -/
theorem uniformPaddingCore :
    ∃ (d C : ℕ), ∀ {I : Type} (A W k s w : I → ℕ) (_radix : ∀ i, 1 < A i)
      (x : (i : I) → List (Dusk.Grain (w i))) (_len : ∀ i, (x i).length = 2 ^ k i)
      (_selected : ∀ i, s i ≤ k i) (_room : ∀ i, PaddingHeader.extra (A i) (W i) (k i) (s i) ≤ 2 ^ k i),
      let time i := C * (A i + W i + k i + s i + 1) ^ d + 2 * (A i + W i) +
        16 * (2 ^ k i * (w i + 1)) + 8
      EffectiveBoundedTask.Runs core time time
        (fun i => .fork (ParamLiterals.literal (A i) (W i))
          (send ((tally (k i), tally (s i)), (x i).map Dusk.mark)))
        (fun i => send (tally (2 ^ k i), Padding.padded (PaddingHeader.extra (A i) (W i) (k i) (s i)) (x i))) := by
  obtain ⟨d, C, run⟩ := core_exists.choose_spec
  refine ⟨d, C, ?_⟩
  intro I A W k s w radix x len selected room time
  let v (i : I) : Input :=
    Input.mk (Descriptor.mk (A i) (W i) (k i) (s i) (radix i)) (w i) (x i) (len i) (selected i) (room i)
  have fit (i : I) : budget d C (v i) ≤ time i := by
    let N := 2 ^ k i
    let V := N * (w i + 1)
    have hN : 0 < N := Nat.two_pow_pos _
    have hNV : N ≤ V := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hk : k i < N := Nat.lt_two_pow_self
    have hs := selected i
    have film : size ((x i).map Dusk.mark) ≤ 9 * V := by
      rw [Padding.marks_size, len i]
      dsimp only [V, N]
      ring_nf
      omega
    have input : size (params (Input.toDescriptor (v i)), start (v i)) ≤ 2 * (A i + W i) + 15 * V + 8 := by
      simp only [params, start, widths, size_prod, size_tally, tally_length]
      change 2 * A i + 1 + (2 * W i + 1) + 1 +
        (2 * k i + 1 + (2 * s i + 1) + 1 + size ((x i).map Dusk.mark) + 1) + 1 ≤ _
      omega
    change C * (A i + W i + k i + s i + 1) ^ d +
      size (params (Input.toDescriptor (v i)), start (v i)) + V ≤ _
    dsimp only [time]
    change _ ≤ C * (A i + W i + k i + s i + 1) ^ d + 2 * (A i + W i) + 16 * V + 8
    omega
  exact (run.on v).mono fit fit

/-- Run the generated schedule with a shared command on the reached records.
The clock charges the setup and exactly the base-digit multiplicities. -/
theorem uniformAgendaSweep :
    ∃ (header : Cmd) (d C J : ℕ),
      ∀ {I D : Type} [Codec D] {step : Cmd} (A W k s w : I → ℕ)
        (_radix : ∀ i, 1 < A i) (nonempty : ∀ i, 0 < W i)
        (v : I → ℕ → D) (t : I → ℕ → ℕ) (space : I → ℕ),
        let L i := schedule (A i) (W i) (nonempty i) (k i) (s i) (w i)
        (∀ i j, j ≤ (L i).length → size (v i j) ≤ space i) →
        EffectiveBoundedTask.Runs step (fun z : (i : I) × Fin (L i).length => t z.1 ((L z.1).get z.2).level)
            (fun z => space z.1) (fun z => send (Header.wire (A z.1) ((L z.1).get z.2), v z.1 z.2))
            (fun z => send (Header.wire (A z.1) ((L z.1).get z.2), v z.1 (z.2.val+1))) →
        let price i := C * (A i + W i + k i + s i + w i + 1) ^ d
        let G i := max (price i) (J * (price i + 1)) + space i
        let clock i := 2 * (G i + 1) + ∑ j : Fin (walshPieceDigits (A i) (s i)).length,
          (walshPieceDigits (A i) (s i)).get j * (t i j + G i + 1)
        EffectiveBoundedTask.Runs (agendaCmd D header step) clock G
          (fun i => .fork (.fork (ParamLiterals.literal (A i) (W i))
            (send ((tally (k i), tally (s i)), tally (w i + 1)))) (send (v i 0)))
          (fun i => send (v i (L i).length)) := by
  obtain ⟨header, d, C, J, headerRun⟩ := uniformAgendaHeader
  refine ⟨header, d, C, J, ?_⟩
  intro I D _ step A W k s w radix nonempty v t space L fit piece price G clock
  let wires i := (L i).map (Header.wire (A i))
  let T i j := t i (levelAt (L i) j)
  obtain ⟨build, agendaSize⟩ := headerRun A W k s w radix nonempty
  have prep := AgendaOps.left build (fun i => send (v i 0))
  have hp : EffectiveBoundedTask.Runs step (fun z : (i : I) × Fin (wires i).length => T z.1 z.2)
      (fun z => space z.1) (fun z => send ((wires z.1).get z.2, v z.1 z.2))
      (fun z => send ((wires z.1).get z.2, v z.1 (z.2.val+1))) := by
    let idx (z : (i : I) × Fin (wires i).length) : (i : I) × Fin (L i).length :=
      ⟨z.1, ⟨z.2.val, by simpa only [wires, List.length_map] using z.2.isLt⟩⟩
    apply AgendaOps.conform (piece.on idx) _ (fun _ => rfl) _ _
    · intro z
      dsimp only [Function.comp_apply]
      rw [show T z.1 z.2 = t z.1 (levelAt (L z.1) (idx z).2) from rfl, levelAt_fin]
    all_goals
      intro z
      simp only [Function.comp_apply, idx, wires, List.get_eq_getElem, List.getElem_map]
  have run := Sequence.walkWith wires v T space (by simpa only [wires, List.length_map] using fit) hp
  simp only [wires, List.length_map] at run
  have both := AgendaOps.compose prep run
  have g (i : I) : size (wires i) + space i ≤ G i :=
    Nat.add_le_add_right ((agendaSize i).trans (le_max_right ..)) _
  apply both.mono (fun i => ?_) (fun i => ?_)
  · change price i + (size (wires i) + space i + 1 +
      ∑ j ∈ Finset.range (L i).length, (T i j + (size (wires i) + space i) + 1)) ≤ _
    have sumBound := Finset.sum_le_sum (s := Finset.range (L i).length) (fun j _ =>
      Nat.add_le_add_right (Nat.add_le_add_left (g i) (T i j)) 1)
    have reduction := (range_levels (L i) (fun j => t i j + G i + 1)).trans
      (schedule_sum_nat (radix i) (nonempty i) (k i) (s i) (w i) (fun j => t i j + G i + 1))
    change (∑ j ∈ Finset.range (L i).length, (T i j + G i + 1)) = _ at reduction
    rw [reduction] at sumBound
    have hprice : price i ≤ G i := (le_max_left ..).trans (Nat.le_add_right ..)
    have harena := g i
    dsimp only [clock]
    omega
  · exact max_le (Nat.add_le_add (le_max_left ..) (fit i 0 (Nat.zero_le _))) (g i)

end OAI.Computability.NearSquareRoot.PhysicalWalsh

#print axioms OAI.Computability.NearSquareRoot.PhysicalWalsh.uniformAgendaHeader
#print axioms OAI.Computability.NearSquareRoot.PhysicalWalsh.uniformPaddingCore
#print axioms OAI.Computability.NearSquareRoot.PhysicalWalsh.uniformAgendaSweep
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
