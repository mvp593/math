/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFrame

/-!
# Recovering the original packet input from `NativeGeometry.bankInit`

`bankInit i = .fork (.fork (regime.header i) (childHeader i)) (rows i)`, where

* `(regime.header i) = send (mkStageHeader parameter G.fragment i)` and
  `mkStageHeader = stageWire i (fragment i) (stageReserve parameter i.1.n)
  (mkStageParams parameter i.1.n (fragment i))`, whose first component is
  `packetHeader i = (tally i.1.n, shape P, shape G, shape B)`; hence
  `send (packetHeader i) = i.1.description` is retained inside the régime
  header (the header is kept separately available, and its leftmost
  component is the parent description);
* `childHeader i = (G.slot i).child.description`;
* `rows i = AdaptivePacketNative.payload (G.slot i).child`.

So the original packet input is recoverable from `bankInit i` by a uniform
`BoundedTask` in `O(volume i.1)` time and space:

1. extract the régime header (retained separately), the child description
   and the row payload from the fork triple (`dropRight`/`dropLeft`);
2. extract the parent description from the régime header's first component;
3. reassemble `.fork (childHeader i) (rows i) = AdaptivePacketNative.input
   (child i)` (`rfl`);
4. run `AdaptivePacketNative.decodePayload` at the child packet, which turns
   the tally payload back into `stripe child.rows (send ∘ child.bits)`;
   by `Slice.childTab` this is `stripe i.1.rows (send ∘ i.1.bits)`;
5. reassemble `.fork i.1.description (stripe i.1.rows _ ) = i.1.input`.

The main theorem `recoverOriginalInput` states the full result with budget
`C * (volume i.1 + 1)`, `C` uniform in `i` and in `G : NativeGeometry _ _`.
This file imports only `AdaptiveNativeFrame` (no `FrameStage` duplicate, no
`EndpointTransport`/`FrameDatumBank` closure).
-/

namespace AdaptiveTape.NativeBankDecode

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.InterchangeBeadConvert
open OAI.Computability.NearSquareRoot.AdaptivePacketNative
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeNativeFrame

noncomputable section

variable {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)

/-- The child packet of the slot view. -/
abbrev childP (i : WidePacket cutoff) : Packet := (G.slot i).child

/-- **Exact decoded packet identity at the child packet.** The pair parked in
`bankInit` is, tree-for-tree, `(header, childHeader, rows)` reassembled as
`.fork childHeader rows = AdaptivePacketNative.input child`, and
`rows = AdaptivePacketNative.payload child`. -/
theorem bankInit_childInput (i : WidePacket cutoff) :
    Tree.fork (G.childHeader i) (G.rows i) =
      AdaptivePacketNative.input (G.slot i).child := rfl

/-- `bankInit` is definitionally the explicit fork triple. -/
theorem bankInit_eq_fork (i : WidePacket cutoff) :
    G.bankInit i =
      .fork (.fork ((G.regime).header i) (G.childHeader i)) (G.rows i) := rfl

/-- The parent description is retained as the leftmost component of the
régime header: `regime.header i = send (mkStageHeader … i)`,
`mkStageHeader = stageWire … = ((packetHeader i, …), …)` and
`send (packetHeader i) = i.1.description`. -/
theorem regimeHeader_eq_description_fork (i : WidePacket cutoff) :
    (G.regime).header i =
      .fork (.fork i.1.description
        (.fork (send (tally (G.fragment i)))
          (send (tally (OAI.Computability.NearSquareRoot.AdaptiveTape.stageReserve
            parameter i.1.n)))))
        (send (mkStageParams parameter i.1.n (G.fragment i))) := rfl

/-- **Strongest exact decoded packet identity (original packet).**
`i.1.input` is rebuilt from components retained in `bankInit i`: its
description (leftmost component of the régime header) and its bit stripe,
which is literally the child's bit stripe by `Slice.childTab`
(`stripe_eq` : `stripe s v = send (s.tab v)`; then `childTab`). -/
theorem parentInput_eq (i : WidePacket cutoff) :
    i.1.input =
      .fork i.1.description (stripe ((G.slot i).child).rows
        (send ∘ (G.slot i).child.bits)) := by
  change Tree.fork i.1.description (stripe i.1.rows (send ∘ i.1.bits)) = _
  have e1 : stripe i.1.rows (send ∘ i.1.bits) = send (i.1.rows.tab i.1.bits) :=
    stripe_eq' _ _
  have e2 : stripe (G.slot i).child.rows (send ∘ (G.slot i).child.bits) =
      send ((G.slot i).child.rows.tab (G.slot i).child.bits) := stripe_eq' _ _
  rw [e1, e2, (G.slot i).childTab]
  rfl

/-!## Uniform volume bounds for the three retained components -/

/-- The child volume is uniformly `O(volume parent + 1)`, in unfolded
`AdaptivePacketDirect.volume` form (`Slice.childVolume` uses a private
abbrev for the volume; align through the definitional unfolding). -/
theorem childVolume_unfolded :
    ∃ C : ℕ, ∀ s : AdaptivePacketSlice.Slice,
      AdaptivePacketDirect.volume s.child + 1 ≤
        C * (AdaptivePacketDirect.volume s.parent + 1) := by
  obtain ⟨C, hC⟩ := AdaptivePacketSlice.Slice.childVolume
  exact ⟨C, fun s => hC s⟩

/-- Both retained headers plus the row payload are uniformly
`O(volume i.1 + 1)`:
`(regime.header i).count + (childHeader i).count + (rows i).count + 1 ≤
C * (volume i.1 + 1)`.  Régime header via `stageHeaderCost_le_volume`,
child description via `childVolume`, row payload via
`4 * (volume child + 1)` (`stripe_size` on the child's tally-encoded rows). -/
theorem bankComponents_le_volume :
    ∃ C : ℕ, ∀ i, ((G.regime).header i).count + (G.childHeader i).count +
        (G.rows i).count + 1 ≤ C * (AdaptivePacketDirect.volume i.1 + 1) := by
  obtain ⟨B₀, hB₀⟩ := childVolume_unfolded
  obtain ⟨C₀, hC₀⟩ := stageHeaderCost_le_volume cutoff parameter G.fragment G.realizes
  obtain ⟨C, hC⟩ : ∃ C : ℕ, ∀ i,
      stageHeaderCost cutoff parameter G.fragment G.realizes i ≤
        C * AdaptivePacketDirect.volume i.1 := ⟨C₀ + 1, fun i => (hC₀ i).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
  obtain ⟨B, hB1, hB⟩ : ∃ B : ℕ, 1 ≤ B ∧ ∀ s : AdaptivePacketSlice.Slice,
      AdaptivePacketDirect.volume s.child + 1 ≤
        B * (AdaptivePacketDirect.volume s.parent + 1) :=
    ⟨B₀ + 1, Nat.succ_le_succ (Nat.zero_le _), fun s => (hB₀ s).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
  refine ⟨C + 2 * B + 20 * B + 1, fun i => ?_⟩
  have hhead : ((G.regime).header i).count ≤ C * AdaptivePacketDirect.volume i.1 := by
    have h1 : size (mkStageHeader parameter G.fragment i) ≤
        stageHeaderCost cutoff parameter G.fragment G.realizes i := by
      unfold stageHeaderCost
      exact Nat.le_add_left _ _
    have h3 : ((G.regime).header i).count = size (mkStageHeader parameter G.fragment i) := rfl
    rw [h3]
    exact h1.trans (hC i)
  have hpar : (G.slot i).parent = i.1 := rfl
  have hchild : AdaptivePacketDirect.volume (G.slot i).child ≤
      B * (AdaptivePacketDirect.volume i.1 + 1) := by
    have h := hB (G.slot i)
    rw [hpar] at h
    omega
  have hdesc : (G.childHeader i).count ≤
      B * (AdaptivePacketDirect.volume i.1 + 1) := by
    have hd : (G.childHeader i).count ≤
        AdaptivePacketDirect.volume (G.slot i).child := Nat.le_add_left _ _
    exact hd.trans hchild
  have hrows : (G.rows i).count ≤ 4 * (AdaptivePacketDirect.volume (G.slot i).child + 1) := by
    have hle : ∀ bits : List Bool, size (bits.map bitTally) ≤ 4 * bits.length + 1 := by
      intro bits
      induction bits with
      | nil => rfl
      | cons b rest ih =>
        have digit : size (bitTally b) ≤ 3 := by cases b <;> decide
        simp only [List.map_cons, List.length_cons, size_cons]
        omega
    have hstripe := stripe_size (s := (G.slot i).child.rows)
      (fun a => send (((G.slot i).child.bits a).map bitTally))
      (4 * (G.slot i).child.w + 1) (fun a => by
        show size (((G.slot i).child.bits a).map bitTally) ≤ _
        simpa only [((G.slot i).child).exactWidth a] using hle ((G.slot i).child.bits a))
    have hpay : G.rows i =
        stripe (G.slot i).child.rows (fun a => send (((G.slot i).child.bits a).map bitTally)) :=
      AdaptivePacketNative.payload_stripe (G.slot i).child
    rw [hpay]
    refine hstripe.trans ?_
    calc
      (G.slot i).child.rows.count * (4 * (G.slot i).child.w + 1 + 1) + 1 ≤
          (G.slot i).child.rows.count * (4 * ((G.slot i).child.w + 1)) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
      _ = 4 * ((G.slot i).child.rows.count * ((G.slot i).child.w + 1)) + 1 := by ring
      _ ≤ 4 * (AdaptivePacketDirect.volume (G.slot i).child + 1) := by
        unfold AdaptivePacketDirect.volume
        omega
  have hBV : 1 ≤ B * (AdaptivePacketDirect.volume i.1 + 1) :=
    Nat.mul_pos hB1 (Nat.succ_pos _)
  have hrows' : (G.rows i).count ≤ 20 * B * (AdaptivePacketDirect.volume i.1 + 1) := by
    refine hrows.trans ?_
    have h1 : 4 * AdaptivePacketDirect.volume (G.slot i).child ≤
        4 * (B * (AdaptivePacketDirect.volume i.1 + 1)) :=
      Nat.mul_le_mul_left 4 hchild
    have h3 : (4 : ℕ) * (AdaptivePacketDirect.volume (G.slot i).child + 1) =
        4 * AdaptivePacketDirect.volume (G.slot i).child + 4 := by ring
    rw [h3]
    have h4 : 4 * AdaptivePacketDirect.volume (G.slot i).child + 4 ≤
        4 * (B * (AdaptivePacketDirect.volume i.1 + 1)) + 4 := by omega
    have h5 : 4 * (B * (AdaptivePacketDirect.volume i.1 + 1)) + 4 ≤
        20 * B * (AdaptivePacketDirect.volume i.1 + 1) := by
      have e : 20 * B * (AdaptivePacketDirect.volume i.1 + 1) =
          4 * (B * (AdaptivePacketDirect.volume i.1 + 1)) +
            16 * (B * (AdaptivePacketDirect.volume i.1 + 1)) := by ring
      rw [e]
      omega
    exact h4.trans h5
  have hfin : ((G.regime).header i).count + (G.childHeader i).count +
        (G.rows i).count + 1 ≤ (C + 2 * B + 20 * B) *
        (AdaptivePacketDirect.volume i.1 + 1) := by
    rw [Nat.add_mul, Nat.add_mul]
    have e1 : (2 * B) * (AdaptivePacketDirect.volume i.1 + 1) =
        B * (AdaptivePacketDirect.volume i.1 + 1) +
          B * (AdaptivePacketDirect.volume i.1 + 1) := by ring
    rw [e1]
    have hC' : C * AdaptivePacketDirect.volume i.1 ≤
        C * (AdaptivePacketDirect.volume i.1 + 1) :=
      Nat.mul_le_mul_left C (Nat.le_succ _)
    omega
  have e2 : (C + 2 * B + 20 * B + 1) * (AdaptivePacketDirect.volume i.1 + 1) =
      (C + 2 * B + 20 * B) * (AdaptivePacketDirect.volume i.1 + 1) +
        (AdaptivePacketDirect.volume i.1 + 1) := by ring
  rw [e2]
  omega

/-!## Raw `Task` extraction from the fork triple -/

/-- Generic extraction of the pair `(D, R)` from an explicit fork triple
`bank = .fork (.fork H Ch) R` with `H = .fork (.fork D X) Y`, for abstract
`H Ch R D X Y`.  This is the one extraction the full decode needs: `D` is
the parent description (leftmost component of the régime header) and `R`
is the child payload, so `.fork (D i) (R i)` is exactly the input shape of
`AdaptivePacketNative.decodePayload`.

Proof route (`Easy`-encoding).  On the fully decoded bank tuple
`w i = (((D i, X i), Y i), (Ch i, R i))`, the reassociation
`fun z => (z.1.1.1, z.2.2)` is `Easy` (projections + pair).  `hEasy.on w`
is a `Task` from `send (w i)` to `send (fyr (w i))`.  The input conform
uses `hH` (`send (w i)` unfolds definitionally to the bank, modulo
rewriting `H i` by `hH i`); the output is `.fork (D i) (R i)` by
definition of `fyr`/`send` on prods.  The budget `size (w i)` equals the
bank count modulo `hH i` (both unfold to the same fork count), and
`BoundedTask.of_time` closes it. -/
theorem extractPairBT_gen {H Ch R D X Y : WidePacket cutoff → Tree}
    (hH : ∀ i, H i = .fork (.fork (D i) (X i)) (Y i)) :
    BoundedTask (fun i => (Tree.fork (Tree.fork (H i) (Ch i)) (R i)).count +
        (Tree.fork (Tree.fork (H i) (Ch i)) (R i)).count)
      (fun i => (Tree.fork (Tree.fork (H i) (Ch i)) (R i)).count +
        (Tree.fork (Tree.fork (H i) (Ch i)) (R i)).count)
      (fun i => Tree.fork (Tree.fork (H i) (Ch i)) (R i))
      (fun i => Tree.fork (D i) (R i)) := by
  let w : WidePacket cutoff → (((Tree × Tree) × Tree) × Tree) × Tree :=
    fun i => ((((D i, X i), Y i), Ch i), R i)
  let fyr : (((Tree × Tree) × Tree) × Tree) × Tree → Tree × Tree :=
    fun z => (z.1.1.1.1, z.2)
  have hEasy : Easy fyr := by
    have e1 : Easy (fun z : (((Tree × Tree) × Tree) × Tree) × Tree => z.1) := Easy.fst
    have e2 : Easy (fun z : (((Tree × Tree) × Tree) × Tree) × Tree => z.1.1) :=
      e1.fstCompose
    have e3 : Easy (fun z : (((Tree × Tree) × Tree) × Tree) × Tree => z.1.1.1) :=
      e2.fstCompose
    have e4 : Easy (fun z : (((Tree × Tree) × Tree) × Tree) × Tree => z.1.1.1.1) :=
      e3.fstCompose
    have e5 : Easy (fun z : (((Tree × Tree) × Tree) × Tree) × Tree => z.2) := Easy.snd
    exact Easy.pair e4 e5
  have htask : Code.Task (fun i => size (w i)) (fun i => send (w i))
      (fun i => send (fyr (w i))) := hEasy.on w
  -- input conform: `send (w i) = bank`, by `hH` and `send` on prods (`rfl`
  -- after rewriting `H i`)
  have hin : ∀ i, send (w i) = Tree.fork (Tree.fork (H i) (Ch i)) (R i) := by
    intro i
    change Tree.fork (Tree.fork (Tree.fork (Tree.fork (D i) (X i)) (Y i)) (Ch i)) (R i) = _
    rw [hH i]
  -- output conform: `send (fyr (w i)) = .fork (D i) (R i)` by definition
  have hout : ∀ i, send (fyr (w i)) = Tree.fork (D i) (R i) := fun i => rfl
  -- time conform: `size (w i) = bank count`
  have htime : ∀ i, size (w i) =
      (Tree.fork (Tree.fork (H i) (Ch i)) (R i)).count := by
    intro i
    show (send (w i)).count = _
    rw [hin i]
  have hbt : BoundedTask (fun i => size (w i))
      (fun i => (send (w i)).count + size (w i))
      (fun i => send (w i)) (fun i => send (fyr (w i))) :=
    BoundedTask.of_time htask
  have hbt2 : BoundedTask
      (fun i => (Tree.fork (Tree.fork (H i) (Ch i)) (R i)).count +
        (Tree.fork (Tree.fork (H i) (Ch i)) (R i)).count)
      (fun i => (Tree.fork (Tree.fork (H i) (Ch i)) (R i)).count +
        (Tree.fork (Tree.fork (H i) (Ch i)) (R i)).count)
      (fun i => send (w i)) (fun i => send (fyr (w i))) :=
    hbt.bound 2 2 (fun i => by
      have h := htime i
      omega) (fun i => by
      have h := htime i
      have e := hin i
      rw [e]
      omega)
  exact hbt2.conform (fun _ => rfl) (fun _ => rfl) hin hout

/-!## The full recovery -/

/-- **Main theorem: uniform `O(volume)` recovery of the original packet
input from `bankInit`, with the régime header retained separately.**

`∃ C, BoundedTask (C * (volume + 1)) (C * (volume + 1)) bankInit
(fun i => i.1.input)`, with `C` uniform over all wide packets `i`.
The header is retained separately in the sense that the decode first
extracts the fork pair `.fork i.1.description (rows i)` — the description
being component `D` of the régime header — and the régime header itself
remains available as the far-left component of the bank (see
`regimeHeader_eq_description_fork`); no information besides `bankInit`
is used. -/
theorem recoverOriginalInput :
    ∃ C : ℕ, BoundedTask (fun i => C * (AdaptivePacketDirect.volume i.1 + 1))
      (fun i => C * (AdaptivePacketDirect.volume i.1 + 1))
      (fun i => G.bankInit i) (fun i => i.1.input) := by
  -- Step 1: extract (description, rows) = fork D R from the bank.
  have hH : ∀ i, (G.regime).header i =
      .fork (.fork i.1.description
        (.fork (send (tally (G.fragment i)))
          (send (tally (OAI.Computability.NearSquareRoot.AdaptiveTape.stageReserve
            parameter i.1.n)))))
        (send (mkStageParams parameter i.1.n (G.fragment i))) := fun i =>
    regimeHeader_eq_description_fork G i
  have step1 := extractPairBT_gen (H := fun i => (G.regime).header i)
    (Ch := fun i => G.childHeader i) (R := fun i => G.rows i)
    (D := fun i => i.1.description)
    (X := fun i => .fork (send (tally (G.fragment i)))
      (send (tally (OAI.Computability.NearSquareRoot.AdaptiveTape.stageReserve
        parameter i.1.n))))
    (Y := fun i => send (mkStageParams parameter i.1.n (G.fragment i))) hH
  -- `step1` input/output are definitionally `G.bankInit i` / `.fork desc (rows i)`;
  -- conform the input to `G.bankInit` by `rfl`.
  have step1' : BoundedTask
      (fun i => (G.bankInit i).count + (G.bankInit i).count)
      (fun i => (G.bankInit i).count + (G.bankInit i).count)
      (fun i => G.bankInit i) (fun i => .fork i.1.description (G.rows i)) :=
    step1.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  -- Step 2: decodePayload at the child packet.
  -- `rows i = AdaptivePacketNative.payload (child i)` by definition.
  have step2 : BoundedTask
      (fun i => i.1.description.count + AdaptivePacketDirect.volume (G.slot i).child)
      (fun i => i.1.description.count + AdaptivePacketDirect.volume (G.slot i).child)
      (fun i => .fork i.1.description (AdaptivePacketNative.payload (G.slot i).child))
      (fun i => .fork i.1.description
        (stripe (G.slot i).child.rows (send ∘ (G.slot i).child.bits))) :=
    AdaptivePacketNative.decodePayload (fun i => (G.slot i).child)
      (fun i => i.1.description)
  have step2' : BoundedTask
      (fun i => i.1.description.count + AdaptivePacketDirect.volume (G.slot i).child)
      (fun i => i.1.description.count + AdaptivePacketDirect.volume (G.slot i).child)
      (fun i => .fork i.1.description (G.rows i))
      (fun i => .fork i.1.description
        (stripe (G.slot i).child.rows (send ∘ (G.slot i).child.bits))) :=
    step2.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  -- Step 3: compose; the final output is `i.1.input` by `parentInput_eq`.
  have comp := step1'.compose step2'
  obtain ⟨C₀, hC₀⟩ := childVolume_unfolded
  have hchildvol : ∀ i, AdaptivePacketDirect.volume (G.slot i).child ≤
      C₀ * (AdaptivePacketDirect.volume i.1 + 1) := by
    intro i
    have h := hC₀ (G.slot i)
    have hpar : (G.slot i).parent = i.1 := rfl
    rw [hpar] at h
    omega
  obtain ⟨Cb, hCb⟩ := bankComponents_le_volume G
  -- composed budget: time = bank.count + (desc.count + vol child);
  -- space = max bank.count (desc.count + vol child) ≤ composed time budget form.
  -- Enlarge both to `C * (volume + 1)` with `C = Cb + C₀ + 2`-sized constant.
  refine ⟨2 * Cb + C₀ + 5, comp.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
    |>.bound (2 * Cb + C₀ + 5) (2 * Cb + C₀ + 5) ?_ ?_⟩
  · intro i
    exact (parentInput_eq G i).symm
  · intro i
    have hbank : (G.bankInit i).count ≤
        (Cb + 1) * (AdaptivePacketDirect.volume i.1 + 1) := by
      have h := hCb i
      show (Tree.fork (Tree.fork ((G.regime).header i) (G.childHeader i)) (G.rows i)).count ≤ _
      simp only [Tree.count]
      rw [Nat.add_mul]
      omega
    have hdesc : i.1.description.count ≤ AdaptivePacketDirect.volume i.1 :=
      Nat.le_add_left _ _
    have hch := hchildvol i
    have hv : 1 ≤ AdaptivePacketDirect.volume i.1 + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hmul2 : (2 * Cb) * (AdaptivePacketDirect.volume i.1 + 1) ≤
        (2 * Cb + C₀ + 5) * (AdaptivePacketDirect.volume i.1 + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul3 : C₀ * (AdaptivePacketDirect.volume i.1 + 1) ≤
        (2 * Cb + C₀ + 5) * (AdaptivePacketDirect.volume i.1 + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul4 : (1 : ℕ) * (AdaptivePacketDirect.volume i.1 + 1) ≤
        (2 * Cb + C₀ + 5) * (AdaptivePacketDirect.volume i.1 + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have eC : (2 * Cb + C₀ + 5) * (AdaptivePacketDirect.volume i.1 + 1) =
        (Cb + 1) * (AdaptivePacketDirect.volume i.1 + 1) +
          (Cb + 1) * (AdaptivePacketDirect.volume i.1 + 1) +
          C₀ * (AdaptivePacketDirect.volume i.1 + 1) +
          3 * (AdaptivePacketDirect.volume i.1 + 1) := by ring
    have hbank2 : (G.bankInit i).count + (G.bankInit i).count ≤
        (Cb + 1) * (AdaptivePacketDirect.volume i.1 + 1) +
          (Cb + 1) * (AdaptivePacketDirect.volume i.1 + 1) :=
      Nat.add_le_add hbank hbank
    have hgoal : (G.bankInit i).count + (G.bankInit i).count +
          (i.1.description.count + AdaptivePacketDirect.volume (G.slot i).child) + 1 ≤
        (2 * Cb + C₀ + 5) * (AdaptivePacketDirect.volume i.1 + 1) := by
      rw [eC]
      omega
    have hle : (2 * Cb + C₀ + 5) * (AdaptivePacketDirect.volume i.1 + 1) ≤
        (2 * Cb + C₀ + 5) * ((2 * Cb + C₀ + 5) * (AdaptivePacketDirect.volume i.1 + 1) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · intro i
    have hbank : (G.bankInit i).count ≤
        (Cb + 1) * (AdaptivePacketDirect.volume i.1 + 1) := by
      have h := hCb i
      show (Tree.fork (Tree.fork ((G.regime).header i) (G.childHeader i)) (G.rows i)).count ≤ _
      simp only [Tree.count]
      rw [Nat.add_mul]
      omega
    have hdesc : i.1.description.count ≤ AdaptivePacketDirect.volume i.1 :=
      Nat.le_add_left _ _
    have hch := hchildvol i
    have hv : 1 ≤ AdaptivePacketDirect.volume i.1 + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have eC : (2 * Cb + C₀ + 5) * (AdaptivePacketDirect.volume i.1 + 1) =
        (Cb + 1) * (AdaptivePacketDirect.volume i.1 + 1) +
          (Cb + 1) * (AdaptivePacketDirect.volume i.1 + 1) +
          C₀ * (AdaptivePacketDirect.volume i.1 + 1) +
          3 * (AdaptivePacketDirect.volume i.1 + 1) := by ring
    have hbank2 : (G.bankInit i).count + (G.bankInit i).count ≤
        (Cb + 1) * (AdaptivePacketDirect.volume i.1 + 1) +
          (Cb + 1) * (AdaptivePacketDirect.volume i.1 + 1) :=
      Nat.add_le_add hbank hbank
    have hgoal : (G.bankInit i).count + (G.bankInit i).count +
          (i.1.description.count + AdaptivePacketDirect.volume (G.slot i).child) + 1 ≤
        (2 * Cb + C₀ + 5) * (AdaptivePacketDirect.volume i.1 + 1) := by
      rw [eC]
      omega
    have hle : (2 * Cb + C₀ + 5) * (AdaptivePacketDirect.volume i.1 + 1) ≤
        (2 * Cb + C₀ + 5) * ((2 * Cb + C₀ + 5) * (AdaptivePacketDirect.volume i.1 + 1) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

#print axioms bankInit_childInput
#print axioms parentInput_eq
#print axioms extractPairBT_gen
#print axioms recoverOriginalInput

end
end AdaptiveTape.NativeBankDecode
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
