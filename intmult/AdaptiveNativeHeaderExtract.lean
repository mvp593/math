/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeDyadicGeometry
import AdaptiveNativeLiveLabelRun

/-!
# Uniform header extraction from the live slot bank

`G.bankInit i = fork (fork H C) R`, where `H = G.regime.header i =
send (mkStageHeader parameter G.fragment i)` is the *generated* stage
regime header.  Inside `mkStageHeader`, the wire is
`stageWire i (G.fragment i) (stageReserve parameter i.1.n) params =
((packetHeader i, (tally (G.fragment i), tally reserve)), params)`, so
`tally (G.fragment i)` sits at `z.1.1.1.2.1` of the encoded header pair.

This proves a uniform `BoundedTask O(volume)` (both time and space,
with constants independent of `i`) from `G.bankInit i` to

  `fork (G.regime.header i)
        (fork (send (tally (G.fragment i)))
              (AdaptivePacketNative.input (G.slot i).child))`,

extracting the tally component *from the generated regime header
inside the bank* by a fixed tuple rearrangement (one `Easy`), and
rebuilding the child input `fork childHeader rows` from the two
components already parked in the bank.  No input is reindexed: the
input function is literally `fun i => G.bankInit i`, and the tally is
read off the encoded bank, not recomputed from `i`.

Volume charges (all uniform in `i`):
* header: `size (mkStageHeader …) ≤ stageHeaderCost … ≤ V * volume i.1`
  (`stageHeaderCost_le_volume`);
* child header: `(child.description).count ≤ volume child ≤ C*(volume i.1+1)`
  (`Slice.childVolume`, parent `= i.1`);
* rows: `(payload child).count ≤ 4*(volume child + 1)`
  (`AdaptivePacketNative.payload_count`).
-/

namespace AdaptiveTape.NativeHeaderExtract

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptiveTape.MultiplierWorkDraft
open AdaptiveTape.InterchangeStepLedger
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeNativeFrame

noncomputable section

variable {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)

/-- The encoded bank triple read off `G.bankInit i`: the generated
stage header, the child header and the native row bank. -/
def encoded (i : WidePacket cutoff) :
    (StageHeader × Tree) × Tree :=
  ((mkStageHeader parameter G.fragment i, G.childHeader i), G.rows i)

/-- Rearrangement of the encoded bank: keep the whole generated stage
header, project out the fragment tally `z.1.1.1.2.1 =
tally (G.fragment i)`, and pair the child header with the row bank.
Sent, this is exactly
`fork H (fork (send (tally (G.fragment i))) (fork childHeader rows))`. -/
def extractFun : (StageHeader × Tree) × Tree → StageHeader × (Tally × (Tree × Tree)) :=
  fun z => (z.1.1, (z.1.1.1.2.1, (z.1.2, z.2)))

theorem extractFun_easy : Easy (extractFun) := by
  have hHeader : Easy (fun z : (StageHeader × Tree) × Tree => z.1.1) :=
    Easy.fst.compose Easy.fst
  have hFrag : Easy (fun z : (StageHeader × Tree) × Tree => z.1.1.1.2.1) :=
    ((((Easy.fst.compose Easy.fst).compose Easy.fst).compose Easy.snd).compose Easy.fst)
  have hChild : Easy (fun z : (StageHeader × Tree) × Tree => z.1.2) :=
    Easy.fst.compose Easy.snd
  have hRows : Easy (fun z : (StageHeader × Tree) × Tree => z.2) := Easy.snd
  exact hHeader.pair (hFrag.pair (hChild.pair hRows))

theorem encoded_send (i : WidePacket cutoff) :
    send (encoded G i) = G.bankInit i := rfl

theorem extractFun_send (i : WidePacket cutoff) :
    send (extractFun (encoded G i)) =
      Tree.fork (G.regime.header i)
        (Tree.fork (send (tally (G.fragment i)))
          (AdaptivePacketNative.input (G.slot i).child)) := rfl

/-- The extraction task at encoded-bank budget. -/
theorem extract_task :
    Code.Task (fun i => size (encoded G i)) (fun i => G.bankInit i)
      (fun i => Tree.fork (G.regime.header i)
        (Tree.fork (send (tally (G.fragment i)))
          (AdaptivePacketNative.input (G.slot i).child))) :=
  extractFun_easy.on (encoded G) |>.conform
    (fun _ => rfl) (fun i => (encoded_send G i).symm) (fun i => (extractFun_send G i).symm)

open OAI.Computability.NearSquareRoot.AdaptivePacketNative in
open private payload_count from AdaptivePacketNative in
private theorem payload_count_le (p : Packet) :
    (AdaptivePacketNative.payload p).count ≤
      4 * (AdaptivePacketDirect.volume p + 1) :=
  payload_count p

/-- Size of the encoded bank is `O(volume)`, uniformly. -/
theorem encoded_size_le_volume :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ i : WidePacket cutoff,
      size (encoded G i) + 1 ≤ K * (AdaptivePacketDirect.volume i.1 + 1) := by
  obtain ⟨V, hV⟩ := stageHeaderCost_le_volume cutoff parameter G.fragment G.realizes
  obtain ⟨Cc, hCc⟩ := AdaptivePacketSlice.Slice.childVolume
  refine ⟨V + 5 * Cc + 4, by omega, fun i => ?_⟩
  -- header component
  have hHdrCost : size (mkStageHeader parameter G.fragment i) ≤
      stageHeaderCost cutoff parameter G.fragment G.realizes i := by
    unfold stageHeaderCost
    exact Nat.le_add_left _ _
  have hHdr : size (mkStageHeader parameter G.fragment i) ≤
      V * (AdaptivePacketDirect.volume i.1 + 1) :=
    (hHdrCost.trans (hV i)).trans (Nat.mul_le_mul_left V (Nat.le_succ _))
  -- child volume
  have hChildVol : AdaptivePacketDirect.volume (G.slot i).child + 1 ≤
      Cc * (AdaptivePacketDirect.volume i.1 + 1) := hCc (G.slot i)
  have hVol1 : 1 ≤ AdaptivePacketDirect.volume i.1 + 1 := Nat.succ_pos _
  -- child header component: description count `≤ volume child`
  have hChild : (G.childHeader i).count ≤ Cc * (AdaptivePacketDirect.volume i.1 + 1) := by
    have hdesc : (G.childHeader i).count ≤
        AdaptivePacketDirect.volume (G.slot i).child := Nat.le_add_left _ _
    omega
  -- rows component: payload bound
  have hRows : (G.rows i).count ≤ 4 * (Cc * (AdaptivePacketDirect.volume i.1 + 1)) := by
    have hpay : (AdaptivePacketNative.payload (G.slot i).child).count ≤
        4 * (AdaptivePacketDirect.volume (G.slot i).child + 1) :=
      payload_count_le (G.slot i).child
    have hmul : 4 * (AdaptivePacketDirect.volume (G.slot i).child + 1) ≤
        4 * (Cc * (AdaptivePacketDirect.volume i.1 + 1)) :=
      Nat.mul_le_mul_left 4 hChildVol
    exact hpay.trans hmul
  -- encoded size unfolds to the sum of the three components (+2 forks)
  have hsize : size (encoded G i) =
      size (mkStageHeader parameter G.fragment i) + (G.childHeader i).count +
        (G.rows i).count + 2 := by
    unfold encoded
    simp only [size_prod]
    -- `size x = (send x).count` definitionally for the two Tree factors
    have hc : size (G.childHeader i) = (G.childHeader i).count := rfl
    have hr : size (G.rows i) = (G.rows i).count := rfl
    rw [hc, hr]; omega
  rw [hsize]
  -- Expand the uniform multiple over the volume atom so the three
  -- component bounds combine linearly.
  have hexp : (V + 5 * Cc + 4) * (AdaptivePacketDirect.volume i.1 + 1) =
      V * (AdaptivePacketDirect.volume i.1 + 1) + 5 * (Cc * (AdaptivePacketDirect.volume i.1 + 1)) +
        4 * (AdaptivePacketDirect.volume i.1 + 1) := by ring
  rw [hexp]
  have hrows' : (G.rows i).count ≤ 5 * (Cc * (AdaptivePacketDirect.volume i.1 + 1)) := by
    have h4 : (G.rows i).count ≤ 4 * (Cc * (AdaptivePacketDirect.volume i.1 + 1)) := hRows
    omega
  omega

/-- **Uniform `O(volume)` header extraction.** From the live bank
`G.bankInit i`, extract `send (tally (G.fragment i))` from the
generated regime header parked inside the bank, retaining the header
and rebuilding the child native input, at uniform linear time and
space in the parent packet volume. -/
theorem headerExtract_bounded :
    ∃ T S : ℕ, BoundedTask (fun i : WidePacket cutoff =>
        T * (AdaptivePacketDirect.volume i.1 + 1))
      (fun i : WidePacket cutoff => S * (AdaptivePacketDirect.volume i.1 + 1))
      (fun i => G.bankInit i)
      (fun i => Tree.fork (G.regime.header i)
        (Tree.fork (send (tally (G.fragment i)))
          (AdaptivePacketNative.input (G.slot i).child))) := by
  obtain ⟨K, hK1, hK⟩ := encoded_size_le_volume G
  refine ⟨K, 2 * K + 4, ?_⟩
  have base := BoundedTask.of_time (extract_task G)
  -- `of_time` time budget is `size (encoded ·)`; `bound` targets are
  -- `T*(volume+1)`, `S*(volume+1)`.  `BoundedTask.bound` needs
  -- `time i + 1 ≤ T' * (time' i + 1)`: with `T' = 1` this is
  -- `size(encoded i)+1 ≤ 1*(K*(vol+1)+1)`, true since `!(vol+1) ≥ 1`
  -- absorbs the `+1`.  Space similarly.
  refine base.bound 2 (2 * K + 1) (fun i => ?_) (fun i => ?_)
  · -- time: size(encoded i) + 1 ≤ 2 * (K*(vol+1) + 1)
    have h := hK i
    have hge : (0:ℕ) ≤ AdaptivePacketDirect.volume i.1 + 1 := Nat.zero_le _
    -- goal shape: size (encoded G i) + 1 ≤ 2 * (K * (vol+1) + 1)
    have hexp : 2 * (K * (AdaptivePacketDirect.volume i.1 + 1) + 1) =
        K * (AdaptivePacketDirect.volume i.1 + 1) + (K * (AdaptivePacketDirect.volume i.1 + 1) + 2) := by ring
    rw [hexp]; omega
  · -- space: (count + size(encoded i)) + 1 ≤ (2K+1) * ((2K+4)*(vol+1) + 1)
    have h := hK i
    have hcount : (G.bankInit i).count = size (encoded G i) := by
      rw [← encoded_send G i]; rfl
    rw [hcount]
    have hv : 1 ≤ AdaptivePacketDirect.volume i.1 + 1 := Nat.succ_pos _
    -- RHS ≥ (2K+1) ≥ 2K+1, and LHS ≤ 2*(K*(vol+1)) ≤ RHS since (vol+1)≥1 gives
    -- (2K+4)*(vol+1) ≥ 2K+4 > 2K+1... use crude omega-friendly bounds:
    have hRHS : (2 * K + 1) * ((2 * K + 4) * (AdaptivePacketDirect.volume i.1 + 1) + 1) ≥
        2 * (K * (AdaptivePacketDirect.volume i.1 + 1)) := by
      have h1 : 1 ≤ (2 * K + 4) * (AdaptivePacketDirect.volume i.1 + 1) + 1 :=
        Nat.succ_pos _
      have h2 : (2 * K + 1) * ((2 * K + 4) * (AdaptivePacketDirect.volume i.1 + 1) + 1) ≥
          (2 * K + 1) * 1 := Nat.mul_le_mul_left _ h1
      have h3 : (2 * K + 1) * 1 = 2 * K + 1 := Nat.mul_one _
      -- need 2K+1 ≥ 2*K*(vol+1) is false in general; use the other factor instead:
      have h4 : (2 * K + 4) * (AdaptivePacketDirect.volume i.1 + 1) ≥
          2 * (K * (AdaptivePacketDirect.volume i.1 + 1)) := by
        have hx : (2 * K + 4) * (AdaptivePacketDirect.volume i.1 + 1) =
            2 * (K * (AdaptivePacketDirect.volume i.1 + 1)) + 4 * (AdaptivePacketDirect.volume i.1 + 1) := by ring
        omega
      have h5 : (2 * K + 1) * ((2 * K + 4) * (AdaptivePacketDirect.volume i.1 + 1) + 1) ≥
          1 * ((2 * K + 4) * (AdaptivePacketDirect.volume i.1 + 1)) := by
        have := Nat.mul_le_mul_right ((2 * K + 4) * (AdaptivePacketDirect.volume i.1 + 1))
          (show 1 ≤ 2 * K + 1 by omega)
        have := Nat.mul_le_mul_left (2 * K + 1)
          (show (2 * K + 4) * (AdaptivePacketDirect.volume i.1 + 1) ≤
            (2 * K + 4) * (AdaptivePacketDirect.volume i.1 + 1) + 1 by omega)
        omega
      omega
    omega

/-- The same extraction with the volume budget itself, after folding
the uniform constants: `BoundedTask (fun i => volume i.1) …` does not
hold with constant `1` in general (volume can be `0`), so the sharp
form is `headerExtract_bounded` above with named `T, S`.  This form
records it with budgets `T*(volume+1)` minimized through `bound`
constant `1`: i.e. `BoundedTask` at budgets `fun i => T*(vol i+1)`
is already the statement; here we restate it as existence-free by
specializing `T, S` from `headerExtract_bounded` via `BoundedTask.mono`
to the larger budgets `fun i => (T+S)*(volume i+1)`. -/
theorem headerExtract_uniform :
    ∃ C : ℕ, BoundedTask (fun i : WidePacket cutoff =>
        C * (AdaptivePacketDirect.volume i.1 + 1))
      (fun i : WidePacket cutoff => C * (AdaptivePacketDirect.volume i.1 + 1))
      (fun i => G.bankInit i)
      (fun i => Tree.fork (G.regime.header i)
        (Tree.fork (send (tally (G.fragment i)))
          (AdaptivePacketNative.input (G.slot i).child))) := by
  obtain ⟨T, S, hT⟩ := headerExtract_bounded G
  refine ⟨T + S + 1, hT.mono (fun i => Nat.mul_le_mul_right _ (by omega)) (fun i => Nat.mul_le_mul_right _ (by omega))⟩

#print axioms extractFun_easy
#print axioms encoded_send
#print axioms extractFun_send
#print axioms extract_task
#print axioms encoded_size_le_volume
#print axioms headerExtract_bounded
#print axioms headerExtract_uniform

/-- **Header extraction at parent-volume budgets.**  The uniform
constant is folded into `BoundedTask.bound`: from
`C*(volume+1)` budgets to plain `volume` budgets at factor `C+1`
(`C*(v+1)+1 ≤ (C+1)*(v+1)`). -/
theorem headerExtract_volume :
    BoundedTask (fun i : WidePacket cutoff => AdaptivePacketDirect.volume i.1)
      (fun i : WidePacket cutoff => AdaptivePacketDirect.volume i.1)
      (fun i => G.bankInit i)
      (fun i => Tree.fork (G.regime.header i)
        (Tree.fork (send (tally (G.fragment i)))
          (AdaptivePacketNative.input (G.slot i).child))) := by
  obtain ⟨C, hC⟩ := headerExtract_uniform G
  refine hC.bound (C + 1) (C + 1) (fun i => ?_) (fun i => ?_) <;>
    have hv : 1 ≤ AdaptivePacketDirect.volume i.1 + 1 := Nat.succ_pos _ <;>
    simp only [Nat.add_mul, Nat.one_mul] <;> omega

#print axioms headerExtract_volume

end

end AdaptiveTape.NativeHeaderExtract
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
