/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeExponent
import AdaptiveNativePowPrice
import AdaptiveNativeFigureMint
import AdaptiveNativeAstraMintDisplay
import AdaptiveNativeChartLayout
import AdaptiveNativeMergeDims
import AdaptiveNativeAstraChartSetup

/-! # Priced base header `tally (2^f (Jb H i))` from the Ready context

Per chapters 03–04 of `intmult-handoff/completion-proof` (native predictor
repair / frame rates) and the slim45/exponent task: from
`H.clock.radices.context` build an actual
`NativeAstraChart.Pass (budget parameter d)` for `tally (2^f (Jb H i))`
with uniform `d`, all parameters varying (`cutoff`, `parameter`, packet
`i`); no hardcoded `m` or `p`.

**Route.**  The context is `(hdrVal D i, marks …)` with
`hdrVal D i = mkStageHeader parameter D.geometry.fragment i`
(`Radices.context`, `hdrVal`).  Its ninth stage parameter is
`stageSlotWidth (hdrVal D i) = tally (slotWidth i.1.n (frag) (stageReserve)
(stageArity))` (`stageSlotWidth_mk`), and `slotWidth` there is exactly
`f (Jb H i)`: `f j = ((src j).n - frag j)/slots j` with
`slots j = a j + m j + a j`, `a (Jb H i) = stageReserve parameter i.1.n`
(`rectFromDyadic_reserve` through `job`/`strideStageFromDyadicRect`),
`m (Jb H i) = interchangeArity parameter i.1.n` (pad preserves `n`), and
`frag (Jb H i) = D.geometry.fragment i` (`job_fragment`).  Hence one
`Easy` projection of the context yields `tally (f (Jb H i))`.

Exponentiation is the priced `NativePowPrice.pow2TallyOf` leaf
(`pow2TallyOf_tally : pow2TallyOf (tally k) = tally (2^k)`,
time `pow2Time ≤ 24·(out+in+1)`), composed as a `BoundedTask` on the
ten-ary index reindexed by `fun i => tally (f (Jb H i))`.  This is the
concrete form of `StrokeExponent.two_pow_fast_of_cost`
(`Fast R N (tally e) (tally (2^e))` from `Cost R N (2^e)`): here
`2^(f (Jb H i)) ≤ 2^n ≤ volume i.1 ≤ budget parameter 1 i`, so both the
pow-task time/space and the context size are `Fits (budget parameter 1)`,
and `Pass.ofTask` re-prices them at the uniform budget `d = 1`
(`ReadyMint.budget`, `ReadyMint.grow`).

Gate opcode convention `StrokeFanWireSlim40.gateCode` is vacuous here:
no gate code is emitted; only the priced base tally `2^f` that a later
gate expansion consumes.  No downstream imports; no `sorry`. -/
namespace AdaptiveTape.StrokeMinor.StrokeBaseHeaderSlim45

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space
open AdaptiveTape.NativeLiveFrame AdaptiveTape.NativeLiveFrame.Radices
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.NativeAstraChart.Layout
open AdaptiveTape.NativeSite.AstraMint.StrokeExponent
open AdaptiveTape.NativeSite.AstraMint.ReadyMint
open AdaptiveTape.NativeMergeDims
open AdaptiveTape.NativeAstraChart.Slab.Setup

noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)

/-- The slot width `f (Jb H i)` is the ninth stage parameter of the
actual stage header in the Ready context, definitionally once the job's
reserve/arities are unfolded. -/
theorem slotWidth_eq_f (i : WidePacket cutoff) :
    AdaptiveTape.InterchangeFrameExec.slotWidth i.1.n
        (H.clock.radices.geometry.fragment i)
        (AdaptiveTape.stageReserve parameter i.1.n)
        (AdaptiveTape.stageArity parameter i.1.n) =
      f (Jb H i) := rfl

/-- Headline: from the actual Ready context, `tally (2^f (Jb H i))` is a
`NativeAstraChart.Pass` at the uniform budget `budget parameter 1`
(`d = 1`, independent of `cutoff`, `parameter`, `H`, `i`). -/
theorem base_pass :
    NativeAstraChart.Pass (budget parameter 1) H.clock.radices.context
      (fun j => tally (2 ^ f (Jb H j))) := by
  -- 1. `f (Jb H j)` tally is an Easy projection of the context.
  have hproj : ∀ j : WidePacket cutoff,
      AdaptiveTape.InterchangeNativeChartLayout.stageSlotWidth
          (H.clock.radices.context j).1 = tally (f (Jb H j)) := by
    intro j
    show AdaptiveTape.InterchangeNativeChartLayout.stageSlotWidth
        (hdrVal H.clock.radices j) = _
    rw [hdrVal,
      AdaptiveTape.InterchangeNativeChartLayout.stageSlotWidth_mk]
    rw [slotWidth_eq_f H j]
  -- 2. The pow2 task on the exponent tally, reindexed to packets.
  have htask : BoundedTask
      (fun j : WidePacket cutoff => AdaptiveTape.NativePowPrice.pow2Time (tally (f (Jb H j))))
      (fun j : WidePacket cutoff => (send (tally (f (Jb H j)))).count + AdaptiveTape.NativePowPrice.pow2Time (tally (f (Jb H j))))
      (fun j => send (tally (f (Jb H j)))) (fun j => send (tally (2 ^ f (Jb H j)))) :=
    ((BoundedTask.of_time AdaptiveTape.NativePowPrice.pow2TallyOf_task).on _).conform
      (fun j => rfl) (fun j => rfl) (fun j => rfl)
      (fun j => by rw [AdaptiveTape.NativePowPrice.pow2TallyOf_tally])
  -- 3. Price both sides by `budget parameter 1`.
  have h2f : ∀ j : WidePacket cutoff, 2 ^ f (Jb H j) ≤ budget parameter 1 j := by
    intro j
    have hle : f (Jb H j) ≤ j.1.n := f_le_n H j
    calc 2 ^ f (Jb H j) ≤ 2 ^ j.1.n :=
          Nat.pow_le_pow_right (by norm_num) hle
      _ ≤ AdaptivePacketDirect.volume j.1 :=
          AdaptiveTape.NativeFigureMint.two_pow_n_le_volume j
      _ ≤ budget parameter 1 j := by
          have hv : AdaptivePacketDirect.volume j.1 + 1 ≤
              Entry.scale parameter j 100000 :=
            Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
          have hpow1 : 1 ≤ (W parameter j) ^ 1 :=
            Nat.one_le_pow _ _ (Nat.two_pow_pos _)
          calc AdaptivePacketDirect.volume j.1
              ≤ Entry.scale parameter j 100000 := (Nat.le_succ _).trans hv
            _ ≤ Entry.scale parameter j 100000 * (W parameter j) ^ 1 :=
                Nat.le_mul_of_pos_right _ hpow1
            _ = budget parameter 1 j := rfl
  have hfit_out : NativeAstraChart.Fits (budget parameter 1)
      (fun j => size (tally (2 ^ f (Jb H j)))) := by
    refine ⟨2, fun j => ?_⟩
    simp only [size_tally, tally_length]
    have hj := h2f j
    omega
  have hsizeIn_le : ∀ j : WidePacket cutoff,
      size (tally (f (Jb H j))) ≤ size (tally (2 ^ f (Jb H j))) := by
    intro j; simp only [size_tally, tally_length]
    have hf1 : f (Jb H j) ≤ 2 ^ f (Jb H j) := Nat.lt_two_pow_self.le
    omega
  have hfit_time : NativeAstraChart.Fits (budget parameter 1)
      (fun j => AdaptiveTape.NativePowPrice.pow2Time (tally (f (Jb H j)))) := by
    apply (hfit_out.scale 100).mono
    intro j
    have hpowle := AdaptiveTape.NativePowPrice.pow2Time_le (tally (f (Jb H j)))
    rw [AdaptiveTape.NativePowPrice.pow2TallyOf_tally] at hpowle
    have hsi := hsizeIn_le j
    have hs1 : 1 ≤ size (tally (2 ^ f (Jb H j))) := by
      simp only [size_tally, tally_length]; omega
    omega
  have hfit_space : NativeAstraChart.Fits (budget parameter 1)
      (fun j => (send (tally (f (Jb H j)))).count +
        AdaptiveTape.NativePowPrice.pow2Time (tally (f (Jb H j)))) := by
    apply (hfit_out.add hfit_time).mono
    intro j
    have hcnt : (send (tally (f (Jb H j)))).count = size (tally (f (Jb H j))) := rfl
    have hsi := hsizeIn_le j
    omega
  -- 4. Compose: context --Easy proj--> tally f --pow2--> tally (2^f).
  have hproj_pass : NativeAstraChart.Pass (budget parameter 1)
      H.clock.radices.context (fun j => tally (f (Jb H j))) := by
    have hctx : NativeAstraChart.Fits (budget parameter 1)
        (fun j => size (H.clock.radices.context j)) := by
      obtain ⟨K, hK⟩ := meta_paid H.clock.radices
      refine ⟨2 * K, fun j => ?_⟩
      have hg := AdaptiveTape.NativeSite.AstraMint.ReadyMint.grow (parameter := parameter) 1 j
      calc size (H.clock.radices.context j)
          ≤ K * (scale (parameter := parameter) j + 1) := hK j
        _ ≤ K * (budget parameter 1 j + 1) :=
            Nat.mul_le_mul_left K (by omega)
        _ ≤ 2 * K * (budget parameter 1 j + 1) := by
            have hK2 : K ≤ 2 * K := by omega
            exact Nat.mul_le_mul_right _ hK2
    have heasy : Easy (fun q : Radices.Meta =>
        AdaptiveTape.InterchangeNativeChartLayout.stageSlotWidth q.1) := by
      unfold AdaptiveTape.InterchangeNativeChartLayout.stageSlotWidth
      fun_prop
    exact (NativeAstraChart.Pass.easy hctx _ heasy).eq hproj
  exact hproj_pass.trans
    (NativeAstraChart.Pass.ofTask htask hfit_time hfit_space)

#print axioms base_pass

end
end AdaptiveTape.StrokeMinor.StrokeBaseHeaderSlim45
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
