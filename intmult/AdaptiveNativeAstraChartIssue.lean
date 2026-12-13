/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartRoute

/-! Issue all the label-local callbacks without supplying their derived
controls. The parent sees only `D.context` and a list of actual operand
buffers with two slot numbers. -/
namespace AdaptiveTape.NativeAstraChart.Slab
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeMergeDims NativeLiveFrame.Radices NativeStrideGather
open InterchangeFrameExec InterchangeStepLedger Layout
noncomputable section
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {X Y : Type} [Codec X] [Codec Y]

namespace Plan
variable {D : Radices cutoff parameter} (p : Plan D)

def packed := (Setup.stock D).pair p.source

theorem copies (i : WidePacket cutoff) : ((p.ask i).length+1)*size (compact (D.job i)) ≤
    480 * Entry.scale parameter i 100000 := by
  have hh := compact_paid (job_slack D i)
  have ha : (p.ask i).length+1 ≤ 3*N D i := by
    have := p.bound i; have := Slab.positive D i; omega
  have hb := hh.trans (Nat.mul_le_mul_left _ (paid _))
  exact (Nat.mul_le_mul ha hb).trans ((le_of_eq (show 3*N D i * (80*rate (D.job i)) = 240*(N D i * rate (D.job i)) by ring)).trans
    ((Nat.mul_le_mul_left 240 (rate_le D i)).trans (le_of_eq (Nat.mul_assoc 240 2 _).symm)))

theorem emit : Pass (Setup.scale (parameter := parameter)) p.packed.get p.issued.get := by
  let e := Setup.scale (cutoff := cutoff) (parameter := parameter)
  let z := p.packed.get
  have h := stock_paid p.packed
  have hc : Pass e z (fun i => compact (D.job i)) := Pass.easy h _ Easy.fst
  have hu : Pass e z p.requests := Pass.easy h _ Easy.snd
  have hn : Pass e z (fun i => tally (p.ask i).length) :=
    (hu.post ruler (by fun_prop)).eq (fun i => by
      rw [← recover_tally (ruler _),ruler_length]; unfold requests; rw [List.length_map])
  have hpay : NativeAstraChart.Fits e (fun i => ((p.ask i).length+1)*size (compact (D.job i))) :=
    ⟨480,fun i => (p.copies i).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  have ht := duplicate hn hc hpay
  exact ((ht.pair hu).post attach attach_easy).eq (fun i => attach_eq (job_slack D i) (p.ask i))

theorem acts : (D.metaStock.pair p.source).Acts p.target := by
  have h := stock_run p.packed p.issued p.emit
  exact ((Setup.ready D).keep p.source).thenDo (h.thenDo p.issued_acts)

#print axioms emit
#print axioms acts
end Plan
end
end AdaptiveTape.NativeAstraChart.Slab
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
