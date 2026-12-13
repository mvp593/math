/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeCubic
import AdaptiveNativeAstraMintRun
import OAI.Computability.IntegerMultiplication.Carry.Figure

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open private repairScanPayload from AdaptiveWalshTapeRepairRows
open private PackedRepairHeader walshRepairHeader_dom from AdaptiveWalshTapeRepairSolve
noncomputable section
set_option maxHeartbeats 610000

structure Ticket where
  k : ℕ
  sign : Fin (walshQueryCount k) → ZMod 2
  i : Check k
  clean : ∀ j : Check k, liftFactor j = 2 ^ walshScaledScale k j.val

namespace Ticket
abbrev Input := PackedRepairHeader × Tally × Tally × Tally
def src (p : Ticket) := (p.k,List.ofFn (fun j => p.sign j == 1))
def input (p : Ticket) : Input := (generatedWalshRepairHeader p.src,
  tally (walshShiftCount p.k),tally (walshRepairChecks p.k),tally p.i.val)

def scale (p : Ticket) := walshBatchWidth p.k

theorem small : Dom scale (fun p => walshRepairRowsScale p.src) := by
  refine ⟨1,48,fun p => ?_⟩
  obtain ⟨a,b,c,d,e⟩ := small_axes p.k
  unfold walshWindowDegree at e
  simp only [walshRepairRowsScale,walshRepairBankScale,repairScanPayload,src,scale,size_prod,
    size_word,size_tally,tally_length,List.length_ofFn,pow_one]
  omega

theorem gauge : Dom scale (fun p => size p.input) := by
  have g := (walshRepairHeader_dom.map src).sub small
  refine (g.add ((Dom.const _ 8).mul ((Dom.base _).add (Dom.const _ 1)))).mono ?_
  intro p
  obtain ⟨a,b,_⟩ := small_axes p.k
  have hi := p.i.isLt
  change size (generatedWalshRepairHeader p.src)+size (tally (walshShiftCount p.k),
    tally (walshRepairChecks p.k),tally p.i.val)+1 ≤ _
  simp only [size_prod,size_tally,tally_length,scale]; omega

def reg : Regime Ticket := ⟨scale,send ∘ input,gauge⟩
theorem data : reg.Has input := Regime.self
theorem hdr : reg.Has (fun p => generatedWalshRepairHeader p.src) := data.ez Easy.fst
theorem shifts : Realizes reg (fun p => walshShiftCount p.k) := data.ez Easy.snd.fstCompose
theorem checks : Realizes reg (fun p => walshRepairChecks p.k) := data.ez Easy.snd.sndCompose.fstCompose
theorem degree : Realizes reg (fun p => walshWindowDegree p.k) := hdr.ez Easy.snd.fstCompose
theorem bits : Realizes reg (fun p => walshShiftDegree p.k) :=
  hdr.ez (show Easy (fun q : PackedRepairHeader => q.1.1.1.1) by fun_prop)
theorem query : Realizes reg (fun p => walshQueryCount p.k) :=
  hdr.ez (show Easy (fun q : PackedRepairHeader => q.1.1.2.1.1) by fun_prop)

theorem width : Realizes reg (fun p => precision p.k) := by
  have rr := (shifts.times shifts).times checks
  have dd := (Realizes.fix 1).plus (degree.times degree)
  have den := (rr.plus dd).plus rr
  have col := (shifts.plus (Realizes.fix 1)).times checks
  have rad : Realizes reg (fun p => walshWindowRadius p.k) := by
    convert degree.dividing (Realizes.fix 4) using 1
    funext p; unfold walshWindowDegree; omega
  have pred := ((query.plus ((Realizes.fix 2).times rad)).plus ((Realizes.fix 2).times degree)).plus (Realizes.fix 2)
  have weight := checks.plus ((col.plus (pred.plus (Realizes.fix 1))).plus col)
  have lift := (((Realizes.fix 6).times (bits.times bits)).times checks).plus (Realizes.fix 1)
  simp only [precision,denBits,weightBits,columnBits,liftBits,walshPredictorBits,pow_two]
  exact (den.plus (weight.plus lift)).plus (Realizes.fix 1)

theorem den : Figure reg (fun p => divisor p.k) := by
  have rr := (Figure.fact shifts).repeated checks
  exact (rr.multiplied ((Figure.natural 2).multiplied (Figure.fact degree))).multiplied rr

theorem predictors : reg.Has (fun p => generatedWalshRepairPredictors p.src) :=
  Regime.Small.chain hdr ((generatedWalshRepairPredictors_task.map src).mono small)

#print axioms predictors
#print axioms den
#print axioms width
end Ticket
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
