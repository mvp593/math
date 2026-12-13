/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierTransfer

/-! Passes on literal `List Checks` streams in the fixed [span*S] order.
The input size control for `front` follows by decoding the already-bounded
encoded matrix; no second copy of a rectangularity hypothesis is needed. -/
namespace AdaptiveTape.NativeFourier.Wire.Skinny
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeAstraChart NativeAstraChart.Layout NativeStrideGather NativeGood NativeLarge AstraSolve
open NativeSite.AstraMint
noncomputable section
set_option maxHeartbeats 1000000

variable (enc : E × E → Word) (dec : Word → E × E)

def writeBank (ys : List Checks) :=
  ys.map (fun y => (Batch.thinPack y).map (fun z => [enc z]))

def readBank (xs : List TapeBuffer) :=
  xs.map (fun x => Batch.thinUnpack (x.map (fun l => dec (l.headD []))))

theorem write_easy (he : Easy enc) : Easy (writeBank enc) := by
  have h : Easy (fun z => [enc z]) := (he.pair (Easy.const [])).compose Easy.cons
  exact (Batch.thinPack_easy.compose h.mapping).mapping

theorem read_easy (hd : Easy dec) : Easy (readBank dec) := by
  have h : Easy (fun l : List Word => dec (l.headD [])) := (Iter.leader []).compose hd
  exact (h.mapping.compose Batch.thinUnpack_easy).mapping

variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter) (hm : 2 ≤ m j)
    (a : (batch j hm).Sheet)

def bank := List.ofFn fun u : Fin (Space j hm) =>
  let v := (finProdFinEquiv (m := (batch j hm).span) (n := (batch j hm).S)).symm u
  a v.1 v.2

theorem bank_at (r : Fin (batch j hm).span) (d : Fin (batch j hm).S) :
    (bank j hm a)[(finProdFinEquiv (r,d)).val]? = some (a r d) := by
  simp only [bank,List.getElem?_ofFn,dite_eq_left (finProdFinEquiv (r,d)).isLt]
  exact congrArg some (congrArg (fun v => a v.1 v.2) (finProdFinEquiv.symm_apply_apply (r,d)))

theorem write_eq : writeBank enc (bank j hm a) = localRecords j hm a enc := by
  rw [writeBank,bank,List.map_ofFn]; rfl

theorem read_eq (hd : Function.LeftInverse dec enc) (ha : (batch j hm).Rectangular a) :
    readBank dec (localRecords j hm a enc) = bank j hm a := by
  rw [readBank,localRecords,List.map_ofFn,bank]
  apply congrArg List.ofFn
  funext z
  obtain ⟨⟨r,d⟩,rfl⟩ := finProdFinEquiv.surjective z
  simp only [Function.comp_apply,Equiv.symm_apply_apply,List.map_map,Function.comp_def,List.headD_cons,hd _]
  change Batch.thinUnpack (List.map id (Batch.thinPack (a r d))) = a r d
  rw [List.map_id]
  exact Batch.thinUnpack_thinPack ((ha r d).1.trans (ha r d).2.symm)

namespace Transfer
variable {I : Type} (v : I → Transfer)
    (hw : Dom (fun i => (v i).short) (fun i => (v i).w))
    (same : ∀ i, (v i).enc = enc) (hd : Function.LeftInverse dec enc)

def stream (t : Transfer) (b : Bool) := bank t.j t.hm (t.data b)

include same hd in
theorem stream_read (i : I) (b : Bool) : readBank dec ((v i).localTape b) = (v i).stream b := by
  unfold localTape
  rw [same i]
  exact read_eq enc dec _ _ _ hd ((v i).shape b)

include same hw hd in
theorem front (he : Easy enc) (hdec : Easy dec) :
    Fast (fun i => (v i).short) (fun i => (v i).long * (v i).short)
      (fun i => (tally (v i).short,(v i).stream false))
      (fun i => (v i).panelJob.sheet.raw.2.2.2.2) := by
  have tr := to_chart v hw
  have h := tr.start.easy (Easy.fst.pair (Easy.snd.compose (read_easy dec hdec)))
  simp only [stream_read enc dec v same hd] at h
  have ep := Fast.easy h (Easy.fst.pair (Easy.snd.compose (write_easy enc he)))
  exact (ep.eq (y' := fun i => (tally (v i).short,(v i).localTape false)) (fun i => by
    dsimp only [stream,localTape]; rw [same i,write_eq])).thenDo tr

include same hw hd in
theorem back (hdec : Easy dec) :
    Fast (fun i => (v i).short) (fun i => (v i).long * (v i).short)
      (fun i => ((tally (v i).short,tally (v i).long),(v i).panelJob.sheet.result))
      (fun i => (v i).stream true) := by
  have tr := from_chart v hw
  exact (tr.thenDo (Fast.easy tr.finish (read_easy dec hdec))).eq (fun i => stream_read enc dec v same hd i true)

#print axioms front
#print axioms back
end Transfer
end
end AdaptiveTape.NativeFourier.Wire.Skinny
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
