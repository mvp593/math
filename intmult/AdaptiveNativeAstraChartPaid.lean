/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartAddressed

/-! The mixed paid-gate ABI. The two declared ordinal tallies are the
only per-letter bytes. Each proposed child gets a freshly reconstructed
compact header and the actual preceding response, in order. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Program
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {H : Ready cutoff parameter} (p : Program H) (i : WidePacket cutoff)

def addresses (d : EntryRow H i) : Bare :=
  (d.ops.map (fun t => let x := move (reserve_eq H i) t; (tally x.1.val,tally x.2.val)),d.src.code)

theorem raw_eq : p.plates.raw.get i = (p.rows i).map (addresses i) := by
  have h : p.plates.raw.get i = (p.source.get i).map bare := by
    simp only [source,Plates.raw,Plates.source]
  rw [h,input,List.map_map]
  apply List.map_congr_left; intro d _
  simp only [Function.comp_apply,bare,addresses,List.map_map,tick]; rfl

abbrev incoming := H.clock.radices.metaStock.pair p.plates.raw

theorem paid_script : Scoped p.incoming p.target p.plates.calls := p.plates.addressed

theorem acts : p.incoming.Acts p.target := p.paid_script.acts

theorem size : (p.plates.calls i).length = ((p.rows i).map (fun d => d.ops.length)).sum := by
  simp only [Plates.calls,Slab.Batch.calls,List.length_map,Plates.visits,plates]
  generalize p.rows i = l
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.map_cons,List.flatMap_cons,List.length_append,ih,List.map_cons,List.sum_cons]
    exact congrArg (· + _) ((len _ _ _).trans (List.length_map _))

#print axioms raw_eq
#print axioms paid_script
#print axioms acts
#print axioms size
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Program
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
