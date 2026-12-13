/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartScript
import AdaptiveNativeAstraChartWhole

/-! Exact `Stock` and read interface for varying ordered paid scripts,
including mixtures of early↔late and main↔main exchanges on a single
row. No output of any script prefix is supplied in the input. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 430000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)

structure EntryRow (H : Ready cutoff parameter) (i : WidePacket cutoff) where
  src : Row (Jb H i)
  ops : List (Letter H i)
  valid : ops.length ≤ a (Jb H i)

structure Program (H : Ready cutoff parameter) where
  rows : (i : WidePacket cutoff) → List (EntryRow H i)
  bound : ∀ i, (rows i).length ≤ 2*N H.clock.radices i

namespace Program
variable {H} (p : Program H)

def compile (w : EntryRow H i) : Job (Jb H i) :=
  ⟨w.src,w.ops.map (move (reserve_eq H i)),by rw [List.length_map]; exact w.valid⟩

def plates : Plates H.clock.radices where
  rows i := (p.rows i).map (compile i)
  bound i := by rw [List.length_map]; exact p.bound i

abbrev source := p.plates.source
abbrev target := p.plates.target

theorem execute : Scoped p.source p.target p.plates.calls := p.plates.certified

theorem input : p.source.get i = (p.rows i).map (fun d =>
    (d.ops.map (fun t => tick (move (reserve_eq H i) t)),d.src.code)) := by
  simp only [source,Plates.source,Plates.input,plates,List.map_map,Function.comp_def,emit,compile]

theorem answer_at (w : EntryRow H i) (n : ℕ) (h : (p.rows i)[n]? = some w) :
    (p.target.get i)[n]? = some (answer (job_slack H.clock.radices i) w.src
      (w.ops.map (move (reserve_eq H i)))).code := by
  simp only [target,Plates.target,Plates.output,plates,List.getElem?_map,h,Option.map_some]; rfl

variable (b : BatchIx H i) (u : Fin (pre (Jb H i))) (v : Lab parameter i)
  (r : Fin (B H i).R) (c : Fin (B H i).C) (g : Fin (G (Jb H i))) (s : Fin (S (Jb H i)))

include b v in
theorem read (w : EntryRow H i) (n : ℕ) (h : (p.rows i)[n]? = some w) (z : LandAt H i) (P : ℕ) :
    Sweep.read P (((p.target.get i)[n]?).getD []) (place H i u r c g s z).val =
      w.src.atF P (place H i u r c g s (AstraPivot.Gate.run (w.ops.reverse.map (gate (Jb H i))) z)) := by
  rw [answer_at i p w n h]; dsimp only [Option.getD]; rw [Row.code_read]
  exact congrArg (NativeFieldZmod.wordValZ P) (script H i b u v r c g s w.ops w.src z)

#print axioms execute
#print axioms input
#print axioms read
end Program
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
