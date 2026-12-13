/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartPinned
import AdaptiveNativeAstraChartMasks

/-! A read theorem at any position of a dynamic mask sweep, indexed by
membership at that exact source list ordinal. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Masks
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary Interchange
open NativeLiveFrame NativeMergeDims NativeLiveFrame.Radices NativeStrideGather
open InterchangeFrameExec InterchangeStepLedger Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 510000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {H : Ready cutoff parameter}
  (v : Masks H) (i : WidePacket cutoff)

abbrev reply (d : Input H i) := answer (job_slack H.clock.radices i) d.2 (moves (reserve_eq H i) d.1)

theorem output : v.plates.target.get i = (v.requests i).map (fun d => (reply i d).code) := by
  simp only [Plates.target,Plates.output,plates,List.map_map]; rfl

theorem item (d : Input H i) (r : ℕ) (hr : (v.requests i)[r]? = some d) :
    (v.plates.target.get i)[r]? = some (reply i d).code := by rw [output,List.getElem?_map,hr]; rfl

abbrev shelf := Shelf (Jb H i) (Mod (parameter := parameter) i) (k parameter i)

variable (q : Fin (P (Jb H i))) (g : Fin (G (Jb H i))) (s : Fin (S (Jb H i)))
  (u w : Shelf (Jb H i) (Mod (parameter := parameter) i) (k parameter i)) (x : Mains (Jb H i))

theorem read (d : Input H i) (r : ℕ) (hr : (v.requests i)[r]? = some d) (p : ℕ) :
    let z := AstraPivot.Both.partialSwap d.1 (u,w)
    Sweep.read p (((v.plates.target.get i)[r]?).getD [])
      (atLoc (reserve_eq H i) q g s (u,x,w)).val =
      d.2.atF p (atLoc (reserve_eq H i) q g s (z.1,x,z.2)) := by
  rw [item v i d r hr]; dsimp only [Option.getD]
  rw [Row.code_read]
  exact congrArg (NativeFieldZmod.wordValZ p) (at_mask _ _ _ _ _ _ _ _ _ _)

theorem project {hp : 0 < Mod (parameter := parameter) i} {key : AstraPivot.Key (k parameter i) hp}
    (b : AstraPivot.Pin key) (row : Row (Jb H i)) (r : ℕ)
    (hr : (v.requests i)[r]? = some (pinned b,row)) (p : ℕ) :
    let z := AstraPivot.Relative.exchange b.project b.idem (u,w)
    Sweep.read p (((v.plates.target.get i)[r]?).getD [])
      (atLoc (reserve_eq H i) q g s (adapt b u,x,adapt b w)).val =
      row.atF p (atLoc (reserve_eq H i) q g s (adapt b z.1,x,adapt b z.2)) := by
  have e := read v i q g s (adapt b u) (adapt b w) x (pinned b,row) r hr p
  dsimp only at e
  rw [on_exchange] at e; exact e

#print axioms item
#print axioms read
#print axioms project
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Masks
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
