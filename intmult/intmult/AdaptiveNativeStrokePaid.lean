/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCompiler
import AdaptiveNativeAstraGatesSingle

namespace AdaptiveTape.NativeSite.AstraMint.ReadyMint
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec NativeFourier
open NativeAstraChart NativeAstraChart.Slab Walk Wing.Group Slice
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (e : ℕ)

/-- A single paid instruction, with variable address and arbitrary live row.
Both ordinals are part of the source.  No decoded coordinates or result
rows are assumed. -/
def singleInput (u : Index H) (x : Cell H u.i) (w : Letter H u.i) :=
  ((score H).context u.i,[Program.addresses u.i (entry H u.i x w)])

private theorem singleOutput (u : Index H) (x : Cell H u.i) (w : Letter H u.i) :
    ((Slice.one H u.i x w).target.get u.i).flatten = (next H u.i x w).code := by
  change (((Slice.one H u.i x w).rows u.i).map (Program.compile u.i) |>.map
    (Walk.run (job_slack H.clock.radices u.i))).flatten = _
  rw [here,List.map_singleton,List.map_singleton,List.flatten_singleton]
  rfl

theorem paidOne (x : (u : Index H) → Cell H u.i) (w : (u : Index H) → Letter H u.i) :
    Layer H e (fun u => singleInput H u (x u) (w u))
      (fun u => (next H u.i (x u) (w u)).code) := by
  let p : Index H → Program H := fun u => Slice.one H u.i (x u) (w u)
  have h := (programRibbon H p e).post List.flatten Easy.flatten
  have src : (fun u : Index H => ((score H).context u.i,((p u).rows u.i).map (Program.addresses u.i))) =
      (fun u => singleInput H u (x u) (w u)) := by
    funext u; unfold p; rw [here]; rfl
  rw [src] at h
  exact ⟨_,h.out_eq (fun u => singleOutput H u (x u) (w u)),
    Score.platesTariff (fun u => (p u).plates) (fun _ => rfl)⟩

#print axioms paidOne
end
end AdaptiveTape.NativeSite.AstraMint.ReadyMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
