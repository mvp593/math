/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeRun
import AdaptiveNativeStrokeFold
import AdaptiveNativeStrokePrepared
import AdaptiveNativeStrokePack

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint StrokeMicro
noncomputable section
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) {X : Type} [Codec X]
  (key : ∀ i, Micro H i → X)

abbrev LocalEvent := StrokeFold.Event (Cell H) (Micro H)

def ScansAt (e : ℕ) := NativeAstraChart.Pass (fun u : LocalEvent H => budget parameter e u.1)
  (fun u => (key u.1 u.2.2,u.2.1.code)) (fun u => (updateRow H u.1 u.2.1 u.2.2).code)

def slotPlan (i : WidePacket cutoff) (g : Atom H i) :=
  g.calls.map (fun t => let x := move (reserve_eq H i) t; (tally x.1.val,tally x.2.val))

def issue (i : WidePacket cutoff) (g : Atom H i) :=
  (((score H).context i,slotPlan H i g),(scans g).map (key i))

/-- The scan interpreter is invoked on the actual arriving row. Only
state-independent tickets appear on the instruction tape. -/
theorem issue_prepares {e d C : ℕ} (h : ScansAt H key e)
    (bound : ∀ i (g : Atom H i), (scans g).length ≤ C * (W parameter i+1)^d) :
    Prepares H (issue H key) (d+e) := by
  let w := fun u : Occ H => u.1
  let x := fun u : Occ H => u.2.1
  let g := fun u : Occ H => u.2.2
  let s := fun u : Occ H => scans (g u)
  let E := fun u : Occ H => budget parameter e (w u)
  let F := fun u : Occ H => budget parameter (d+e) (w u)
  let store := fun (u : Occ H) (r : Cell H (w u)) => r.code
  let stamp := fun u : Occ H => key (w u)
  let step := fun u : Occ H => updateRow H (w u)
  let Event := StrokeFold.Event (fun u : Occ H => Cell H (w u)) (fun u => Micro H (w u))
  have single : NativeAstraChart.Pass (fun v : Event => E v.1)
      (fun v => (stamp v.1 v.2.2,store v.1 v.2.1)) (StrokeFold.after store step) := by
    obtain ⟨cmd,K,hK⟩ := h
    exact ⟨cmd,K,fun v => hK ⟨w v.1,v.2⟩⟩
  have price : NativeAstraChart.Fits F (fun u => (s u).length * (E u+1)) :=
    loopPrice w (d := d) (C := C) e (fun u => bound (w u) (g u))
  have finish := cellPrice H w (d+e) (fun u => (s u).foldl (step u) (x u))
  have run := StrokeFold.fold store stamp step x s single price finish
  have actual : NativeAstraChart.Pass F (fun u => ((s u).map (stamp u),(x u).code))
      (fun u => (prepared H (w u) (x u) (g u)).code) :=
    run.eq (fun u => congrArg (fun r : Cell H (w u) => r.code) (micro_prepares H (w u) (x u) (g u)))
  exact actual.packSlot (c := fun u => (score H).context (w u)) (a := fun u => slotPlan H (w u) (g u))
    (mixedRibbon H w x g (d+e)).start

#print axioms issue_prepares
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
