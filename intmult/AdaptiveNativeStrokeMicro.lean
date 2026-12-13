/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeGatherFold
import AdaptiveNativeStrokePostDecomp
import AdaptiveNativeStrokeFirst
import AdaptiveNativeStrokeSecond
import AdaptiveNativeAstraTriFeed

namespace AdaptiveTape.NativeSite.AstraMint.StrokeMicro
open AstraPivot StrokeGatherFold StrokePostDecomp StrokeSplitPost
open OAI.Computability.NearSquareRoot.Interchange
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option genSizeOf false
set_option genInjectivity false

/-- These are precisely the local cases, with the coordinates and coefficient
needed to issue a scalar scan. An exchange contributes no local instruction. -/
inductive Scan (p k f m : ℕ)
  | sign (side : Bool) (axis : Axis p k)
  | feed (src : Slot p k m) (axis : Axis p k) (c : ZMod (2^f))
  | pull (side : Bool) (j : Fin m) (axis : Axis p k) (c : ZMod (2^f))
  | post (side : Bool) (j : Fin m) (axis : Axis p k) (c : ZMod (2^f))

variable {p k f m : ℕ}

def atom : Scan p k f m → Gate p k (2^f) m
  | .sign b a => AstraTri.signGate b a
  | .feed src a c => AstraTri.inject src a c
  | .pull b j a c => if b then StrokeSecond.gateGatherSecond j a c else StrokeFirst.gatePull j a c
  | .post b j a c => if b then StrokePostRight.gateRight j a c else StrokePostLeft.gatePostLeft j a c

theorem free (u : Scan p k f m) : (atom u).calls = [] := by
  cases u with
  | sign b a => cases b <;> rfl
  | feed s a c => cases s <;> rfl
  | pull b j a c | post b j a c => cases b <;> rfl

def pulls (j : Fin m) (g : Reserve p k (2^f) →+ Pair (2^f)) (a : Axis p k) : List (Scan p k f m) :=
  [.pull false j a (g (spike a)).1,.pull true j a (g (spike a)).2]

theorem pulls_eq (j : Fin m) (g : Reserve p k (2^f) →+ Pair (2^f)) (a : Axis p k) :
    (pulls j g a).map atom = axisGates j g a := by
  have h : StrokeFirst.homPull a (g (spike a)).1 = axisHom g a false := by
    ext x <;> simp [StrokeFirst.homPull,axisHom,compPair,mul_comm]
  have r : StrokeSecond.gatherHomSecond a (g (spike a)).2 = axisHom g a true := by
    ext x <;> simp [StrokeSecond.gatherHomSecond,axisHom,compPair,mul_comm]
  simp [pulls,atom,StrokeFirst.gatePull,StrokeSecond.gateGatherSecond,h,r,axisGates]

def posts (j : Fin m) (g : Pair (2^f) →+ Reserve p k (2^f)) (a : Axis p k) : List (Scan p k f m) :=
  [.post false j a (g (1,0) a),.post true j a (g (0,1) a)]

def scans : Gate p k (2^f) m → List (Scan p k f m)
  | .across _ | .pair _ => []
  | .signL a => [.sign false a]
  | .signR a => [.sign true a]
  | .feed a b c => [.feed (.inl a) b c]
  | .feedPair j b c => [.feed (.inr j) b c]
  | .pull j g => (axesRank p k).flatMap (pulls j g)
  | .post j g => (StrokeScript.axes p k).flatMap (posts j g)

theorem pulls_map (j : Fin m) (g : Reserve p k (2^f) →+ Pair (2^f)) :
    (scans (.pull j g)).map atom = pullDigitGates j g := by
  rw [scans,List.map_flatMap,pullDigitGates,foldList]
  exact List.flatMap_congr (fun a _ => pulls_eq j g a)

theorem posts_map (j : Fin m) (g : Pair (2^f) →+ Reserve p k (2^f)) :
    (scans (.post j g)).map atom = decomp (g.toZModLinearMap (2^f)) j := by
  rw [scans,List.map_flatMap,decomp]
  rfl

theorem forward (g : Gate p k (2^f) m) (hg : g.calls = []) :
    Gate.run ((scans g).map atom) = g.step := by
  cases g with
  | across | pair => contradiction
  | pull j h => rw [pulls_map,pullDigitGates_run_fun]
  | post j h =>
    rw [posts_map]
    exact (post_step_eq_run_decomp_fun (h.toZModLinearMap (2^f)) j).symm
  | _ => rfl

theorem backward (g : Gate p k (2^f) m) (hg : g.calls = []) (x : Addr p k (2^f) m) :
    Gate.run (Gate.back ((scans g).map atom)) x = g.undo.step x := by
  have a := Gate.run_back ((scans g).map atom) (g.undo.step x)
  have u : g.undo.undo = g := by cases g <;> simp [Gate.undo]
  have h := Gate.step_undo g.undo x
  rw [u] at h
  rw [forward g hg,h] at a
  exact a

theorem length (g : Gate p k (2^f) m) : (scans g).length ≤ 2*StrokeScript.width p k+1 := by
  cases g with
  | pull j h =>
    have e : StrokeScript.width p k = hammingReserve p k :=
      (Fintype.card_congr (axisIndex p k)).trans (Fintype.card_fin _)
    rw [← List.length_map (f := atom),pulls_map,pullDigitGates_length,e]
    exact Nat.le_succ _
  | post j h =>
    rw [← List.length_map (f := atom),posts_map,decomp_length]
    exact Nat.le_succ _
  | _ => simp [scans]

#print axioms backward
#print axioms free
#print axioms length
end
end AdaptiveTape.NativeSite.AstraMint.StrokeMicro
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
