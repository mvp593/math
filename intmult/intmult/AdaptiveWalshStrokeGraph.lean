/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshReachedSweep

namespace AdaptiveTape.SharedExecution.VisitSplice.Root
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
open AstraPredict AstraWeighted Filter
noncomputable section
set_option maxHeartbeats 710000
set_option synthInstance.maxSize 1024

/-- Only nodes obtained from the actual rounded command, closed over its
physical contacts. No choice of program is supplied to the running machine. -/
inductive Played (op : Cmd) (L : ℕ) : Node → Prop
  | leaf (n : Node) (hz : n.s.level = 0)
      (path : ∃ σ ≤ n.k/2, AgendaDescendant n.k σ n) (small : n.InputBound)
      (out : n.y = finished (stridedEquiv (A n.k) n.s hz) n.x) : Played op L n
  | branch (n : Node) (hl : 0 < n.s.level) (w : Wiring (n.parent hl))
      (guard : Route.Good (n.parent hl) n.k)
      (valid : AstraPredict.Routes.Valid (w.circuit n.x) n.x op L)
      (out : (w.circuit n.x).answer n.x = n.y)
      (calls : ∀ m ∈ AstraPredict.Routes.physical (w.circuit n.x) n.x, Played op L m) : Played op L n

variable {op : Cmd} {L : ℕ}

theorem Played.bottom : Terminal 0 (Played op L) := by
  intro n hn hz
  cases hn with
  | leaf n _ path small out => exact ⟨Nat.zero_le _,path,small,out⟩
  | branch n hl => omega

theorem Played.expand (i : Route.Active (Played op L)) :
    ∃ w : Wiring (Route.parent i), Route.Good (Route.parent i) i.val.k ∧
      AstraPredict.Routes.Valid (w.circuit i.val.x) i.val.x op L ∧
      (w.circuit i.val.x).answer i.val.x = i.val.y ∧
      ∀ n ∈ AstraPredict.Routes.physical (w.circuit i.val.x) i.val.x, Played op L n := by
  obtain ⟨n,h,hl⟩ := i
  cases h with
  | leaf n hz => omega
  | branch n _ w g v out calls => exact ⟨w,g,v,out,calls⟩

def PointMachine : Prop := ∀ {I : Type} (P : I → Parent) (w : (i : I) → Wiring (P i))
  (x : (i : I) → (P i).Bank), Wiring.PointWork P w x

theorem Played.routes (point : PointMachine) (supply : Script.Available (Played op L)) :
    Nonempty Routes := by
  choose w h using (Played.expand (op := op) (L := L))
  exact ⟨⟨Played op L,w,fun i => (h i).1,op,L,fun i => (h i).2.1,
    fun i => (h i).2.2.1,fun i => (h i).2.2.2,point _ _ _,Played.bottom,supply⟩⟩

#print axioms Played.routes
end
end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
