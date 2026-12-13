/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexIssue
import AdaptiveWalshStrokeChips
import AdaptiveWalshFlexTable

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Filter Route
open private charged_mem free_mem from AdaptiveWalshStrokeChips
noncomputable section
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 1024

structure Data (N : ℕ) where
  p : Parent
  big : N ≤ p.k
  good : Good p p.k
  n : ℕ
  hn : n ∈ scheduledDescending (walshWindowDegree p.k)
  saved : p.Bank
  x : p.Bank
  a : p.Bank
  y : p.Bank

structure Charge (N : ℕ) extends Data N where
  i : ℕ
  hi : i < chargedRectCount p.k
  q : Query p.k

structure Free (N : ℕ) extends Data N where
  f : Rect p.k
  hf : f ∈ freeList p.k

variable {N : ℕ}

def Data.frame (u : Data N) (b : Block u.p.k) (h : b ∈ plan u.p.k) : Frame :=
  ⟨u.p,u.good,b,h,u.saved,u.x,u.a,u.y⟩

def Charge.start (u : Charge N) := u.frame _ (charged_mem (P := u.p) u.hn u.hi u.q).1
def Charge.stop (u : Charge N) := u.frame _ (charged_mem (P := u.p) u.hn u.hi u.q).2
def Free.start (u : Free N) := u.frame (u.n,.source u.f) (free_mem (P := u.p) u.hn u.hf List.mem_cons_self)
def Free.sendTo (u : Free N) := u.frame (u.n,.deliver u.f) (free_mem (P := u.p) u.hn u.hf (by simp [sides]))
def Free.stop (u : Free N) := u.frame (u.n,.commit u.f) (free_mem (P := u.p) u.hn u.hf (by simp [sides]))

structure Kernels (N : ℕ) (ops : ∀ P : Parent, Ops P) (T U : Parent → ℕ) : Prop where
  gather : Dock.gather.task (Charge.start (N := N))
    (fun u => (ops u.p).gather u.i u.q.1.val u.q.2 u.x) T U
  scatter : Dock.scatter.task (Charge.stop (N := N))
    (fun u => (ops u.p).scatter u.i u.q.1.val u.q.2 u.y u.a) T U
  front : Dock.gather.task (Free.start (N := N)) (fun u => (ops u.p).front u.f u.x) T U
  middle : Dock.middle.task (Free.sendTo (N := N)) (fun u => (ops u.p).middle u.f u.y) T U
  back : Dock.scatter.task (Free.stop (N := N)) (fun u => (ops u.p).back u.f u.y u.a) T U

#print axioms Charge.start
#print axioms Free.sendTo
#print axioms Kernels
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
