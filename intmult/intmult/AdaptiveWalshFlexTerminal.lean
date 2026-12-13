/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexDockRoute
import AdaptiveWalshFlexAdd

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space PhysicalWalshGrid
open WalshGeneratedPhysical VisitSplice VisitSplice.Root.Flex Film MultiplierWorkDraft
noncomputable section
set_option maxHeartbeats 420000
variable {d : Budget} {N : ℕ}

def Data.lower (u : Data N) : Data 0 := ⟨u.p,Nat.zero_le _,u.good,u.n,u.hn,u.saved,u.x,u.a,u.y⟩
def Free.lower (u : Free N) : Free 0 := ⟨u.toData.lower,u.f,u.hf⟩

abbrev WingsAt := (k : ℕ) → Rect k → Chart k

theorem front (p : InterchangeProgram) (cost : d.Covers (routeTime p) stepRoom) (s : WingsAt)
    (gen : Generated (context (Free.start (N:=0))) (k:=fun u => u.p.k) (fun u => s u.p.k u.f)) :
    ∃ n : ℕ, ∀ N ≥ n, Dock.gather.task (Free.start (N:=N))
      (fun u => routeBank (s u.p.k u.f) u.x) d.scan d.scratch := by
  obtain ⟨n,h⟩ := route (Free.start (N:=0)) p cost (fun u => s u.p.k u.f) gen
  exact ⟨n,fun N big => h (Free.lower (N:=N)) (fun u => big.trans u.big) (fun u => u.x)⟩

private theorem pairUp {I : Type} (v : I → Frame) (d : Budget) :
    BoundedTask (fun i => d.scan (v i).p) (fun i => d.scratch (v i).p)
      (fun i => .fork (send (packet v i)) (.fork (bank (v i).y) (bank (v i).a)))
      (fun i => .fork (.fork (send (packet v i)) (bank (v i).y)) (bank (v i).a)) := by
  have e : Easy (fun z : Tree × Tree × Tree => ((z.1,z.2.1),z.2.2)) := by fun_prop
  obtain ⟨M,hM⟩ := ready_bound
  let x i := (send (packet v i),bank (v i).y,bank (v i).a)
  have a : ∀ i, size (x i) ≤ (M+4)*(d.scratch (v i).p+1) := by
    intro i
    have h : size (send (packet v i)) ≤ M*(v i).p.volume := hM _ (v i).good _ (v i).legal
    have y : size (bank (v i).y) ≤ (v i).p.volume := (v i).p.words_le _
    have z : size (bank (v i).a) ≤ (v i).p.volume := (v i).p.words_le _
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ (d.scratch_le _)))
    simp only [x,size_prod,Nat.add_mul,Nat.mul_succ]; omega
  exact (easyWithin _ e x _ a).mono (fun _ => min_le_left ..) (fun _ => le_rfl)

theorem back (p : InterchangeProgram) (cost : d.Covers (routeTime p) stepRoom) (s : WingsAt)
    (gen : Generated (context (Free.stop (N:=0))) (k:=fun u => u.p.k) (fun u => s u.p.k u.f)) :
    ∃ n : ℕ, ∀ N ≥ n, Dock.scatter.task (Free.stop (N:=N))
      (fun u => routeBank (s u.p.k u.f) u.y + u.a) d.scan d.scratch := by
  obtain ⟨n,h⟩ := route (Free.stop (N:=0)) p cost (fun u => s u.p.k u.f) gen
  refine ⟨n,?_⟩
  intro N big
  have run := h (Free.lower (N:=N)) (fun u => big.trans u.big) (fun u => u.y)
  let y (u : Free N) := routeBank (P:=u.p) (s u.p.k u.f) u.y
  have add := (addTask (fun u : Free N => u.p) y (fun u => u.a)).mono
    (fun u => d.scan_le u.p) (fun u => d.scratch_le u.p)
  refine (pairUp (Free.stop (N:=N)) d).pipe (BoundedTask.pipe ?_ add)
  apply (run.left (fun u => bank u.a)).bound 1 2
  · intro u; simp only [Free.lower,Data.lower,Free.stop,Data.frame,one_mul]; exact le_rfl
  · intro u
    have ha : (bank u.a).count ≤ d.scratch u.p := (u.p.words_le _).trans (d.scratch_le _)
    simp only [Free.lower,Data.lower,Free.stop,Data.frame]; omega

#print axioms front
#print axioms back
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
