/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexChargePacket
import AdaptiveWalshFlexSeed
import AdaptiveWalshFlexChargeRun

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board.Charge
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space
open WalshGeneratedPhysical VisitSplice VisitSplice.Root.Flex Film MultiplierWorkDraft
open private p queries_eq from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1024
variable {N d : ℕ} {D : Budget}

def lower (u : Charge N) : Charge 0 :=
  ⟨⟨u.p,Nat.zero_le _,u.good,u.n,u.hn,u.saved,u.x,u.a,u.y⟩,u.i,u.hi,u.q⟩

abbrev Ports := (k : ℕ) → Fin (p k+1) → Chart k

def schedule := recipients (P:=fun u : Charge 0 => u.p) (u:=row) (environment stop) stopKeys

def inbound (c : Ports) (u : Charge N) := liftRows (pool u.row u.q.2) (routeBank (c u.p.k u.q.1) u.x)

def outbound (c : Ports) (u : Charge N) := mergeRows (addAt u.row u.q.1 u.q.2)
  (routeBank (c u.p.k u.q.1) (liftRows (broadcast u.q.2) u.y)) u.a

theorem gather (machine : InterchangeProgram) (hd : 3 ≤ d) (cost : D.Covers (MaxBill machine d) stepRoom)
    (c : Ports) (gen : Generated (context (start (N:=0))) (k:=fun u => u.p.k) (fun u => c u.p.k u.q.1)) :
    ∃ n : ℕ, ∀ N ≥ n, Dock.gather.task (start (N:=N)) (inbound c) D.scan D.scratch := by
  obtain ⟨n,run⟩ := collectRun (P:=fun u : Charge 0 => u.p) (s:=fun u => u.q.2) (u:=row)
    machine hd cost (environment start) shiftStart startKeys (fun u => c u.p.k u.q.1) gen
  refine ⟨n,fun N h => ?_⟩
  exact (seed (start (N:=N)) D (fun u => u.x)).pipe
    (run (lower (N:=N)) (fun u => h.trans u.big) (fun u => u.x))

theorem scatter (machine : InterchangeProgram) (hd : 3 ≤ d) (cost : D.Covers (MaxBill machine d) stepRoom)
    (c : Ports) (gen : Generated schedule.item (k:=fun z => z.1.p.k) (fun z _ => c z.1.p.k z.1.q.1 z.2)) :
    ∃ n : ℕ, ∀ N ≥ n, Dock.scatter.task (stop (N:=N)) (outbound c) D.scan D.scratch := by
  have short (u : Charge 0) : coeffWidth u.coeff ≤ W u.p.k^d :=
    coefficient_fits u.row (u.q.1.cast (queries_eq u.p.k)) u.q.2 hd
  obtain ⟨n,run⟩ := scatterRun (X:=Charge 0) (r:=context stop) (P:=fun u : Charge 0 => u.p) (s:=fun u => u.q.2) (u:=row)
    machine hd cost (environment stop) shiftStop schedule schedule.readTag coeff weight short
    (fun u => c u.p.k u.q.1) gen
  refine ⟨n,fun N h => ?_⟩
  have e : outbound (N:=N) c = fun u : Charge N => waves (p:=u.p) (Film.dispatch (k:=u.p.k) u.coeff (c u.p.k u.q.1) u.q.2)
      (Gather.destinations u.row) u.y u.a := funext fun u =>
    (dispatch_credits (P:=u.p) u.row u.q.1 u.q.2 (c u.p.k u.q.1) u.y u.a).symm
  rw [e]
  exact run (lower (N:=N)) (fun u => h.trans u.big) (fun u => u.y) (fun u => u.a)

#print axioms gather
#print axioms scatter
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board.Charge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
