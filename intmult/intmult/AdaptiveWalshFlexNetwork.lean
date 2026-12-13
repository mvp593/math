/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCrossDock
import AdaptiveWalshFlexChargeDock

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space
open WalshGeneratedPhysical VisitSplice VisitSplice.Root.Flex Film MultiplierWorkDraft
open private p from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1024

/-- Only signed column charts vary between implementations. Coefficients,
accumulation order, lane sets and the child ledger are fixed. -/
structure Network where
  enter : Charge.Ports
  leave : Charge.Ports
  first : WingsAt
  bridge : Free.Bridges
  last : WingsAt

namespace Network
variable (a : Network)

def operations (P : Parent) : Ops P where
  gather i j s x := if hi : i < chargedRectCount P.k then if hj : j < p P.k+1 then
    liftRows (pool ((chargedList P.k)[i]'hi) s) (routeBank (a.enter P.k ⟨j,hj⟩) x) else 0 else 0
  scatter i j s x y := if hi : i < chargedRectCount P.k then if hj : j < p P.k+1 then
    mergeRows (addAt ((chargedList P.k)[i]'hi) ⟨j,hj⟩ s)
      (routeBank (a.leave P.k ⟨j,hj⟩) (liftRows (broadcast s) x)) y else 0 else 0
  front u x := routeBank (a.first P.k u) x
  middle u x := Cross.mix (u:=P) u (a.bridge P.k u) x
  back u x y := routeBank (a.last P.k u) x + y

structure Ready : Prop where
  enter : Generated (context (Charge.start (N:=0))) (k:=fun u => u.p.k) (fun u => a.enter u.p.k u.q.1)
  leave : Generated Charge.schedule.item (k:=fun z => z.1.p.k) (fun z _ => a.leave z.1.p.k z.1.q.1 z.2)
  first : Generated (context (Free.start (N:=0))) (k:=fun u => u.p.k) (fun u => a.first u.p.k u.f)
  bridge : Generated Free.schedule.item (k:=fun z => z.1.p.k) (fun z _ => a.bridge z.1.p.k z.1.f z.2)
  last : Generated (context (Free.stop (N:=0))) (k:=fun u => u.p.k) (fun u => a.last u.p.k u.f)

theorem kernels (machine : InterchangeProgram) {D : Budget}
    (simple : D.Covers (routeTime machine) stepRoom) (many : D.Covers (MaxBill machine 4) stepRoom)
    (ok : a.Ready) : ∃ N, Kernels N a.operations D.scan D.scratch := by
  obtain ⟨i,ga⟩ := Charge.gather machine (by decide : 3 ≤ 4) many a.enter ok.enter
  obtain ⟨j,sc⟩ := Charge.scatter machine (by decide : 3 ≤ 4) many a.leave ok.leave
  obtain ⟨l,fr⟩ := front machine simple a.first ok.first
  obtain ⟨m,mi⟩ := Free.middle machine le_rfl many a.bridge ok.bridge
  obtain ⟨n,ba⟩ := back machine simple a.last ok.last
  let N := i+j+l+m+n
  refine ⟨N,?_,?_,fr N (by unfold N; omega),mi N (by unfold N; omega),ba N (by unfold N; omega)⟩
  · have e (u : Charge N) : (a.operations u.p).gather u.i u.q.1.val u.q.2 u.x = Charge.inbound a.enter u := by
      simp only [operations,dif_pos u.hi,dif_pos u.q.1.isLt]; rfl
    simp only [e]
    exact ga N (by unfold N; omega)
  · have e (u : Charge N) : (a.operations u.p).scatter u.i u.q.1.val u.q.2 u.y u.a = Charge.outbound a.leave u := by
      simp only [operations,dif_pos u.hi,dif_pos u.q.1.isLt]; rfl
    simp only [e]
    exact sc N (by unfold N; omega)

#print axioms kernels
end Network
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
