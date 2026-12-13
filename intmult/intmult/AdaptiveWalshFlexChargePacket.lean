/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexFrame

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board.Charge
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space
open WalshGeneratedPhysical VisitSplice Film Tape
open private queries_eq from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 1024
variable {N : ℕ}

def row (u : Charge N) : Lookup.ChargedRow u.p.k := (chargedList u.p.k)[u.i]'u.hi

def coeff (u : Charge N) := Lookup.chargedWord u.row (u.q.1.cast (queries_eq u.p.k)) u.q.2

theorem pins {X : Type} (v : X → Frame) : (context v).Has (fun i => pin (v i).b) :=
  (packet_has v).ez (Easy.fst.compose (Easy.fst.compose Easy.snd))

theorem shiftStart : (context (start (N:=N))).Has (fun u => tally u.q.2.val) :=
  (pins start).ez (show Easy (fun z : Pin => z.2.2.2.2.1) by fun_prop)

theorem shiftStop : (context (stop (N:=N))).Has (fun u => tally u.q.2.val) :=
  (pins stop).ez (show Easy (fun z : Pin => z.2.2.2.2.1) by fun_prop)

theorem queryStart : (context (start (N:=N))).Has (fun u => tally u.q.1.val) :=
  (pins start).ez (show Easy (fun z : Pin => z.2.2.2.1) by fun_prop)

theorem queryStop : (context (stop (N:=N))).Has (fun u => tally u.q.1.val) :=
  (pins stop).ez (show Easy (fun z : Pin => z.2.2.2.1) by fun_prop)

theorem startKeys : (context (start (N:=N))).Has (fun u => (Gather.destinations u.row).map Gather.key) := by
  have eq : (fun u : Charge N => (Gather.destinations u.row).map Gather.key) =
      (fun u => (packet start u).2.1) := funext fun u => (Routes.charged u.n u.i u.hi u.q.1 u.q.2).1.symm
  rw [eq]
  exact (packet_has start).ez (Easy.snd.compose Easy.fst)

theorem stopKeys : (context (stop (N:=N))).Has (fun u => (Gather.destinations u.row).map Gather.key) := by
  have eq : (fun u : Charge N => (Gather.destinations u.row).map Gather.key) =
      (fun u => (packet stop u).2.1) := funext fun u => (Routes.charged u.n u.i u.hi u.q.1 u.q.2).2.symm
  rw [eq]
  exact (packet_has stop).ez (Easy.snd.compose Easy.fst)

theorem weight : (context (stop (N:=N))).Has coeff := by
  have eq : (coeff (N:=N)) = (fun u => (packet stop u).1.2.1.2) := by
    funext u
    exact congrArg Prod.snd (Lookup.collect u.n u.i u.hi u.q.1 u.q.2).symm
  rw [eq]
  exact (packet_has stop).ez (Easy.fst.compose (Easy.snd.compose (Easy.fst.compose Easy.snd)))

#print axioms startKeys
#print axioms stopKeys
#print axioms weight
#print axioms shiftStart
#print axioms shiftStop
#print axioms queryStart
#print axioms queryStop
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board.Charge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
