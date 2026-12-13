/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexBoard
import AdaptiveWalshFlexChart

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space
open WalshGeneratedPhysical VisitSplice Film
noncomputable section
set_option maxHeartbeats 370000
variable {I : Type} (v : I → Frame)

def packet (i : I) := Routes.ready (v i).p (v i).b

theorem packet_dom : Dom (fun i => (v i).p.k) (fun i => size (packet v i)) := by
  obtain ⟨d,C,h⟩ := Routes.task
  have r : Lookup.reg.Has (fun u => Routes.ready u.parent u.b) := ⟨_,⟨d,C,fun _ => le_rfl⟩,h.forget⟩
  exact r.extent.map (fun i => ⟨(v i).p,(v i).good.width,(v i).good.high,(v i).b,(v i).legal⟩)

def context : Regime I := ⟨fun i => (v i).p.k,fun i => send (packet v i),packet_dom v⟩

theorem packet_has : (context v).Has (packet v) := Regime.self

theorem environment : Environment (context v) (fun i => (v i).p) := by
  refine ⟨fun _ => rfl,fun i => (v i).good,?_⟩
  exact (packet_has v).ez (Easy.fst.compose (Easy.fst.compose Easy.fst))

#print axioms environment
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
