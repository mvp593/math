/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPoolIdeal
import AdaptiveWalshFlexPortNetwork

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.Computability.IntegerMultiplication
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape Film
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 390000
variable {P : Parent} (x : P.Bank) (i : Film.Index P.k) (q : Query P.k)

def inputBank := (Board.ports.operations P).gather i.val q.1.val q.2 x

def inputLane := selectedChart P (inputBank x i q) (scratchLabel P.k) q.2

def parts (v : View P) (z : AstraWeighted.Address P) := (Gather.destinations (rowAt i)).map fun w =>
  (Film.Port.enter P.k q.1 w).act (read x v.g v.t w q.2) z

theorem input_read (v : View P) (z : AstraWeighted.Address P) :
    inputLane x i q (v.g,z,v.t) = (parts x i q v z).sum := by
  change read (inputBank x i q) v.g v.t (scratchLabel P.k) q.2 z = _
  simp only [inputBank,Board.Network.operations,dif_pos i.isLt,dif_pos q.1.isLt,routeBank,liftRows,
    read_write,pool,and_self,ite_true,shuffle]
  rfl

theorem input_range {U D ε : ℝ} (a : Enclosed P U D ε) (hx : Quiet x U) (v : View P) :
    slice v (inputLane x i q) = pooled v x i q ∧
    ∀ z, ‖value P.k (inputLane x i q (v.g,z,v.t))‖ ≤ sumPeak P.k U := by
  have good (z : AstraWeighted.Address P) :
      Grid.focus (componentBits P.k) ((parts x i q v z).map Grid.aspect).sum ∧
      ‖value P.k (parts x i q v z).sum‖ ≤ sumPeak P.k U := by
    have len : (parts x i q v z).length ≤ (Gather.labels P.k).length := by
      rw [parts,List.length_map,Gather.destinations]; exact List.length_filter_le ..
    have b : (parts x i q v z).length * U ≤ sumPeak P.k U :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len) a.hu
    have h := sum_range (parts x i q v z) U (by
      intro u hu
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hu
      rw [act_norm]; exact hx v w q.2 _) (b.trans a.caps.gather)
    exact ⟨h.1,h.2.trans b⟩
  constructor
  · funext z
    rw [slice,input_read,component_sum _ _ (good z).1,parts,List.map_map,pooled]
    apply congrArg List.sum
    apply List.map_congr_left
    intro w _
    exact congrFun (component_act (Film.Port.enter P.k q.1 w) v.part (read x v.g v.t w q.2)) z
  · intro z; rw [input_read]; exact (good z).2

#print axioms input_range
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
