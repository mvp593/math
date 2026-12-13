/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedAccuracy
import AdaptiveWalshPlanRealizesProd
import AdaptiveWalshPieceBaseNorm
import AdaptiveWalshVisitRootRun

/-! Discharge the child contract on actual physical leaves. In particular
the fibers are strided by suff, not consecutive blocks of four, and the
program itself is independent of the bank value at which it will run. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion
open VisitSplice VisitStrideIndex VisitBase VisitSplice.Root
open private terminalProg from AdaptiveWalshFreeLiveTransforms
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {p : Parent} {a k : ℕ} {s : Shape}

def leaf (a k : ℕ) (s : Shape) (hz : s.level = 0) : WalshTrajectorySegment (count a s) :=
  terminalSegGeneral (stridedEquiv a s hz).toEmbedding (fun _ => (0 : Record k))

theorem leaf_finish (hz : s.level = 0) (x : Fin (count a s) → Record k) :
    walshArrayRecords (leaf a k s hz).2 x (leaf a k s hz).1 =
      finished (stridedEquiv a s hz) x := by rfl

theorem leaf_op (hz : s.level = 0) : op (leaf a k s hz) =
    (terminalLane (I := Unit) (precision := k) (stridedEquiv a s hz).toEmbedding
      (fun _ _ => 0)).action () := by rw [Pass.action]; rfl

theorem leaf_certified (a k : ℕ) (s : Shape) (hz : s.level = 0) :
    Certified (leaf a k s hz) 2 3 0 := by
  let e := (stridedEquiv a s hz).toEmbedding
  let x : Fin (count a s) → Record k := fun _ => 0
  refine ⟨terminalSegGeneral_valid e x, ?_, ?_⟩
  · have hs : leaf a k s hz =
        ⟨3,walshLanePlan e ((terminalProg (fun _ : Unit => x ∘ e)).segment ()).2⟩ := rfl
    rw [hs]
    refine ⟨le_rfl, fun t ht => ?_⟩
    have h := walshArrayOperator_lanePlan_opNorm_le e _ t (by norm_num : (1:ℝ) ≤ 4)
      (terminalProg_stage_opNorm_le (x ∘ e) t ht)
    simpa only [Nat.zero_add,show (2:ℝ)^2=4 by norm_num] using h
  · rw [leaf_op]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z; rw [one_mul]
    exact (terminalSegGeneral_isometry e x z).le

theorem leaf_action (a k : ℕ) (s : Shape) (hz : s.level = 0)
    (v : EuclideanSpace ℂ (Fin (count a s))) (y : ℕ → ℂ)
    (hy : ∀ j : Fin (count a s), y j.val = v j) (j : Fin (count a s)) :
    op (leaf a k s hz) v j = FlatWalshNode.idealRow a s y j.val := by
  obtain ⟨i,rfl⟩ := (stridedEquiv a s hz).surjective j
  obtain ⟨⟨g,b⟩,rfl⟩ := (terminalCells (s.pref*s.suff)).surjective i
  obtain ⟨⟨q,r⟩,rfl⟩ := (finProdFinEquiv (m := s.pref) (n := s.suff)).surjective g
  rw [leaf_op,stridedEquiv_terminalCells_val, Nat.mul_comm q.val 4]
  have he := PlanRealizesProd.idealRowEE_zero_chart (A := a) s hz y q.val r.val b r.isLt
  refine Eq.trans (terminalSegGeneral_action (stridedEquiv a s hz).toEmbedding
    (fun _ => (0 : Record k)) v (finProdFinEquiv (q,r)) b) (Eq.trans ?_ he.symm)
  apply Finset.sum_congr rfl
  intro i _
  rw [← hy,Equiv.toEmbedding_apply,stridedEquiv_terminalCells_val,Nat.mul_comm q.val 4]

theorem child_zero (hl : p.s.level = 1) (v : CoreVisit p.k) : (visitShape p.s v).level = 0 := by
  rw [VisitDescent.visitShape_level,hl]

def leaves (hl : p.s.level = 1) : p.Plans :=
  fun v => leaf (A p.k) p.k (visitShape p.s v) (child_zero hl v)

theorem leaves_children (hl : p.s.level = 1) (src : CoreSource) :
    Children (leaves hl) src 2 3 0 := by
  refine ⟨fun v _ => leaf_certified _ _ _ (child_zero hl v), ?_⟩
  intro v _ x y hy j
  exact leaf_action _ _ _ (child_zero hl v) x y hy j

theorem leaves_endpoint (hl : p.s.level = 1) {vs : List (CoreVisit p.k)} {x : p.Bank}
    {j : Job} (hj : j ∈ p.jobs (p.actions (leaves hl)) vs x) : ∀ hz : j.node.s.level = 0,
      j.node.y = finished (stridedEquiv (A j.node.k) j.node.s hz) j.node.x := by
  obtain ⟨_,v,_,_,rfl,_⟩ := p.mem_jobs_decomp hj
  intro hz
  exact leaf_finish (a := A p.k) (s := visitShape p.s v) hz _

#print axioms leaf_finish
#print axioms leaf_certified
#print axioms leaf_action
#print axioms leaves_children
#print axioms leaves_endpoint
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
