/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeReply

namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitAxisProjection LevelRecursion
open AstraPredict AstraPredict.Pencil.Film
open private jobs_append from AdaptiveWalshAstraPredictOrder
noncomputable section
set_option maxHeartbeats 390000

def Node.Close (n : Node) (ε : ℝ) := ∃ y : ℕ → ℂ,
  (∀ i : Fin (count (A n.k) n.s), y i.val = value n.k (n.x i)) ∧
  ‖recordArray n.y - WithLp.toLp 2 (fun i => FlatWalshNode.idealRow (A n.k) n.s y i.val)‖ ≤ ε

def Job.LocalClose (j : Job) (ε : ℝ) := ∃ y : ℕ → ℂ,
  (∀ i : Fin j.p.N, y i.val = value j.p.k (j.node.x i)) ∧
  SliceBound (Addr (A j.p.k) (H j.p.k j.p.s)) (recordArray j.node.y - WithLp.toLp 2
    (fun i => FlatWalshNode.idealRow (A j.p.k) j.shape y i.val)) ε

def Job.Close (ε : ℝ) (qs : List Job) := ∀ j ∈ qs, j.LocalClose ε

theorem Job.Close.of_nodes {ε : ℝ} {qs : List Job} (h : ∀ j ∈ qs, j.node.Close ε) : Job.Close ε qs := by
  intro j hj
  obtain ⟨y,hy,err⟩ := h j hj
  exact ⟨y,hy,SliceBound.of_norm _ err⟩

variable {p : Parent} (prog : p.Programs) (src : CoreSource) (r : Lane p.k) (x : p.Bank) {ε : ℝ}

theorem reply_of_job (i : Fin (A p.k))
    (h : (p.job prog (src,i,role r.1 r.2) x).LocalClose ε) :
    Reply prog (src,i,role r.1 r.2) (selectedChart p x r.1 r.2) ε := by
  let j : CoreVisit p.k := (src,i,role r.1 r.2)
  have hin : childInput j (selectedChart p x r.1 r.2) = x ∘ (p.site j).emb := by
    funext n
    let c := (visitChart p.hl i).symm n
    have hj := visitChart_read p.hl p.hd i c.1 c.2.2 r.1 r.2 c.2.1
    rw [show visitChart p.hl i (c.1,c.2.1,c.2.2) = n from Equiv.apply_symm_apply _ _] at hj
    exact congrArg x hj.symm
  change Reply prog j (selectedChart p x r.1 r.2) ε
  unfold Reply childOutput
  rw [hin]
  exact h

theorem block_replies (axes : List (Fin (A p.k)))
    (h : Job.Close ε (p.jobs prog (block (P := p) src axes r) x)) :
    Replies prog (selectedChart p x r.1 r.2) src r axes ε := by
  intro a i b e
  let pre := block (P := p) src a r
  have hs : selectedChart p (pre.foldl (p.advance prog) x) r.1 r.2 =
      AstraPredict.Pencil.Film.advance prog src a r (selectedChart p x r.1 r.2) := by
    apply foldl_selectedChart prog (vs := pre) _ x
    intro j hj
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
    rfl
  rw [← hs]
  apply reply_of_job
  apply h
  rw [e,block,List.map_append,jobs_append,List.map_cons,Parent.jobs]
  exact List.mem_append_right _ List.mem_cons_self

#print axioms Job.Close.of_nodes
#print axioms block_replies
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
