/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeAmplitude
import AdaptiveWalshStrokeJobReply

namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitAxisProjection LevelRecursion
open AstraPredict AstraPredict.Pencil.Film
open private jobs_append from AdaptiveWalshAstraPredictOrder
noncomputable section
set_option maxHeartbeats 370000

def Job.Below (j : Job) (D : ℝ) := ∀ i, ‖value j.node.k (j.node.x i)‖ ≤ D

def Pending (D ε : ℝ) (qs : List Job) := ∀ j ∈ qs, j.Below D → j.LocalClose ε

def Cleared (D ε : ℝ) (qs : List Job) := ∀ j ∈ qs, j.Below D ∧ j.LocalClose ε

variable {D ε U L : ℝ} {qs rs : List Job}

theorem Pending.split (h : Pending D ε (qs ++ rs)) : Pending D ε qs ∧ Pending D ε rs :=
  ⟨fun j hj => h j (List.mem_append_left _ hj),fun j hj => h j (List.mem_append_right _ hj)⟩

theorem Cleared.append (a : Cleared D ε qs) (b : Cleared D ε rs) : Cleared D ε (qs ++ rs) :=
  fun j hj => (List.mem_append.mp hj).elim (a j) (b j)

theorem Cleared.close (a : Cleared D ε qs) : Job.Close ε qs := fun j hj => (a j hj).2

variable {p : Parent} (prog : p.Programs) (src : CoreSource) (r : Lane p.k) (x : p.Bank)

theorem below_chart (i : Fin (A p.k))
    (hx : ∀ c, ‖value p.k (selectedChart p x r.1 r.2 c)‖ ≤ D) :
    (p.job prog (src,i,role r.1 r.2) x).Below D := by
  intro n
  let c := (visitChart p.hl i).symm n
  have hj := visitChart_read p.hl p.hd i c.1 c.2.2 r.1 r.2 c.2.1
  rw [show visitChart p.hl i (c.1,c.2.1,c.2.2) = n from Equiv.apply_symm_apply _ _] at hj
  have h := hx c
  unfold selectedChart at h
  rw [← hj] at h
  exact h

theorem clear_block (axes : List (Fin (A p.k))) (hu : 0 ≤ U) (he : 0 ≤ ε)
    (hl : (axes.length:ℝ) ≤ L) (cap : amplitude p U L ε ≤ D)
    (hx : ∀ c, ‖value p.k (selectedChart p x r.1 r.2 c)‖ ≤ U)
    (h : Pending D ε (p.jobs prog (block (P := p) src axes r) x)) :
    Cleared D ε (p.jobs prog (block (P := p) src axes r) x) := by
  induction axes using List.reverseRecOn with
  | nil => simp [Cleared,block,Parent.jobs]
  | append_singleton a i ih =>
    have ha : (a.length:ℝ) ≤ L := le_trans (Nat.cast_le.mpr (by simp)) hl
    rw [block,List.map_append,jobs_append,List.map_cons,List.map_nil,Parent.jobs,Parent.jobs] at h ⊢
    have pre := ih ha h.split.1
    apply pre.append
    intro j hj
    obtain rfl := List.mem_singleton.mp hj
    suffices below : (p.job prog (src,i,role r.1 r.2) ((block (P := p) src a r).foldl (p.advance prog) x)).Below D from
      ⟨below,h.split.2 _ List.mem_cons_self below⟩
    apply below_chart
    have hs : selectedChart p ((block (P := p) src a r).foldl (p.advance prog) x) r.1 r.2 =
        AstraPredict.Pencil.Film.advance prog src a r (selectedChart p x r.1 r.2) := by
      apply foldl_selectedChart prog (vs := block (P := p) src a r) _ x
      intro j hj; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj; rfl
    rw [hs]
    rintro ⟨g,z,t⟩
    exact (advance_range ⟨g,t,false,r.1,r.2⟩ prog src r a _ hu he ha
      (block_replies prog src r x a pre.close) (fun _ => hx _) z).trans cap

#print axioms clear_block
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
