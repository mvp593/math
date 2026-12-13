/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeComplexAxis

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection LevelRecursion Matrix
open AstraPredict AstraPredict.Pencil AstraPredict.Pencil.Film
open private complexPlan_seq from AdaptiveWalshFreeSourceFactor
open private oneRow_identity from OAI.Computability.NearSquareRoot.KernelPassAxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
variable {p : Parent}

def product (l : List (Fin (A p.k))) (u : Row p) : Row p := WithLp.toLp 2 (spine l u)

theorem product_nil (u : Row p) : product [] u = u := by
  have hi : complexPlan (H p.k p.s) (identity (A := A p.k)) = 1 := by
    unfold complexPlan
    rw [oneRow_identity]
    ext z v; by_cases h : z = v <;> simp [Matrix.one_apply,h]
  change WithLp.toLp 2 (complexPlan _ identity *ᵥ u.ofLp) = u
  rw [hi,one_mulVec]

theorem product_push (l : List (Fin (A p.k))) (i : Fin (A p.k)) (u : Row p) :
    product (l ++ [i]) u = axis i (product l u) := by
  unfold product spine
  rw [List.reverse_append]
  change WithLp.toLp 2 (complexPlan _ (.seq (.child i) (fullConversion l.reverse)) *ᵥ u.ofLp) = _
  rw [complexPlan_seq,← Matrix.mulVec_mulVec]; rfl

theorem complex_chain (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff)
    (prog : p.Programs) (src : CoreSource) (r : Lane p.k) (x : ChartBank p)
    (l : List (Fin (A p.k))) {ε : ℝ} (h : Replies prog x src r l ε) (u : Row p) :
    ‖row g t (advance prog src l r x) - product l u‖ ≤ l.length * ε + ‖row g t x - u‖ := by
  induction l using List.reverseRecOn with
  | nil => simp [product_nil,Film.advance,block]
  | append_singleton a i ih =>
    have before : Replies prog x src r a ε := by
      intro b j c e
      exact h b j (c ++ [i]) (by rw [e]; simp)
    have last := complex_reply g t prog _ _ (h a i [] rfl)
    have step : advance prog src (a ++ [i]) r x =
        chartStep p prog (src,i,role r.1 r.2) (advance prog src a r x) := by
      simp only [Film.advance,block,List.map_append,List.map_singleton,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [step,product_push,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm (_ * ε) ε,add_assoc]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add last ?_)
    rw [axis_dist]; exact ih before

#print axioms complex_chain
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
