/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierTile
import AdaptiveNativeRouteOrder
import AdaptiveNativeAstraFourierStretch

namespace AdaptiveTape.NativeFourier.Triangle
open NativeAstraChart
noncomputable section
set_option maxHeartbeats 750000
variable {P L G S M : ℕ}

def flags (Q : Fin M → Fin M) (z : Fin M) : Flag := (decide (z < Q z),decide (Q z < z))

theorem at_rank (h : count P L G S = M) (p : Fin P) (l : Fin L) (g : Fin G)
    (r : Fin L) (s : Fin S) : flags (exchange h) (Axis.atRow h p l g r s) = cmp l r := by
  unfold flags cmp
  refine Prod.ext (decide_eq_decide.mpr ?_) (decide_eq_decide.mpr (Axis.sign h p l g r s))
  simpa only [Axis.swap] using Axis.sign h p r g l s

theorem board_flags (h : count P L G S = M) :
    board P L G S = List.ofFn (flags (exchange h)) := by
  subst M
  rw [board,tile_eq,← List.ofFn_const]
  simp only [Route.flatten_ofFn_pair]
  apply List.ofFn_inj.mpr
  funext z
  obtain ⟨p,l,g,r,s,rfl⟩ := Axis.atRow_surj (rfl : count P L G S = _) z
  rw [at_rank]
  change let t := finProdFinEquiv (p,finProdFinEquiv (l,finProdFinEquiv (g,finProdFinEquiv (r,s))))
         cmp (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).1
           (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).2).2).1 = _
  simp only [Equiv.symm_apply_apply]

theorem board_copies {D : ℕ} (h : count P L G S = M) :
    board (D*P) L G S = List.ofFn (fun z : Fin (D*M) =>
      flags (exchange h) (finProdFinEquiv.symm z).2) := by
  rw [← Route.flatten_ofFn_pair (fun _ : Fin D => flags (exchange h)),← board_flags h,List.ofFn_const]
  unfold board
  induction D with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ,List.flatten_cons,← ih,Nat.succ_mul,Nat.add_comm,List.replicate_add,List.flatten_append]

#print axioms board_copies
end
end AdaptiveTape.NativeFourier.Triangle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
