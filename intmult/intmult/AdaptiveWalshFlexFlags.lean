/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexGlobal
import AdaptiveWalshAstraPredictRepeat

/-! The physical label mask is a periodic strip. No physical address counter
is needed, and no list of full-width masks is stored with the program. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip Carry Staff
open OAI.Computability.NearSquareRoot PhysicalWalshNode
open WalshGeneratedPhysical VisitSplice AstraWeighted Expand
open private idx regroup from AdaptiveWalshVisitBank
noncomputable section
set_option maxHeartbeats 460000

variable (P : Parent)
abbrev blocks := groups (W P.k) P.s
abbrev breadth := walshShiftCount P.k * cells P

theorem shapeFlags : extent P = blocks P * (labelWidth P.k * breadth P) := by
  rw [← dimensions]; simp only [slabs,blocks,breadth,Nat.mul_assoc]

theorem breadth_pos : 0 < breadth P := by
  have s : 0 < walshShiftCount P.k := by unfold walshShiftCount; positivity
  exact Nat.mul_pos s (Nat.mul_pos (Nat.two_pow_pos _) P.s.suff_pos)

def indicators (q : Gate P.k) := List.ofFn (fun j : Fin (labelWidth P.k) =>
  decide (j = label P.k q.1 ∧ q.2.1 ≠ q.2.2))

private theorem at_label (q : Gate P.k) (g : Fin (blocks P)) (v : Fin (labelWidth P.k)) (c : Fin (breadth P)) :
    enabled P q (idx (shapeFlags P) g (idx rfl v c)) = decide (v = label P.k q.1 ∧ q.2.1 ≠ q.2.2) := by
  obtain ⟨⟨b,t⟩,rfl⟩ := (finProdFinEquiv (m:=walshShiftCount P.k) (n:=cells P)).surjective c
  obtain ⟨l,rfl⟩ := (label P.k).surjective v
  obtain ⟨z,rfl⟩ := (cell P.k P.s P.hl).surjective t
  have pos : idx (shapeFlags P) g (idx rfl (label P.k l) (finProdFinEquiv (b,cell P.k P.s P.hl z))) =
      physical P (b,placeRank P ((g,l),z)) := by
    apply Fin.ext
    change g.val * (labelWidth P.k * breadth P) + ((label P.k l).val * breadth P +
      ((cell P.k P.s P.hl z).val + cells P * b.val)) =
      (physical P (b,finProdFinEquiv (finProdFinEquiv (g,label P.k l),cell P.k P.s P.hl z))).val
    rw [physical_val]
    change _ = (((label P.k l).val + labelWidth P.k * g.val) * walshShiftCount P.k + b.val) * cells P + _
    unfold breadth; ring
  rw [pos]
  simp only [enabled,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]

theorem flags_eq (q : Gate P.k) : flags P q = ringStrip (blocks P) (stretch (breadth P) (indicators P q)).flatten := by
  rw [flags,← regroup (shapeFlags P)]
  have e (g : Fin (blocks P)) : (List.ofFn fun j => enabled P q (idx (shapeFlags P) g j)) =
      (stretch (breadth P) (indicators P q)).flatten := by
    rw [← regroup (show labelWidth P.k * breadth P = labelWidth P.k * breadth P from rfl)]
    simp only [at_label,List.map_const',List.length_finRange,indicators,stretch,List.ofFn_eq_map,List.map_map]; rfl
  simp only [e,List.map_const',List.length_finRange,ringStrip]

variable {X : Type} {r : Regime X}

theorem flags_mint (p : X → Parent) (q : (i : X) → Gate (p i).k)
    (g : Figure r (fun i => blocks (p i))) (n : Figure r (fun i => breadth (p i)))
    (t : r.Has (fun i => indicators (p i) (q i))) : PhysicalWalsh.Mint r (fun i => flags (p i) (q i)) := by
  have len i : 0 < (indicators (p i) (q i)).length := by
    rw [indicators,List.length_ofFn]; unfold labelWidth; positivity
  have a := stretch_mint n (fun i => breadth_pos (p i)) t len
  have eq i : (stretch (breadth (p i)) (indicators (p i) (q i))).flatten.length =
      (indicators (p i) (q i)).length * breadth (p i) := by
    simp [stretch,List.length_flatten,List.map_const',Function.comp_def]
  have b := Expand.flatten a (fun i => by
    rw [eq]; simp only [stretch,List.length_map]; exact Nat.le_mul_of_pos_right _ (breadth_pos _))
  simp only [flags_eq]
  exact ring_mint g (fun i => show 1 ≤ blocks (p i) from le_max_left ..) b (fun i => by rw [eq]; exact Nat.mul_pos (len i) (breadth_pos _))

#print axioms flags_mint
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
