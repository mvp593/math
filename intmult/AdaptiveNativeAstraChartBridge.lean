/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartBulk

/-! Label-local and packet-global ordinals are *different*. This identifies
where a value read back by a pivot callback lives in the physical ordinal,
and proves the induced permutation, rather than merely comparing lengths. -/
namespace AdaptiveTape.NativeAstraChart.Slab
open OAI.Computability.IntegerMultiplication Strip Strip.Dims Adic
open OAI.Computability.NearSquareRoot InterchangeROMBinary
open NativeStrideGather NativeLabelWire Layout
noncomputable section
set_option maxHeartbeats 950000

private theorem grouped {P L G S C M P' G' S' : ℕ} (h : count P L G S = M)
    (h' : count P' L G' S' = C*M) (hp : P' = C*P) (hg : G' = G) (hs : S' = S)
    (c : Fin C) (i : Fin M) :
    exchange h' (finProdFinEquiv (c,i)) = finProdFinEquiv (c,exchange h i) := by
  subst P' G' S'
  have at_rank (p : Fin P) (l : Fin L) (g : Fin G) (r : Fin L) (s : Fin S) :
      finProdFinEquiv (c,Fin.cast h (rank (p,l,g,r,s))) =
      Fin.cast h' (rank (finProdFinEquiv (c,p),l,g,r,s)) := by
    apply Fin.ext
    simp only [finProdFinEquiv,Equiv.coe_fn_mk,Fin.val_cast,rank_val]
    subst M; unfold count; ring
  obtain ⟨⟨p,l,g,r,s⟩,rfl⟩ := (rank.trans (finCongr h)).surjective i
  change exchange h' (finProdFinEquiv (c,Fin.cast h (rank (p,l,g,r,s)))) =
    finProdFinEquiv (c,exchange h (Fin.cast h (rank (p,l,g,r,s))))
  rw [exchange_rank,at_rank,at_rank,exchange_rank]

variable {cutoff parameter : ℕ} {j : StrideStage cutoff parameter}

theorem by_label (h : slack j) (u v : Loc j) (c : Fin (cols j)) (i : Fin (cells j)) :
    (cross j u v).perm (finProdFinEquiv (c,i)) = finProdFinEquiv (c,(panel h u v).perm i) := by
  have ht := small_le h
  have hn : frag j ≤ (src j).n := j.1.fragmentFits
  have hs (w : Loc j) : (src j).n - (start j w + f j) = (thin j).n - (left j w + f j) := by
    change _ = ((src j).n - moved j) - _
    unfold start left moved; omega
  refine grouped (extent h u v) (Layout.extent j u v) ?_ ?_ ?_ c i
  · unfold before pref; ac_rfl
  · rw [hs u]; simp only [room_cat,room_field]
    have hv : 2^start j v = 2^moved j * 2^left j v := by
      rw [← pow_add]; congr 1; unfold start moved left; omega
    rw [hv]
    change _ = _ * (room ((src j).G ++ field 2 (moved j)) * _)
    rw [room_cat,room_field]; ac_rfl
  · rw [hs v]; rfl

variable (j)

/-- Coerce a label-row bit ordinal to its unique global padded ordinal. -/
def global (c : Fin (cols j)) (i : Fin (cells j * (src j).w)) : Fin (bits (strideLabels j)).length :=
  Fin.cast ((length j).trans (Nat.mul_assoc (cols j) (cells j) (src j).w)).symm (finProdFinEquiv (c,i))

theorem global_val (c : Fin (cols j)) (i : Fin (cells j * (src j).w)) :
    (global j c i).val = c.val * (cells j * (src j).w) + i.val := by
  simp [global,finProdFinEquiv]; ring

theorem global_row (c : Fin (cols j)) (i : Fin (cells j)) (b : Fin (src j).w) :
    global j c (finProdFinEquiv (i,b)) = Fin.cast (length j).symm
      (finProdFinEquiv (finProdFinEquiv (c,i),b)) := by
  apply Fin.ext; rw [global_val]; simp [finProdFinEquiv]; ring

variable {j}

def act (h : slack j) (u v : Loc j) : Equiv.Perm (Fin (cells j * (src j).w)) :=
  extendPerm (panel h u v).perm (src j).w

/-- Action on the physical query `k+1` restricts to each label with exactly
this local callback. The equality holds on padded and arbitrary live bits. -/
theorem Q_global (h : slack j) (k : Fin (m j)) (c : Fin (cols j)) (i : Fin (cells j * (src j).w)) :
    Q j k (global j c i) = global j c (act h (main j k) (main j k) i) := by
  obtain ⟨⟨z,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  let u := main j k
  have hh : act h u u (finProdFinEquiv (z,b)) = finProdFinEquiv ((panel h u u).perm z,b) :=
    extendPerm_at _ _ _
  change _ = global j c (act h u u _)
  let t : Fin (cells j) := (panel h u u).perm z
  refine (congrArg (Q j k) (global_row j c z b)).trans ?_
  refine Eq.trans ?_ (((congrArg (global j c) hh).trans (global_row j c t b)).symm)
  let e : Fin (bits (strideLabels j)).length ≃ Fin ((cols j * cells j) * (src j).w) := finCongr (length j)
  let a : Equiv.Perm (Fin ((cols j * cells j) * (src j).w)) := extendPerm (cross j u u).perm (src j).w
  have he : a (finProdFinEquiv (finProdFinEquiv (c,z),b)) =
      finProdFinEquiv (finProdFinEquiv (c,t),b) := by
    exact (extendPerm_at (cross j u u).perm (finProdFinEquiv (c,z)) b).trans
      (congrArg (fun w => finProdFinEquiv (w,b)) (by_label h u u c z))
  change e.symm (a (e (e.symm (finProdFinEquiv (finProdFinEquiv (c,z),b))))) = _
  exact congrArg e.symm ((congrArg a (e.apply_symm_apply _)).trans he)

#print axioms by_label
#print axioms global_val
#print axioms Q_global
end
end AdaptiveTape.NativeAstraChart.Slab
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
