/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartWing
import AdaptiveNativeAstraPivotBoth

/-! A single physically executed early-left ↔ late-right conversion acts
on the Hamming reserve coordinates exactly by `AstraPivot.swapAt`. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing
open OAI.Computability.NearSquareRoot.Interchange
open NativeStrideGather Layout NativeFourier.Axis AstraPivot AstraPivot.Digits
noncomputable section
set_option maxHeartbeats 1000000
variable {cutoff parameter p k : ℕ} {j : StrideStage cutoff parameter}
    (ha : a j = hammingReserve p k)

abbrev Land (j : StrideStage cutoff parameter) (p k : ℕ) := Addr p k (2^f j) (m j)
abbrev Shelf (j : StrideStage cutoff parameter) (p k : ℕ) := AstraPivot.Reserve p k (2^f j)

def slot : AstraPivot.Axis p k ≃ Fin (a j) := (axisIndex p k).trans (finCongr ha.symm)

def cross (b : AstraPivot.Axis p k) := select (slot ha b)

def shape (ha : a j = hammingReserve p k) : Capacity p k (f j) (m j) (G j) (S j) = T j := by
  unfold Capacity; rw [← ha]; exact suffix j

def site (q : Fin (P j)) (z : Fin (T j)) : Col j :=
  Fin.cast (by unfold P T cells; ac_rfl) (cat q z)

def atLoc (q : Fin (P j)) (g : Fin (G j)) (s : Fin (S j)) (z : Land j p k) : Col j :=
  site q (AstraPivot.loc (shape ha) g s z)

def digits (u : Shelf j p k) : Fin (a j) → Fin (L j) :=
  fun i => (ZMod.finEquiv (2^f j)).symm (u ((slot ha).symm i))

private theorem pack_slot {A : ℕ} (h : A = hammingReserve p k) (w : ℕ) (u : AstraPivot.Reserve p k (2^w)) :
    (pack (2^w) A (fun i => (ZMod.finEquiv _).symm (u (((axisIndex p k).trans
      (finCongr h.symm)).symm i)))).val = (bankIndex p k w u).val := by
  subst A; rfl

private theorem pack_val_eq (u : Shelf j p k) :
    (pack (L j) _ (digits ha u)).val = (bankIndex p k (f j) u).val := pack_slot ha _ u

private theorem update (u : Shelf j p k) (b : AstraPivot.Axis p k) (d : ZMod (2^f j)) :
    digits ha (Function.update u b d) = Function.update (digits ha u) (slot ha b) ((ZMod.finEquiv _).symm d) := by
  funext i; obtain ⟨q,rfl⟩ := (slot ha).surjective i
  by_cases h : q = b <;> simp [digits,h]

abbrev Mains (j : StrideStage cutoff parameter) := Fin (m j) → AstraPivot.Pair (2^f j)

def spacer (g : Fin (G j)) (x : Mains j) : Fin (gap j) :=
  let d := (ZMod.finEquiv (2^f j)).symm
  cat (cat (pack _ _ (fun i => d (x i).1)) g) (pack _ _ (fun i => d (x i).2))

private theorem address (q : Fin (P j)) (g : Fin (G j)) (s : Fin (S j))
    (u v : Shelf j p k) (x : Mains j) :
    atLoc ha q g s (u,x,v) = pos (full j) q (spacer g x) s (digits ha u) (digits ha v) := by
  apply Fin.ext
  simp only [atLoc,site,Fin.val_cast,cat_val,AstraPivot.loc,pos,val,spacer,pack_val_eq]
  rw [← shape ha,ha]
  unfold Capacity count D gap L; ring

theorem action (h : slack j) (b : AstraPivot.Axis p k) (q : Fin (P j)) (g : Fin (G j))
    (s : Fin (S j)) (u v : Shelf j p k) (x : Mains j) :
    act h (cross ha b).1 (cross ha b).2 (atLoc ha q g s (u,x,v)) =
      atLoc ha q g s ((swapAt b (u,v)).1,x,(swapAt b (u,v)).2) := by
  unfold cross select; dsimp only
  rw [digit_eq,address,address]
  change (NativeFourier.Axis.band (full j)).Q (slot ha b) _ = _
  rw [swap_digit]
  simp only [swapAt,update,digits,Equiv.symm_apply_apply]

#print axioms shape
#print axioms atLoc
#print axioms action
end
end AdaptiveTape.NativeAstraChart.Slab.Wing
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
