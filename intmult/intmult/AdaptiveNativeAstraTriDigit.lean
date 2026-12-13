/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotPosition
import AdaptiveNativeAstraPivotGate

/-! Split an actual packed Hamming reserve at any physical digit. The
same preceding and following coordinates work for every replacement. -/
namespace AdaptiveTape.NativeSite.AstraTri
open OAI.Computability.NearSquareRoot.Interchange
open AstraPivot AstraPivot.Digits NativeFourier.Axis
noncomputable section
variable {n m p k f : ℕ}

theorem split (i : Fin m) (x : Fin m → Fin n) :
    ∃ u : Fin (n^i.val), ∃ v : Fin (n^(m-1-i.val)), ∀ z : Fin n,
    (pack n m (Function.update x i z)).val = (u.val*n+z.val)*n^(m-1-i.val)+v.val := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨⟨0,by simp⟩, Fin.cast (by simp) (pack n m (x ∘ Fin.succ)),fun z => ?_⟩
      simp only [pack_val,Function.update_self,update_head,Fin.val_zero]
      simp
    | succ i =>
      obtain ⟨u,v,h⟩ := ih i (x ∘ Fin.succ)
      refine ⟨Fin.cast (pow_succ' n i.val).symm (cat (x 0) u),Fin.cast (by
        rw [Fin.val_succ]; congr 1; omega) v, fun z => ?_⟩
      rw [pack_val,Function.update_of_ne (Fin.succ_ne_zero i).symm,update_tail,h]
      simp only [Fin.val_cast,cat_val,Fin.val_succ,show m+1-1-(i.val+1)=m-1-i.val by omega]
      have hp : n^m = n^i.val*n*n^(m-1-i.val) := by
        rw [← pow_succ,← pow_add,show i.val+1+(m-1-i.val)=m by omega]
      rw [hp]; ring

abbrev front (a : AstraPivot.Axis p k) (f : ℕ) := (2^f)^(axisIndex p k a).val
abbrev rest (a : AstraPivot.Axis p k) (f : ℕ) := (2^f)^(hammingReserve p k-1-(axisIndex p k a).val)

theorem width (a : AstraPivot.Axis p k) (f : ℕ) :
    front a f * 2^f * rest a f = (2^f)^hammingReserve p k := by
  unfold front rest; rw [← pow_succ,← pow_add]; congr 1; have := (axisIndex p k a).isLt; omega

private theorem digitVal [NeZero n] (x : ZMod n) : ((ZMod.finEquiv n).symm x).val = x.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

theorem splitBank (a : AstraPivot.Axis p k) (x : Reserve p k (2^f)) :
    ∃ u : Fin (front a f), ∃ v : Fin (rest a f), ∀ z : ZMod (2^f),
    (bankIndex p k f (Function.update x a z)).val = (u.val*2^f+z.val)*rest a f+v.val := by
  let d := (ZMod.finEquiv (2^f)).symm
  let y := fun i => d (x ((axisIndex p k).symm i))
  obtain ⟨u,v,h⟩ := split (axisIndex p k a) y
  refine ⟨u,v,fun z => ?_⟩
  have hh : (fun i => d ((Function.update x a z) ((axisIndex p k).symm i))) =
      Function.update y (axisIndex p k a) (d z) := by
    funext i; obtain ⟨b,rfl⟩ := (axisIndex p k).surjective i
    by_cases e : b = a <;> simp [y,e]
  change (pack _ _ (fun i => d ((Function.update x a z) ((axisIndex p k).symm i)))).val = _
  rw [hh,h,show (d z).val = z.val from digitVal _]

theorem neg_eq (a : AstraPivot.Axis p k) (x : Reserve p k n) :
    negateSlot a x = Function.update x a (-x a) := by
  funext b; by_cases e : b = a <;> simp [negateSlot,spike,e]; ring

#print axioms splitBank
#print axioms neg_eq
end
end AdaptiveTape.NativeSite.AstraTri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
