/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotGate

/-! Realization of the earlier symbolic bank charges by literal gate lists. -/
namespace AdaptiveTape.AstraPivot
open Gate
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 512
variable {p k n m : ℕ}

def Compiles (f : Addr p k n m → Addr p k n m) (z : ℕ) : Prop :=
  ∃ s : List (Gate p k n m), run s = f ∧ (trace s).length ≤ z

namespace Compiles
variable {f g : Addr p k n m → Addr p k n m} {x y : ℕ}

theorem idle : Compiles (id : Addr p k n m → _) 0 := ⟨[],rfl,le_rfl⟩

theorem one (a : Gate p k n m) : Compiles a.step a.calls.length := ⟨[a],rfl,by simp [trace]⟩

theorem weaken (h : Compiles f x) (e : x ≤ y) : Compiles f y := by
  obtain ⟨s,hs,z⟩ := h; exact ⟨s,hs,z.trans e⟩

theorem thenDo (h : Compiles f x) (k : Compiles g y) : Compiles (g ∘ f) (x+y) := by
  obtain ⟨s,rfl,z⟩ := h; obtain ⟨t,rfl,w⟩ := k
  exact ⟨s++t,funext (run_append s t),by simp [Nat.add_le_add z w]⟩

theorem backward {e : Equiv.Perm (Addr p k n m)} (h : Compiles ⇑e x) : Compiles ⇑e.symm x := by
  obtain ⟨s,he,z⟩ := h
  refine ⟨back s,?_,by simp [trace_back,z]⟩
  funext x; obtain ⟨x,rfl⟩ := e.surjective x
  rw [e.symm_apply_apply,← he,run_back]

def left (w : Reserve p k n → Reserve p k n) (x : Addr p k n m) : Addr p k n m := (w x.1,x.2)

def right (w : Reserve p k n → Reserve p k n) (x : Addr p k n m) : Addr p k n m :=
  (x.1,x.2.1,w x.2.2)

def twin (w : Twin (Axis p k) (ZMod n) → Twin (Axis p k) (ZMod n)) (x : Addr p k n m) : Addr p k n m :=
  ((w (x.1,x.2.2)).1,x.2.1,(w (x.1,x.2.2)).2)

theorem left_edit (a b : Axis p k) (c : ZMod n) (h : a ≠ b) :
    Compiles (m := m) (left (addSlot a b c)) 2 := by
  refine ⟨[.across b,.feed a b c,.across b],?_,le_rfl⟩
  funext u; refine Prod.ext ?_ (Prod.ext rfl ?_) <;> funext t <;> by_cases e : t = b <;>
    simp [run,step,addSlot,left,h,spike,e]

theorem right_edit (a b : Axis p k) (c : ZMod n) (h : a ≠ b) :
    Compiles (m := m) (right (addSlot a b c)) 2 := by
  refine ⟨[.across a,.feed a b c,.across a],?_,le_rfl⟩
  funext u; refine Prod.ext ?_ (Prod.ext rfl ?_) <;> funext t <;> by_cases e : t = a <;>
    simp [run,step,addSlot,right,h,spike,e]

theorem bank {w : Reserve p k n → Reserve p k n} (h : Bank w x) :
    Compiles (m := m) (left w) x ∧ Compiles (m := m) (right w) x := by
  induction h with
  | idle => exact ⟨idle,idle⟩
  | edit a b c h => exact ⟨left_edit _ _ _ h,right_edit _ _ _ h⟩
  | flip a => exact ⟨one (.signL a),one (.signR a)⟩
  | thenDo _ _ h k => exact ⟨h.1.thenDo k.1,h.2.thenDo k.2⟩
  | weaken _ h ih => exact ⟨ih.1.weaken h,ih.2.weaken h⟩

theorem banks {w : Twin (Axis p k) (ZMod n) → Twin (Axis p k) (ZMod n)} (h : Both w x) :
    Compiles (m := m) (twin w) x := by
  induction h with
  | idle => exact idle
  | left h => exact (bank h).1
  | right h => exact (bank h).2
  | across a => exact one (.across a)
  | thenDo _ _ h k => exact h.thenDo k
  | weaken _ h ih => exact ih.weaken h
end Compiles
end
#print axioms Compiles.banks
#print axioms Compiles.backward
end AdaptiveTape.AstraPivot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
