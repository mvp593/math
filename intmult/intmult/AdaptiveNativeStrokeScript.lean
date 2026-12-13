/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFan
import AdaptiveNativeAstraPivotEmit

/-! A gate script with a bound on *all* instructions as well as on paid calls.
The enumeration of the reserve is by physical tape ordinal. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeScript
open AstraPivot
noncomputable section
variable {p k n m : ℕ}

abbrev width (p k : ℕ) := Fintype.card (Axis p k)

def axes (p k : ℕ) := List.ofFn (axisIndex p k).symm

theorem unique (p k : ℕ) : (axes p k).Nodup :=
  List.nodup_ofFn_ofInjective (axisIndex p k).symm.injective

theorem full (a : Axis p k) : a ∈ axes p k :=
  List.mem_ofFn.mpr ⟨axisIndex p k a,Equiv.symm_apply_apply _ _⟩

structure Script (f : Addr p k n m → Addr p k n m) (paid total : ℕ) where
  code : List (Gate p k n m)
  acts : Gate.run code = f
  tariff : (Gate.trace code).length ≤ paid
  size : code.length ≤ total

namespace Script
variable {f g : Addr p k n m → Addr p k n m} {a b c d : ℕ}

def empty : Script (id : Addr p k n m → _) 0 0 := ⟨[],rfl,le_rfl,le_rfl⟩

def join (s : Script f a b) (t : Script g c d) : Script (g ∘ f) (a+c) (b+d) where
  code := s.code ++ t.code
  acts := by funext x; rw [Gate.run_append,s.acts,t.acts]; rfl
  tariff := by rw [Gate.trace_append,List.length_append]; exact Nat.add_le_add s.tariff t.tariff
  size := by rw [List.length_append]; exact Nat.add_le_add s.size t.size

def retarget (s : Script f a b) (e : f = g) (ha : a ≤ c) (hb : b ≤ d) : Script g c d :=
  ⟨s.code,s.acts.trans e,s.tariff.trans ha,s.size.trans hb⟩

def reverse {e : Equiv.Perm (Addr p k n m)} (s : Script ⇑e a b) : Script ⇑e.symm a b where
  code := Gate.back s.code
  acts := by
    funext x; obtain ⟨x,rfl⟩ := e.surjective x
    rw [Equiv.symm_apply_apply]
    exact (congrArg (Gate.run (Gate.back s.code)) (congrFun s.acts x).symm).trans (Gate.run_back _ _)
  tariff := by rw [Gate.trace_back,List.length_reverse]; exact s.tariff
  size := by simpa only [Gate.back,List.length_map,List.length_reverse] using s.size

end Script

def fan (a : Axis p k) (u : Reserve p k n) (h : u a = 0) :
    Script (Compiles.left (m := m) (fun x : Reserve p k n => x + x a • u)) (2*width p k) (3*width p k) :=
  ⟨StrokeFan.fan (axes p k) a u,
    funext (StrokeFan.fan_run _ (unique p k) full a u h),
    StrokeFan.fan_trace_card_le _ (unique p k) full a u,
    StrokeFan.fan_length_card_le _ (unique p k) full a u⟩

#print axioms Script.join
#print axioms Script.reverse
#print axioms fan
end
end AdaptiveTape.NativeSite.AstraMint.StrokeScript
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
