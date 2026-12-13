/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeScript
import AdaptiveNativeStrokeGather

namespace AdaptiveTape.NativeSite.AstraMint.StrokeScript
open AstraPivot
noncomputable section
variable {p k n m : ℕ}

private theorem count (s : Bool) (a : Axis p k) (φ : Reserve p k n →ₗ[ZMod n] ZMod n)
    (l : List (Axis p k)) : (StrokeGather.gather (m := m) s a φ l).length ≤ 3*l.length := by
  induction l with
  | nil => simp [StrokeGather.gather]
  | cons b l ih =>
    have h : (StrokeGather.stroke (m := m) s a b (φ (spike b))).length ≤ 3 := by
      cases s <;> by_cases e : b = a <;> simp [StrokeGather.stroke,e]
    unfold StrokeGather.gather at *
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    exact (Nat.add_le_add h ih).trans (by omega)

def gather (s : Bool) (a : Axis p k) (φ : Reserve p k n →ₗ[ZMod n] ZMod n)
    (h : φ (spike a) = 0) : Script (StrokeGather.targetAddr (m := m) s a φ)
      (2*width p k) (3*width p k) where
  code := StrokeGather.gather s a φ (axes p k)
  acts := funext (StrokeGather.gather_run s a φ h (unique p k) full)
  tariff := (StrokeGather.gather_trace_length_le s a φ _).trans
    (Nat.mul_le_mul_left 2 (StrokeFan.fan_card_length _ (unique p k) full).le)
  size := (count s a φ _).trans
    (Nat.mul_le_mul_left 3 (StrokeFan.fan_card_length _ (unique p k) full).le)

def both (a : Axis p k) (φ : Reserve p k n →ₗ[ZMod n] ZMod n) (h : φ (spike a) = 0) :
    Script (Compiles.twin (m := m) (Prod.map (StrokeGather.target a φ) (StrokeGather.target a φ)))
      (4*width p k) (6*width p k) :=
  ((gather (m := m) false a φ h).join (gather true a φ h)).retarget rfl (by omega) (by omega)

#print axioms gather
#print axioms both
end
end AdaptiveTape.NativeSite.AstraMint.StrokeScript
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
