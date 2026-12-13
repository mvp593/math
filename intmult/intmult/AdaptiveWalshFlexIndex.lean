/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexGateRun

namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication Code Strip Space Staff Carry PhysicalWalshNode
open _root_.AdaptiveTape.MultiplierWorkDraft
noncomputable section
set_option maxHeartbeats 460000
variable {X : Type} {r : Regime X} {a : X → ℕ} {s : X → Shape}

structure Known (r : Regime X) (a : X → ℕ) (s : X → Shape) : Prop where
  large : ∀ i, 4 ≤ a i
  level : ∀ i, 0 < (s i).level
  arity : Realizes r a
  span : Realizes r (fun i => spanBits (a i) (s i))
  width : Realizes r (fun i => (s i).w+1)
  high : Figure r (fun i => (s i).pref)
  low : Figure r (fun i => (s i).suff)

abbrev Index (r : Regime X) (u : (i : X) → Fin (a i+1)) := Realizes r (fun i => (u i).val)

variable {u v z : (i : X) → Fin (a i+1)}

theorem sameIndex (hu : Index r u) (hv : Index r v) : Classified r (fun i => u i = v i) := by
  have b := (Realizes.plus (Realizes.minused hu hv) (Realizes.minused hv hu)).below (Realizes.fix 1)
  convert b using 1
  funext i
  exact propext (by omega)

theorem swapIndex (hu : Index r u) (hv : Index r v) (hz : Index r z) :
    Index r (fun i => Equiv.swap (u i) (v i) (z i)) := by
  have t := Realizes.select hv (Realizes.select hu hz (sameIndex hz hv)) (sameIndex hz hu)
  unfold Index
  convert t using 1
  funext i
  simp only [Equiv.swap_apply_def]
  split_ifs <;> rfl

variable (p : InterchangeProgram) (b : Known r a s)
include b

theorem knownCenter : GateRun p r a s (fun i => PhysicalWalshNode.xor (a i)
    (destination (b.large i),origin (b.large i)) (s i)) := by
  have half := b.arity.dividing (Realizes.fix 2)
  apply centerRun p b.large b.level b.width _ b.span
  · exact b.low.multiplied ((Figure.natural 2).repeated
      (((b.arity.minused half).minused (Realizes.fix 2)).times b.span))
  · exact (Figure.natural 2).repeated (b.high.short_log.plus (half.times b.span))

theorem knownAxis (hu : Index r u) (hv : Index r v) :
    GateRun p r a s (fun i => Route.axisSwap (u i) (v i) (s i)) := by
  have same := sameIndex hu hv
  have lt := Realizes.below hu hv
  have small : Realizes r (fun i => min (u i).val (v i).val) := by
    convert Realizes.select hu hv lt using 1
    funext i; split <;> omega
  have big : Realizes r (fun i => max (u i).val (v i).val) := by
    convert Realizes.select hv hu lt using 1
    funext i; split <;> omega
  have all : Realizes r (fun i => grow (a i+1) (s i).level) := by
    convert (b.arity.plus (Realizes.fix 1)).times b.span using 1
    funext i
    unfold spanBits grow
    rw [Nat.mul_left_comm (a i+1) 2,← pow_succ',Nat.sub_add_cancel (b.level i)]
  have pre := (b.high.short_log.plus all).select (b.high.short_log.plus (small.times b.span)) same
  have gap := (Realizes.fix 0).select (((big.minused small).minused (Realizes.fix 1)).times b.span) same
  have wing := (Realizes.fix 0).select b.span same
  have trail := (Realizes.fix 0).select ((b.arity.minused big).times b.span) same
  apply axisRun p b.large b.level b.width u v
  · refine Regime.Has.pair (show Realizes r (fun i => (rectangle (u i) (v i) (s i)).pre) from ?_)
      (Regime.Has.pair (show Realizes r (fun i => (rectangle (u i) (v i) (s i)).gap) from ?_)
        (show Realizes r (fun i => (rectangle (u i) (v i) (s i)).wing) from ?_))
    · convert pre using 1
      funext i
      have hp : 1 ≤ (s i).pref := (s i).pref_pos
      simp only [rectangle,SlotSwap.geometry,groups,Nat.div_one,max_eq_right hp]
      split <;> rfl
    · convert gap using 1
      funext i; unfold rectangle; split <;> rfl
    · convert wing using 1
      funext i; unfold rectangle; split <;> rfl
  · convert ((Figure.natural 2).repeated trail).multiplied b.low using 1
    funext i; unfold tailCount; split <;> simp [SlotSwap.stride,SlotSwap.trailBits,ElementarySchedule.slotWidth,spanBits]

#print axioms knownAxis
#print axioms knownCenter
#print axioms swapIndex
end
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
