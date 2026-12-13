/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexFlow
import AdaptiveWalshFlexIndicator
import AdaptiveWalshFlexRouter

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Space
open Controlled.PositionProgram.FlexStream (ticks deckSize cover within)
open WalshGeneratedPhysical VisitSplice AstraWeighted MultiplierWorkDraft
noncomputable section
set_option maxHeartbeats 450000

def stepTime (p : InterchangeProgram) (P : Parent) := ticks p (predecessor P.k) P.s + P.volume
def stepRoom (P : Parent) := deckSize (predecessor P.k) P.s + P.volume

theorem step_fits (p : InterchangeProgram) (P : Parent) : stepRoom P ≤ stepTime p P :=
  Nat.add_le_add (within p _ _).2 le_rfl

variable {X : Type} {r : Regime X} {P : X → Parent} {q : (i : X) → Gate (P i).k}

theorem passTask (p : InterchangeProgram) (b : GateInfo r P q)
    (hw : ∀ i, (P i).s.w = componentBits (P i).k) :
    ∃ D H : ℕ, ∀ {Y : Type} (pick : Y → X) (x : (y : Y) → (P (pick y)).Bank),
    (∀ y, H*(r.scale (pick y)+1)^D ≤ 2^(predecessor (P (pick y)).k/2-2)) →
    BoundedTask (fun y => stepTime p (P (pick y))) (fun y => stepRoom (P (pick y)))
      (fun y => .fork (r.header (pick y)) (bank (x y))) (fun y => bank (pass (x y) (q (pick y)))) := by
  obtain ⟨e,h,run⟩ := globalTask p P q hw b.shape b.dst b.src
  obtain ⟨d,C,write⟩ := b.mask.bounded
  refine ⟨d+e,1+h,?_⟩
  intro Y pick x fit
  let V y := (P (pick y)).volume
  let T y := stepTime p (P (pick y))
  let U y := stepRoom (P (pick y))
  have ut y : U y ≤ T y := step_fits ..
  have vu y : V y ≤ U y := Nat.le_add_left ..
  have small y : (r.scale (pick y)+1)^d ≤ U y := by
    apply le_trans _ ((fit y).trans ((cover _ _ (b.shape.large _) (P (pick y)).hl).trans
      ((within p _ _).1.trans (Nat.le_add_right ..))))
    exact (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d e)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have maskSize y : size (flags (P (pick y)) (q (pick y))) ≤ 2 * V y := by
    simp only [flags,Bits.size_word,List.length_ofFn,extent,V,Parent.volume]
    ring_nf; omega
  have flagTask : BoundedTask U U (fun y => r.header (pick y))
      (fun y => send (flags (P (pick y)) (q (pick y)))) := by
    apply (write.on pick).bound (C+3) (C+3) <;> intro y
    all_goals
      have := Nat.mul_le_mul_left C (small y)
      have := maskSize y
      have := vu y
      rw [Nat.add_mul,Nat.mul_succ]; omega
  have first := (flagTask.mono ut (fun _ => le_rfl)).headOnly (fun y => bank (x y))
    (fun y => ((P (pick y)).words_le (x y)).trans (vu y)) ut
  have raw := run pick x (fun y => le_trans (by gcongr <;> omega) (fit y))
  have moved : BoundedTask T U (fun y => .fork (r.header (pick y)) (bank (x y)))
      (fun y => bank (global (b.shape.large (pick y)) (q (pick y)) (x y))) :=
    BoundedTask.mono raw (fun _ => Nat.le_add_right ..) (fun _ => Nat.le_add_right ..)
  have blend := selectTask (P ∘ pick) (fun y => b.shape.large (pick y)) (fun y => q (pick y)) x
  exact (first.fan (moved.retain ut) ut).pipe (blend.mono (fun y => (vu y).trans (ut y)) vu)

#print axioms passTask
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
