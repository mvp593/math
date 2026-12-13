/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotSteps
import AdaptiveNativeAstraPivotMerged
import AdaptiveNativeAstraPivotVolume

/-! A certificate for a whole live-radix stage with physical suffixes.
`task` is ONE command on an arbitrary reached arithmetic layer, not a
command generating its wires or performing the intervening permutations.
`ledger`, `slot_limit` and `correct` all use the same literal program. -/
namespace AdaptiveTape.AstraPivot.Recipe
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Interchange AdaptiveTape Space
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 512

structure Lot where
  p : ℕ
  hp : Fact p.Prime
  odd : 2 < p
  m : ℕ
  hm : 2 ≤ m
  d : ℕ
  f : ℕ
  G : ℕ
  S : ℕ
  n : ℕ
  shape : Capacity p (adaptiveLabelRadixExponent p m) f m G S = n
  bias : Vec p d →+ Vec p d
  moves : Fin m → Vec p d →+ Vec p d
  X : Lbl p (adaptiveLabelRadixExponent p m) → Fin n → Vec p d

namespace Lot
variable (l : Lot)
instance : Fact l.p.Prime := l.hp
abbrev k := adaptiveLabelRadixExponent l.p l.m
abbrev K := width l.p l.k l.m l.d
abbrev stage := plan l.p l.k l.bias l.moves

def stages := layers (back l.shape l.odd) l.stage (all l.bias l.moves).some l.X

def slots := Pin.schedule l.odd l.f l.stage

def result := merged l.shape l.odd l.bias l.moves l.X

theorem correct (v : Lbl l.p l.k) (z : Fin l.n) : l.result v z = l.bias (l.X v z) +
    ∑ j, l.moves j (l.X v ((NativeFourier.Axis.band l.shape).Q j z)) :=
  merged_eq _ _ _ _ _ _ _

theorem five : l.stages.length = 5 := (count _ _ _ _).trans (Recipe.five l.bias l.moves)

theorem slot_limit : l.slots.length ≤
    4 * (15*hammingReserve l.p l.k+1) * (1+incidence l.p l.k) * Fintype.card (Lbl l.p l.k) :=
  Pin.adaptive _ _ _ _ l.hm

theorem ledger (e : ℕ) : (l.stages.map (fun u => u.total e)).sum =
    registers l.stage*l.d*((l.K+1)*((l.n+1)*(1+Rows.width l.p+2)^e)) + 5 := by
  unfold stages; rw [Recipe.ledger,Recipe.five]

abbrev Visit := Σ t : Lot, Fin t.stages.length

def visit (v : Visit) := v.1.stages.get v.2

theorem task : ∃ e : ℕ, 2 ≤ e ∧
    BoundedTask (fun v : Visit => (visit v).total e) (fun v => (visit v).total e)
      (fun v => (visit v).input) (fun v => (visit v).output) ∧
    ∀ t : Lot, (t.stages.map (fun u => u.total e)).sum =
      registers t.stage*t.d*((t.K+1)*((t.n+1)*(1+Rows.width t.p+2)^e)) + 5 := by
  obtain ⟨e,he,h⟩ := Layer.task
  exact ⟨e,he,h.on visit,fun t => t.ledger e⟩
end Lot
end
#print axioms Lot.correct
#print axioms Lot.slot_limit
#print axioms Lot.task
end AdaptiveTape.AstraPivot.Recipe
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
