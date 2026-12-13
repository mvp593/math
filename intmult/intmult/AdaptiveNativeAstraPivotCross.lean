/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotBoth

/-! Certified cost of a pinned exchange: 4 one-coordinate gathers and
one masked list of ordinary early/late swaps, at most 9a charged swaps.
For an empty second side only the masked swaps are necessary. -/
namespace AdaptiveTape.AstraPivot.Pin
open OAI.Computability.NearSquareRoot.Interchange Pt Both
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {p k : ℕ} {hp : 0 < p} {r : Key k hp} (b : Pin r) {R : Type} [CommRing R]

def adjust : Outer p k R →ₗ[R] R := b.read - LinearMap.proj b.z

theorem adjust_apply (x : Outer p k R) : b.adjust x = b.read x - x b.z := rfl

theorem annihilate (h : b.alt.side ≠ b.ref.side) : b.adjust (b.unit : Outer p k R) = 0 := by
  rw [adjust_apply,read_unit _ h,at_z,sub_self]

def head (x : Outer p k R) := x + b.adjust x • b.unit

def tail (x : Outer p k R) := x + (-b.adjust x) • b.unit

theorem at_head (x : Outer p k R) : b.head x b.z = b.read x := by simp [head,adjust_apply]

theorem off_head (x : Outer p k R) {a : Axis p k} (ha : a ≠ b.z) : b.head x a = x a := by
  simp [head,unit,ha]

theorem undo (h : b.alt.side ≠ b.ref.side) (x : Outer p k R) : b.tail (b.head x) = x := by
  simp [tail,head,b.annihilate h]

theorem diag (x y : Outer p k R) : b.head (cross b.project x y) =
    fun a => if live r a ∧ a ≠ b.z then b.head y a else b.head x a := by
  funext a
  by_cases e : a = b.z
  · subst a; simp [at_head,cross]
  by_cases t : live r a <;> simp [off_head _ _ e,cross,project_eq,unit,e,mask_apply,t]

theorem formula (h : b.alt.side ≠ b.ref.side) :
    ⇑(Relative.exchange (b.project (R := R)) b.idem) =
    Prod.map b.tail b.tail ∘ (partialSwap (fun a => live r a ∧ a ≠ b.z) ∘ Prod.map b.head b.head) := by
  funext x
  apply Prod.ext
  · refine ((congrArg b.tail (b.diag x.1 x.2)).symm.trans (b.undo h _)).symm.trans ?_
    simp only [Function.comp_apply,Prod.map_fst,partialSwap,Prod.map_snd]
  · refine ((congrArg b.tail (b.diag x.2 x.1)).symm.trans (b.undo h _)).symm.trans ?_
    simp only [Function.comp_apply,Prod.map_fst,partialSwap,Prod.map_snd]

theorem absent (h : b.alt.side = b.ref.side) :
    ⇑(Relative.exchange (b.project (R := R)) b.idem) = partialSwap (live r) := by
  funext x; apply Prod.ext <;> funext a <;> by_cases t : live r a <;>
    simp [Relative.exchange,cross,project_eq,b.read_absent h,mask_apply,partialSwap,t]

theorem exchanged : Both (⇑(Relative.exchange (b.project (R := R)) b.idem)) (9*Fintype.card (Axis p k)) := by
  by_cases h : b.alt.side = b.ref.side
  · rw [b.absent h]; exact (Both.mask _).weaken (by omega)
  rw [b.formula h]
  have h₁ : Bank (b.head (R := R)) (2*Fintype.card (Axis p k)) := Bank.gather b.z b.adjust (b.annihilate h)
  have h₂ : Bank (b.tail (R := R)) (2*Fintype.card (Axis p k)) :=
    Bank.gather b.z (-b.adjust) (by rw [LinearMap.neg_apply,show spike b.z = b.unit from rfl,
      b.annihilate h,neg_zero])
  exact (((Both.twice h₁).thenDo (Both.mask _)).thenDo (Both.twice h₂)).weaken (by omega)
end
#print axioms formula
#print axioms exchanged
end AdaptiveTape.AstraPivot.Pin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
