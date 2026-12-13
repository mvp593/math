/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexShearBlock

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass
noncomputable section

structure FreeEnd (n h c s : ℕ) extends ShearBlock n h c s where
  slots : Bits n ≃ₗ[ZMod 2] Bits h × Bits c × Bits s
  refPhase : Bilinear n
  altPhase : Bilinear n
  constant : ∀ x y, (base x).2 = (base y).2 →
    altPhase x x + refPhase x x = altPhase y y + refPhase y y

namespace FreeEnd
variable {n h c s : ℕ} (E : FreeEnd n h c s)

def wire := E.slots.trans E.base.symm
def keys := E.wire.trans E.stitch
def front : Signed n := ⟨E.wire,fun z => E.refPhase (E.wire z) (E.wire z)⟩
def back : Signed n := ⟨E.wire.symm,fun x => E.refPhase x x⟩
def fourier := partialChart E.slots E.slots

theorem wire_eq (z : Bits n) : E.base (E.wire z) = E.slots z := E.base.apply_symm_apply _
theorem unwire (x : Bits n) : E.slots (E.wire.symm x) = E.base x := E.slots.apply_symm_apply _
theorem fst (z : Bits n) : (E.keys z).1 = (E.slots z).1 := by
  have a := congrArg Prod.fst (E.wire_eq z)
  exact a
theorem resid (z x : Bits n) : (E.keys z).2 = (E.alt x).2 ↔ (E.slots z).2 = (E.base x).2 := by
  rw [← E.wire_eq z]; exact (E.fiber_iff (E.wire z) x).symm

def cost (z : Bits n) := (E.slots z).1 ⬝ᵥ E.delta (E.wire z) +
  (E.altPhase (E.wire z) (E.wire z) + E.refPhase (E.wire z) (E.wire z))

variable (T : FreeEnd n c h s) (S : FreeEnd n h c s)

def flipKeys (h c s : ℕ) : (Bits c × Bits h × Bits s) ≃ₗ[ZMod 2] Bits h × Bits c × Bits s where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def link := T.keys.trans ((flipKeys h c s).trans S.keys.symm)
def bridge : Signed n := ⟨link T S,fun z => T.cost z + S.cost (link T S z)⟩
def pivot (y x : Bits n) := T.keys.symm ((S.alt x).2.1,(T.alt y).2)

theorem linked (z : Bits n) : S.keys (link T S z) =
    ((T.keys z).2.1,(T.keys z).1,(T.keys z).2.2) := S.keys.apply_symm_apply _

theorem support (z y x : Bits n) :
    (T.slots z).2 = (T.base y).2 ∧ (S.slots (link T S z)).2 = (S.base x).2 ↔
    z = pivot T S y x ∧ (T.alt y).2.2 = (S.alt x).2.2 := by
  rw [← T.resid,← S.resid,linked,pivot,LinearEquiv.eq_symm_apply]
  change _ ∧ ((T.keys z).1,(T.keys z).2.2) = (S.alt x).2 ↔ _
  constructor
  · rintro ⟨a,b⟩
    have f := congrArg Prod.fst b
    have g := congrArg Prod.snd b
    exact ⟨Prod.ext f a,(congrArg Prod.snd a).symm.trans g⟩
  · rintro ⟨a,b⟩; rw [a]; exact ⟨rfl,Prod.ext rfl b⟩

#print axioms support
end FreeEnd
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
