/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPure

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass BinaryQuery
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
noncomputable section
variable {d m n h c : ℕ}

abbrev Raw (m n : ℕ) := Bits (Arity (m+1) n)

def heads (x : Raw m n) : Bits (m+1) × Bits (m+1) :=
  let a := splitBits (m+1+n) (m+1+n) x
  ((splitBits (m+1) n a.1).1,(splitBits (m+1) n a.2).1)

theorem all_zero (x : Bits (m+1)) (j : Fin (m+1)) (a : x j = 0)
    (b : ∀ i, x (j.succAbove i) = 0) : x = 0 := by
  funext k
  by_cases e : k = j
  · subst k; exact a
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq e; exact b i

variable (p q : Dual d n) (out : Bool) (u : Cut d h c)

theorem pure_heads (axis : ∀ z, (u z).2 = 0 → (p z).1 = 0 ∧ (q z).1 = 0)
    (x : Raw m n) (j : Fin (m+1))
    (e : (regroupFree m out u (physicalLinear j p q x)).2 = 0) : heads x = 0 := by
  obtain ⟨a,b,z⟩ := pure out u _ e
  have l := (axis _ a).1
  have r := (axis _ b).2
  let y := splitBits (m+1+n) (m+1+n) x
  change (p (p.symm ((heads x).1 j,(splitBits (m+1) n y.1).2))).1 = 0 at l
  change (q (q.symm ((heads x).2 j,(splitBits (m+1) n y.2).2))).1 = 0 at r
  rw [LinearEquiv.apply_symm_apply] at l r
  exact Prod.ext (all_zero _ j l (fun i => congrArg (fun t => t.1 0 i) z))
    (all_zero _ j r (fun i => congrArg (fun t => t.2 0 i) z))

theorem same_physical (x : Raw m n) (j k : Fin (m+1)) (e : heads x = 0) :
    physicalLinear j p q x = physicalLinear k p q x := by
  have a (i : Fin (m+1)) : (heads x).1 i = 0 := by rw [e]; rfl
  have b (i : Fin (m+1)) : (heads x).2 i = 0 := by rw [e]; rfl
  let y := splitBits (m+1+n) (m+1+n) x
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · funext t; change p.symm ((heads x).1 j,(splitBits (m+1) n y.1).2) = p.symm ((heads x).1 k,(splitBits (m+1) n y.1).2)
    rw [a,a]
  · funext t; change q.symm ((heads x).2 j,(splitBits (m+1) n y.2).2) = q.symm ((heads x).2 k,(splitBits (m+1) n y.2).2)
    rw [b,b]
  · funext t i; exact (a (j.succAbove i)).trans (a (k.succAbove i)).symm
  · funext t i; exact (b (j.succAbove i)).trans (b (k.succAbove i)).symm

theorem phase_change (dual : ∀ a b, a ⬝ᵥ b = walshSplitDot (p a) (q b))
    (x : Raw m n) (j k : Fin (m+1)) :
    chirp (physicalLinear j p q x) + chirp (physicalLinear k p q x) =
    (heads x).1 j * (heads x).2 j + (heads x).1 k * (heads x).2 k := by
  let y := splitBits (m+1+n) (m+1+n) x
  let t := walshTailDot (splitBits (m+1) n y.1).2 (splitBits (m+1) n y.2).2
  have f (i : Fin (m+1)) : chirp (physicalLinear i p q x) = (heads x).1 i * (heads x).2 i + t := by
    change p.symm ((heads x).1 i,(splitBits (m+1) n y.1).2) ⬝ᵥ
      q.symm ((heads x).2 i,(splitBits (m+1) n y.2).2) = _
    rw [dual,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]; rfl
  rw [f,f,add_add_add_comm,ZModModule.add_self,add_zero]

#print axioms phase_change
#print axioms pure_heads
#print axioms same_physical
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
