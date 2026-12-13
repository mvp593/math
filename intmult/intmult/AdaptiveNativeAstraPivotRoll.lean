/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotDriver
import AdaptiveNativeAstraFourierPredict

/-! # Assemble all clock columns of the literal low-rank stage, and iterate it -/
namespace AdaptiveTape.AstraPivot
open NativeSite NativeFourier AdaptiveNativeDigitOrdinal
open OAI.Computability.NearSquareRoot.Interchange StageScript
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

section
variable (a : Slice) {k : ℕ} {D : Swaps a.m a.S} (W : Placement a.p k D) (hp : 2 < a.p)
    {U : Type} (prefixes : (U × Lbl a.p k) ≃ Fin a.layout.pre)

def step (x : Pencil.Data a) (s : ℕ) : Pencil.Data a := fun z =>
  let d := (idxEquiv.trans (finCongr a.layout.count)).symm z
  let h := prefixes.symm d.1.1
  execute a W hp s (fun v => prefixes (h.1,v)) x h.2 d.2 d.1.2

theorem step_eq (s : ℕ) (hs : s < a.tree.stageLen) (x : Pencil.Data a) :
    step a W hp prefixes x s = Pencil.stage a D 0 s x := by
  funext z
  obtain ⟨⟨⟨u,t⟩,d⟩,rfl⟩ := (idxEquiv.trans (finCongr a.layout.count)).surjective z
  obtain ⟨⟨u,v⟩,rfl⟩ := prefixes.surjective u
  simp only [step,Equiv.symm_apply_apply]
  exact congrFun (execute_eq a W hp s hs (fun v => prefixes (u,v)) x v d) t

def roll (x : Pencil.Data a) : Pencil.Data a :=
  (List.range a.tree.stageLen).foldl (step a W hp prefixes) x

theorem roll_eq (x : Pencil.Data a) : roll a W hp prefixes x = Pencil.run a D 0 x := by
  have h (s : ℕ) (hs : s ≤ a.tree.stageLen) :
      (List.range s).foldl (step a W hp prefixes) x =
      ((List.range s).map (Pencil.stage a D 0)).reverse.prod x := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
        step_eq _ _ _ _ s hs,ih (by omega)]
      rw [List.map_append,List.reverse_append,List.prod_append,List.map_singleton,
        List.reverse_singleton,List.prod_singleton,Module.End.mul_apply]
  exact h _ le_rfl
end

structure Grouping (B : Batch) (p k : ℕ) where
  W : Placement p k B.swaps
  Extra : Type
  head : (Extra × Lbl p k) ≃ Fin B.P

namespace Grouping
variable {B : Batch} {p k n : ℕ} [Fact p.Prime] (M : Grouping B p k)

def extend {X Y : Type} {P b : ℕ} (h : X × Y ≃ Fin P) :
    ((X × Fin b) × Y) ≃ Fin (P*b) :=
  (Equiv.prodAssoc X (Fin b) Y).trans (((Equiv.refl X).prodCongr (Equiv.prodComm _ _)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans ((h.prodCongr (Equiv.refl _)).trans finProdFinEquiv)))

variable (hp : 2 < p) (hn : B.N = n)

def apply (hp : 2 < p) (hn : B.N = n) (x : Fin n → ZMod p) : Fin n → ZMod p :=
  B.push hn (fun r => roll (B.pencil p r) M.W hp (extend M.head) (B.pull hn x r))

theorem apply_eq (x : Fin n → ZMod p) : M.apply hp hn x = B.predict hn x := by
  have h (r : Fin B.R) :
      roll (B.pencil p r) M.W hp (extend M.head) (B.pull hn x r) = B.rowPredict p r (B.pull hn x r) :=
    roll_eq _ _ _ _ _
  funext z
  exact congrFun (h ((B.addr hn).symm z).1) ((B.addr hn).symm z).2
end Grouping
end
#print axioms step_eq
#print axioms roll_eq
#print axioms Grouping.apply_eq
end AdaptiveTape.AstraPivot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
