/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPack
import AdaptiveWalshFlexSignedAt

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Matrix
open private p from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 540000
variable {X : Type} {r : Regime X} {P : X → Parent} {k n d m : ℕ}

def phase (u : Coordinates n d m) : Bilinear n :=
  let l := LinearMap.proj (0 : Fin 1) ∘ₗ LinearMap.fst _ _ _ ∘ₗ LinearMap.fst _ _ _ ∘ₗ u.toLinearMap
  let h := LinearMap.proj (0 : Fin 1) ∘ₗ LinearMap.snd _ _ _ ∘ₗ LinearMap.fst _ _ _ ∘ₗ u.toLinearMap
  (dotProductBilin (ZMod 2) (ZMod 2)).compl₁₂ l h

def transition (u v : Coordinates n d m) : Signed n :=
  ⟨u.trans v.symm, fun x => phase u x x⟩

theorem transition_at (u v : (i : X) → LocalChart (P i).k)
    (steps : ∀ {I : Type} {s : Regime I} (j : I → X), Access s r j →
      Realized s (fun i => P (j i)) (fun i => u (j i)) ∧
      Realized s (fun i => P (j i)) (fun i => v (j i))) :
    SignedAt r (n:=fun i => A (P i).k) (fun i => transition (u i) (v i)) := by
  refine ⟨fun i => phase (u i),fun _ _ => rfl,?_⟩
  intro I s j g x y hx hy
  obtain ⟨a,b⟩ := steps j g
  have h := (a x).mp hx
  refine ⟨(b _).mpr ?_,h.1.1.dot ((a y).mp hy).2.1⟩
  simp only [transition,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact h

def enter (k : ℕ) (j : Fin (p k+1)) : Chart k :=
  fun v => transition (inside k false) (outside (k:=k) j v)

def leave (k : ℕ) (j : Fin (p k+1)) : Chart k :=
  fun w => transition (outside (k:=k) j w) (inside k true)

theorem enter_generated (b : Environment r P) (q : (i : X) → Fin (p (P i).k+1))
    (hq : r.Has (fun i => tally (q i).val)) :
    Generated r (k:=fun i => (P i).k) (fun i => enter (P i).k (q i)) := by
  apply generateBy b
  intro I s j g v hv
  refine transition_at (P:=fun i => P (j i)) (fun i => inside (P (j i)).k false)
    (fun i => outside (k:=(P (j i)).k) (q (j i)) (v i)) ?_
  intro J t l a
  have e := (g.trans a).env b
  exact ⟨inside_at e false,outside_at e (fun i => q (j (l i))) (fun i => v (l i))
    ((g.trans a).get hq) (a.get hv)⟩

theorem leave_generated (b : Environment r P) (q : (i : X) → Fin (p (P i).k+1))
    (v : (i : X) → WalshFilmLabel (P i).k) (hq : r.Has (fun i => tally (q i).val))
    (hv : r.Has (fun i => Gather.key (v i))) :
    Generated r (k:=fun i => (P i).k) (fun i _ => leave (P i).k (q i) (v i)) := by
  apply generateBy b
  intro I s j g _ _
  refine transition_at (P:=fun i => P (j i)) (fun i => outside (k:=(P (j i)).k) (q (j i)) (v (j i)))
    (fun i => inside (P (j i)).k true) ?_
  intro J t l a
  have e := (g.trans a).env b
  exact ⟨outside_at e (fun i => q (j (l i))) (fun i => v (j (l i)))
    ((g.trans a).get hq) ((g.trans a).get hv),inside_at e true⟩

#print axioms enter_generated
#print axioms leave_generated
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
